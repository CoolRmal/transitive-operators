module

public import TransitiveOperators.Approx.BlockAlgebraRepresentation
public import TransitiveOperators.Approx.ContinuousInvertibleApprox
public import TransitiveOperators.Approx.Blocks
public import TransitiveOperators.Approx.Similarity
public import TransitiveOperators.Approx.TriangularSpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Continuous corrections in the finite-block spectral pencil

The spectral pencil of an orthogonal sum of finite blocks admits small continuous
corrections to invertibility on bounded portions of a line. The corrections preserve
the blocks and can be supported close to the noninvertible portion.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem finite_spectrum_of_finiteDimensional [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) : (spectrum ℂ A).Finite := by
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) H).symm
  rw [← AlgEquiv.spectrum_eq e A]
  exact Module.End.finite_spectrum _

set_option maxHeartbeats 500000 in
private theorem exists_supported_pencil_correction_lp {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, Nontrivial (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (p : lp (fun i ↦ E i →L[ℂ] E i) ∞) (o v : ℂ)
    {l r a b γ : ℝ} (hlr : l < r) (hγ : 0 < γ) {V : Set ℝ} (hV : IsOpen V)
    (hVb : V ⊆ Icc a b)
    (hinv : ∀ t ∈ Icc l r, t ∉ V →
      o + v * (t : ℂ) ∉ spectrum ℂ (blockAlgebraRepresentation p)) :
    ∃ g : ℝ → lp (fun i ↦ E i →L[ℂ] E i) ∞, UniformContinuous g ∧ (∀ t ∉ V, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ γ) ∧
      ∀ t ∈ Icc l r, IsUnit (blockAlgebraRepresentation p -
        algebraMap ℂ (lp E 2 →L[ℂ] lp E 2) (o + v * (t : ℂ)) -
        blockAlgebraRepresentation (g t)) := by
  let A := lp (fun i ↦ E i →L[ℂ] E i) ∞
  let q (t : ℝ) : A := p - algebraMap ℂ A (o + v * (t : ℂ))
  have hq : Continuous q := continuous_const.sub
    ((continuous_algebraMap ℂ A).comp (by fun_prop))
  have hqmap (t : ℝ) :
      blockAlgebraRepresentation (q t) = blockAlgebraRepresentation p -
        algebraMap ℂ (lp E 2 →L[ℂ] lp E 2) (o + v * (t : ℂ)) := by
    unfold q
    rw [map_sub, AlgHom.commutes]
  have hqinv (t : ℝ) (ht : t ∈ Icc l r) (ht' : t ∉ V) : IsUnit (q t) := by
    apply (isUnit_blockAlgebraRepresentation_iff _).mp
    rw [hqmap]
    exact IsUnit.sub_iff.mp (spectrum.notMem_iff.mp (hinv t ht ht'))
  obtain ⟨f, hfc, hf₀, hfn, hfi⟩ :=
    exists_supported_unit_correction_lp (B := fun i ↦ E i →L[ℂ] E i)
      (fun _ ↦ finite_spectrum_of_finiteDimensional) q hq hlr hγ hV hVb hqinv
  refine ⟨f, hfc, hf₀, hfn, fun t ht ↦ ?_⟩
  have h := (hfi t ht).map (blockAlgebraRepresentation (F := E))
  rw [map_sub, hqmap] at h
  exact h

set_option maxHeartbeats 500000 in
/-- A finite-block operator has a small continuous pencil correction along any affine real line.
The correction is supported in a prescribed bounded open neighborhood of the noninvertible
portion, and every correction operator leaves the original blocks invariant. -/
theorem exists_supported_pencil_correction_of_finite_blocks
    (A : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (F i)]
    (hortho : Pairwise (fun i j ↦ F i ⟂ F j)) (htotal : (⨆ i, F i).topologicalClosure = ⊤)
    (hA : ∀ i x, x ∈ F i → A x ∈ F i) (o v : ℂ)
    {l r a b γ : ℝ} (hlr : l < r) (hγ : 0 < γ) {V : Set ℝ} (hV : IsOpen V)
    (hVb : V ⊆ Icc a b)
    (hinv : ∀ t ∈ Icc l r, t ∉ V → o + v * (t : ℂ) ∉ spectrum ℂ A) :
    ∃ g : ℝ → H →L[ℂ] H, UniformContinuous g ∧ (∀ t ∉ V, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ γ) ∧
      (∀ t ∈ Icc l r,
        IsUnit (A - algebraMap ℂ (H →L[ℂ] H) (o + v * (t : ℂ)) - g t)) ∧
      ∀ i t x, x ∈ F i → g t x ∈ F i := by
  classical
  let ι := {i : ℕ // F i ≠ ⊥}
  let G (i : ι) := F i
  let : ∀ i : ι, Nontrivial (G i) := fun i ↦ Submodule.nontrivial_iff_ne_bot.mpr i.property
  let w (i : ι) := (G i).subtypeₗᵢ
  have horth : OrthogonalFamily ℂ (fun i : ι ↦ G i) w :=
    fun i j hij x y ↦ (hortho (fun h ↦ hij (Subtype.ext h))).inner_eq x.property y.property
  have hG : (⨆ i : ι, G i) = ⨆ i, F i := by
    apply le_antisymm
    · exact iSup_le fun i ↦ le_iSup F i.val
    · apply iSup_le
      intro i
      by_cases hi : F i = ⊥
      · rw [hi]
        exact bot_le
      · exact le_iSup G ⟨i, hi⟩
  let hf := IsHilbertSum.mkInternal G horth (hG ▸ htotal.ge)
  let e := hf.linearIsometryEquiv
  let R (i : ι) := compressTo (G i) A
  have hR (i : ι) : ‖R i‖ ≤ ‖A‖ := by
    apply opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    exact ((G i).norm_orthogonalProjectionOnto_apply_le _).trans (A.le_opNorm (x : H))
  let p : lp (fun i : ι ↦ G i →L[ℂ] G i) ∞ :=
    ⟨R, memℓp_infty_iff.mpr ⟨‖A‖, by rintro _ ⟨i, rfl⟩; exact hR i⟩⟩
  let Φ := blockAlgebraRepresentation (F := fun i : ι ↦ G i)
  have heA : e.conjStarAlgEquiv A = Φ p := by
    ext1 x
    apply e.symm.injective
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    apply HasSum.unique (((hf.hasSum_linearIsometryEquiv_symm x).map A.toAddMonoidHom A.continuous)) _
    have h := hf.hasSum_linearIsometryEquiv_symm (Φ p x)
    convert h using 1
    ext1 i
    change A (x i : H) = (compressTo (G i) A (x i) : H)
    rw [compressTo_apply]
    exact ((G i).starProjection_eq_self_iff.mpr (hA i _ (x i).property)).symm
  have hpσ (t : ℝ) (ht : t ∈ Icc l r) (ht' : t ∉ V) :
      o + v * (t : ℂ) ∉ spectrum ℂ (Φ p) := by
    rw [← heA, spectrum_conjStarAlgEquiv]
    exact hinv t ht ht'
  obtain ⟨f, hfc, hf₀, hfn, hfi⟩ :=
    exists_supported_pencil_correction_lp p o v hlr hγ hV hVb hpσ
  let g (t : ℝ) := e.symm.conjStarAlgEquiv (Φ (f t))
  have hconj : Isometry e.symm.conjStarAlgEquiv := isometry_conjStarAlgEquiv _
  have hΦc : UniformContinuous Φ :=
    (lipschitz_blockAlgebraRepresentation (F := fun i : ι ↦ G i)).uniformContinuous
  refine ⟨g, hconj.uniformContinuous.comp (hΦc.comp hfc),
    fun t ht ↦ by simp [g, hf₀ t ht], ?_, ?_, ?_⟩
  · intro t
    rw [show g t = _ from rfl, norm_conjStarAlgEquiv]
    exact (norm_blockAlgebraRepresentation_le (f t)).trans (hfn t)
  · intro t ht
    have ht' := hfi t ht
    change IsUnit (Φ p - _ - Φ (f t)) at ht'
    rw [← heA] at ht'
    let Q := e.symm.conjStarAlgEquiv.toAlgEquiv
    have ht'' := ht'.map Q
    rw [map_sub, map_sub, AlgEquiv.commutes] at ht''
    have hconjA : Q (e.conjStarAlgEquiv A) = A := by
      change (e.conjStarAlgEquiv).symm (e.conjStarAlgEquiv A) = A
      exact StarAlgEquiv.symm_apply_apply _ _
    rw [hconjA] at ht''
    exact ht''
  · intro i t x hx
    by_cases hi : F i = ⊥
    · rw [hi, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · let k : ι := ⟨i, hi⟩
      let y : G k := ⟨x, hx⟩
      have hy : e.symm (lp.single 2 k y) = x := by
        rw [hf.linearIsometryEquiv_symm_apply_single]
        rfl
      rw [← hy, show g t = _ from rfl, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
      have hsingle : Φ (f t) (lp.single 2 k y) = lp.single 2 k (f t k y) :=
        lpMapCLM_single (p := 2) (fun i ↦ f t i) (f t).property k y
      rw [hsingle, hf.linearIsometryEquiv_symm_apply_single]
      exact (f t k y).property

end TransitiveOperators
