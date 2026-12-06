module

public import TransitiveOperators.Approx.BlockInvertibleInterpolation
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous approximation by invertibles on an interval

A continuous function into an algebra with dense invertibles can be approximated by
invertible-valued paths when nearby invertibles admit controlled interpolation.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace TransitiveOperators

private theorem exists_glued_path {E : Type*} [TopologicalSpace E]
    (x : ℕ → ℝ) (hx : StrictMono x) (y : ℕ → E) (P : ℕ → ℝ → E)
    (hP₀ : ∀ k, P k 0 = y k) (hP₁ : ∀ k, P k 1 = y (k + 1))
    (hPc : ∀ k, Continuous (P k)) (n : ℕ) :
    ∃ Y : ℝ → E, Continuous Y ∧ Y (x n) = y n ∧
      ∀ k < n, EqOn Y (fun t ↦ P k ((t - x k) / (x (k + 1) - x k)))
        (Icc (x k) (x (k + 1))) := by
  induction n with
  | zero => exact ⟨fun _ ↦ y 0, continuous_const, rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨Y, hYc, hYend, hY⟩ := ih
    let p (t : ℝ) := P n ((t - x n) / (x (n + 1) - x n))
    have hleft : p (x n) = y n := by simpa [p] using hP₀ n
    have hright : p (x (n + 1)) = y (n + 1) := by
      simpa [p, (sub_pos.mpr (hx (Nat.lt_succ_self n))).ne'] using hP₁ n
    have hpc : Continuous p := (hPc n).comp (by fun_prop)
    let Z := (Iic (x n)).piecewise Y p
    have hZc : Continuous Z := by
      refine hYc.piecewise (fun t ht ↦ ?_) hpc
      obtain rfl := mem_singleton_iff.mp (frontier_Iic_subset _ ht)
      rw [hYend, hleft]
    refine ⟨Z, hZc, ?_, ?_⟩
    · simpa [Z, not_le.mpr (hx (Nat.lt_succ_self n))] using hright
    · intro k hk t ht
      rcases (Nat.le_of_lt_succ hk).lt_or_eq with hkn | rfl
      · unfold Z
        rw [piecewise_eq_of_mem (s := Iic (x n)) (f := Y) (g := p)
          (ht.2.trans (hx.monotone (Nat.succ_le_of_lt hkn)))]
        exact hY k hkn ht
      · by_cases he : t ≤ x k
        · have hte : t = x k := he.antisymm ht.1
          subst t
          change Z (x k) = p (x k)
          simpa [Z] using hYend.trans hleft.symm
        · change Z t = p t
          simp [Z, he]

private theorem exists_mem_mesh_interval {x : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (x 0) (x n)) :
    ∃ k < n, t ∈ Icc (x k) (x (k + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ x n
    · by_cases h₀ : n = 0
      · subst n
        exact ⟨0, by decide, ht⟩
      · obtain ⟨k, hk, hkt⟩ := ih (Nat.pos_of_ne_zero h₀) ⟨ht.1, h⟩
        exact ⟨k, hk.trans (Nat.lt_succ_self n), hkt⟩
    · exact ⟨n, Nat.lt_succ_self n, (lt_of_not_ge h).le, ht.2⟩

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A continuous curve can be approximated by a continuous invertible-valued curve on a
compact interval if invertibles are dense and the controlled unitary paths exist. The
approximant is defined continuously on the whole line. -/
theorem exists_continuous_unit_approximation_on_Icc
    (hd : ∀ x : A, ∀ ε > 0, ∃ y : A, IsUnit y ∧ ‖y - x‖ < ε)
    (hpath : ∀ u : A, u ∈ unitary A → ∃ U : ℝ → A,
      U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary A) ∧ Continuous U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : A, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖)
    (f : ℝ → A) (hf : Continuous f) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ Y : ℝ → A, Continuous Y ∧
      ∀ t ∈ Icc a b, IsUnit (Y t) ∧ ‖Y t - f t‖ < ε := by
  let τ := ε / 12
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let K := f '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image hf
  obtain ⟨δ, hδ, hδnorm⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt CFC.abs
      (fun _ _ ↦ CFC.continuous_abs.continuousAt) (Metric.dist_mem_uniformity hτ))
  let η := min δ τ / 2
  have hη : 0 < η := half_pos (lt_min hδ hτ)
  have hηδ : 2 * η ≤ δ := by dsimp [η]; linarith [min_le_left δ τ]
  have hητ : 2 * η ≤ τ := by dsimp [η]; linarith [min_le_right δ τ]
  obtain ⟨ρ, hρ, hρf⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc a b) hf.continuousOn) η hη
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / ρ)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let w := (b - a) / (n : ℝ)
  have hw : 0 < w := div_pos (sub_pos.mpr hab) hn'
  have hwρ : w < ρ := by
    apply (div_lt_iff₀ hn').mpr
    have h := (div_lt_iff₀ hρ).mp hm
    dsimp [n]
    push_cast
    nlinarith
  let x (k : ℕ) := a + (k : ℝ) * w
  have hx : StrictMono x := fun k l hkl ↦ by
    dsimp [x]
    gcongr
  have hx₀ : x 0 = a := by simp [x]
  have hxn : x n = b := by
    dsimp [x, w]
    rw [mul_div_cancel₀ _ hn'.ne']
    ring
  have hxw (k : ℕ) : x (k + 1) - x k = w := by
    dsimp [x]
    push_cast
    ring
  have hxmem (k : ℕ) (hk : k ≤ n) : x k ∈ Icc a b :=
    ⟨hx₀ ▸ hx.monotone (Nat.zero_le _), hxn ▸ hx.monotone hk⟩
  choose y hyu hy using fun k ↦ hd (f (x k)) η hη
  choose P hP₀ hP₁ hPc hP using fun k ↦
    exists_controlled_invertible_path hpath (hyu k) (hyu (k + 1))
  obtain ⟨Y, hYc, _, hY⟩ := exists_glued_path x hx y P hP₀ hP₁ hPc n
  refine ⟨Y, hYc, fun t ht ↦ ?_⟩
  obtain ⟨k, hk, hkt⟩ := exists_mem_mesh_interval (x := x) (t := t) hn
    (by rwa [hx₀, hxn])
  have hxt : ‖f t - f (x k)‖ < η := by
    rw [← dist_eq_norm]
    apply hρf t ht (x k) (hxmem k hk.le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkt.1)]
    exact (sub_le_sub_right hkt.2 _).trans_lt (hxw k ▸ hwρ)
  have hxk : ‖f (x (k+1)) - f (x k)‖ < η := by
    rw [← dist_eq_norm]
    apply hρf _ (hxmem (k + 1) hk) _ (hxmem k hk.le)
    rw [Real.dist_eq, hxw, abs_of_pos hw]
    exact hwρ
  have hyk : ‖y (k + 1) - f (x k)‖ < 2 * η := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y (k + 1)) (f (x (k + 1))) (f (x k)),
      hy (k + 1)]
  have hCFC (z : A) (hz : ‖z - f (x k)‖ < 2 * η) :
      ‖CFC.abs z - CFC.abs (f (x k))‖ < τ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    have hd' : dist (f (x k)) z < δ := by
      rw [dist_comm, dist_eq_norm]
      exact hz.trans_le hηδ
    exact hδnorm hd' ⟨x k, hxmem _ hk.le, rfl⟩
  have hsep : ‖y (k + 1) - y k‖ < 3 * η := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y (k + 1)) (f (x k)) (y k),
      norm_sub_rev (f (x k)) (y k), hy k]
  have habs : ‖CFC.abs (y (k + 1)) - CFC.abs (y k)‖ < 2 * τ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (CFC.abs (y (k + 1))) (CFC.abs (f (x k)))
      (CFC.abs (y k)), norm_sub_rev (CFC.abs (f (x k))) (CFC.abs (y k)),
      hCFC _ hyk, hCFC (y k) ((hy k).trans (by linarith))]
  let s := (t - x k) / (x (k + 1) - x k)
  have hs : s ∈ Icc 0 1 := by
    rw [show s = (t - x k) / w from by dsimp [s]; rw [hxw]]
    exact ⟨div_nonneg (sub_nonneg.mpr hkt.1) hw.le,
      (div_le_one hw).mpr ((sub_le_sub_right hkt.2 _).trans_eq (hxw k))⟩
  have hp := hP k s hs
  rw [hY k hk hkt]
  refine ⟨hp.1, ?_⟩
  have hbnd := norm_sub_le_norm_sub_add_norm_sub (P k s) (y k) (f t)
  have hbnd' := norm_sub_le_norm_sub_add_norm_sub (y k) (f (x k)) (f t)
  dsimp [τ] at *
  linarith [hp.2, hy k, norm_sub_rev (f (x k)) (f t)]

/-- If the noninvertible portion of a continuous curve is contained in a bounded open
set, the correction can be chosen to vanish outside that open set. -/
theorem exists_supported_unit_correction_on_Icc
    (hd : ∀ x : A, ∀ ε > 0, ∃ y : A, IsUnit y ∧ ‖y - x‖ < ε)
    (hpath : ∀ u : A, u ∈ unitary A → ∃ U : ℝ → A,
      U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary A) ∧ Continuous U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : A, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖)
    (f : ℝ → A) (hf : Continuous f) {l r a b γ : ℝ} (hlr : l < r) (hγ : 0 < γ)
    {V : Set ℝ} (hV : IsOpen V) (hVb : V ⊆ Icc a b)
    (hinv : ∀ t ∈ Icc l r, t ∉ V → IsUnit (f t)) :
    ∃ g : ℝ → A, UniformContinuous g ∧ (∀ t ∉ V, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ γ) ∧ ∀ t ∈ Icc l r, IsUnit (f t - g t) := by
  let S := Icc l r ∩ (f ⁻¹' {x | IsUnit x})ᶜ
  have hS : IsClosed S := isClosed_Icc.inter (Units.isOpen.preimage hf).isClosed_compl
  have hSV : S ⊆ V := fun t ht ↦ by
    by_contra hv
    exact ht.2 (hinv t ht.1 hv)
  obtain ⟨W, hW, hSW, hWV⟩ := normal_exists_closure_subset hS hV hSV
  have hdis : Disjoint Vᶜ (closure W) := disjoint_left.mpr fun _ ht ht' ↦ ht (hWV ht')
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_continuous_zero_one_of_isClosed
    hV.isClosed_compl isClosed_closure hdis
  let K := f '' (Icc l r ∩ Wᶜ)
  have hK : IsCompact K := (isCompact_Icc.inter_right hW.isClosed_compl).image hf
  have hKunit : K ⊆ {x | IsUnit x} := by
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    by_contra hu
    exact ht' (hSW ⟨ht, hu⟩)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open Units.isOpen hKunit
  obtain ⟨Y, hYc, hY⟩ := exists_continuous_unit_approximation_on_Icc hd hpath f hf hlr
    (lt_min hγ hδ)
  let g (t : ℝ) := χ t • (f (Set.projIcc l r hlr.le t) - Y (Set.projIcc l r hlr.le t))
  have hgc : Continuous g := by
    unfold g
    have hc : Continuous (fun t ↦ (Set.projIcc l r hlr.le t : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    exact χ.continuous.smul ((hf.comp hc).sub (hYc.comp hc))
  have hg₀ (t : ℝ) (ht : t ∉ V) : g t = 0 := by simp [g, hχ₀ ht]
  have hbound (t : ℝ) : ‖g t‖ < min γ δ := by
    let s := Set.projIcc l r hlr.le t
    have hn : ‖f s - Y s‖ < min γ δ := by simpa only [norm_sub_rev] using (hY s s.property).2
    change ‖χ t • (f s - Y s)‖ < min γ δ
    rw [norm_smul, Real.norm_of_nonneg (hχ t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ t).2).trans_lt hn
  refine ⟨g, ?_, hg₀, fun t ↦ (hbound t).le.trans (min_le_left _ _), ?_⟩
  · apply hgc.uniformContinuous_of_tendsto_cocompact (x := 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_Icc (a := a) (b := b)).compl_mem_cocompact] with t ht
    exact (hg₀ t (fun h ↦ ht (hVb h))).symm
  · intro t ht
    by_cases hw : t ∈ W
    · have hχt : χ t = 1 := hχ₁ (subset_closure hw)
      have hgt : g t = f t - Y t := by
        simp [g, hχt, Set.projIcc_of_mem hlr.le ht]
      simpa only [hgt, sub_sub_cancel] using (hY t ht).1
    · apply hδK
      refine Metric.mem_thickening_iff.mpr ⟨f t, ⟨t, ⟨ht, hw⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (hbound t).trans_le (min_le_right _ _)

/-- Continuous curves in a bounded sum of finite-spectrum algebras have small corrections
to invertible curves supported on any bounded open neighborhood of the singular portion. -/
theorem exists_supported_unit_correction_lp {ι : Type*} {B : ι → Type*}
    [∀ i, CStarAlgebra (B i)] [∀ i, Nontrivial (B i)]
    [∀ i, PartialOrder (B i)] [∀ i, StarOrderedRing (B i)]
    (hσ : ∀ i (a : B i), (spectrum ℂ a).Finite)
    (f : ℝ → lp B ∞) (hf : Continuous f) {l r a b γ : ℝ} (hlr : l < r) (hγ : 0 < γ)
    {V : Set ℝ} (hV : IsOpen V) (hVb : V ⊆ Icc a b)
    (hinv : ∀ t ∈ Icc l r, t ∉ V → IsUnit (f t)) :
    ∃ g : ℝ → lp B ∞, UniformContinuous g ∧ (∀ t ∉ V, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ γ) ∧ ∀ t ∈ Icc l r, IsUnit (f t - g t) := by
  let : CStarAlgebra (lp B ∞) := {}
  let : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing (lp B ∞)
  refine exists_supported_unit_correction_on_Icc (A := lp B ∞) (fun x ε hε ↦ ?_)
    (fun u hu ↦ ?_) f hf hlr hγ hV hVb hinv
  · exact exists_unit_norm_sub_lt_of_lp_finite_spectra x (fun i ↦ hσ i (x i)) hε
  · exact exists_continuous_controlled_unitary_path_lp hu (fun i ↦ hσ i (u i))

end TransitiveOperators
