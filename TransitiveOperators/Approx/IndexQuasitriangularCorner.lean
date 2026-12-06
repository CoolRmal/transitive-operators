module

public import TransitiveOperators.Approx.IndexQuasitriangularCauchy
public import TransitiveOperators.Approx.IndexQuasitriangularTests

/-!
# The compact off-diagonal corner of the plane multiplier

On the closed derivative-test subspace, the quotient of multiplication by the plane
coordinate factors through the compact inverse of the Wirtinger derivative.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap MeasureTheory Set
open scoped ComplexConjugate

namespace TransitiveOperators

private theorem complexPartial_mul_coord {G : ℂ → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℝ G z) :
    complexPartial (fun w => w * G w) z = z * complexPartial G z + G z := by
  have h : DifferentiableAt ℝ (fun w => w * G w) z := differentiableAt_id.mul hG
  have hd := fderiv_fun_mul differentiableAt_id hG
  simp only [id_eq] at hd
  rw [complexPartial_eq h, complexPartial_eq hG, hd]
  simp only [fderiv_id, add_apply, smul_apply, smul_eq_mul, id_apply]
  calc
    _ = z * ((fderiv ℝ G z 1 - I * fderiv ℝ G z I) / 2) +
      (1 - I ^ 2) * G z / 2 := by ring
    _ = _ := by rw [I_sq]; ring

/-- The component of coordinate multiplication from the derivative-test subspace to its
orthogonal complement is compact. -/
theorem isCompactOperator_derivativeTestCorner {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω)
    (A : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hA : ∀ v, ⇑(A v) =ᵐ[volume.restrict Ω] fun z => z * v z) :
    IsCompactOperator ((derivativeTestSubmodule Ω).orthogonal.starProjection.comp
      (A.comp (derivativeTestSubmodule Ω).subtypeL)) := by
  let μ := (volume : Measure ℂ).restrict Ω
  let B := derivativeTestSubmodule Ω
  let P := B.orthogonal.starProjection
  obtain ⟨T, hTc, hT⟩ := exists_compact_inverse_complexPartial hΩ hb
  let c : ℂ := (Real.pi : ℂ)⁻¹
  let D := P.comp A - c • P.comp T
  have hD (v : Lp ℂ 2 μ) (hv : v ∈ derivativeTests Ω) : D v = 0 := by
    obtain ⟨G, hG, hGc, hGs, hvG⟩ := hv
    let g := (hG.continuous.memLp_of_hasCompactSupport hGc : MemLp G 2 μ).toLp G
    have hg : ⇑g =ᵐ[μ] G := MemLp.coeFn_toLp _
    let L : ℂ → ℂ := fun z => z * G z
    have hL : ContDiff ℝ 1 L := contDiff_id.mul hG
    have hLc : HasCompactSupport L := hGc.mul_left
    have hLs : tsupport L ⊆ Ω := tsupport_mul_subset_right.trans hGs
    have hmg : A v + g ∈ derivativeTests Ω := by
      refine ⟨L, hL, hLc, hLs, ?_⟩
      filter_upwards [Lp.coeFn_add (A v) g, hA v, hg, hvG] with z hz ha hg' hv'
      change (A v + g) z = (A v) z + g z at hz
      rw [hz, ha, hg', hv', complexPartial_mul_coord ((hG.differentiable one_ne_zero) z)]
    have hzero : P (A v + g) = 0 := by
      change B.orthogonal.starProjection (A v + g) = 0
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact B.le_orthogonal_orthogonal
        (Submodule.le_topologicalClosure _ (Submodule.subset_span hmg))
    have hvT : T v = (- (Real.pi : ℂ)) • g := by
      apply Lp.ext
      filter_upwards [hT G hG hGc hGs v hvG, Lp.coeFn_smul (- (Real.pi : ℂ)) g, hg]
        with z ht hsmul hgz
      change ((-(Real.pi : ℂ)) • g) z = (-(Real.pi : ℂ)) • g z at hsmul
      rw [ht, hsmul, hgz, smul_eq_mul, neg_mul]
    have hc : c * -(Real.pi : ℂ) = -1 := by
      rw [show c = (Real.pi : ℂ)⁻¹ from rfl, mul_neg, inv_mul_cancel₀]
      exact ofReal_ne_zero.mpr Real.pi_ne_zero
    change P (A v) - c • P (T v) = 0
    rw [hvT, map_smul, smul_smul, hc, neg_smul, one_smul, sub_neg_eq_add, ← map_add]
    exact hzero
  have hcD : IsClosed {v : Lp ℂ 2 μ | D v = 0} := isClosed_eq D.continuous continuous_const
  have hker : Submodule.span ℂ (derivativeTests Ω) ≤ D.ker :=
    Submodule.span_le.mpr hD
  have hB : B ≤ D.ker := closure_minimal hker hcD
  have he : P.comp (A.comp B.subtypeL) = c • (P.comp (T.comp B.subtypeL)) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := hB v.2
    change P (A (v : Lp ℂ 2 μ)) - c • P (T (v : Lp ℂ 2 μ)) = 0 at h
    exact sub_eq_zero.mp h
  rw [he]
  exact ((hTc.comp_clm B.subtypeL).clm_comp P).smul c

/-- The inclusion of the derivative-test subspace intertwines its compression with
coordinate multiplication up to a compact operator. -/
theorem isCompactOperator_sub_compress_derivativeTestSubmodule {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (A : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hA : ∀ v, ⇑(A v) =ᵐ[volume.restrict Ω] fun z => z * v z) :
    let B := derivativeTestSubmodule Ω
    let : CompleteSpace B := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    IsCompactOperator (A.comp B.subtypeL - B.subtypeL.comp (compressTo B A)) := by
  dsimp only
  let B := derivativeTestSubmodule Ω
  let : CompleteSpace B := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let U := B.orthogonal.starProjection.comp (A.comp B.subtypeL)
  have he : A.comp B.subtypeL - B.subtypeL.comp (compressTo B A) = U := by
    apply ContinuousLinearMap.ext
    intro v
    change A (v : Lp ℂ 2 (volume.restrict Ω)) -
      (compressTo B A v : Lp ℂ 2 (volume.restrict Ω)) = B.orthogonal.starProjection (A v)
    rw [compressTo_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val]
  rw [he]
  exact isCompactOperator_derivativeTestCorner hΩ hb A hA

end TransitiveOperators
