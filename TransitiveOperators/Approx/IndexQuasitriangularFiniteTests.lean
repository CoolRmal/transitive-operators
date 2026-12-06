module

public import TransitiveOperators.Approx.IndexQuasitriangularL2Coordinates
public import TransitiveOperators.Approx.IndexQuasitriangularTests

/-!
# Quasitriangularity of finite-coordinate test compressions

The local spectral-splitting property of a scalar compression passes to the compression
onto the same subspace in each of finitely many coordinates.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TransitiveOperators

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}

private theorem tendsto_norm_shift_pow_of_intertwines {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : X →L[ℂ] X} {D : Y →L[ℂ] Y} (S : X →L[ℂ] Y) (hS : ∀ x, D (S x) = S (A x))
    {c : ℂ} {x : X} {r : ℝ} (hr : 0 < r)
    (hx : Tendsto (fun n : ℕ => ‖((A - c • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖((D - c • 1) ^ n) (S x)‖ / r ^ n) atTop (𝓝 0) := by
  have hshift (v : X) : (D - c • 1) (S v) = S ((A - c • 1) v) := by
    change D (S v) - c • S v = S (A v - c • v)
    rw [map_sub, map_smul, hS]
  have hpow (n : ℕ) : ((D - c • 1) ^ n) (S x) = S (((A - c • 1) ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hshift, pow_succ', mul_apply_eq_comp]
  have hu : Tendsto (fun n : ℕ => ‖S‖ * (‖((A - c • 1) ^ n) x‖ / r ^ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => by positivity)
  intro n
  change ‖((D - c • 1) ^ n) (S x)‖ / r ^ n ≤ ‖S‖ * (‖((A - c • 1) ^ n) x‖ / r ^ n)
  rw [hpow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (S.le_opNorm _) (pow_nonneg hr.le _)

/-- The finite coordinate sum of a scalar kernel compression inherits its dense span
of vectors with small shifted-power growth. -/
theorem dense_span_small_power_compressTo_l2CoordinateSubmodule
    (B : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace B]
    [(l2CoordinateSubmodule (ι := ι) B).HasOrthogonalProjection]
    {g : α → ℂ} (hg : MemLp g ∞ μ) {r : ℝ} (hr : 0 < r)
    (hs : Dense (Submodule.span ℂ {x : B | ∃ c : ℂ,
      Tendsto (fun n : ℕ =>
        ‖((compressTo B (scalarMultiplier (hg.toLp g)) - c • 1) ^ n) x‖ / r ^ n)
        atTop (𝓝 0)} : Set B)) :
    let B' := l2CoordinateSubmodule (ι := ι) B
    Dense (Submodule.span ℂ {x : B' | ∃ c : ℂ,
      Tendsto (fun n : ℕ =>
        ‖((compressTo B' (scalarMultiplier (hg.toLp g)) - c • 1) ^ n) x‖ / r ^ n)
        atTop (𝓝 0)} : Set B') := by
  classical
  let B' := l2CoordinateSubmodule (ι := ι) B
  let A := compressTo B (scalarMultiplier (hg.toLp g))
  let D := compressTo B' (scalarMultiplier (hg.toLp g))
  let Good := {x : B | ∃ c : ℂ,
    Tendsto (fun n : ℕ => ‖((A - c • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)}
  let Good' := {x : B' | ∃ c : ℂ,
    Tendsto (fun n : ℕ => ‖((D - c • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)}
  let J (i : ι) : B →L[ℂ] B' :=
    ((l2Single i).comp B.subtypeL).codRestrict B' fun x =>
      l2Single_mem_l2CoordinateSubmodule x.2 i
  have hJ (i : ι) (x : B) : D (J i x) = J i (A x) := by
    apply Subtype.ext
    apply eq_of_l2Coordinate_eq
    intro j
    simp only [D, A, J, compressTo_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    change l2Coordinate j (B'.starProjection (scalarMultiplier (hg.toLp g) (l2Single i x))) =
      l2Coordinate j (l2Single i (B.starProjection (scalarMultiplier (hg.toLp g) x)))
    rw [l2Coordinate_starProjection, l2Coordinate_scalarMultiplier]
    by_cases h : j = i
    · subst j
      rw [l2Coordinate_l2Single_same, l2Coordinate_l2Single_same]
    · rw [l2Coordinate_l2Single_of_ne h, l2Coordinate_l2Single_of_ne h, map_zero, map_zero]
  have hm (i : ι) : MapsTo (J i) (Submodule.span ℂ Good) (Submodule.span ℂ Good') := by
    change Submodule.span ℂ Good ≤ (Submodule.span ℂ Good').comap (J i).toLinearMap
    exact Submodule.span_le.mpr fun x ⟨c, hx⟩ =>
      Submodule.subset_span ⟨c, tendsto_norm_shift_pow_of_intertwines (J i) (hJ i) hr hx⟩
  change Dense (Submodule.span ℂ Good' : Set B')
  intro y
  let x (i : ι) : B := ⟨l2Coordinate i y, mem_l2CoordinateSubmodule.mp y.2 i⟩
  have hy : (∑ i, J i (x i)) = y := by
    apply Subtype.ext
    change B'.subtype (∑ i, J i (x i)) = (y : VectorL2 ι μ)
    rw [map_sum]
    exact sum_l2Single_l2Coordinate (y : VectorL2 ι μ)
  have hmem (i : ι) :
      J i (x i) ∈ (Submodule.span ℂ Good').topologicalClosure :=
    (hm i).closure (J i).continuous (hs (x i))
  change y ∈ (Submodule.span ℂ Good').topologicalClosure
  rw [← hy]
  exact Submodule.sum_mem _ fun i _ => hmem i

/-- The adjoint of a scalar multiplier multiplies by the conjugate symbol. -/
theorem adjoint_scalarMultiplier_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {g : α → ℂ}
    (hg : MemLp g ∞ μ) (hc : MemLp (fun x => conj (g x)) ∞ μ) :
    (scalarMultiplier (X := E) (hg.toLp g)).adjoint =
      scalarMultiplier (hc.toLp (fun x => conj (g x))) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_scalarMultiplier_toLp hg v, coeFn_scalarMultiplier_toLp hc f]
    with a hv hf
  rw [hv, hf, inner_smul_left, inner_smul_right]

/-- The adjoint of the coordinate-multiplier compression on a finite-coordinate derivative
test space is locally quasitriangular. -/
theorem isLocallyQuasitriangular_adjoint_testCompression_fin {Ω : Set ℂ}
    (hg : MemLp (id : ℂ → ℂ) ∞ (volume.restrict Ω))
    (hc : MemLp (fun z : ℂ => conj z) ∞ (volume.restrict Ω)) :
    let B := derivativeTestSubmodule Ω
    let B' := l2CoordinateSubmodule (ι := ι) B
    let : CompleteSpace B' :=
      (isClosed_l2CoordinateSubmodule (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    IsLocallyQuasitriangular
      (compressTo B' (scalarMultiplier (hg.toLp id))).adjoint := by
  let B := derivativeTestSubmodule Ω
  let B' := l2CoordinateSubmodule (ι := ι) B
  let : CompleteSpace B := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace B' :=
    (isClosed_l2CoordinateSubmodule (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  change IsLocallyQuasitriangular (compressTo B' (scalarMultiplier (hg.toLp id))).adjoint
  rw [adjoint_compressTo, adjoint_scalarMultiplier_conj hg hc]
  apply isLocallyQuasitriangular_of_dense_span_small_power
  intro r hr
  apply dense_span_small_power_compressTo_l2CoordinateSubmodule B hc hr
  let A : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    scalarMultiplier (hc.toLp fun z => conj z)
  have hA (f : Lp ℂ 2 (volume.restrict Ω)) :
      ⇑(A f) =ᵐ[volume.restrict Ω] fun z => conj z * f z := by
    simpa only [smul_eq_mul] using coeFn_scalarMultiplier_toLp hc f
  have hmap := mapsTo_derivativeTestSubmodule_of_ae_mul_conj A hA
  have he : compressTo B A = A.restrict hmap := by
    apply ContinuousLinearMap.ext
    intro x
    rw [compressTo_apply]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, hmap x.2⟩
  change Dense (Submodule.span ℂ {x : B | ∃ c : ℂ,
    Tendsto (fun n : ℕ => ‖((compressTo B A - c • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set B)
  rw [he]
  exact dense_span_small_power_restrict_derivativeTestSubmodule hA hr

end TransitiveOperators
