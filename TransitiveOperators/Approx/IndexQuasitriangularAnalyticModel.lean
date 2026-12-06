module

public import TransitiveOperators.Approx.IndexQuasitriangularCorner
public import TransitiveOperators.Approx.IndexQuasitriangularFiniteTests
public import TransitiveOperators.Approx.IndexQuasitriangularTestIntegral
public import TransitiveOperators.Approx.Splitting

/-!
# Quasitriangular approximation on a neighborhood of the spectrum

A cutoff resolvent intertwiner for each vector of a finite trial basis puts the trial space into
a closed invariant subspace. The finite-coordinate derivative-test complement allows the
intertwining argument to give quasitriangular approximations there. Its adjoint is
quasitriangular, and its compact dilation and the local multiplier simulation remove the
auxiliary summand.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal ComplexConjugate

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mapsTo_l2CoordinateSubmodule_scalarMultiplier
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} {g : α → ℂ}
    (hg : MemLp g ∞ μ) (A : Submodule ℂ (Lp ℂ 2 μ))
    (hA : MapsTo (scalarMultiplier (X := ℂ) (hg.toLp g)) A A) :
    MapsTo (scalarMultiplier (X := EuclideanSpace ℂ ι) (hg.toLp g))
      (l2CoordinateSubmodule (ι := ι) A) (l2CoordinateSubmodule (ι := ι) A) := by
  intro x hx
  apply mem_l2CoordinateSubmodule.mpr
  intro i
  rw [l2Coordinate_scalarMultiplier hg]
  exact hA (mem_l2CoordinateSubmodule.mp hx i)

private theorem exists_cutoff_resolvent_intertwiner_fin
    {ι : Type*} [Fintype ι] {T : H →L[ℂ] H} {Ω : Set ℂ} [IsFiniteMeasure (volume.restrict Ω)]
    (χ : ℂ → ℂ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω)
    (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (hg : MemLp (id : ℂ → ℂ) ∞ (volume.restrict Ω)) (v : ι → H)
    (hA : MapsTo (scalarMultiplier (X := ℂ) (hg.toLp id)) (derivativeTestSubmodule Ω)ᗮ
      (derivativeTestSubmodule Ω)ᗮ) :
    let B := l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω)
    ∃ S : Bᗮ →L[ℂ] H,
      (∀ x, T (S x) = S (compressTo Bᗮ (scalarMultiplier (hg.toLp id)) x)) ∧
        Set.range v ⊆ Set.range S := by
  classical
  let μ := volume.restrict Ω
  let A₀ := (derivativeTestSubmodule Ω)ᗮ
  let A := (l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω))ᗮ
  let M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := scalarMultiplier (hg.toLp id)
  let N : VectorL2 ι μ →L[ℂ] VectorL2 ι μ := scalarMultiplier (hg.toLp id)
  have hM (f : Lp ℂ 2 μ) : ⇑(M f) =ᵐ[μ] fun z ↦ z * f z := coeFn_scalarMultiplier_toLp hg f
  have hc : Lp.const 2 μ (1 : ℂ) ∈ A₀ := const_one_mem_orthogonal_derivativeTestSubmodule
  choose J hJ hJ₁ using fun i ↦ exists_cutoff_resolvent_intertwiner T (v i) hχ hχc hχ₁ hχs
    M hM A₀ hA (fun x ↦ integral_mul_dbar_eq_zero_of_mem_orthogonal_derivativeTestSubmodule
      hχ hχc hχs x.prop) hc
  let c (i : ι) : A →L[ℂ] A₀ := ((l2Coordinate i).comp A.subtypeL).codRestrict A₀ (fun x ↦ by
    have hx := x.prop
    change x.val ∈ (l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω))ᗮ at hx
    rw [l2CoordinateSubmodule_orthogonal] at hx
    exact mem_l2CoordinateSubmodule.mp hx i)
  let S := ∑ i, (J i).comp (c i)
  have hAN : MapsTo N A A := by
    change MapsTo N (l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω))ᗮ
      (l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω))ᗮ
    rw [l2CoordinateSubmodule_orthogonal]
    exact mapsTo_l2CoordinateSubmodule_scalarMultiplier hg A₀ hA
  have hcm (i : ι) (x : A) : c i (compressTo A N x) = compressTo A₀ M (c i x) := by
    apply Subtype.ext
    change l2Coordinate i (A.starProjection (N x)) = A₀.starProjection (M (c i x))
    rw [A.starProjection_eq_self_iff.mpr (hAN x.prop),
      A₀.starProjection_eq_self_iff.mpr (hA (c i x).prop), l2Coordinate_scalarMultiplier hg]
    rfl
  refine ⟨S, ?_, ?_⟩
  · intro x
    change T (S x) = S (compressTo A N x)
    simp only [S, sum_apply, comp_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcm]
    exact hJ i (c i x)
  · rintro _ ⟨i, rfl⟩
    have hf : l2Single i (Lp.const 2 μ (1 : ℂ)) ∈ A := by
      change l2Single i (Lp.const 2 μ (1 : ℂ)) ∈
        (l2CoordinateSubmodule (ι := ι) (derivativeTestSubmodule Ω))ᗮ
      rw [l2CoordinateSubmodule_orthogonal]
      exact l2Single_mem_l2CoordinateSubmodule hc i
    let f : A := ⟨l2Single i (Lp.const 2 μ (1 : ℂ)), hf⟩
    refine ⟨f, ?_⟩
    simp only [S, sum_apply, comp_apply]
    rw [Finset.sum_eq_single i]
    · convert hJ₁ i using 1
      apply congrArg (J i)
      apply Subtype.ext
      exact l2Coordinate_l2Single_same i _
    · intro j _ hj
      rw [show c j f = 0 by
        apply Subtype.ext
        exact l2Coordinate_l2Single_of_ne hj _, map_zero]
    · simp

private theorem exists_invariant_intertwiner_range_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : E →L[ℂ] H} {T : H →L[ℂ] H} {A : E →L[ℂ] E} (hS : ∀ x, T (S x) = S (A x)) :
    ∃ (Q : Submodule ℂ H) (_ : CompleteSpace Q) (U : Q →L[ℂ] Q) (J : E →L[ℂ] Q),
      DenseRange J ∧ (∀ x, U (J x) = J (A x)) ∧
        (∀ x : Q, T x = (U x : H)) ∧ Set.range S ⊆ Q := by
  let R := LinearMap.range S.toLinearMap
  let Q := R.topologicalClosure
  have hQ : MapsTo T Q Q := by
    have hR : MapsTo T R R := by rintro _ ⟨x, rfl⟩; exact ⟨A x, (hS x).symm⟩
    exact hR.closure T.continuous
  let J := S.codRestrict Q (fun x ↦ Submodule.le_topologicalClosure R ⟨x, rfl⟩)
  let U := T.restrict hQ
  have hJ : DenseRange J := by
    intro y
    apply closure_subtype.mpr
    change y.val ∈ closure (Subtype.val '' Set.range J)
    rw [← Set.range_comp]
    exact y.prop
  refine ⟨Q, (Submodule.isClosed_topologicalClosure _).completeSpace_coe, U, J, hJ,
    fun x ↦ Subtype.ext (hS x), fun _ ↦ rfl, ?_⟩
  exact fun _ ⟨x, hx⟩ ↦ hx ▸ (J x).prop

/-- If the spectrum lies in a bounded open set close to a compact subset of the left essential
spectrum, the distance to local invariance is bounded by the same tolerance. -/
theorem hasLocalInvariantDefectLe_of_spectrum_subset_open
    {T : H →L[ℂ] H} {S Ω : Set ℂ} (hS : IsCompact S) (hS₀ : S.Nonempty)
    (hST : S ⊆ leftEssentialSpectrum T) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : spectrum ℂ T ⊆ Ω) {a : ℝ} (ha : 0 ≤ a)
    (hnear : ∀ z ∈ Ω, ∃ w ∈ S, ‖z - w‖ ≤ a) : HasLocalInvariantDefectLe T a := by
  classical
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  have hb' : ∀ᵐ z ∂μ, ‖z‖ ≤ R := (ae_restrict_mem hΩ.measurableSet).mono fun z hz ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hg : MemLp (id : ℂ → ℂ) ∞ μ := memLp_top_of_bound continuous_id.aestronglyMeasurable R hb'
  have hc : MemLp (fun z : ℂ ↦ conj z) ∞ μ :=
    memLp_top_of_bound Complex.continuous_conj.aestronglyMeasurable R (by simpa using hb')
  obtain ⟨χ, hχ, hχc, hχs, hχ₁⟩ := exists_contDiff_complex_cutoff (spectrum.isCompact ℂ T) hΩ hσ
  intro X hX ε hε
  let ι := Fin (Module.finrank ℂ X)
  let b : OrthonormalBasis ι ℂ X := stdOrthonormalBasis ℂ X
  let v (i : ι) := (b i : H)
  let B₀ := derivativeTestSubmodule Ω
  let B := l2CoordinateSubmodule (ι := ι) B₀
  let M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := scalarMultiplier (hg.toLp id)
  let N : VectorL2 ι μ →L[ℂ] VectorL2 ι μ := scalarMultiplier (hg.toLp id)
  let : CompleteSpace B₀ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace B :=
    (isClosed_l2CoordinateSubmodule (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  have hA₀ : MapsTo M B₀ᗮ B₀ᗮ := by
    apply mapsTo_orthogonal_of_mapsTo_adjoint
    rw [adjoint_scalarMultiplier_conj hg hc]
    exact mapsTo_derivativeTestSubmodule_of_ae_mul_conj _
      (fun y ↦ coeFn_scalarMultiplier_toLp hc y)
  have hAB : MapsTo N Bᗮ Bᗮ := by
    change MapsTo N (l2CoordinateSubmodule (ι := ι) B₀)ᗮ (l2CoordinateSubmodule (ι := ι) B₀)ᗮ
    rw [l2CoordinateSubmodule_orthogonal]
    exact mapsTo_l2CoordinateSubmodule_scalarMultiplier hg B₀ᗮ hA₀
  obtain ⟨J, hJ, hvJ⟩ :=
    exists_cutoff_resolvent_intertwiner_fin χ hχ hχc hχs hχ₁ hg v hA₀
  obtain ⟨Q, hQ, U, J', hJ'd, hJ', hU, hJQ⟩ := exists_invariant_intertwiner_range_closure hJ
  have hXQ : X ≤ Q := by
    have hp : (⊤ : Submodule ℂ X) ≤ Q.comap X.subtype := by
      rw [← b.toBasis.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change ((b.toBasis i : X) : H) ∈ (Q : Set H)
      simpa only [OrthonormalBasis.coe_toBasis, v] using hJQ (hvJ (Set.mem_range_self i))
    exact fun x hx ↦ hp (show (⟨x, hx⟩ : X) ∈ (⊤ : Submodule ℂ X) from Submodule.mem_top)
  have hB₀c := isCompactOperator_sub_compress_derivativeTestSubmodule hΩ.measurableSet hb M
    (fun y ↦ coeFn_scalarMultiplier_toLp hg y)
  have hBc := isCompactOperator_l2CoordinateSubmodule_dilationDefect (ι := ι) hg B₀ hB₀c
  have hQT : IsLocallyQuasitriangular (hilbertUpperTriangularOp U 0 (compressTo B N)) :=
    isLocallyQuasitriangular_of_orthogonal_model B hAB hBc J' hJ'd hJ'
      (fun r hr ↦ dense_span_small_power_scalarMultiplier measurable_id hb' hr)
  have hBa : IsLocallyQuasitriangular (compressTo B N).adjoint :=
    isLocallyQuasitriangular_adjoint_testCompression_fin (ι := ι) hg hc
  let X' := X.comap Q.subtype
  have hX' : FiniteDimensional ℂ X' := by
    let e : X' →ₗ[ℂ] X := (Q.subtype.comp X'.subtype).codRestrict X (fun x ↦ x.prop)
    apply FiniteDimensional.of_injective e
    intro x y h
    have hxy := congrArg (Subtype.val : X → H) h
    change x.val.val = y.val.val at hxy
    exact Subtype.ext (Subtype.ext hxy)
  obtain ⟨F, hF, hF', hFdef⟩ := exists_finiteDimensional_le_defect_of_compact_dilation ha
    Q.subtypeₗᵢ hU B.subtypeₗᵢ hBc hBa hQT
    (fun E hE Y hY δ hδ ↦ exists_local_intertwine_scalarMultiplier measurable_id hg hS hS₀
      hST ha ((ae_restrict_mem hΩ.measurableSet).mono hnear) E Y hδ) X' hε
  refine ⟨F, hF, fun x hx ↦ hF' ?_, hFdef⟩
  exact ⟨⟨x, hXQ hx⟩, hx, rfl⟩

end TransitiveOperators
