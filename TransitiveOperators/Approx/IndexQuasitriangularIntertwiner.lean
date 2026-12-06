module

public import TransitiveOperators.Approx.IndexQuasitriangularCutoff
public import TransitiveOperators.Approx.IndexQuasitriangularMultiplier
public import TransitiveOperators.Approx.IndexQuasitriangularModel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# The resolvent intertwiner on the analytic summand

Multiplication by the complex coordinate intertwines with the given operator after integration
against its resolvent and a smooth cutoff derivative. The error vanishes on the annihilator of
the derivatives of scalar test functions.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

open Lavrentiev Riesz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Integration against a square-integrable vector-valued function is bounded on scalar
square-integrable functions. -/
def weightedIntegralL2 {v : α → H} (hv : MemLp v 2 μ) : Lp ℂ 2 μ →L[ℂ] H :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).lpPairing μ 2 2).flip (hv.toLp v)

theorem weightedIntegralL2_apply {v : α → H} (hv : MemLp v 2 μ) (f : Lp ℂ 2 μ) :
    weightedIntegralL2 hv f = ∫ z, f z • v z ∂μ := by
  change (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).lpPairing μ 2 2
    f (hv.toLp v) = _
  rw [lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with z hz
  exact congrArg (fun y : H ↦ f z • y) hz

end Lp

section OrthogonalModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The orthogonal complement of an invariant summand can serve as a quasitriangular model
after replacing the invariant restriction by a dense intertwining image. -/
theorem isLocallyQuasitriangular_of_orthogonal_model
    (B : Submodule ℂ E) [CompleteSpace B] {N : E →L[ℂ] E}
    (hA : MapsTo N Bᗮ Bᗮ)
    (hC : IsCompactOperator (N.comp B.subtypeL - B.subtypeL.comp (compressTo B N)))
    {T : H →L[ℂ] H} (S : Bᗮ →L[ℂ] H) (hS : DenseRange S)
    (hST : ∀ x, T (S x) = S (compressTo Bᗮ N x))
    (hN : ∀ r : ℝ, 0 < r → Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((N - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set E)) :
    IsLocallyQuasitriangular (hilbertUpperTriangularOp T 0 (compressTo B N)) := by
  let A := Bᗮ
  let e := B.orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdComm 2 ℂ B A)
  let C := A.orthogonalProjectionOnto.comp (N.comp B.subtypeL)
  let C' := N.comp B.subtypeL - B.subtypeL.comp (compressTo B N)
  have hCc : IsCompactOperator C := by
    have heq : C = A.orthogonalProjectionOnto.comp C' := by
      apply ContinuousLinearMap.ext
      intro y
      change A.orthogonalProjectionOnto (N y) =
        A.orthogonalProjectionOnto (N y - B.starProjection (N y))
      rw [map_sub, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (B.le_orthogonal_orthogonal (B.starProjection_apply_mem _)), sub_zero]
    rw [heq]
    exact hC.clm_comp A.orthogonalProjectionOnto
  let D := hilbertUpperTriangularOp (compressTo A N) C (compressTo B N)
  have he (x : E) : e x = WithLp.toLp 2 (A.orthogonalProjectionOnto x,
      B.orthogonalProjectionOnto x) := by simp [e, A]
  have he' (x : WithLp 2 (A × B)) : e.symm x = (x.fst : E) + (x.snd : E) := by
    change B.orthogonalDecomposition.symm (WithLp.toLp 2 (x.snd, x.fst)) = _
    simp [add_comm]
  have hD : e.conjStarAlgEquiv N = D := by
    apply ContinuousLinearMap.ext
    intro x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he', map_add, he]
    have hzero : B.orthogonalProjectionOnto (N (x.fst : E)) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hA x.fst.prop)
    apply WithLp.ofLp_injective 2
    change (A.orthogonalProjectionOnto (N x.fst + N x.snd),
        B.orthogonalProjectionOnto (N x.fst + N x.snd)) =
      (A.orthogonalProjectionOnto (N x.fst) + A.orthogonalProjectionOnto (N x.snd),
        B.orthogonalProjectionOnto (N x.snd))
    rw [map_add, map_add, hzero, zero_add]
  refine isLocallyQuasitriangular_hilbertUpperTriangularOp_zero_of_intertwines hCc S hS hST
    fun r hr ↦ ?_
  exact dense_span_small_power_of_intertwines e.toContinuousLinearEquiv.toContinuousLinearMap
    e.surjective.denseRange (fun x ↦ by
      change D (e x) = e (N x)
      rw [← hD, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]) hr (hN r hr)

end OrthogonalModel

omit [CompleteSpace H] in
private theorem dbar_eq_zero_off_tsupport {χ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport χ) :
    dbar χ z = 0 := by
  have hset : (tsupport χ)ᶜ ∈ 𝓝 z :=
    (isClosed_closure.isOpen_compl).mem_nhds hz
  have hzero : χ =ᶠ[𝓝 z] 0 :=
    Filter.Eventually.mono hset fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
  simp [dbar, hzero.fderiv_eq]

omit [CompleteSpace H] in
private theorem hasCompactSupport_cutoff_resolvent_apply
    (T : H →L[ℂ] H) (x : H) {χ : ℂ → ℂ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (fun z ↦ dbar χ z • resolvent T z x) := by
  refine hχc.isCompact.of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra h
  exact hz (by simp [dbar_eq_zero_off_tsupport h])

omit [CompleteSpace H] in
private theorem cutoff_resolvent_apply_commutator
    (T : H →L[ℂ] H) (x : H) {χ : ℂ → ℂ}
    (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1) (z : ℂ) :
    T (dbar χ z • resolvent T z x) =
      z • (dbar χ z • resolvent T z x) - dbar χ z • x := by
  by_cases hz : z ∈ spectrum ℂ T
  · have hzero : dbar χ z = 0 := by simp [dbar, (hχ₁ z hz).fderiv_eq]
    simp [hzero]
  · have hmul := Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hz)
    have heq : z • resolvent T z x - T (resolvent T z x) = x := by
      simpa only [resolvent, mul_apply_eq_comp, sub_apply,
        ContinuousLinearMap.algebraMap_apply, one_apply_eq_self] using
        congrArg (fun A : H →L[ℂ] H ↦ A x) hmul
    rw [map_smul, show T (resolvent T z x) = z • resolvent T z x - x by
      rw [sub_eq_iff_eq_add.mp heq]; abel]
    rw [smul_sub, smul_comm _ z]

/-- The cutoff resolvent integral intertwines multiplication on any invariant subspace that
annihilates the cutoff derivative. On constant one it gives the prescribed vector. -/
theorem exists_cutoff_resolvent_intertwiner
    (T : H →L[ℂ] H) (x : H) {Ω : Set ℂ} [IsFiniteMeasure (volume.restrict Ω)]
    {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (hχΩ : tsupport χ ⊆ Ω)
    (M : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hM : ∀ f, ⇑(M f) =ᵐ[volume.restrict Ω] fun z ↦ z * f z)
    (A : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω))) [A.HasOrthogonalProjection]
    (hA : MapsTo M A A)
    (hann : ∀ f : A, ∫ z in Ω, (f : Lp ℂ 2 (volume.restrict Ω)) z * dbar χ z = 0)
    (hconst : Lp.const 2 (volume.restrict Ω) (1 : ℂ) ∈ A) :
    ∃ S : A →L[ℂ] H, (∀ f, T (S f) = S (compressTo A M f)) ∧
      S ⟨Lp.const 2 (volume.restrict Ω) (1 : ℂ), hconst⟩ = x := by
  let μ := volume.restrict Ω
  let v (z : ℂ) := dbar χ z • resolvent T z x
  have hvc : Continuous v := ((ContinuousLinearMap.apply ℂ H x).continuous.comp
    (continuous_dbar_smul_resolvent T hχ hχ₁))
  have hvcs : HasCompactSupport v := hasCompactSupport_cutoff_resolvent_apply T x hχc
  have hv : MemLp v 2 μ := hvc.memLp_of_hasCompactSupport hvcs
  let S₀ := weightedIntegralL2 hv
  let S := ((-Real.pi : ℂ)⁻¹) • (S₀.comp A.subtypeL)
  refine ⟨S, fun f ↦ ?_, ?_⟩
  · let F := (f : Lp ℂ 2 μ)
    have hMF : ((compressTo A M f : A) : Lp ℂ 2 μ) = M F :=
      A.starProjection_eq_self_iff.mpr (hA f.prop)
    have hSz : T (S₀ F) = S₀ (M F) := by
      rw [show S₀ F = ∫ z, F z • v z ∂μ from weightedIntegralL2_apply hv F,
        show S₀ (M F) = ∫ z, (M F) z • v z ∂μ from weightedIntegralL2_apply hv (M F)]
      have hF : Integrable (fun z ↦ F z • v z) μ :=
        memLp_one_iff_integrable.mp ((Lp.memLp F).smul hv)
      have hG : Integrable (fun z ↦ (M F) z • v z) μ :=
        memLp_one_iff_integrable.mp ((Lp.memLp (M F)).smul hv)
      have hdχ₂ : MemLp (dbar χ) 2 μ :=
        (continuous_dbar hχ).memLp_of_hasCompactSupport (hasCompactSupport_dbar hχc)
      have hχF : Integrable (fun z ↦ F z * dbar χ z) μ :=
        memLp_one_iff_integrable.mp ((Lp.memLp F).mul hdχ₂)
      rw [← T.integral_comp_comm hF]
      calc
        _ = ∫ z, ((M F) z • v z - (F z * dbar χ z) • x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hM F] with z hz
          rw [map_smul, cutoff_resolvent_apply_commutator T x hχ₁ z, smul_sub, hz,
            smul_smul, smul_smul, mul_comm (F z) z]
          simp only [v, smul_smul]
        _ = ∫ z, (M F) z • v z ∂μ := by
          rw [integral_sub hG (hχF.smul_const x), integral_smul_const, hann f, zero_smul,
            sub_zero]
    change T (((-Real.pi : ℂ)⁻¹) • S₀ F) =
      ((-Real.pi : ℂ)⁻¹) • S₀ (↑(compressTo A M f) : Lp ℂ 2 μ)
    rw [map_smul, hMF, hSz]
  · have hconst' :
        S₀ (Lp.const 2 (volume.restrict Ω) (1 : ℂ)) = ∫ z in Ω, v z := by
      rw [show S₀ (Lp.const 2 (volume.restrict Ω) (1 : ℂ)) = _
        from weightedIntegralL2_apply hv _]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with z hz
      change Lp.const 2 μ (1 : ℂ) z • v z = v z
      rw [hz, Function.const_apply, one_smul]
    have hvi : Integrable (fun z ↦ dbar χ z • resolvent T z) := by
      apply (continuous_dbar_smul_resolvent T hχ hχ₁).integrable_of_hasCompactSupport
      refine hχc.isCompact.of_isClosed_subset isClosed_closure ?_
      apply closure_minimal _ isClosed_closure
      intro z hz
      by_contra h
      exact hz (by simp [dbar_eq_zero_off_tsupport h])
    have hval : ∫ z in Ω, v z = (-Real.pi : ℂ) • x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz ↦ show v z = 0 by simp [v, dbar_eq_zero_off_tsupport (fun h ↦ hz (hχΩ h))])]
      change ∫ z, (ContinuousLinearMap.apply ℂ H x) (dbar χ z • resolvent T z) = _
      rw [ContinuousLinearMap.integral_comp_comm _ hvi,
        integral_dbar_smul_resolvent T hχ hχc hχ₁]
      rfl
    change ((-Real.pi : ℂ)⁻¹) • S₀ (Lp.const 2 (volume.restrict Ω) (1 : ℂ)) = x
    rw [hconst', hval, smul_smul, inv_mul_cancel₀, one_smul]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

end TransitiveOperators
