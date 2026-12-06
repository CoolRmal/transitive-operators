module

public import TransitiveOperators.Analysis.LavrentievPompeiu
public import TransitiveOperators.Approx.IndexQuasitriangularMultiplier
public import TransitiveOperators.Approx.IndexQuasitriangularSplitting
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compactly supported derivative tests for the scalar multiplier

On a bounded plane domain, the closure of the derivatives of compactly supported tests
is invariant under multiplication by the conjugate coordinate. Smooth localization of
the tests gives small local power growth for the restriction of that multiplier.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate Manifold

namespace TransitiveOperators

/-- The complex derivative `∂ = (∂ₓ - i ∂ᵧ) / 2` on real differentiable test functions. -/
def complexPartial (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (Lavrentiev.dbar (fun w ↦ conj (G w)) z)

theorem complexPartial_eq {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    complexPartial G z = (fderiv ℝ G z 1 - I * fderiv ℝ G z I) / 2 := by
  have h := (conjCLE.hasFDerivAt.comp z hG.hasFDerivAt).fderiv
  change fderiv ℝ (fun w ↦ conj (G w)) z = _ at h
  have htwo : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  simp [complexPartial, Lavrentiev.dbar, h, htwo, sub_eq_add_neg]

theorem continuous_complexPartial {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) :
    Continuous (complexPartial G) := by
  exact continuous_conj.comp (Lavrentiev.continuous_dbar (conjCLE.contDiff.comp hG))

theorem tsupport_complexPartial_subset (G : ℂ → ℂ) :
    tsupport (complexPartial G) ⊆ tsupport G := by
  intro z hz
  have h : tsupport (fun w ↦ conj (G w)) = tsupport G := by
    unfold tsupport
    congr 1
    ext w
    simp [Function.mem_support]
  rw [← h]
  apply tsupport_fderiv_subset ℝ
  refine closure_mono (t := Function.support (fderiv ℝ (fun w ↦ conj (G w)))) ?_ hz
  intro w hw hd
  exact hw (by simp [complexPartial, Lavrentiev.dbar, hd])

theorem memLp_complexPartial (μ : Measure ℂ) [IsFiniteMeasureOnCompacts μ] {G : ℂ → ℂ}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) : MemLp (complexPartial G) 2 μ :=
  (continuous_complexPartial hG).memLp_of_hasCompactSupport
    (hGc.isCompact.of_isClosed_subset isClosed_closure (tsupport_complexPartial_subset G))

private theorem complexPartial_conj_mul {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    complexPartial (fun w ↦ conj w * G w) z = conj z * complexPartial G z := by
  have hd : DifferentiableAt ℝ (fun w ↦ conj w * G w) z :=
    Complex.differentiable_conj.differentiableAt.mul hG
  rw [complexPartial_eq hd,
    complexPartial_eq hG, fderiv_fun_mul Complex.differentiable_conj.differentiableAt hG]
  have hc : fderiv ℝ (conj : ℂ → ℂ) z = (conjCLE : ℂ →L[ℝ] ℂ) := conjCLE.fderiv
  simp only [add_apply, smul_apply, smul_eq_mul, hc, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_one, conj_I]
  calc
    _ = conj z * ((fderiv ℝ G z 1 - I * fderiv ℝ G z I) / 2) +
        (I ^ 2 + 1) * G z / 2 := by ring
    _ = _ := by rw [I_sq]; ring

private theorem complexPartial_finsetSum {ι : Type*} (s : Finset ι) (G : ι → ℂ → ℂ)
    {z : ℂ} (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) z) :
    complexPartial (fun w ↦ ∑ i ∈ s, G i w) z = ∑ i ∈ s, complexPartial (G i) z := by
  rw [complexPartial_eq (DifferentiableAt.fun_sum hG), fderiv_fun_sum hG]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦ (complexPartial_eq (hG i hi)).symm

/-- Square-integrable derivatives of smooth compactly supported tests in the domain. -/
def derivativeTests (Ω : Set ℂ) : Set (Lp ℂ 2 (volume.restrict Ω)) :=
  {v | ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ tsupport G ⊆ Ω ∧
    ⇑v =ᵐ[volume.restrict Ω] complexPartial G}

/-- The closed span of the derivatives of the test functions in `Ω`. -/
def derivativeTestSubmodule (Ω : Set ℂ) : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
  (Submodule.span ℂ (derivativeTests Ω)).topologicalClosure

theorem mapsTo_derivativeTestSubmodule_of_ae_mul_conj {Ω : Set ℂ}
    (A : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hA : ∀ v, ⇑(A v) =ᵐ[volume.restrict Ω] fun z ↦ conj z * v z) :
    MapsTo A (derivativeTestSubmodule Ω) (derivativeTestSubmodule Ω) := by
  have hm : MapsTo A (derivativeTests Ω) (derivativeTests Ω) := by
    rintro v ⟨G, hG, hGc, hGs, hv⟩
    refine ⟨fun z ↦ conj z * G z, conjCLE.contDiff.mul hG, hGc.mul_left,
      tsupport_mul_subset_right.trans hGs, ?_⟩
    filter_upwards [hA v, hv] with z hz hGz
    rw [hz, hGz, complexPartial_conj_mul ((hG.differentiable one_ne_zero) z)]
  have hm' : MapsTo A (Submodule.span ℂ (derivativeTests Ω))
      (Submodule.span ℂ (derivativeTests Ω)) := by
    change Submodule.span ℂ (derivativeTests Ω) ≤
      (Submodule.span ℂ (derivativeTests Ω)).comap A.toLinearMap
    exact Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span (hm hv)
  exact hm'.closure A.continuous

private theorem exists_localized_derivative_test_sum {Ω : Set ℂ} {r : ℝ} (hr : 0 < r)
    {v : Lp ℂ 2 (volume.restrict Ω)} (hv : v ∈ derivativeTests Ω) :
    ∃ (s : Finset ℂ) (w : ℂ → Lp ℂ 2 (volume.restrict Ω)),
      v = ∑ c ∈ s, w c ∧ ∀ c ∈ s, w c ∈ derivativeTests Ω ∧
        ∀ᵐ z ∂(volume.restrict Ω), z ∉ Metric.ball c r → w c z = 0 := by
  classical
  obtain ⟨G, hG, hGc, hGs, hv⟩ := hv
  obtain ⟨centers, -, hfin, hcov⟩ := hGc.isCompact.finite_cover_balls hr
  let : Fintype centers := hfin.fintype
  let U (i : centers) := Metric.ball (i : ℂ) r
  have hcov' : tsupport G ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hcov hz)
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hzc⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ))
    (E := ℂ) (M := ℂ) isClosed_closure U (fun _ ↦ Metric.isOpen_ball) hcov'
  let G' (i : centers) (z : ℂ) := ρ i z • G z
  have hG' (i) : ContDiff ℝ 1 (G' i) :=
    ((ρ i).contMDiff.contDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).smul hG
  have hG'c (i) : HasCompactSupport (G' i) :=
    show HasCompactSupport ((fun z : ℂ ↦ ρ i z) • G) from hGc.smul_left
  have hG's (i) : tsupport (G' i) ⊆ Ω := (tsupport_smul_subset_right _ _).trans hGs
  have hGloc (i) : tsupport (G' i) ⊆ U i := (tsupport_smul_subset_left _ _).trans (hρ i)
  have hdecomp : G = fun z ↦ ∑ i, G' i z := by
    funext z
    by_cases hz : z ∈ tsupport G
    · have hsum := ρ.sum_eq_one hz
      rw [finsum_eq_sum_of_fintype] at hsum
      simp only [G', ← Finset.sum_smul, hsum, one_smul]
    · simp [G', image_eq_zero_of_notMem_tsupport hz]
  let v' (i : centers) := (memLp_complexPartial (volume.restrict Ω) (hG' i) (hG'c i)).toLp
    (complexPartial (G' i))
  have hv' (i) : ⇑(v' i) =ᵐ[volume.restrict Ω] complexPartial (G' i) := MemLp.coeFn_toLp _
  have hsum : v = ∑ i, v' i := by
    apply Lp.ext
    filter_upwards [hv, Lp.coeFn_fun_finsetSum Finset.univ v', ae_all_iff.mpr hv'] with z hz₁ hz₂ hz₃
    rw [hz₁, hz₂, hdecomp, complexPartial_finsetSum _ _ (fun i _ ↦
      (hG' i).differentiable one_ne_zero z)]
    exact Finset.sum_congr rfl fun i _ ↦ (hz₃ i).symm
  let w (c : ℂ) := if hc : c ∈ centers then v' ⟨c, hc⟩ else 0
  refine ⟨hfin.toFinset, w, hsum.trans ?_, fun c hc ↦ ?_⟩
  · apply Finset.sum_bij (fun i _ ↦ i.val)
    · simp
    · exact fun i _ j _ h ↦ Subtype.ext h
    · intro c hc
      exact ⟨⟨c, hfin.mem_toFinset.mp hc⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp [w, i.property]
  · let i : centers := ⟨c, hfin.mem_toFinset.mp hc⟩
    have hw : w c = v' i := dite_eq_left i.property
    refine ⟨⟨G' i, hG' i, hG'c i, hG's i, hw ▸ hv' i⟩, ?_⟩
    rw [hw]
    filter_upwards [hv' i] with z hz hzc
    exact hz.trans (image_eq_zero_of_notMem_tsupport fun hz' ↦
      hzc (hGloc i (tsupport_complexPartial_subset _ hz')))

/-- Localized test functions have small power growth for the restriction of multiplication
by the conjugate coordinate. Their derivatives densely span the test subspace. -/
theorem dense_span_small_power_restrict_derivativeTestSubmodule {Ω : Set ℂ}
    {A : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hA : ∀ v, ⇑(A v) =ᵐ[volume.restrict Ω] fun z ↦ conj z * v z)
    {r : ℝ} (hr : 0 < r) :
    let B := derivativeTestSubmodule Ω
    let T := A.restrict (mapsTo_derivativeTestSubmodule_of_ae_mul_conj A hA)
    Dense (Submodule.span ℂ {v : B | ∃ c : ℂ,
      Tendsto (fun n : ℕ ↦ ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0)} : Set B) := by
  classical
  let B := derivativeTestSubmodule Ω
  let T := A.restrict (mapsTo_derivativeTestSubmodule_of_ae_mul_conj A hA)
  let D := {v : B | ∃ c : ℂ, Tendsto (fun n : ℕ ↦ ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0)}
  let F := Submodule.span ℂ D
  have hpow (c : ℂ) (n : ℕ) (v : B) :
      (((T - c • 1) ^ n) v : Lp ℂ 2 (volume.restrict Ω)) = ((A - c • 1) ^ n) v.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change A (↑(((T - c • 1) ^ n) v)) - c • (↑(((T - c • 1) ^ n) v) : Lp ℂ 2 _) = _
      rw [ih]
      rfl
  have hspan : Submodule.span ℂ (derivativeTests Ω) ≤ F.map B.subtype := by
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    obtain ⟨s, w, he, hw⟩ := exists_localized_derivative_test_sum (half_pos hr) hv
    rw [he]
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    let u : B := ⟨w c, Submodule.le_topologicalClosure _ (Submodule.subset_span (hw c hc).1)⟩
    refine ⟨u, Submodule.subset_span ⟨conj c, ?_⟩, rfl⟩
    have hloc : ∀ᵐ z ∂(volume.restrict Ω),
        z ∉ (conj : ℂ → ℂ) ⁻¹' Metric.ball (conj c) (r / 2) → w c z = 0 := by
      filter_upwards [(hw c hc).2] with z hz hn
      apply hz
      intro hzc
      exact hn (by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub, norm_conj]
        using hzc)
    have hlim := tendsto_norm_pow_div_of_ae_support (g := conj) (fun x ↦ by
      simpa only [smul_eq_mul] using hA x) (w c) (conj c) hr hloc
    change Tendsto (fun n : ℕ ↦ ‖((T - conj c • 1) ^ n) u‖ / r ^ n) atTop (𝓝 0)
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    exact congrArg (fun v : Lp ℂ 2 (volume.restrict Ω) ↦ ‖v‖ / r ^ n) (hpow (conj c) n u).symm
  change Dense (F : Set B)
  intro v
  exact closure_subtype.mpr ((Submodule.topologicalClosure_mono hspan) v.property)

end TransitiveOperators
