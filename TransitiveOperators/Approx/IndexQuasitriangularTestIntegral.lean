module

public import TransitiveOperators.Approx.IndexQuasitriangularIntertwiner
public import TransitiveOperators.Approx.IndexQuasitriangularTests

/-!
# Orthogonality identities for derivatives of tests
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped Interval InnerProductSpace ComplexConjugate

namespace TransitiveOperators

open Lavrentiev

private theorem integral_dbar_eq_zero
    {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z, dbar G z = 0 := by
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hnorm (z : ℂ) (hz : z ∈ tsupport G) : ‖z‖ < r := by
    have h := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    dsimp [r]
    linarith [le_max_left R 0]
  let z : ℂ := ⟨-r, -r⟩
  let w : ℂ := ⟨r, r⟩
  have hre : z.re ≤ w.re := by change -r ≤ r; linarith
  have him : z.im ≤ w.im := by change -r ≤ r; linarith
  let Q := Icc z.re w.re ×ℂ Icc z.im w.im
  have hQ : tsupport G ⊆ Q := by
    intro v hv
    have h := hnorm v hv
    change v.re ∈ Icc (-r) r ∧ v.im ∈ Icc (-r) r
    have h₁ := abs_lt.mp ((abs_re_le_norm v).trans_lt h)
    have h₂ := abs_lt.mp ((abs_im_le_norm v).trans_lt h)
    exact ⟨⟨h₁.1.le, h₁.2.le⟩, ⟨h₂.1.le, h₂.2.le⟩⟩
  have hbdRe (x : ℂ) (hx : |x.re| = r) : G x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hxG ↦ ((abs_re_le_norm x).trans_lt (hnorm x hxG)).ne hx
  have hbdIm (x : ℂ) (hx : |x.im| = r) : G x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hxG ↦ ((abs_im_le_norm x).trans_lt (hnorm x hxG)).ne hx
  have h₁ (x : ℝ) : G (x + z.im * I) = 0 := hbdIm _ (by
    simp [z, abs_of_nonneg hr.le])
  have h₂ (x : ℝ) : G (x + w.im * I) = 0 := hbdIm _ (by
    simp [w, abs_of_nonneg hr.le])
  have h₃ (y : ℝ) : G (w.re + y * I) = 0 := hbdRe _ (by
    simp [w, abs_of_nonneg hr.le])
  have h₄ (y : ℝ) : G (z.re + y * I) = 0 := hbdRe _ (by
    simp [z, abs_of_nonneg hr.le])
  have he (v : ℂ) : I • fderiv ℝ G v 1 - fderiv ℝ G v I = (2 * I : ℂ) • dbar G v := by
    simp only [smul_eq_mul, dbar]
    calc
      _ = I * fderiv ℝ G v 1 + I ^ 2 * fderiv ℝ G v I := by rw [I_sq]; ring
      _ = _ := by ring
  have hint : Integrable (fun x ↦ (2 * I : ℂ) • dbar G x) :=
    ((continuous_dbar hG).integrable_of_hasCompactSupport
      (hasCompactSupport_dbar hGc)).smul (2 * I : ℂ)
  have hstokes := integral_boundary_rect_of_differentiableOn_real G z w
    (hG.differentiable one_ne_zero).differentiableOn
    (by simpa only [he, uIcc_of_le hre, uIcc_of_le him] using hint.integrableOn (s := Q))
  simp only [h₁, h₂, h₃, h₄, intervalIntegral.integral_zero, sub_zero, smul_zero,
    zero_add, he] at hstokes
  rw [← integral_rect_complex_eq_iterated hre him hint.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_),
    integral_smul] at hstokes
  · have hnz : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    exact (smul_right_injective _ hnz) (by simpa only [smul_zero] using hstokes.symm)
  · have hxG : x ∉ tsupport G := fun h ↦ hx (hQ h)
    have hset : (tsupport G)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxG
    have hz : G =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono hset fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    simp [dbar, hz.fderiv_eq]

private theorem integral_complexPartial_eq_zero
    {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z, complexPartial G z = 0 := by
  change ∫ z, conj (dbar (fun w ↦ conj (G w)) z) = 0
  rw [integral_conj]
  have hc : HasCompactSupport (fun z ↦ conj (G z)) := by
    have he : Function.support (fun z ↦ conj (G z)) = Function.support G := by
      ext z
      simp [Function.mem_support]
    change IsCompact (closure (Function.support (fun z ↦ conj (G z))))
    rwa [he]
  have hg' : ContDiff ℝ 1 (fun z ↦ conj (G z)) := conjCLE.contDiff.comp hG
  rw [integral_dbar_eq_zero hg' hc, map_zero]

/-- Constant functions are orthogonal to the derivatives of supported tests. -/
theorem const_one_mem_orthogonal_derivativeTestSubmodule {Ω : Set ℂ}
    [IsFiniteMeasure (volume.restrict Ω)] :
    Lp.const 2 (volume.restrict Ω) (1 : ℂ) ∈ (derivativeTestSubmodule Ω)ᗮ := by
  let μ := volume.restrict Ω
  let f := Lp.const 2 μ (1 : ℂ)
  let L := innerSL ℂ f
  apply ((derivativeTestSubmodule Ω).mem_orthogonal' f).mpr
  have hle : derivativeTestSubmodule Ω ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨G, hG, hGc, hGs, hv⟩
    change ⟪f, v⟫_ℂ = 0
    rw [L2.inner_def]
    calc
      _ = ∫ z in Ω, complexPartial G z := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ), hv] with z hf hv
        change ⟪(f : Lp ℂ 2 μ) z, v z⟫_ℂ = _
        rw [show f z = 1 from hf, hv, RCLike.inner_apply', map_one, one_mul]
      _ = ∫ z, complexPartial G z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
          image_eq_zero_of_notMem_tsupport
            (fun h ↦ hz (hGs (tsupport_complexPartial_subset G h)))
      _ = 0 := integral_complexPartial_eq_zero hG hGc
  exact fun v hv ↦ hle hv

/-- Orthogonality to test derivatives makes the error of the cutoff resolvent intertwiner zero. -/
theorem integral_mul_dbar_eq_zero_of_mem_orthogonal_derivativeTestSubmodule {Ω : Set ℂ}
    {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {f : Lp ℂ 2 (volume.restrict Ω)} (hf : f ∈ (derivativeTestSubmodule Ω)ᗮ) :
    ∫ z in Ω, f z * dbar χ z = 0 := by
  let χ' (z : ℂ) := conj (χ z)
  have hχ' : ContDiff ℝ 1 χ' := conjCLE.contDiff.comp hχ
  have he : tsupport χ' = tsupport χ := by
    unfold tsupport
    congr 1
    ext z
    simp [χ', Function.mem_support]
  have hχ'c : HasCompactSupport χ' := by change IsCompact (tsupport χ'); rw [he]; exact hχc.isCompact
  let μ := volume.restrict Ω
  let η := (memLp_complexPartial μ hχ' hχ'c).toLp (complexPartial χ')
  have hη : η ∈ derivativeTestSubmodule Ω :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨χ', hχ', hχ'c, he ▸ hχΩ, MemLp.coeFn_toLp _⟩)
  have hinner := ((derivativeTestSubmodule Ω).mem_orthogonal f).mp hf η hη
  rw [L2.inner_def] at hinner
  refine (integral_congr_ae ?_).trans hinner
  filter_upwards [MemLp.coeFn_toLp (memLp_complexPartial μ hχ' hχ'c)] with z hz
  change f z * dbar χ z = ⟪η z, f z⟫_ℂ
  rw [hz, RCLike.inner_apply, complexPartial]
  simp [χ']

end TransitiveOperators
