module

public import Mathlib

/-!
# The Cauchy–Pompeiu formula in polar coordinates

For `G : ℂ → ℂ` of class `C¹` with compact support, `dbar G = (∂ₓG + i ∂_yG) / 2` and every
`w : ℂ`,
`∫∫_{r > 0, -π < θ < π} ∂̄G(w + r e^{iθ}) e^{-iθ} dr dθ = -π G(w)`.
In the plane this is `G(w) = -(1/π) ∫ ∂̄G(ζ) / (ζ - w) dA(ζ)`, but the polar form has a bounded
integrand: `2 ∂̄G(ζ) e^{-iθ} = DG(ζ)(e^{iθ}) + i DG(ζ)(i e^{iθ})`, the first term is
`∂_r G(w + r e^{iθ})` and integrates to `-G(w)` along every ray, the second is
`r⁻¹ ∂_θ G(w + r e^{iθ})` and integrates to `0` along every circle.
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- The Cauchy–Riemann operator `∂̄G = (∂ₓG + i ∂_yG) / 2` of a function `G : ℂ → ℂ`. -/
def dbar (G : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (fderiv ℝ G ζ 1 + I * fderiv ℝ G ζ I) / 2

theorem polarCoord_symm_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * exp (p.2 * I) := by
  rw [Complex.polarCoord_symm_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

theorem continuous_dbar {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) : Continuous (dbar G) := by
  have h := hG.continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const))).div_const _

theorem hasCompactSupport_dbar {G : ℂ → ℂ} (hG : HasCompactSupport G) :
    HasCompactSupport (dbar G) := by
  refine (hG.fderiv ℝ).mono fun ζ hζ => ?_
  rw [Function.mem_support] at hζ ⊢
  intro h
  exact hζ (by simp [dbar, h])

/-- `2 ∂̄G e^{-iθ} = DG(e^{iθ}) + i DG(e^{iθ} i)`, for any `ℝ`-linear map in place of `DG`. -/
theorem dbar_mul_exp_neg (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    (L 1 + I * L I) / 2 * exp (-(θ * I)) =
      (L (exp (θ * I)) + I * L (exp (θ * I) * I)) / 2 := by
  have h1 : exp (θ * I) = (Real.cos θ : ℝ) • (1 : ℂ) + (Real.sin θ : ℝ) • I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.real_smul, Complex.real_smul, mul_one]
  have h2 : exp (θ * I) * I = (-Real.sin θ : ℝ) • (1 : ℂ) + (Real.cos θ : ℝ) • I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.real_smul, Complex.real_smul, mul_one,
      add_mul, mul_assoc, I_mul_I]
    push_cast
    ring
  have h3 : exp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  rw [h2, h1, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h3]
  simp only [Complex.real_smul, ofReal_neg]
  linear_combination (-(L I) * (Real.sin θ : ℂ) / 2) * I_sq

/-- A continuous function on `ℝ × ℝ` vanishing for `r ≥ R₀` is integrable on the target
`(0, ∞) × (-π, π)` of the polar coordinates. -/
theorem integrableOn_target {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) {R₀ : ℝ} (hR₀ : ∀ p : ℝ × ℝ, R₀ ≤ p.1 → f p = 0) :
    IntegrableOn f polarCoord.target := by
  have hc : IntegrableOn f (Icc 0 R₀ ×ˢ Icc (-Real.pi) Real.pi) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hc.of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet fun p hp => ?_
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  apply hR₀
  by_contra h
  push Not at h
  exact hp3 ⟨⟨le_of_lt hp1, h.le⟩, ⟨hp2.1.le, hp2.2.le⟩⟩

/-- A continuous function on `ℝ` vanishing on `[R₀, ∞)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_zero {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {R₀ : ℝ} (hR₀ : ∀ r, R₀ ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  refine (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => hR₀ r ?_
  by_contra h
  push Not at h
  exact hr.2 ⟨le_of_lt hr.1, h.le⟩

/-- **Cauchy–Pompeiu formula** in polar coordinates centred at `w`. -/
theorem integral_dbar_polar {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (w : ℂ) :
    ∫ p in polarCoord.target, dbar G (w + p.1 * exp (p.2 * I)) * exp (-(p.2 * I)) =
      -(Real.pi * G w) := by
  set D := fderiv ℝ G with hD
  have hDc : Continuous D := hG.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ G := hG.differentiable one_ne_zero
  -- far from `w` the function `G` and its derivative vanish
  obtain ⟨R₁, hR₁⟩ := hGc.isCompact.isBounded.subset_closedBall 0
  have hfar : ∀ r θ : ℝ, R₁ + ‖w‖ + 1 ≤ r → w + r * exp (θ * I) ∉ tsupport G := by
    intro r θ hr hmem
    have h1 := hR₁ hmem
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 : ‖(r : ℂ) * exp (θ * I)‖ = |r| := by simp [norm_exp_ofReal_mul_I]
    have h3 : ‖(r : ℂ) * exp (θ * I)‖ ≤ ‖w + r * exp (θ * I)‖ + ‖w‖ := by
      calc ‖(r : ℂ) * exp (θ * I)‖ = ‖(w + r * exp (θ * I)) - w‖ := by ring_nf
        _ ≤ ‖w + r * exp (θ * I)‖ + ‖w‖ := norm_sub_le _ _
    have h4 := le_abs_self r
    linarith
  have hD0 : ∀ r θ : ℝ, R₁ + ‖w‖ + 1 ≤ r → D (w + r * exp (θ * I)) = 0 := fun r θ hr =>
    image_eq_zero_of_notMem_tsupport fun h => hfar r θ hr (tsupport_fderiv_subset ℝ h)
  -- the radial derivative `A` and the angular derivative `B`
  set A : ℝ × ℝ → ℂ := fun p => D (w + p.1 * exp (p.2 * I)) (exp (p.2 * I)) with hA
  set B : ℝ × ℝ → ℂ := fun p => D (w + p.1 * exp (p.2 * I)) (exp (p.2 * I) * I) with hB
  have hpt : Continuous fun p : ℝ × ℝ => w + (p.1 : ℂ) * exp (p.2 * I) := by fun_prop
  have hAc : Continuous A := (hDc.comp hpt).clm_apply (by fun_prop)
  have hBc : Continuous B := (hDc.comp hpt).clm_apply (by fun_prop)
  have hAi : IntegrableOn A polarCoord.target :=
    integrableOn_target (R₀ := R₁ + ‖w‖ + 1) hAc fun p hp => by
    simp [hA, hD0 p.1 p.2 hp]
  have hBi : IntegrableOn B polarCoord.target :=
    integrableOn_target (R₀ := R₁ + ‖w‖ + 1) hBc fun p hp => by
    simp [hB, hD0 p.1 p.2 hp]
  -- the integrand is `(A + i B) / 2`
  have hint : (fun p : ℝ × ℝ => dbar G (w + p.1 * exp (p.2 * I)) * exp (-(p.2 * I))) =
      fun p => (A p + I * B p) / 2 := funext fun p => dbar_mul_exp_neg _ p.2
  rw [hint, integral_div, integral_add hAi (hBi.const_mul I), integral_const_mul]
  -- radial part: integrate in `r` first
  have hray : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), A (r, θ) = -G w := by
    intro θ
    have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => G (w + r * exp (θ * I))) (A (r, θ)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => w + (r : ℂ) * exp (θ * I)) (exp (θ * I)) r := by
        simpa using ((hasDerivAt_id r).ofReal_comp.mul_const (exp (θ * I))).const_add w
      exact (hdiff _).hasFDerivAt.comp_hasDerivAt r h1
    have hi : IntegrableOn (fun r => A (r, θ)) (Ioi 0) :=
      integrableOn_Ioi_zero (R₀ := R₁ + ‖w‖ + 1) (hAc.comp (continuous_id.prodMk continuous_const))
        fun r hr => by
        simp [hA, hD0 r θ hr]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r : ℝ => G (w + r * exp (θ * I)))
      (m := 0) (hderiv 0).continuousAt.continuousWithinAt (fun r _ => hderiv r) hi
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (R₁ + ‖w‖ + 1)] with r hr
        exact (image_eq_zero_of_notMem_tsupport (hfar r θ hr)).symm))
    simpa using h
  have hArad : ∫ p in polarCoord.target, A p = -(2 * Real.pi * G w) := by
    have hAi' : Integrable A ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hAi
    have h1 : ∫ p in polarCoord.target, A p =
        ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), A (r, θ) := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← integral_prod_swap]
      exact integral_prod _ hAi'.swap
    rw [h1]
    simp_rw [hray]
    rw [setIntegral_const]
    simp only [measureReal_def, Real.volume_Ioo, sub_neg_eq_add]
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul]
    push_cast
    ring
  -- angular part: integrate in `θ` first
  have hcirc : ∀ r : ℝ, 0 < r → ∫ θ in Ioo (-Real.pi) Real.pi, B (r, θ) = 0 := by
    intro r hr
    have hderiv : ∀ θ : ℝ,
        HasDerivAt (fun θ : ℝ => G (w + r * exp (θ * I))) (r * B (r, θ)) θ := by
      intro θ
      have h2 : HasDerivAt (fun θ : ℝ => exp ((θ : ℂ) * I)) (exp (θ * I) * I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
      have h1 : HasDerivAt (fun θ : ℝ => w + (r : ℂ) * exp (θ * I))
          ((r : ℂ) * (exp (θ * I) * I)) θ := by
        simpa using (h2.const_mul (r : ℂ)).const_add w
      have h4 : ∀ (L : ℂ →L[ℝ] ℂ) (v : ℂ), L ((r : ℂ) * v) = (r : ℂ) * L v := fun L v => by
        rw [← Complex.real_smul, map_smul, Complex.real_smul]
      have h3 := (hdiff _).hasFDerivAt.comp_hasDerivAt θ h1
      rw [h4] at h3
      exact h3
    have h1 : ∫ θ in (-Real.pi)..Real.pi, (r : ℂ) * B (r, θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
        ((continuous_const.mul
          (hBc.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
      have h4 : exp ((-Real.pi : ℝ) * I) = exp (Real.pi * I) := by
        rw [exp_mul_I, exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg, Complex.sin_pi]
        simp
      rw [h4, sub_self]
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ θ in (-Real.pi)..Real.pi, B (r, θ) = 0 :=
      (mul_eq_zero.1 h1).resolve_left (ofReal_ne_zero.2 hr.ne')
    rwa [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at h2
  have hBang : ∫ p in polarCoord.target, B p = 0 := by
    rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod B hBi,
      setIntegral_congr_fun measurableSet_Ioi fun r hr => hcirc r hr]
    simp
  rw [hArad, hBang]
  ring

end TransitiveOperators.Lavrentiev
