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

open Complex Set MeasureTheory Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- The Cauchy–Riemann operator `∂̄G = (∂ₓG + i ∂_yG) / 2` of a function `G : ℂ → ℂ`. -/
def dbar (G : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (fderiv ℝ G ζ 1 + I * fderiv ℝ G ζ I) / 2

theorem polarCoord_symm_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * exp (p.2 * I) := by
  sorry

theorem continuous_dbar {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) : Continuous (dbar G) := by
  sorry

theorem hasCompactSupport_dbar {G : ℂ → ℂ} (hG : HasCompactSupport G) :
    HasCompactSupport (dbar G) := by
  sorry

/-- A continuous function on `ℝ × ℝ` vanishing for `r ≥ R₀` is integrable on the target
`(0, ∞) × (-π, π)` of the polar coordinates. -/
theorem integrableOn_target {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) {R₀ : ℝ} (hR₀ : ∀ p : ℝ × ℝ, R₀ ≤ p.1 → f p = 0) :
    IntegrableOn f polarCoord.target := by
  sorry

/-- **Cauchy–Pompeiu formula** in polar coordinates centred at `w`. -/
theorem integral_dbar_polar {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (w : ℂ) :
    ∫ p in polarCoord.target, dbar G (w + p.1 * exp (p.2 * I)) * exp (-(p.2 * I)) =
      -(Real.pi * G w) := by
  sorry

end TransitiveOperators.Lavrentiev
