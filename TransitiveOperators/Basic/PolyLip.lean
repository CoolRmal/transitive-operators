module

public import Mathlib

/-!
# A dimension-free Lipschitz bound for polynomials

Section 2 of the manuscript ("Dimension-independent tolerances"): for elements of norm at most
`C` of any normed algebra,
`‖f(a) - f(b)‖ ≤ ‖a - b‖ Σ_j j |a_j| C^{j-1}` where `f = Σ_j a_j z^j`,
by `a^j - b^j = Σ_{k<j} a^k (a - b) b^{j-1-k}`. The constant `lipConst f C` depends only on the
coefficients of `f` and on `C`, not on the space; this is what lets a stage of the construction
request a radius for all future perturbations before the future spaces are known.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- `Σ_j j |a_j| C^{j-1}` for `f = Σ_j a_j z^j`. -/
def lipConst (f : ℂ[X]) (C : ℝ) : ℝ := ∑ j ∈ f.support, (j : ℝ) * ‖f.coeff j‖ * C ^ (j - 1)

theorem lipConst_nonneg (f : ℂ[X]) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ lipConst f C := by
  sorry

theorem norm_aeval_sub_aeval_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (f : ℂ[X])
    {C : ℝ} {a b : A} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖aeval a f - aeval b f‖ ≤ lipConst f C * ‖a - b‖ := by
  sorry

end TransitiveOperators
