module

public import TransitiveOperators.Basic.PolyLip

/-!
# Dimension-free estimates for the exponential

Two estimates for `NormedSpace.exp` in complex Banach algebras, with constants that do not depend
on the algebra (they are used on operator spaces whose dimension is chosen later):

* `norm_exp_smul_apply_le`: if `‖S^k y‖ ≤ r^k ‖y‖` for every `k`, then `‖e^{cS} y‖ ≤ e^{|c| r} ‖y‖`,
  summing the series of `e^{cS} y` term by term;
* `norm_exp_sub_exp_le`: `‖e^a - e^b‖ ≤ e^{2C+2} ‖a - b‖` for `‖a‖, ‖b‖ ≤ C`, from
  `‖a^n - b^n‖ ≤ n C^{n-1} ‖a - b‖` (`norm_pow_sub_pow_le`) and `n C^{n-1} ≤ (2C+2)^n`.

`exp_smul_eq_smul_exp_smul_sub` splits off a scalar: `e^{cT} = e^{cz} e^{c(T - z)}`.
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace TransitiveOperators

/-- The exponential series of `x`, times `y`. -/
theorem hasSum_pow_div_factorial_mul (x y : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n ! * y) (Real.exp x * y) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.mul_right y

/-- **The exponential on a vector.** If `‖S^k y‖ ≤ r^k ‖y‖` for every `k`, then
`‖e^{cS} y‖ ≤ e^{|c| r} ‖y‖`. -/
theorem norm_exp_smul_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (S : E →L[ℂ] E) (c : ℂ) (y : E) {r : ℝ}
    (h : ∀ k : ℕ, ‖(S ^ k) y‖ ≤ r ^ k * ‖y‖) :
    ‖NormedSpace.exp (c • S) y‖ ≤ Real.exp (‖c‖ * r) * ‖y‖ := by
  have h1 : HasSum (fun n : ℕ => ((n ! : ℂ)⁻¹ • (c • S) ^ n) y) (NormedSpace.exp (c • S) y) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • S)).mapL (ContinuousLinearMap.apply ℂ E y)
  refine h1.norm_le_of_bounded (hasSum_pow_div_factorial_mul (‖c‖ * r) ‖y‖) fun n => ?_
  rw [smul_pow, smul_apply, smul_apply, norm_smul, norm_smul, norm_inv, Complex.norm_natCast,
    norm_pow]
  calc (n ! : ℝ)⁻¹ * (‖c‖ ^ n * ‖(S ^ n) y‖) ≤ (n ! : ℝ)⁻¹ * (‖c‖ ^ n * (r ^ n * ‖y‖)) := by
        gcongr
        exact h n
    _ = (‖c‖ * r) ^ n / n ! * ‖y‖ := by rw [mul_pow]; ring

/-- `n C^{n-1} ≤ (2C+2)^n` for `C ≥ 0`. -/
theorem natCast_mul_pow_pred_le {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    (n : ℝ) * C ^ (n - 1) ≤ (2 * C + 2) ^ n := by
  have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : C ^ (n - 1) ≤ (C + 1) ^ n :=
    (pow_le_pow_left₀ hC (by linarith) (n - 1)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1))
  calc (n : ℝ) * C ^ (n - 1) ≤ 2 ^ n * (C + 1) ^ n :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 * C + 2) ^ n := by rw [← mul_pow]; ring_nf

/-- **Lipschitz bound for the exponential**: `‖e^a - e^b‖ ≤ e^{2C+2} ‖a - b‖` for
`‖a‖, ‖b‖ ≤ C`, in any complex Banach algebra. -/
theorem norm_exp_sub_exp_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {C : ℝ} (hC : 0 ≤ C) {a b : A} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖NormedSpace.exp a - NormedSpace.exp b‖ ≤ Real.exp (2 * C + 2) * ‖a - b‖ := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).sub
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) b)
  refine h1.norm_le_of_bounded (hasSum_pow_div_factorial_mul (2 * C + 2) ‖a - b‖) fun n => ?_
  rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
  calc (n ! : ℝ)⁻¹ * ‖a ^ n - b ^ n‖ ≤ (n ! : ℝ)⁻¹ * ((2 * C + 2) ^ n * ‖a - b‖) := by
        gcongr
        exact (norm_pow_sub_pow_le ha hb n).trans
          (mul_le_mul_of_nonneg_right (natCast_mul_pow_pred_le hC n) (norm_nonneg _))
    _ = (2 * C + 2) ^ n / n ! * ‖a - b‖ := by ring

/-- Splitting off a scalar: `e^{cT} = e^{cz} e^{c(T - z)}`. -/
theorem exp_smul_eq_smul_exp_smul_sub {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (c z : ℂ) (T : A) :
    NormedSpace.exp (c • T) =
      Complex.exp (c * z) • NormedSpace.exp (c • (T - algebraMap ℂ A z)) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hsplit : c • T = algebraMap ℂ A (c * z) + c • (T - algebraMap ℂ A z) := by
    rw [smul_sub, map_mul, ← Algebra.smul_def]
    abel
  rw [hsplit, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def, Complex.exp_eq_exp_ℂ]

end TransitiveOperators
