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

The ring need not satisfy `‖1‖ = 1`, so the telescoping identity is used in the recursive form
`a^{j+1} - b^{j+1} = a (a^j - b^j) + (a - b) b^j` from `j = 1` on, which never meets `‖1‖`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- `Σ_j j |a_j| C^{j-1}` for `f = Σ_j a_j z^j`. -/
def lipConst (f : ℂ[X]) (C : ℝ) : ℝ := ∑ j ∈ f.support, (j : ℝ) * ‖f.coeff j‖ * C ^ (j - 1)

theorem lipConst_nonneg (f : ℂ[X]) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ lipConst f C :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `‖a^j - b^j‖ ≤ j C^{j-1} ‖a - b‖` for `‖a‖, ‖b‖ ≤ C`, in any normed ring. -/
theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] {C : ℝ} {a b : A} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) (j : ℕ) : ‖a ^ j - b ^ j‖ ≤ j * C ^ (j - 1) * ‖a - b‖ := by
  rcases j with _ | j
  · simp
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : a ^ (j + 1 + 1) - b ^ (j + 1 + 1) =
        a * (a ^ (j + 1) - b ^ (j + 1)) + (a - b) * b ^ (j + 1) := by
      simp only [pow_succ' a (j + 1), pow_succ' b (j + 1), mul_sub, sub_mul]
      abel
    have hbj : ‖b ^ (j + 1)‖ ≤ C ^ (j + 1) :=
      (norm_pow_le' b (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hb _)
    rw [hsplit]
    calc ‖a * (a ^ (j + 1) - b ^ (j + 1)) + (a - b) * b ^ (j + 1)‖
        ≤ ‖a‖ * ‖a ^ (j + 1) - b ^ (j + 1)‖ + ‖a - b‖ * ‖b ^ (j + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ C * (((j + 1 : ℕ) : ℝ) * C ^ (j + 1 - 1) * ‖a - b‖) + ‖a - b‖ * C ^ (j + 1) := by
          gcongr
          · exact (norm_nonneg a).trans ha
      _ = ((j + 1 + 1 : ℕ) : ℝ) * C ^ (j + 1 + 1 - 1) * ‖a - b‖ := by
          simp only [Nat.add_sub_cancel]
          push_cast
          ring

theorem norm_aeval_sub_aeval_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (f : ℂ[X])
    {C : ℝ} {a b : A} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖aeval a f - aeval b f‖ ≤ lipConst f C * ‖a - b‖ := by
  have hsum : ∀ x : A, aeval x f = ∑ j ∈ f.support, f.coeff j • x ^ j := by
    intro x
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  rw [hsum, hsum, ← Finset.sum_sub_distrib, lipConst, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub]
  calc ‖f.coeff j • (a ^ j - b ^ j)‖ ≤ ‖f.coeff j‖ * ‖a ^ j - b ^ j‖ := norm_smul_le _ _
    _ ≤ ‖f.coeff j‖ * (j * C ^ (j - 1) * ‖a - b‖) := by
        gcongr
        exact norm_pow_sub_pow_le ha hb j
    _ = (j : ℝ) * ‖f.coeff j‖ * C ^ (j - 1) * ‖a - b‖ := by ring

end TransitiveOperators
