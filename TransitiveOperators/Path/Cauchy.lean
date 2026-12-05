module

public import Mathlib

/-!
# Cauchy's coefficient estimate, and polynomials of operators close to a scalar

`norm_coeff_mul_pow_le`: if `|g| ≤ s` on the circle `|z| = r`, then `|g_k| r^k ≤ s` for every
coefficient of the polynomial `g`. Elementary proof: averaging `g(r ω^m) ω^{-mk}` over the `N`-th
roots of unity `ω^m`, `N > deg g, k`, extracts `g_k r^k`.

`norm_aeval_apply_le_of_pow`: if `‖(T - c)^k y‖ ≤ (r/4)^k ‖y‖` for all `k` and `|f| ≤ s` on the
circle of radius `r` about `c`, then `‖f(T) y‖ ≤ (4/3) s ‖y‖`, by Taylor's formula
`f(T) = Σ_k (taylor c f)_k (T - c)^k` and Cauchy's estimate.
-/

@[expose] public section

noncomputable section

open Polynomial Complex

namespace TransitiveOperators

/-- **Cauchy's coefficient estimate** for polynomials on a circle about `0`. -/
theorem norm_coeff_mul_pow_le (g : ℂ[X]) {r s : ℝ} (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → ‖g.eval z‖ ≤ s) (k : ℕ) : ‖g.coeff k‖ * r ^ k ≤ s := by
  set N := g.natDegree + k + 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hkN : k < N := by omega
  have hdeg : g.natDegree < N := by omega
  set ω : ℂ := exp (2 * Real.pi * I / N)
  have hω : IsPrimitiveRoot ω N := isPrimitiveRoot_exp N hN0
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hN0
  -- the inner sums over the roots of unity
  have geom : ∀ j ∈ Finset.range N,
      ∑ m ∈ Finset.range N, (ω ^ (j + N - k)) ^ m = if j = k then (N : ℂ) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hjk
    · subst hjk
      rw [Nat.add_sub_cancel_left, hω.pow_eq_one]
      simp
    · have hne : ω ^ (j + N - k) ≠ 1 := by
        rw [Ne, hω.pow_eq_one_iff_dvd]
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have : N * (c + 1 + 1) ≥ 2 * N := by nlinarith
          omega
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
        zero_div]
  -- averaging extracts the coefficient
  have key : ∑ m ∈ Finset.range N, g.eval (r * ω ^ m) * (ω ^ m) ^ (N - k) =
      N * (g.coeff k * r ^ k) := by
    have hterm : ∀ j m : ℕ, g.coeff j * (r * ω ^ m) ^ j * (ω ^ m) ^ (N - k) =
        g.coeff j * r ^ j * (ω ^ (j + N - k)) ^ m := by
      intro j m
      have h1 : ω ^ (m * j) * ω ^ (m * (N - k)) = ω ^ ((j + N - k) * m) := by
        rw [← pow_add]
        congr 1
        rw [Nat.add_sub_assoc hkN.le]
        ring
      calc g.coeff j * (r * ω ^ m) ^ j * (ω ^ m) ^ (N - k)
          = g.coeff j * r ^ j * (ω ^ (m * j) * ω ^ (m * (N - k))) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            ring
        _ = g.coeff j * r ^ j * (ω ^ (j + N - k)) ^ m := by rw [h1, pow_mul]
    simp_rw [eval_eq_sum_range' hdeg, Finset.sum_mul, hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj => by rw [geom j hj]]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range N) k, ite_eq_left (Finset.mem_range.2 hkN)]
    ring
  have hbound : ‖∑ m ∈ Finset.range N, g.eval (r * ω ^ m) * (ω ^ m) ^ (N - k)‖ ≤ N * s := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range N, ‖g.eval (r * ω ^ m) * (ω ^ m) ^ (N - k)‖
        ≤ ∑ m ∈ Finset.range N, s := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_pow, norm_pow, hω1, one_pow, one_pow, mul_one]
          refine hg _ ?_
          rw [norm_mul, norm_pow, hω1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr]
      _ = N * s := by simp
  rw [key, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hbound
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  nlinarith

/-- **Cauchy's estimate** for the Taylor coefficients of a polynomial at `c`. -/
theorem norm_taylor_coeff_mul_pow_le (f : ℂ[X]) (c : ℂ) {r s : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z - c‖ = r → ‖f.eval z‖ ≤ s) (k : ℕ) :
    ‖(taylor c f).coeff k‖ * r ^ k ≤ s :=
  norm_coeff_mul_pow_le _ hr (fun z hz => by
    rw [taylor_eval]
    exact hf _ (by rw [add_sub_cancel_right, hz])) k

/-- Polynomials of an operator that is close to the scalar `c` along the powers applied to `y`:
if `‖(T - c)^k y‖ ≤ (r/4)^k ‖y‖` for all `k` and `|f| ≤ s` on the circle of radius `r` about
`c`, then `‖f(T) y‖ ≤ (4/3) s ‖y‖`. -/
theorem norm_aeval_apply_le_of_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (c : ℂ) (y : E) (f : ℂ[X]) {r s : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z - c‖ = r → ‖f.eval z‖ ≤ s)
    (hT : ∀ k : ℕ, ‖((T - algebraMap ℂ (E →L[ℂ] E) c) ^ k) y‖ ≤ (r / 4) ^ k * ‖y‖) :
    ‖aeval T f y‖ ≤ 4 / 3 * s * ‖y‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (hf (c + r) (by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]))
  set S := T - algebraMap ℂ (E →L[ℂ] E) c
  set g := taylor c f
  have hexp : aeval T f = ∑ k ∈ g.support, g.coeff k • S ^ k := by
    conv_lhs => rw [← sum_taylor_eq f c]
    rw [Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_sub, aeval_C, aeval_X, aeval_C, Algebra.smul_def]
  have hgeom : ∑ k ∈ g.support, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    calc ∑ k ∈ g.support, (1 / 4 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range (g.natDegree + 1), (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range_natDegree_succ)
            fun _ _ _ => by positivity
      _ ≤ (1 / 4 : ℝ) ^ 0 / (1 - 1 / 4) := by
          rw [Finset.range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = 4 / 3 := by norm_num
  rw [hexp, sum_apply]
  calc ‖∑ k ∈ g.support, (g.coeff k • S ^ k) y‖
      ≤ ∑ k ∈ g.support, ‖(g.coeff k • S ^ k) y‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ g.support, s * (1 / 4 : ℝ) ^ k * ‖y‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_apply, norm_smul]
        have hc := norm_taylor_coeff_mul_pow_le f c hr hf k
        calc ‖g.coeff k‖ * ‖(S ^ k) y‖ ≤ ‖g.coeff k‖ * ((r / 4) ^ k * ‖y‖) := by
              gcongr
              exact hT k
          _ = ‖g.coeff k‖ * r ^ k * (1 / 4 : ℝ) ^ k * ‖y‖ := by
                rw [div_eq_mul_one_div r 4, mul_pow]
                ring
          _ ≤ s * (1 / 4 : ℝ) ^ k * ‖y‖ := by gcongr
    _ = s * ‖y‖ * ∑ k ∈ g.support, (1 / 4 : ℝ) ^ k := by rw [Finset.mul_sum]; ring_nf
    _ ≤ s * ‖y‖ * (4 / 3) := by gcongr
    _ = 4 / 3 * s * ‖y‖ := by ring

end TransitiveOperators
