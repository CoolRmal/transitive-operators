module

public import Mathlib

/-!
# Lemma 7A: matching Taylor coefficients while staying small on `K`

Section 7 of the manuscript normalizes a nonempty compact connected `K` so that
`0 ∈ K ⊆ {z : |1 + z| ≤ 1}`. Then `h(z) = 1 + z/2` satisfies `|h| ≤ 1` on `K` with equality only
at `0`, so `z^k h(z)^N → 0` uniformly on `K` for `k ≥ 1`. Correcting the coefficients of `z, …,
z^{d-1}` one at a time by terms `c z^k h^N` gives, for every polynomial `p` with `p(0) = 0`, a
polynomial `q` with `z^d ∣ q - p` and `sup_K |q| < η`. Since `q - p` is divisible by `z^d`, `q`
acts like `p` on every nilpotent matrix of order at most `d`.

## Implementation notes

The uniform convergence is proved with an explicit rate on the whole disc `|1 + z| ≤ 1`, so the
compactness of `K` is not used: the parallelogram law gives `|h(z)|² + |z/2|² ≤ 1`, and comparing
`|h|^{2N}` with a geometric sum gives `(|z/2| |h(z)|^N)² (N + 1) ≤ 1`. The coefficients are
matched by induction on `d`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- On the disc `|1 + z| ≤ 1` the parallelogram law gives `|1 + z/2|² + |z/2|² ≤ 1`. -/
private theorem norm_one_add_half_sq_add_le {z : ℂ} (hz : z ∈ Metric.closedBall (-1 : ℂ) 1) :
    ‖1 + z / 2‖ ^ 2 + ‖z / 2‖ ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
  have h := parallelogram_law_with_norm ℂ (1 + z / 2) (z / 2)
  rw [show 1 + z / 2 + z / 2 = z + 1 by ring, show 1 + z / 2 - z / 2 = 1 by ring,
    norm_one] at h
  have h1 : ‖z + 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  linarith

/-- `(1 - u) u ^ N (N + 1) ≤ 1` for `0 ≤ u ≤ 1`: compare `u ^ N` with the geometric sum
`∑_{i ≤ N} u ^ i = (1 - u ^ (N + 1)) / (1 - u)`. -/
private theorem one_sub_mul_pow_mul_succ_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ) :
    (1 - u) * u ^ N * (N + 1) ≤ 1 := by
  have hsum : ∑ _i ∈ Finset.range (N + 1), u ^ N ≤ ∑ i ∈ Finset.range (N + 1), u ^ i :=
    Finset.sum_le_sum fun i hi =>
      pow_le_pow_of_le_one hu0 hu1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at hsum
  have h := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hu1)
  rw [mul_neg_geom_sum] at h
  linarith [pow_nonneg hu0 (N + 1)]

/-- On the disc `|1 + z| ≤ 1`: `(|z/2| |1 + z/2| ^ N)² (N + 1) ≤ 1`. -/
private theorem sq_norm_half_mul_pow_mul_succ_le {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) 1) (N : ℕ) :
    (‖z / 2‖ * ‖1 + z / 2‖ ^ N) ^ 2 * (N + 1) ≤ 1 := by
  have hpar := norm_one_add_half_sq_add_le hz
  have key := one_sub_mul_pow_mul_succ_le (u := ‖1 + z / 2‖ ^ 2) (by positivity)
    (by linarith [sq_nonneg ‖z / 2‖]) N
  calc (‖z / 2‖ * ‖1 + z / 2‖ ^ N) ^ 2 * (N + 1)
      = ‖z / 2‖ ^ 2 * (‖1 + z / 2‖ ^ 2) ^ N * (N + 1) := by ring
    _ ≤ (1 - ‖1 + z / 2‖ ^ 2) * (‖1 + z / 2‖ ^ 2) ^ N * (N + 1) := by
        gcongr
        linarith
    _ ≤ 1 := key

/-- For `k ≥ 1`, `c z ^ k (1 + z/2) ^ N → 0` uniformly on the disc `|1 + z| ≤ 1`. -/
private theorem exists_forall_norm_mul_pow_lt (c : ℂ) {k : ℕ} (hk : k ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z ∈ Metric.closedBall (-1 : ℂ) 1, ‖c * z ^ k * (1 + z / 2) ^ N‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖c‖ * 2 ^ k) ^ 2 / ε ^ 2)
  refine ⟨N, fun z hz => ?_⟩
  have hsq := sq_norm_half_mul_pow_mul_succ_le hz N
  have hz2 : ‖z / 2‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
    have h := norm_sub_le (z + 1) 1
    rw [add_sub_cancel_right, norm_one] at h
    rw [norm_div, Complex.norm_two, div_le_one two_pos]
    linarith
  -- `|c z ^ k (1 + z/2) ^ N| ≤ |c| 2 ^ k |z/2| |1 + z/2| ^ N`, using `|z/2| ≤ 1` and `k ≥ 1`
  have hle : ‖c * z ^ k * (1 + z / 2) ^ N‖ ≤ ‖c‖ * 2 ^ k * (‖z / 2‖ * ‖1 + z / 2‖ ^ N) := by
    have hzk : ‖z‖ ^ k ≤ 2 ^ k * ‖z / 2‖ := by
      calc ‖z‖ ^ k = 2 ^ k * ‖z / 2‖ ^ k := by
            rw [← mul_pow, norm_div, Complex.norm_two, mul_div_cancel₀ _ two_ne_zero]
        _ ≤ 2 ^ k * ‖z / 2‖ := by
            gcongr
            exact pow_le_of_le_one (norm_nonneg _) hz2 hk
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖c‖ * ‖z‖ ^ k * ‖1 + z / 2‖ ^ N ≤ ‖c‖ * (2 ^ k * ‖z / 2‖) * ‖1 + z / 2‖ ^ N := by
          gcongr
      _ = ‖c‖ * 2 ^ k * (‖z / 2‖ * ‖1 + z / 2‖ ^ N) := by ring
  -- the square of the right side is at most `(|c| 2 ^ k) ^ 2 / (N + 1) < ε ^ 2`
  have hlt : (‖c‖ * 2 ^ k * (‖z / 2‖ * ‖1 + z / 2‖ ^ N)) ^ 2 < ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hN
    refine lt_of_mul_lt_mul_right (a := (N : ℝ) + 1) ?_ (by positivity)
    calc (‖c‖ * 2 ^ k * (‖z / 2‖ * ‖1 + z / 2‖ ^ N)) ^ 2 * (N + 1)
        = (‖c‖ * 2 ^ k) ^ 2 * ((‖z / 2‖ * ‖1 + z / 2‖ ^ N) ^ 2 * (N + 1)) := by ring
      _ ≤ (‖c‖ * 2 ^ k) ^ 2 * 1 := by gcongr
      _ < ε ^ 2 * (N + 1) := by nlinarith
  exact hle.trans_lt ((pow_lt_pow_iff_left₀ (by positivity) hε.le two_ne_zero).mp hlt)

/-- Lemma 7A with the coefficients of `1, z, …, z^d` matched. Compactness of `K` is not
needed: the estimates hold on the whole disc `|1 + z| ≤ 1`. -/
private theorem exists_X_pow_succ_dvd_sub_forall_norm_eval_lt {K : Set ℂ}
    (hK1 : K ⊆ Metric.closedBall (-1) 1) {p : ℂ[X]} (hp : p.coeff 0 = 0) (d : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ q : ℂ[X], X ^ (d + 1) ∣ q - p ∧ ∀ z ∈ K, ‖q.eval z‖ < η := by
  induction d generalizing η with
  | zero =>
    refine ⟨0, ?_, fun z _ => by simpa using hη⟩
    rw [zero_add, pow_one, X_dvd_iff, coeff_sub, hp, coeff_zero, sub_zero]
  | succ d ih =>
    -- correct the coefficient of `z ^ (d + 1)` by `c z ^ (d + 1) (1 + z/2) ^ N`
    obtain ⟨q, hq, hqK⟩ := ih (half_pos hη)
    set c := (p - q).coeff (d + 1) with hc
    obtain ⟨N, hN⟩ := exists_forall_norm_mul_pow_lt c d.succ_ne_zero (half_pos hη)
    refine ⟨q + C c * X ^ (d + 1) * (1 + C (1 / 2 : ℂ) * X) ^ N, ?_, fun z hz => ?_⟩
    · rw [X_pow_dvd_iff] at hq ⊢
      intro j hj
      rw [add_sub_right_comm, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
      · rw [hq j hj, ite_eq_right (by omega), mul_zero, add_zero]
      · rw [ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, hc]
        simp
    · have heval : (q + C c * X ^ (d + 1) * (1 + C (1 / 2 : ℂ) * X) ^ N).eval z
          = q.eval z + c * z ^ (d + 1) * (1 + z / 2) ^ N := by
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
        ring
      rw [heval]
      calc ‖q.eval z + c * z ^ (d + 1) * (1 + z / 2) ^ N‖
          ≤ ‖q.eval z‖ + ‖c * z ^ (d + 1) * (1 + z / 2) ^ N‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add (hqK z hz) (hN z (hK1 hz))
        _ = η := add_halves η

-- The compactness of `K` is not needed: the estimates hold on the whole disc `|1 + z| ≤ 1`.
set_option linter.unusedVariables false in
/-- **Lemma 7A** of the manuscript. -/
theorem exists_X_pow_dvd_sub_forall_norm_eval_lt {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) (p : ℂ[X]) (hp : p.coeff 0 = 0) (d : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ q : ℂ[X], X ^ d ∣ q - p ∧ q.coeff 0 = 0 ∧ ∀ z ∈ K, ‖q.eval z‖ < η := by
  obtain ⟨q, hq, hqK⟩ := exists_X_pow_succ_dvd_sub_forall_norm_eval_lt hK1 hp d hη
  refine ⟨q, (pow_dvd_pow X d.le_succ).trans hq, ?_, hqK⟩
  have h0 := X_pow_dvd_iff.mp hq 0 d.succ_pos
  rwa [coeff_sub, hp, sub_zero] at h0

end TransitiveOperators
