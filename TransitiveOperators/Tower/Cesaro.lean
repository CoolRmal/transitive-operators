module

public import Mathlib

/-!
# Moments of a simple random walk, without probability

`cesaroPsi p K c` is the mean of `|c + s₁ + ⋯ + s_K|^p` over the `2^K` sign choices `sᵢ = ±1`,
defined by the recursion `ψ₀(c) = |c|^p`, `ψ_{K+1}(c) = (ψ_K(c - 1) + ψ_K(c + 1)) / 2`.

In the manuscript (§3) the vectors `h_n = b · (sign of step n)` satisfy `h_n ⇀ 0` weakly. The
formalization replaces weak convergence by norm convergence of Cesàro means: at finite levels
`‖c b + h_{N+1} + ⋯ + h_{N+K}‖^p = ‖b‖^p ψ_K(c)`, and here `ψ_K(0)^{1/p} / K → 0`. This needs no
duality of `L^p` and also covers `p = 1`.

* `cesaroPsi_le_of_le_two`: for `1 ≤ p ≤ 2`, `ψ_K(c) ≤ (c² + K)^{p/2}` (concavity of `t^{p/2}`);
* `cesaroPsi_le_of_two_le`: for `p ≥ 2`, `ψ_K(c) ≤ (|c| + K)^{p-2} (c² + K)`;
* `tendsto_cesaroPsi_rpow_div`: `ψ_K(0)^{1/p} / K → 0` for every `p ≥ 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

/-- The mean of `|c + s₁ + ⋯ + s_K|^p` over all signs `sᵢ = ±1`. -/
def cesaroPsi (p : ℝ) : ℕ → ℝ → ℝ
  | 0, c => |c| ^ p
  | K + 1, c => (cesaroPsi p K (c - 1) + cesaroPsi p K (c + 1)) / 2

theorem cesaroPsi_zero (p c : ℝ) : cesaroPsi p 0 c = |c| ^ p := rfl

theorem cesaroPsi_succ (p : ℝ) (K : ℕ) (c : ℝ) :
    cesaroPsi p (K + 1) c = (cesaroPsi p K (c - 1) + cesaroPsi p K (c + 1)) / 2 := rfl

theorem cesaroPsi_nonneg (p : ℝ) (K : ℕ) (c : ℝ) : 0 ≤ cesaroPsi p K c := by
  induction K generalizing c with
  | zero => exact Real.rpow_nonneg (abs_nonneg c) p
  | succ K ih => exact div_nonneg (add_nonneg (ih _) (ih _)) zero_le_two

/-- Midpoint concavity of `t ↦ t ^ r` on `[0, ∞)` for `0 ≤ r ≤ 1`. -/
private theorem rpow_add_div_two_le {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : (x ^ r + y ^ r) / 2 ≤ ((x + y) / 2) ^ r := by
  have h := (Real.concaveOn_rpow hr0 hr1).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  linarith

theorem cesaroPsi_le_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (K : ℕ) (c : ℝ) :
    cesaroPsi p K c ≤ (c ^ 2 + K) ^ (p / 2) := by
  induction K generalizing c with
  | zero =>
    -- `|c| ^ p = (|c| ^ 2) ^ (p / 2)`
    rw [cesaroPsi_zero, Nat.cast_zero, add_zero, ← sq_abs,
      ← Real.rpow_natCast_mul (abs_nonneg c)]
    exact le_of_eq (congrArg _ (by push_cast; ring))
  | succ K ih =>
    rw [cesaroPsi_succ]
    calc (cesaroPsi p K (c - 1) + cesaroPsi p K (c + 1)) / 2
        ≤ (((c - 1) ^ 2 + K) ^ (p / 2) + ((c + 1) ^ 2 + K) ^ (p / 2)) / 2 := by
          gcongr <;> exact ih _
      _ ≤ ((((c - 1) ^ 2 + K) + ((c + 1) ^ 2 + K)) / 2) ^ (p / 2) :=
          rpow_add_div_two_le (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (c ^ 2 + ↑(K + 1)) ^ (p / 2) := by
          congr 1
          push_cast
          ring

theorem cesaroPsi_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (K : ℕ) (c : ℝ) :
    cesaroPsi p K c ≤ (|c| + K) ^ (p - 2) * (c ^ 2 + K) := by
  induction K generalizing c with
  | zero =>
    rw [cesaroPsi_zero, Nat.cast_zero, add_zero, add_zero]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [abs_zero, Real.zero_rpow (by linarith : (0 : ℝ) < p).ne']
      positivity
    · -- `|c| ^ p = |c| ^ (p - 2) * |c| ^ 2`
      rw [← sq_abs c, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.mpr hc)]
      exact le_of_eq (congrArg _ (by push_cast; ring))
  | succ K ih =>
    -- `|c ± 1| + K ≤ |c| + (K + 1)`, and `t ↦ t ^ (p - 2)` is monotone
    have hle : ∀ x : ℝ, |x - c| ≤ 1 → (|x| + K) ^ (p - 2) ≤ (|c| + ↑(K + 1)) ^ (p - 2) := by
      intro x hx
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      push_cast
      linarith [abs_sub_abs_le_abs_sub x c]
    rw [cesaroPsi_succ]
    calc (cesaroPsi p K (c - 1) + cesaroPsi p K (c + 1)) / 2
        ≤ ((|c - 1| + K) ^ (p - 2) * ((c - 1) ^ 2 + K)
            + (|c + 1| + K) ^ (p - 2) * ((c + 1) ^ 2 + K)) / 2 := by
          gcongr <;> exact ih _
      _ ≤ ((|c| + ↑(K + 1)) ^ (p - 2) * ((c - 1) ^ 2 + K)
            + (|c| + ↑(K + 1)) ^ (p - 2) * ((c + 1) ^ 2 + K)) / 2 := by
          gcongr (?_ * _ + ?_ * _) / _
          · exact hle (c - 1) (by simp)
          · exact hle (c + 1) (by simp)
      _ = (|c| + ↑(K + 1)) ^ (p - 2) * (c ^ 2 + ↑(K + 1)) := by
          push_cast
          ring

/-- If `0 ≤ f K ≤ K ^ α` for `K ≥ 1`, with `α < 1`, then `f K / K → 0`. -/
private theorem tendsto_div_natCast_of_le_rpow {f : ℕ → ℝ} {α : ℝ} (hα : α < 1)
    (hf : ∀ K : ℕ, 0 < K → 0 ≤ f K ∧ f K ≤ (K : ℝ) ^ α) :
    Tendsto (fun K : ℕ => f K / K) atTop (𝓝 0) := by
  have hlim : Tendsto (fun K : ℕ => (K : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact div_nonneg (hf K hK).1 (Nat.cast_nonneg K)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub_one hK'.ne']
    gcongr
    exact (hf K hK).2

/-- The Cesàro means of the sign vectors tend to zero in every `ℓ^p`, `1 ≤ p < ∞`. -/
theorem tendsto_cesaroPsi_rpow_div {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun K : ℕ => cesaroPsi p K 0 ^ (1 / p) / K) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hnonneg : ∀ K : ℕ, 0 ≤ cesaroPsi p K 0 ^ (1 / p) := fun K =>
    Real.rpow_nonneg (cesaroPsi_nonneg p K 0) _
  rcases le_total p 2 with hp2 | hp2
  · -- `ψ_K(0) ≤ K ^ (p / 2)`, so `ψ_K(0) ^ (1 / p) ≤ K ^ (1 / 2)`
    refine tendsto_div_natCast_of_le_rpow (α := 1 / 2) (by norm_num) fun K _ =>
      ⟨hnonneg K, ?_⟩
    calc cesaroPsi p K 0 ^ (1 / p) ≤ ((K : ℝ) ^ (p / 2)) ^ (1 / p) := by
          gcongr
          · exact cesaroPsi_nonneg p K 0
          · simpa using cesaroPsi_le_of_le_two hp hp2 K 0
      _ = (K : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg K)]
          congr 1
          field_simp
  · -- `ψ_K(0) ≤ K ^ (p - 1)`, so `ψ_K(0) ^ (1 / p) ≤ K ^ (1 - 1 / p)`
    refine tendsto_div_natCast_of_le_rpow (α := 1 - 1 / p) (by simp [hp0]) fun K hK =>
      ⟨hnonneg K, ?_⟩
    have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    calc cesaroPsi p K 0 ^ (1 / p) ≤ ((K : ℝ) ^ (p - 2 + 1)) ^ (1 / p) := by
          gcongr
          · exact cesaroPsi_nonneg p K 0
          · rw [Real.rpow_add_one hK'.ne']
            simpa using cesaroPsi_le_of_two_le hp2 K 0
      _ = (K : ℝ) ^ (1 - 1 / p) := by
          rw [← Real.rpow_mul hK'.le]
          congr 1
          field_simp
          ring

end TransitiveOperators
