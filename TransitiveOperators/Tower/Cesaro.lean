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
  sorry

theorem cesaroPsi_le_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (K : ℕ) (c : ℝ) :
    cesaroPsi p K c ≤ (c ^ 2 + K) ^ (p / 2) := by
  sorry

theorem cesaroPsi_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (K : ℕ) (c : ℝ) :
    cesaroPsi p K c ≤ (|c| + K) ^ (p - 2) * (c ^ 2 + K) := by
  sorry

/-- The Cesàro means of the sign vectors tend to zero in every `ℓ^p`, `1 ≤ p < ∞`. -/
theorem tendsto_cesaroPsi_rpow_div {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun K : ℕ => cesaroPsi p K 0 ^ (1 / p) / K) atTop (𝓝 0) := by
  sorry

end TransitiveOperators
