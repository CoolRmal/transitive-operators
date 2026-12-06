module

public import Mathlib

/-!
# Powers of perturbed operators and the inverse-moment estimate

The manuscript proves the estimate (inverse-cauchy) of §8,
`∑_k s^k ‖B^{-k} - B₀^{-k}‖ ≤ 2 L² ξ s / (1 - s/τ)`, by Cauchy's coefficient estimate for the
resolvents. The formalization uses an algebraic substitute with the same use:

* `norm_pow_add_le`: if `‖X^i‖ ≤ K ρ^i` for all `i`, then `‖(X + E)^i‖ ≤ K (ρ + K ‖E‖)^i`
  (expand `(X + E)^i - X^i = ∑_{j<i} (X + E)^j E X^{i-1-j}` and induct);
* `norm_pow_add_sub_pow_le`: `‖(X + E)^i - X^i‖ ≤ i K² ‖E‖ (ρ + K ‖E‖)^(i-1)`;
* `exists_inverse_moment_perturb`: for units `u₀` whose inverse powers grow at most like
  `K ρ^i`, and `s ρ < 1`, every `u` close enough to `u₀` is a unit and
  `∑_k s^(k+1) ‖u⁻¹^(k+1) - u₀⁻¹^(k+1)‖` is as small as we like, uniformly in `u₀`
  (the closeness depends only on `K`, `ρ`, `s` and the tolerance);
* unipotent elements `u` (`u - 1` nilpotent) are units with unipotent inverses, and their powers
  grow subexponentially: `‖u^i‖ ≤ K ρ^i` for every `ρ > 1`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

section PowBound

variable {R : Type*} [NormedRing R]

/-- Powers of a perturbation of an element with power bound `K ρ^i`. -/
theorem norm_pow_add_le {X E : R} {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i) (i : ℕ) :
    ‖(X + E) ^ i‖ ≤ K * (ρ + K * ‖E‖) ^ i := by
  sorry

/-- The difference of the powers of a perturbation. -/
theorem norm_pow_add_sub_pow_le {X E : R} {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i) (i : ℕ) :
    ‖(X + E) ^ i - X ^ i‖ ≤ i * K ^ 2 * ‖E‖ * (ρ + K * ‖E‖) ^ (i - 1) := by
  sorry

/-- **The inverse-moment estimate.** The closeness `ξ` depends only on `K`, `ρ`, `s`, `ε`. -/
theorem exists_inverse_moment_perturb [CompleteSpace R] {K ρ s ε : ℝ} (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsρ : s * ρ < 1) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ u u₀ : R, IsUnit u₀ → (∀ i : ℕ, ‖Ring.inverse u₀ ^ i‖ ≤ K * ρ ^ i) →
      ‖u - u₀‖ ≤ ξ → IsUnit u ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n,
        s ^ (k + 1) * ‖Ring.inverse u ^ (k + 1) - Ring.inverse u₀ ^ (k + 1)‖ ≤ ε := by
  sorry

/-- Unipotent elements are units. -/
theorem isUnit_of_isNilpotent_sub_one {u : R} (hu : IsNilpotent (u - 1)) : IsUnit u := by
  sorry

/-- The inverse of a unipotent element is unipotent. -/
theorem isNilpotent_inverse_sub_one {u : R} (hu : IsNilpotent (u - 1)) :
    IsNilpotent (Ring.inverse u - 1) := by
  sorry

/-- Powers of a unipotent element grow subexponentially. -/
theorem exists_norm_pow_le_of_isNilpotent_sub_one {u : R} (hu : IsNilpotent (u - 1)) {ρ : ℝ}
    (hρ : 1 < ρ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ‖u ^ i‖ ≤ K * ρ ^ i := by
  sorry

end PowBound

end TransitiveOperators
