module

public import Mathlib

/-!
# Continuous logarithms and a winding obstruction

Topological input for the polynomial approximation on trees (`Analysis/Lavrentiev.lean`).

* `exists_log_of_starShaped`: a continuous function without zeros on a compact set which is
  star-shaped with respect to a point has a continuous logarithm. The logarithm is written down
  explicitly: `ψ z = Log φ(c) + ∑_{j<N} Log (φ(z_{j+1}) / φ(z_j))` with `z_j = c + (j/N)(z - c)`;
  for `N` large every quotient lies within `1` of `1`, hence in the slit plane.
* `false_of_ne_zero_of_eq_sub`: no continuous function `ℂ → ℂ` without zeros agrees with
  `w ↦ w - ζ₀` outside a ball: on a large circle about `ζ₀` it would have a continuous logarithm,
  and `θ ↦ (ψ (ζ₀ + R e^{iθ}) - log R - iθ) / 2πi` would be a continuous integer-valued function
  dropping by `1` over `[0, 2π]`.
* `false_of_log_of_frontier_subset`: if `w ↦ w - ζ₀` has a continuous logarithm on a compact set
  `K`, then `ζ₀` lies in no bounded set `V` whose frontier is contained in `K`: extend the
  logarithm (Tietze) and paste `exp ∘ L̃` on `V` with `w - ζ₀` outside `V`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- A continuous function without zeros on a compact set which is star-shaped with respect to `c`
has a continuous logarithm. -/
theorem exists_log_of_starShaped {S : Set ℂ} (hS : IsCompact S) {c : ℂ}
    (hstar : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c + t * (z - c) ∈ S) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ S) (hφ0 : ∀ z ∈ S, φ z ≠ 0) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ S ∧ ∀ z ∈ S, exp (ψ z) = φ z := by
  sorry

/-- A continuous function on `ℂ` without zeros cannot agree with `w ↦ w - ζ₀` outside a ball. -/
theorem false_of_ne_zero_of_eq_sub {F : ℂ → ℂ} (hF : Continuous F) (hF0 : ∀ w, F w ≠ 0)
    {ζ₀ : ℂ} {R : ℝ} (hFeq : ∀ w, R ≤ ‖w - ζ₀‖ → F w = w - ζ₀) : False := by
  sorry

/-- If `w ↦ w - ζ₀` has a continuous logarithm on a compact set `K`, then `ζ₀` lies in no
bounded set whose frontier is contained in `K`. -/
theorem false_of_log_of_frontier_subset {K V : Set ℂ} (hK : IsCompact K) {ζ₀ : ℂ}
    {L : ℂ → ℂ} (hL : ContinuousOn L K) (hLexp : ∀ w ∈ K, exp (L w) = w - ζ₀)
    (hV : Bornology.IsBounded V) (hfr : frontier V ⊆ K) (hζ₀ : ζ₀ ∈ V) : False := by
  sorry

end TransitiveOperators.Lavrentiev
