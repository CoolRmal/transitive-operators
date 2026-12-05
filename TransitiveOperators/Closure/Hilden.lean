module

public import TransitiveOperators.Basic.Transitive

/-!
# No power of a transitive quasinilpotent operator is compact

Used in the proof of Theorem C2 of the manuscript, which argues with Schauder's fixed point
theorem. Here Hilden's argument is used instead. Suppose `K = Q^j` is compact. It is nonzero,
since `Q` is injective. Choose `x₀` with `K x₀ ≠ 0` and `r > 0` with `r ‖K‖ < ‖K x₀‖`, and let
`D` be the closed ball of radius `r` about `x₀`; then `0 ∉ D` and the compact set
`C = closure (K D)` misses `0`. Cyclicity and compactness give finitely many polynomials `pᵢ`
such that every `y ∈ C` has some `pᵢ(Q) y` in the interior of `D`. Starting from `y₀ = x₀` and
putting `yₙ₊₁ = pᵢ(Q) K yₙ ∈ D` gives `yₙ = (∏ pᵢ(Q)) Kⁿ x₀`, of norm at most
`cⁿ ‖Kⁿ‖ ‖x₀‖ → 0` since `K = Q^j` is quasinilpotent. Hence `0 ∈ D`, a contradiction.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem not_isCompactOperator_pow_of_isTransitive (hX : ¬ FiniteDimensional ℂ X)
    {Q : X →L[ℂ] X} (hQ : spectrum ℂ Q = {0}) (hQT : IsTransitive Q) {j : ℕ} (hj : 1 ≤ j) :
    ¬ IsCompactOperator (Q ^ j) := by
  sorry

end TransitiveOperators
