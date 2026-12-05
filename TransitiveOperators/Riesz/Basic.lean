module

public import Mathlib

/-!
# Riesz idempotents in complex Banach algebras

If the spectrum of an element `a` of a complex Banach algebra splits into two disjoint nonempty
closed pieces, the Riesz integral `(2πi)⁻¹ ∮_Γ (λ - a)⁻¹ dλ` over a cycle `Γ` surrounding one
piece and not the other is a nontrivial idempotent commuting with `a`. The integral depends
continuously on `a`, which shows that disconnectedness of the spectrum is an open condition.
These are the two facts from the holomorphic functional calculus that the manuscript uses
(Section 1 and Proposition C1 of Section 11).

The cycle is the boundary of a finite union of closed squares of a grid; Mathlib provides the
Cauchy–Goursat theorem for rectangles.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A disconnection of the spectrum gives a nontrivial idempotent commuting with the element. -/
theorem exists_isIdempotentElem_of_not_isPreconnected_spectrum {a : A}
    (ha : ¬ IsPreconnected (spectrum ℂ a)) :
    ∃ P : A, IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Commute P a := by
  sorry

/-- Elements with disconnected spectrum form an open set. -/
theorem eventually_not_isPreconnected_spectrum {a : A}
    (ha : ¬ IsPreconnected (spectrum ℂ a)) :
    ∀ᶠ b in 𝓝 a, ¬ IsPreconnected (spectrum ℂ b) := by
  sorry

end TransitiveOperators
