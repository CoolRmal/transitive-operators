module

public import TransitiveOperators.Statement

/-!
# Transfer of the §8 statement along isomorphisms

`HasNontransitiveInverse` is invariant under continuous linear equivalences: conjugate `T` and
`S` by the equivalence. Spectra, transitivity, finite dimension and finite codimension of the
backward orbit space, and the resolvents all transfer. This gives the Hilbert-space case from
`L²[0,1]` (`Basic/Hilbert.lean`).
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- `HasNontransitiveInverse` transfers along a continuous linear equivalence. -/
theorem HasNontransitiveInverse.of_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (h : HasNontransitiveInverse X) :
    HasNontransitiveInverse Y := by
  sorry

end TransitiveOperators
