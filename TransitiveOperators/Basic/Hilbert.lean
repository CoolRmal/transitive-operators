module

public import TransitiveOperators.Statement
public import TransitiveOperators.Basic.Transitive

/-!
# Separable infinite-dimensional Hilbert spaces are isometric to `L²[0,1]`

A separable Hilbert space has a countable Hilbert basis (`exists_hilbertBasis`), which is
infinite when the space is infinite-dimensional; so the space is isometric to `ℓ²(ℕ)`. The space
`L²[0,1]` is separable and infinite-dimensional (disjoint indicators are linearly independent).
Since transitivity and spectra are invariant under conjugation by isometries (`IsTransitive.conj`,
`spectrum_conj`), constructions on `L²[0,1]` transfer to every separable infinite-dimensional
Hilbert space.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- Every separable infinite-dimensional complex Hilbert space is linearly isometric to
`L²[0,1]`. -/
theorem exists_linearIsometryEquiv_funLp_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : Nonempty (H ≃ₗᵢ[ℂ] FunLp 2) := by
  sorry

end TransitiveOperators
