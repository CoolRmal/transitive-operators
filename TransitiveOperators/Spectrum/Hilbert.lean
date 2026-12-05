module

public import TransitiveOperators.Spectrum.FunLp
public import TransitiveOperators.Basic.Hilbert

/-!
# Prescribed spectra on separable Hilbert spaces

Transfer of `spectraOfTransitiveAreContinua_funLp` at `p = 2` along the isometry
`H ≃ₗᵢ L²[0,1]`. The case `K = {0}` gives a transitive quasinilpotent operator, which is the
existence clause of Theorem C2 (`closure_transitive_hilbert_eq`).
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- On a separable infinite-dimensional Hilbert space the spectra of transitive operators are
exactly the nonempty compact connected sets. -/
theorem spectraOfTransitiveAreContinua_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : SpectraOfTransitiveAreContinua H := by
  sorry

/-- A separable infinite-dimensional Hilbert space carries a transitive quasinilpotent operator. -/
theorem exists_transitive_quasinilpotent (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : ∃ Q : H →L[ℂ] H, spectrum ℂ Q = {0} ∧ IsTransitive Q := by
  sorry

end TransitiveOperators
