module

public import TransitiveOperators.Approx.Corner
public import TransitiveOperators.Approx.Quasitriangular
public import TransitiveOperators.Approx.TwoBlockModel

/-! # Quasinilpotent operators are norm limits of nilpotents -/

@[expose] public section

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A quasinilpotent operator and its adjoint are locally quasitriangular, so the two-block
model gives approximation in operator norm by nilpotent operators. -/
theorem mem_closure_isNilpotent_of_spectrum_eq_zero [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0}) :
    Q ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  have hA : IsLocallyQuasitriangular Q := by
    intro X hX ε hε
    exact @exists_finiteDimensional_err_le_of_spectrum_eq_zero _ _ _ _ _ hQ X hX ε hε
  have hC : IsLocallyQuasitriangular (ContinuousLinearMap.adjoint Q) := by
    intro X hX ε hε
    exact @exists_finiteDimensional_adjoint_err_le _ _ _ _ _
      (gelfandRadius_eq_zero_of_spectrum_eq hQ) X hX ε hε
  exact mem_closure_isNilpotent_of_forall_twoBlock hQ fun δ hδ =>
    exists_twoBlock_model hH hQ hA hC hδ

end TransitiveOperators
