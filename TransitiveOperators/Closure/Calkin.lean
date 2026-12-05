module

public import TransitiveOperators.Statement
public import TransitiveOperators.Riesz.Basic
public import TransitiveOperators.Closure.CalkinAlgebra

/-!
# The Calkin algebra and the essential spectrum

`essentialSpectrum A` (defined in `Statement`) is the set of `z` for which `A - z` is not
invertible modulo the compact operators. Here the Calkin algebra `L(X)/K(X)` is built as a
complex Banach algebra, `essentialSpectrum A` is identified with the spectrum of the image of
`A`, and the facts used in Section 11 of the manuscript follow from general Banach algebra theory:
the essential spectrum is compact, it is nonempty when `X` is infinite-dimensional, and a
disconnection of it survives small perturbations of `A`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The essential spectrum is the spectrum of the image in the Calkin algebra. -/
theorem essentialSpectrum_eq_spectrum_calkinMk (A : X →L[ℂ] X) :
    essentialSpectrum A = spectrum ℂ (calkinMk A) := by
  ext z
  rw [spectrum.mem_iff, IsUnit.sub_iff, ← AlgHom.commutes calkinMk z, ← map_sub,
    isUnit_calkinMk_iff]
  rfl

theorem essentialSpectrum_subset_spectrum (A : X →L[ℂ] X) :
    essentialSpectrum A ⊆ spectrum ℂ A := by
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact AlgHom.spectrum_apply_subset calkinMk A

theorem isCompact_essentialSpectrum (A : X →L[ℂ] X) : IsCompact (essentialSpectrum A) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact spectrum.isCompact ℂ _

theorem essentialSpectrum_nonempty (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X) :
    (essentialSpectrum A).Nonempty := by
  have := nontrivial_calkinAlgebra hX
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact spectrum.nonempty _

/-- Compact perturbations do not change the essential spectrum. -/
theorem essentialSpectrum_add_of_isCompactOperator (A : X →L[ℂ] X) {K : X →L[ℂ] X}
    (hK : IsCompactOperator K) : essentialSpectrum (A + K) = essentialSpectrum A := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, essentialSpectrum_eq_spectrum_calkinMk, map_add,
    calkinMk_eq_zero_iff.mpr hK, add_zero]

/-- A disconnection of the essential spectrum survives small perturbations. -/
theorem eventually_not_isPreconnected_essentialSpectrum {A : X →L[ℂ] X}
    (hA : ¬ IsPreconnected (essentialSpectrum A)) :
    ∀ᶠ B in 𝓝 A, ¬ IsPreconnected (essentialSpectrum B) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hA
  filter_upwards [continuous_calkinMk.continuousAt.eventually
    (eventually_not_isPreconnected_spectrum hA)] with B hB
  rwa [essentialSpectrum_eq_spectrum_calkinMk]

/-- If `B` is invertible modulo the compact operators, then `B` has closed range. -/
theorem isClosed_range_of_not_mem_essentialSpectrum {A : X →L[ℂ] X} {z : ℂ}
    (hz : z ∉ essentialSpectrum A) :
    IsClosed ((A - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) := by
  sorry

end TransitiveOperators
