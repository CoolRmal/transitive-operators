module

public import TransitiveOperators.Basic.Transitive
public import TransitiveOperators.Riesz.Basic
public import TransitiveOperators.Closure.Calkin

/-!
# Spectra of transitive operators

Section 1 of the manuscript. A transitive operator `T` on a nonzero Banach space has connected
spectrum: a disconnection of `σ(T)` gives a Riesz idempotent `P` commuting with `T`, whose kernel
is a closed invariant subspace different from `{0}` and from the whole space. On an
infinite-dimensional Banach space the essential spectrum of a transitive operator is its whole
spectrum, because at a point `z` outside the essential spectrum the range of `T - z` is closed,
which happens for a transitive `T` only off the spectrum.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- An infinite-dimensional space is nontrivial. -/
theorem nontrivial_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) : Nontrivial X :=
  rank_pos_iff_nontrivial.mp (zero_lt_one.trans (one_lt_rank_of_not_finiteDimensional hX))

variable [CompleteSpace X]

/-- A transitive operator on a nonzero Banach space has connected spectrum. -/
theorem IsTransitive.isConnected_spectrum [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsTransitive T) : IsConnected (spectrum ℂ T) := by
  refine ⟨spectrum.nonempty T, ?_⟩
  by_contra h
  obtain ⟨P, hP, hP0, hP1, hPT⟩ := exists_isIdempotentElem_of_not_isPreconnected_spectrum h
  have hinv : ∀ x ∈ LinearMap.ker (P : X →ₗ[ℂ] X), T x ∈ LinearMap.ker (P : X →ₗ[ℂ] X) := by
    intro x hx
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have h' := congrArg (· x) hPT.eq
    simp only [mul_apply_eq_comp] at h'
    rw [h', hx, map_zero]
  rcases hT _ P.isClosed_ker hinv with h' | h'
  · apply hP1
    ext x
    have hinj : Function.Injective P := LinearMap.ker_eq_bot.mp h'
    apply hinj
    simpa using congrArg (· x) hP
  · apply hP0
    ext x
    have hx : x ∈ LinearMap.ker (P : X →ₗ[ℂ] X) := h' ▸ Submodule.mem_top
    simpa using hx

/-- On an infinite-dimensional Banach space the essential spectrum of a transitive operator is
its spectrum. -/
theorem IsTransitive.essentialSpectrum_eq (hX : ¬ FiniteDimensional ℂ X) {T : X →L[ℂ] X}
    (hT : IsTransitive T) : essentialSpectrum T = spectrum ℂ T := by
  refine (essentialSpectrum_subset_spectrum T).antisymm fun z hz => ?_
  by_contra hze
  exact hT.not_isClosed_range_sub (one_lt_rank_of_not_finiteDimensional hX) hz
    (isClosed_range_of_not_mem_essentialSpectrum hze)

/-- On an infinite-dimensional Banach space a transitive operator has connected essential
spectrum. -/
theorem IsTransitive.isConnected_essentialSpectrum (hX : ¬ FiniteDimensional ℂ X)
    {T : X →L[ℂ] X} (hT : IsTransitive T) : IsConnected (essentialSpectrum T) := by
  have := nontrivial_of_not_finiteDimensional hX
  rw [hT.essentialSpectrum_eq hX]
  exact hT.isConnected_spectrum

end TransitiveOperators
