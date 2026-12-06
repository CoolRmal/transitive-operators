module

public import TransitiveOperators.Approx.LeftEssential

/-!
# Room vectors

Let `T` be an operator on a complex Hilbert space `H` and `z` a point of its left essential
spectrum, so that `‖(T - z) eₙ‖ → 0` along an orthonormal sequence `(eₙ)`. Then there is
*room* for an approximate eigenvector of `T` for `z` orthogonal to any finite-dimensional
subspace `Y`: since `(eₙ)` tends weakly to zero and the orthogonal projection `P_Y` is compact,
`P_Y eₙ → 0`, and `(1 - P_Y) eₙ`, normalized, is a unit vector of `Yᗮ` with
`‖(T - z) ·‖` as small as we like (`mem_leftEssentialSpectrum_iff`). This is the leaf ROOM-λ of
the two-block model (`Approx/TwoBlockModel.lean`); it replaces the Gelfand-formula argument of
the leaf ROOM for quasinilpotent operators.

For a quasinilpotent operator `Q` on an infinite-dimensional space the point `0` lies in the left
essential spectrum of `Q` and of `Q†`: the essential spectrum is a nonempty subset of
`σ(Q) = {0}`, hence equal to `{0}`, so `0` is a boundary point of it, and boundary points of the
essential spectrum lie in the left and in the right essential spectrum
(`frontier_essentialSpectrum_subset_leftEssentialSpectrum`,
`frontier_essentialSpectrum_subset_rightEssentialSpectrum`); finally `σᵣₑ(Q) = conj σₗₑ(Q†)`.

## Main results

* `exists_mem_orthogonal_norm_sub_apply_le` (ROOM-λ): if `z ∈ σₗₑ(T)`, then for every
  finite-dimensional `Y` and `η > 0` some unit vector `e ∈ Yᗮ` has `‖(T - z) e‖ ≤ η`.
* `essentialSpectrum_eq_singleton_zero`: `σₑ(Q) = {0}` for quasinilpotent `Q` on an
  infinite-dimensional space.
* `zero_mem_leftEssentialSpectrum_of_spectrum_eq_zero`,
  `zero_mem_leftEssentialSpectrum_adjoint_of_spectrum_eq_zero`: `0 ∈ σₗₑ(Q)` and `0 ∈ σₗₑ(Q†)`.
-/

@[expose] public section

noncomputable section

open Filter Topology ComplexConjugate
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **ROOM-λ.** If `z` lies in the left essential spectrum of `T`, then for every
finite-dimensional subspace `Y` and every `η > 0` there is a unit vector `e ⊥ Y` with
`‖(T - z) e‖ ≤ η`. -/
theorem exists_mem_orthogonal_norm_sub_apply_le {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ leftEssentialSpectrum T) (Y : Submodule ℂ H) [FiniteDimensional ℂ Y] {η : ℝ}
    (hη : 0 < η) :
    ∃ e ∈ Yᗮ, ‖e‖ = 1 ∧ ‖(T - algebraMap ℂ (H →L[ℂ] H) z) e‖ ≤ η := by
  obtain ⟨e, he, he1, hTe⟩ := mem_leftEssentialSpectrum_iff.mp hz η hη Y inferInstance
  exact ⟨e, he, he1, hTe.le⟩

/-- On an infinite-dimensional space the essential spectrum of a quasinilpotent operator is
`{0}`: it is a nonempty subset of the spectrum. -/
theorem essentialSpectrum_eq_singleton_zero (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) : essentialSpectrum Q = {0} := by
  have hsub : essentialSpectrum Q ⊆ {0} := hQ ▸ essentialSpectrum_subset_spectrum Q
  obtain ⟨z, hz⟩ := essentialSpectrum_nonempty hH Q
  have hz0 : z = 0 := hsub hz
  subst hz0
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hz)

/-- On an infinite-dimensional space `0` is a boundary point of the essential spectrum of a
quasinilpotent operator. -/
theorem zero_mem_frontier_essentialSpectrum (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) : (0 : ℂ) ∈ frontier (essentialSpectrum Q) := by
  rw [essentialSpectrum_eq_singleton_zero hH hQ]
  refine ⟨subset_closure rfl, ?_⟩
  rw [interior_singleton]
  exact Set.notMem_empty 0

/-- On an infinite-dimensional space `0` lies in the left essential spectrum of every
quasinilpotent operator. -/
theorem zero_mem_leftEssentialSpectrum_of_spectrum_eq_zero (hH : ¬ FiniteDimensional ℂ H)
    {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0}) : (0 : ℂ) ∈ leftEssentialSpectrum Q :=
  frontier_essentialSpectrum_subset_leftEssentialSpectrum Q
    (zero_mem_frontier_essentialSpectrum hH hQ)

/-- On an infinite-dimensional space `0` lies in the left essential spectrum of the adjoint of
every quasinilpotent operator: it lies in the right essential spectrum of the operator. -/
theorem zero_mem_leftEssentialSpectrum_adjoint_of_spectrum_eq_zero
    (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0}) :
    (0 : ℂ) ∈ leftEssentialSpectrum (ContinuousLinearMap.adjoint Q) := by
  have h := frontier_essentialSpectrum_subset_rightEssentialSpectrum Q
    (zero_mem_frontier_essentialSpectrum hH hQ)
  rw [mem_rightEssentialSpectrum_iff, map_zero] at h
  exact h

end TransitiveOperators
