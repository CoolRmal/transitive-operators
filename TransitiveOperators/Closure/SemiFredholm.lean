module

public import Mathlib

/-!
# Perturbation of semi-Fredholm operators with unequal defect numbers

Proof of Proposition C1(2) of the manuscript. Let `L` have closed range.

* If `ker L` is finite-dimensional and `dim ker L < dim (X / ran L)`, then every operator near
  `L` has closed range different from `X`. (Choose a closed complement `M` of `ker L` and a
  subspace `E` of dimension `dim ker L + 1` meeting `ran L` only in `0`; the map
  `(u, v) ↦ L u + v` on `M × E` is bounded below, and stays so after a small perturbation.)
* If `X / ran L` is finite-dimensional and `dim (X / ran L) < dim ker L`, then every operator
  near `L` has a nonzero kernel. (With a complement `N` of `ran L`, the map `(x, n) ↦ L x + n`
  is onto, so its perturbations stay onto; an onto perturbation of a map whose kernel contains a
  subspace of dimension `k` has a kernel of dimension at least `k`.)
-/

@[expose] public section

noncomputable section

open Filter Topology

universe u

namespace TransitiveOperators

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem eventually_isClosed_range_ne_top {L : X →L[ℂ] Y} (hL : IsClosed (L.range : Set Y))
    (hker : FiniteDimensional ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y)))
    (hlt : Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y)) < Module.rank ℂ (Y ⧸ L.range)) :
    ∀ᶠ R : X →L[ℂ] Y in 𝓝 L, IsClosed (R.range : Set Y) ∧ R.range ≠ ⊤ := by
  sorry

theorem eventually_ker_ne_bot {L : X →L[ℂ] Y} (hL : IsClosed (L.range : Set Y))
    (hcoker : FiniteDimensional ℂ (Y ⧸ L.range))
    (hlt : Module.rank ℂ (Y ⧸ L.range) < Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y))) :
    ∀ᶠ R : X →L[ℂ] Y in 𝓝 L, LinearMap.ker (R : X →ₗ[ℂ] Y) ≠ ⊥ := by
  sorry

end TransitiveOperators
