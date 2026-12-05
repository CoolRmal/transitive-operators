module

public import TransitiveOperators.Statement

/-!
# Basic facts about transitive operators

Section 1 of the manuscript. `cyclicSubspace T x` is the closed linear span of the orbit of `x`;
an operator is transitive exactly when every nonzero vector is cyclic. On a space of dimension at
least two a transitive operator is not a scalar, so `T - z` is injective with dense range for
every `z`; on a Banach space this forces `T - z` to have non-closed range at every spectral point.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The closed linear span `W_x(T)` of the orbit `{Tⁿ x}`. -/
def cyclicSubspace (T : X →L[ℂ] X) (x : X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure

theorem isClosed_cyclicSubspace (T : X →L[ℂ] X) (x : X) :
    IsClosed (cyclicSubspace T x : Set X) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_cyclicSubspace_self (T : X →L[ℂ] X) (x : X) : x ∈ cyclicSubspace T x := by
  sorry

theorem apply_mem_cyclicSubspace (T : X →L[ℂ] X) (x : X) {y : X}
    (hy : y ∈ cyclicSubspace T x) : T y ∈ cyclicSubspace T x := by
  sorry

theorem aeval_mem_cyclicSubspace (T : X →L[ℂ] X) (x : X) (p : ℂ[X]) :
    aeval T p x ∈ cyclicSubspace T x := by
  sorry

theorem cyclicSubspace_le {T : X →L[ℂ] X} {x : X} {M : Submodule ℂ X}
    (hM : IsClosed (M : Set X)) (hinv : ∀ y ∈ M, T y ∈ M) (hx : x ∈ M) :
    cyclicSubspace T x ≤ M := by
  sorry

theorem isTransitive_iff_forall_cyclicSubspace_eq_top {T : X →L[ℂ] X} :
    IsTransitive T ↔ ∀ x : X, x ≠ 0 → cyclicSubspace T x = ⊤ := by
  sorry

/-- For a transitive operator the polynomial orbit of every nonzero vector is dense. -/
theorem IsTransitive.dense_aeval {T : X →L[ℂ] X} (hT : IsTransitive T) {x : X} (hx : x ≠ 0) :
    Dense (Set.range fun p : ℂ[X] => aeval T p x) := by
  sorry

/-- Transitivity is invariant under similarity. -/
theorem isTransitive_conj_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    IsTransitive ((e : X →L[ℂ] Y) ∘L T ∘L (e.symm : Y →L[ℂ] X)) ↔ IsTransitive T := by
  sorry

/-- The spectrum is invariant under similarity. -/
theorem spectrum_conj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    spectrum ℂ ((e : X →L[ℂ] Y) ∘L T ∘L (e.symm : Y →L[ℂ] X)) = spectrum ℂ T := by
  sorry

theorem isTransitive_sub_algebraMap_iff (T : X →L[ℂ] X) (z : ℂ) :
    IsTransitive (T - algebraMap ℂ (X →L[ℂ] X) z) ↔ IsTransitive T := by
  sorry

theorem isTransitive_smul_iff (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    IsTransitive (c • T) ↔ IsTransitive T := by
  sorry

/-- On a space of dimension at least two a transitive operator is not a scalar. -/
theorem IsTransitive.ne_algebraMap {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) : T ≠ algebraMap ℂ (X →L[ℂ] X) z := by
  sorry

theorem IsTransitive.injective_sub {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) :
    Function.Injective (T - algebraMap ℂ (X →L[ℂ] X) z) := by
  sorry

theorem IsTransitive.denseRange_sub {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) :
    DenseRange (T - algebraMap ℂ (X →L[ℂ] X) z) := by
  sorry

/-- At a spectral point of a transitive operator on a Banach space the range is not closed. -/
theorem IsTransitive.not_isClosed_range_sub [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : IsTransitive T) (hX : 1 < Module.rank ℂ X) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    ¬ IsClosed ((T - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) := by
  sorry

theorem one_lt_rank_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    1 < Module.rank ℂ X := by
  sorry

end TransitiveOperators
