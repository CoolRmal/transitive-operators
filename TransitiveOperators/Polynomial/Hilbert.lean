module

public import TransitiveOperators.Polynomial.SquareConstruction
public import TransitiveOperators.Polynomial.PrimeConstruction
public import TransitiveOperators.Basic.Hilbert

/-!
# Theorems `square` and `prime` on a separable Hilbert space (§12)

The records of `SquareConstruction.lean` and `PrimeConstruction.lean` come with dense tower
embeddings into `L²[0,1]`. A separable infinite-dimensional Hilbert space `H` is linearly
isometric to `L²[0,1]` (`exists_linearIsometryEquiv_funLp_two`); composing the embeddings with
the inverse isometry gives dense tower embeddings into `H` (`TowerEmbedding.mapEquiv`), and the
limit arguments of `SquareRecord.lean` and `PolyRecord.lean` run directly on `H`. No operator is
conjugated, so the orthogonal complements of Theorem `square` are those of `H`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
  {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A tower embedding followed by a linear isometry equivalence. -/
def TowerEmbedding.mapEquiv (𝔈 : TowerEmbedding J X) (e : X ≃ₗᵢ[ℂ] Y) : TowerEmbedding J Y where
  ι m := e.toLinearIsometry.comp (𝔈.ι m)
  ι_J m x := by simp [𝔈.ι_J]
  dense := by
    have h : (⋃ m, Set.range (e.toLinearIsometry.comp (𝔈.ι m))) =
        e '' ⋃ m, Set.range (𝔈.ι m) := by
      rw [Set.image_iUnion]
      refine Set.iUnion_congr fun m => ?_
      rw [← Set.range_comp]
      rfl
    rw [h]
    exact e.surjective.denseRange.dense_image e.continuous 𝔈.dense

/-- Theorem `square` on a separable infinite-dimensional Hilbert space. -/
theorem square_not_transitive_aux (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧ IsTransitive T ∧ ¬ IsTransitive (T ^ 2) ∧
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
        (∀ x ∈ M, T x ∈ Mᗮ) ∧ ∀ x ∈ Mᗮ, T x ∈ M := by
  obtain ⟨e⟩ := exists_linearIsometryEquiv_funLp_two H hH
  obtain ⟨𝔯, ⟨𝔰⟩, ⟨𝔈⟩⟩ := exists_squareRecord
  exact 𝔰.exists_square (𝔈.mapEquiv e.symm)

/-- Theorem `prime` on a separable infinite-dimensional Hilbert space. -/
theorem prescribed_prime_divisors_aux (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (P : Set ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧
      ∀ p : ℂ[X], IsTransitive (aeval T p) ↔
        0 < p.natDegree ∧ ∀ ℓ ∈ P, p ∉ Set.range (expand ℂ ℓ) := by
  obtain ⟨e⟩ := exists_linearIsometryEquiv_funLp_two H hH
  obtain ⟨𝔯, ⟨𝔭⟩, ⟨𝔈⟩⟩ := exists_polyRecord hP
  exact 𝔭.exists_prime hP hH (𝔈.mapEquiv e.symm)

end TransitiveOperators
