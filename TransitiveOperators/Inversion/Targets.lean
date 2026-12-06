module

public import TransitiveOperators.Inversion.Certificate
public import TransitiveOperators.Inversion.Transfer
public import TransitiveOperators.Inversion.Construction
public import TransitiveOperators.Inversion.SeqConstruction
public import TransitiveOperators.Basic.Hilbert

/-!
# Transitivity under inversion (§8): assembly

A transitive `T₀` with `σ(T₀) = circK = {w : |w + 1| = 1}` and `x`, `Φ` with `Φ x = 1` and
`Φ((1 + T₀)^{-(k+1)} x) = 0` for all `k` give `T = 1 + T₀`: transitive (translation), with
`σ(T) = 1 + circK = 𝕋`, and the certificate theorem gives a non-transitive inverse
(`hasNontransitiveInverse_of_circK`). On `L^p[0,1]` the construction of §8 provides `T₀`, `x`,
`Φ`, and so does its sequence-space version on `ℓ^p` and `c₀`; on a separable
infinite-dimensional Hilbert space we transfer from `L^2[0,1]`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

theorem spectrum_one_add_eq_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T₀ : X →L[ℂ] X) (hσ : spectrum ℂ T₀ = circK) :
    spectrum ℂ (1 + T₀) = Metric.sphere (0 : ℂ) 1 := by
  have h := spectrum.singleton_add_eq (R := ℂ) T₀ (1 : ℂ)
  rw [map_one] at h
  rw [← h, hσ]
  ext z
  rw [Set.singleton_add, Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_circK_iff w).1 hw
  · intro hz
    exact ⟨z - 1, by rw [mem_circK_iff, add_sub_cancel]; exact hz, add_sub_cancel _ _⟩

theorem hasNontransitiveInverse_of_circK {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T₀ : X →L[ℂ] X) (hT : IsTransitive T₀) (hσ : spectrum ℂ T₀ = circK)
    (x : X) (Φ : X →L[ℂ] ℂ) (hx : Φ x = 1)
    (hmom : ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0) :
    HasNontransitiveInverse X := by
  have hT' : IsTransitive (1 + T₀) := by
    have h := (isTransitive_sub_algebraMap_iff T₀ (-1)).2 hT
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at h
  exact hasNontransitiveInverse_of_certificate (1 + T₀) (spectrum_one_add_eq_sphere T₀ hσ) hT' x
    Φ hx hmom

theorem hasNontransitiveInverse_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (FunLp p) := by
  obtain ⟨T₀, hT, hσ, x, Φ, hx, hmom⟩ := exists_inverseCertificate_funLp p hp
  exact hasNontransitiveInverse_of_circK T₀ hT hσ x Φ hx hmom

theorem hasNontransitiveInverse_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (SeqLp p) := by
  obtain ⟨T₀, hT, hσ, x, Φ, hx, hmom⟩ := exists_inverseCertificate_seqLp p hp
  exact hasNontransitiveInverse_of_circK T₀ hT hσ x Φ hx hmom

theorem hasNontransitiveInverse_c0 : HasNontransitiveInverse C0 := by
  obtain ⟨T₀, hT, hσ, x, Φ, hx, hmom⟩ := exists_inverseCertificate_c0
  exact hasNontransitiveInverse_of_circK T₀ hT hσ x Φ hx hmom

theorem hasNontransitiveInverse_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : HasNontransitiveInverse H := by
  obtain ⟨e⟩ := exists_linearIsometryEquiv_funLp_two H hH
  exact (hasNontransitiveInverse_funLp 2 ENNReal.ofNat_ne_top).of_equiv
    e.symm.toContinuousLinearEquiv

end TransitiveOperators
