module

public import TransitiveOperators.Tower.Coord

/-!
# The finite path lemma (§6) and its net consequence

Section 6 of the manuscript. Let `J` be the forward shift on a list of length `L`, `v` a long flat
unit vector and `f` a long flat unit functional supported away from the first entry, so that
`Jv ≈ v` and `J*f ≈ f`. With `W = I - (e₁ - v) ⊗ (e₁* - f)` (an involution) the nilpotent
`C = W J W` is close to `C̃ = 1 ⊕ D₀`. For a chain `0 = λ₀, λ₁, …, λₙ` with steps
`|λⱼ - λⱼ₋₁| ≤ ρ/100`, the nilpotent
`B = Σⱼ (λⱼ - λⱼ₋₁) P^{⊗(j-1)} ⊗ C ⊗ I^{⊗(n-j)}`
on the `ℓ^p` space of the grid `{1, …, L}ⁿ` is close to a block diagonal `B'` whose blocks are
`λⱼ I + E` with `‖E‖ ≤ ρ/4`, one of them the scalar `λₙ`. Taylor's formula with Cauchy's
estimate bounds polynomials on the blocks, and Neumann series bound the resolvents.

For a compact connected `K ∋ 0`, every point is reached from `0` by such chains inside `K`;
summing the matrices of the chains ending at the points of a finite net of `K` gives the
statement used by the construction of §7 (`exists_pathNilpotent`): arbitrarily large nilpotents
`U` with approximate eigenvalues filling `K`, polynomials bounded by twice their supremum near `K`,
and resolvents bounded off `K`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- **The finite path lemma, net form.** For a compact connected `K ∋ 0`, a net width `κ`, a
neighbourhood width `ρ`, an error `η`, a family of polynomials of degree `< D` with coefficient
sum `≤ A`, and a dimension `L₀`, there is a nilpotent `U` on some `ℓ^p(Fin L)`, `L ≥ L₀`, with
`‖U‖ ≤ R + ρ + η` for every bound `R` of `K`, approximate eigenvalues `κ + η`-close to every
point of `K`, `‖f(U)‖ ≤ 2 sup_{K_ρ} |f| + η` on the family, and `‖(w - U)⁻¹‖ ≤ 2/h` whenever
`dist(w, K) ≥ h ≥ ρ` and `h > 4η`. -/
theorem exists_pathNilpotent {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hη : 0 < η) (D : ℕ)
    (A : ℝ) (L₀ : ℕ) :
    ∃ (L : ℕ) (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)), L₀ ≤ L ∧ IsNilpotent U ∧
      (∀ R : ℝ, (∀ z ∈ K, ‖z‖ ≤ R) → ‖U‖ ≤ R + ρ + η) ∧
      (∀ μ ∈ K, ∃ e : FinLp p (Fin L), ‖e‖ = 1 ∧ ‖U e - μ • e‖ ≤ κ + η) ∧
      (∀ f : ℂ[X], f.natDegree < D → (∑ i ∈ f.support, ‖f.coeff i‖) ≤ A → ∀ s : ℝ,
        (∀ z, Metric.infDist z K ≤ ρ → ‖f.eval z‖ ≤ s) → ‖aeval U f‖ ≤ 2 * s + η) ∧
      (∀ h : ℝ, ∀ w : ℂ, ρ ≤ h → 4 * η < h → h ≤ Metric.infDist w K →
        IsUnit (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U) ∧
          ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U)‖ ≤ 2 / h) := by
  sorry

end TransitiveOperators
