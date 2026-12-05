module

public import TransitiveOperators.Tower.Step
public import TransitiveOperators.Basic.PolyLip
public import TransitiveOperators.Matrix.Lemma2AOp
public import TransitiveOperators.Spectrum.Lemma7A

/-!
# Lemmas for one step of the construction of §7

* `OrdStep.exists_intro_bound`: when a new target family is introduced (§3, "Introducing a
  target"), pointwise reachability of the last slot (Lemma 2A) and compactness of the unit
  spheres give polynomials approximating the targets `target b`, `‖b‖ = 1`, with one norm bound.
* `exists_modFamily`: Lemma 7A applied to the monomials, together with the linear independence
  of the powers of a cyclic nilpotent, replaces any polynomial in a cyclic nilpotent `T` by a
  combination of finitely many fixed polynomials that are small near `K`, with coefficients
  bounded by the operator norm (the "modified representatives" of §7).
* `lipConst_sum_smul_le`: the Lipschitz constant of such combinations.
* `isUnit_sub_of_pow_eq_zero`: resolvents of nilpotents, by the finite Neumann series.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace TransitiveOperators

section intro

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

/-- **New target families are reached with one bound.** If, from every vector with nonzero first
slot, every vector of the last slot is reached by a polynomial in `t` without constant term, then
the targets `target b` with `‖b‖ = 1` are approximated with relative error `ε` by polynomials in
`t` of norm at most one bound `Mbd`. -/
theorem OrdStep.exists_intro_bound (t : E' →L[ℂ] E')
    (hreach : ∀ z : E', S.fst z ≠ 0 → ∀ w : E, ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval t f z = S.tri 0 0 w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Mbd : ℝ, 0 ≤ Mbd ∧ ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      ‖aeval t f‖ ≤ Mbd ∧ ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖ := by
  sorry

end intro

/-- **Modified representatives.** For a cyclic nilpotent `T` there are finitely many polynomials
`q i` without constant term, of modulus at most `δ` on a neighbourhood of `K`, and a constant
`C`, such that every polynomial without constant term acts on `T` as a combination of the `q i`
with coefficients of total size at most `C ‖f(T)‖`. -/
theorem exists_modFamily {K : Set ℂ} (hK : IsCompact K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) ℂ) (hT : IsCyclicNilpotent T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C ρ : ℝ) (q : Fin d → ℂ[X]), 0 < ρ ∧ (∀ i, (q i).coeff 0 = 0) ∧
      (∀ i z, Metric.infDist z K ≤ ρ → ‖(q i).eval z‖ ≤ δ) ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin d → ℂ, (∑ i, ‖a i‖) ≤ C * ‖matOp p (aeval T f)‖ ∧
        aeval T (∑ i, a i • q i) = aeval T f := by
  sorry

theorem lipConst_sum_smul_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) (q : ι → ℂ[X]) {C : ℝ}
    (hC : 0 ≤ C) : lipConst (∑ i ∈ s, a i • q i) C ≤ ∑ i ∈ s, ‖a i‖ * lipConst (q i) C := by
  sorry

/-- Resolvents of a nilpotent operator: `(w - t)⁻¹ = ∑_{j < d} t^j / w^{j+1}`. -/
theorem isUnit_sub_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E →L[ℂ] E} {d : ℕ} (ht : t ^ d = 0) {w : ℂ} (hw : w ≠ 0) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) w - t) ∧
      ‖Ring.inverse (algebraMap ℂ (E →L[ℂ] E) w - t)‖ ≤
        ∑ j ∈ Finset.range d, ‖t‖ ^ j / ‖w‖ ^ (j + 1) := by
  sorry

end TransitiveOperators
