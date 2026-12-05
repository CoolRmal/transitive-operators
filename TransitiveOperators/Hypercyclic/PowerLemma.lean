module

public import TransitiveOperators.Matrix.Lemma2AOp
public import TransitiveOperators.Hypercyclic.Exp

/-!
# The finite power lemma (§10, (P1))

Section 10 of the manuscript, "A finite enlargement that prescribes one power". For a nilpotent
`t` on `ℓ^p(Fin d)`, a polynomial `P` without constant term and `η > 0`, every sufficiently large
time `μ` admits a cyclic nilpotent `s` on `ℓ^p(Fin d ⊕ Fin N)` with

  `‖s - (t ⊕ 0)‖ ≤ η`,  `‖e^{i μ s} - ((1 + P(t)) ⊕ Z)‖ ≤ η`,  `‖Z‖ ≤ Cpow`

(`exists_powerBlock`). The number `N` of new coordinates is unbounded, but `Cpow` is absolute (it
does not depend on `p`, `d`, `t`, `P` or `μ`): this is what keeps the returns uniformly bounded.

## Proof plan (the leaves below)

1. *Fit the exponential on the old coordinates* (`exists_powerRoots`, `exists_powerDiag`). With
   `g = log (1 + P)` near `0`, the equations `i μ ν_j = 2 π i (j + 1) + g(ν_j)` (`j < d`) have
   solutions `ν_j = 2π (j+1)/μ + O(μ⁻²)` by the contraction principle on a disk of radius
   `O(1/μ)`; they are distinct, `e^{i μ ν_j} = 1 + P(ν_j)`, `|ν_j| ≤ 8 (d+1)/μ` and
   `|μ Im ν_j| = |Re g(ν_j)| ≤ 1`. Conjugating `t` to strictly triangular form and adding
   `diag ν` gives a matrix `a` with distinct eigenvalues, hence `a = W diag(ν) W⁻¹`, with
   `a → t` as `μ → ∞` and `e^{i μ a} = W diag(1 + P(ν_j)) W⁻¹ = 1 + P(a)` exactly.
2. *Replace each eigenvalue by a nilpotent block* (`exists_segmentNilpotent`): the path lemma of
   §6 along the segment `[0, ν_j]` with mesh `≤ 1/(100 μ)` and `ρ = 1/μ` gives a nilpotent
   `B_j ≈ ν_j ⊕ D_j` whose block model has blocks `c I + E`, `c ∈ [0, ν_j]`, `‖E‖ ≤ 1/(4μ)`;
   since `|e^{i μ c}| = e^{-μ Im c} ≤ e`, `‖e^{i μ D_j}‖ ≤ e^{5/4} + o(1) ≤ Cpow`. This needs the
   block structure of the path lemma, which the net form `exists_pathNilpotent` does not expose.
3. *Put the blocks together*: collect the distinguished coordinates of `⊕_j B_j` into
   `ℓ^p(Fin d)`, conjugate by `W ⊕ I_N`; with `Z = ⊕_j e^{i μ D_j}` (untouched by the
   conjugation) the result `s₀` satisfies `s₀ ≈ a ⊕ ⊕_j D_j` and
   `e^{i μ s₀} ≈ (1 + P(a)) ⊕ Z`, the errors controlled by `‖W‖ ‖W⁻¹‖` times the tolerance of
   step 2, which is chosen after `μ` and `W`. First `μ` makes `a - t`, `P(a) - P(t)` and the
   `D_j` small, then the tolerance of step 2 makes the remaining errors small.
4. *Make it cyclic* (`exists_isCyclicNilpotent_near`): link the Jordan chains of `s₀` by small
   entries; for fixed `μ`, `s ↦ e^{i μ s}` is continuous, so both estimates survive.

The constant: the draft's route (Cauchy's estimate on the blocks) gives `‖Z‖ ≤ 2 e^2 + 1`; the
block model gives `e^{5/4}`; `Cpow = 16` covers both.

`p = ⊤` is allowed in these finite statements (the draft uses it for `c₀`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- Block-diagonal matrices on `ℓ^p(ι ⊕ κ)` have the larger of the two norms (steps 3 and 4
below, and the margins of the power step). For empty `ι` or `κ` the corresponding norm is `0`. -/
theorem norm_matOp_fromBlocks_diag (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ‖matOp p (fromBlocks A 0 0 B)‖ = max ‖matOp p A‖ ‖matOp p B‖ := by
  sorry

/-- **Step 1a: the roots.** For `P(0) = 0` and large `μ`, the equation `e^{i μ ν} = 1 + P(ν)`
has `d` distinct roots of size `O(1/μ)` with `|μ Im ν| ≤ 1` (contraction principle for
`ν = (2 π (j + 1) - i log (1 + P(ν))) / μ`). -/
theorem exists_powerRoots (P : ℂ[X]) (hP : P.coeff 0 = 0) (d : ℕ) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ ν : Fin d → ℂ, Function.Injective ν ∧
      (∀ j, Complex.exp ((μ : ℂ) * Complex.I * ν j) = 1 + P.eval (ν j)) ∧
      (∀ j, ‖ν j‖ ≤ 8 * ((d : ℝ) + 1) / μ) ∧ ∀ j, |(μ : ℝ) * (ν j).im| ≤ 1 := by
  sorry

/-- **Step 1b: a diagonalizable approximant on which `e^{i μ ·} = 1 + P`.** `t + diag ν` in a
triangularizing basis of `t` has distinct eigenvalues `ν_j`, so it is `W diag(ν) W⁻¹`. -/
theorem exists_powerDiag (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : IsNilpotent t) (P : ℂ[X]) (hP : P.coeff 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ (ν : Fin d → ℂ) (W : Matrix (Fin d) (Fin d) ℂ), IsUnit W ∧
      ‖matOp p (W * diagonal ν * W⁻¹ - t)‖ ≤ ε ∧
      (∀ j, Complex.exp ((μ : ℂ) * Complex.I * ν j) = 1 + P.eval (ν j)) ∧
      (∀ j, ‖ν j‖ ≤ 8 * ((d : ℝ) + 1) / μ) ∧ ∀ j, |(μ : ℝ) * (ν j).im| ≤ 1 := by
  sorry

/-- **Step 2: a segment nilpotent.** The path lemma of §6 along `[0, ν]` (mesh `1/(100 μ)`,
`ρ = 1/μ`): a nilpotent `B` close to `ν ⊕ D` with `‖D‖ ≤ |ν| + 1/μ` and `e^{i μ D}` bounded by
the absolute constant `Cpow`, provided `|μ Im ν| ≤ 1`. -/
theorem exists_segmentNilpotent (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : ℂ) {μ : ℕ} (hμ : 0 < μ)
    (hν : |(μ : ℝ) * ν.im| ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (n : ℕ) (B : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotent B ∧
      ‖matOp p (B - (fromBlocks (Matrix.of fun _ _ => ν) 0 0 D :
        Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ))‖ ≤ ξ ∧
      ‖matOp p D‖ ≤ ‖ν‖ + 1 / μ ∧
      ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p D)‖ ≤ Cpow := by
  sorry

/-- **Step 4: cyclic nilpotents are dense among nilpotents** (conjugate to strictly lower
triangular form and fill the zero subdiagonal entries with small numbers). -/
theorem exists_isCyclicNilpotent_near (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Matrix ι ι ℂ) (hs : IsNilpotent s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s' : Matrix ι ι ℂ, IsCyclicNilpotent s' ∧ ‖matOp p (s' - s)‖ ≤ δ := by
  sorry

/-- **The finite power lemma** (§10, (P1)); see the module docstring for the proof plan. -/
theorem exists_powerBlock (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : IsNilpotent t) (P : ℂ[X]) (hP : P.coeff 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ (N : ℕ) (s : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ)
      (Z : Matrix (Fin N) (Fin N) ℂ), IsCyclicNilpotent s ∧
      ‖matOp p (s - (fromBlocks t 0 0 0 : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ))‖ ≤ η ∧
      ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
          matOp p (fromBlocks (1 + aeval t P) 0 0 Z)‖ ≤ η ∧
      ‖matOp p Z‖ ≤ Cpow := by
  sorry

end TransitiveOperators
