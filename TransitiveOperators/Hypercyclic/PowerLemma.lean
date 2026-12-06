module

public import TransitiveOperators.Matrix.Lemma2AOp
public import TransitiveOperators.Hypercyclic.Exp
public import TransitiveOperators.Hypercyclic.PowerLemma.MatOp
public import TransitiveOperators.Hypercyclic.PowerLemma.Roots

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

## Notes on the formal proof

* The roots (step 1) come from the contraction `w ↦ w + i (e^{iw} - 1 - P(w/μ))` on the disc
  `|w - 2π (j+1)| ≤ 1/16`, in the variable `w = μ ν` (`exists_exp_I_mul_eq_one_add`, in
  `PowerLemma/Roots.lean`); no logarithm is needed, and in fact `|μ Im ν_j| ≤ 1/16`.
* `exists_powerBlock` does steps 2 and 3 for all `ν_j` at once with `exists_blockForm_exp`
  (`Path/BlockForm.lean`), so it does not go through `exists_segmentNilpotent`. The exact
  identity `e^{iμ (a ⊕ D)} = (1 + P(a)) ⊕ e^{iμ D}` is `exp_smul_matOp_fromBlocks`, and the
  errors are controlled by the Lipschitz bound `‖e^x - e^y‖ ≤ e^{2C+2} ‖x - y‖`
  (`norm_exp_sub_exp_le`). The tolerances are chosen in the order `‖a - t‖` (from `t` and `P`),
  then the block form (after `μ` and `W`), then the cyclic perturbation (after `s₀`).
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
  exact le_antisymm (norm_matOp_fromBlocks_le p A B)
    (max_le (norm_matOp_le_fromBlocks_left p A B) (norm_matOp_le_fromBlocks_right p A B))

/-- **Step 1a: the roots.** For `P(0) = 0` and large `μ`, the equation `e^{i μ ν} = 1 + P(ν)`
has `d` distinct roots of size `O(1/μ)` with `|μ Im ν| ≤ 1` (contraction principle for
`ν = (2 π (j + 1) - i log (1 + P(ν))) / μ`). -/
theorem exists_powerRoots (P : ℂ[X]) (hP : P.coeff 0 = 0) (d : ℕ) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ ν : Fin d → ℂ, Function.Injective ν ∧
      (∀ j, Complex.exp ((μ : ℂ) * Complex.I * ν j) = 1 + P.eval (ν j)) ∧
      (∀ j, ‖ν j‖ ≤ 8 * ((d : ℝ) + 1) / μ) ∧ ∀ j, |(μ : ℝ) * (ν j).im| ≤ 1 := by
  set L := lipConst P 1
  have hL0 : 0 ≤ L := lipConst_nonneg P zero_le_one
  have hP0 : P.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
  obtain ⟨μ₀, hμ₀⟩ := exists_nat_gt (8 * (d : ℝ) + 8 + 8 * L + 256 * d * L)
  refine ⟨μ₀, fun μ hμ => ?_⟩
  have hμ' : 8 * (d : ℝ) + 8 + 8 * L + 256 * d * L < μ :=
    hμ₀.trans_le (by exact_mod_cast hμ)
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hdL : 0 ≤ (d : ℝ) * L := mul_nonneg hd0 hL0
  have hμpos : (0 : ℝ) < μ := by linarith
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  -- the centers `2π (j + 1)`
  set w₀ : Fin d → ℂ := fun j => ((2 * Real.pi * ((j : ℕ) + 1 : ℝ) : ℝ) : ℂ) with hw₀
  have hw₀n : ∀ j, ‖w₀ j‖ ≤ 8 * d := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast j.isLt
    rw [hw₀, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hball : ∀ j, ∀ z ∈ Metric.closedBall (w₀ j) (1 / 16), ‖z‖ ≤ 8 * d + 1 / 16 := by
    intro j z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ ≤ ‖w₀ j‖ + ‖z - w₀ j‖ := norm_le_norm_add_norm_sub' z (w₀ j)
      _ ≤ 8 * d + 1 / 16 := by linarith [hw₀n j]
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ 8 * d + 1 / 16 → ‖z / μ‖ ≤ 1 := by
    intro z hz
    rw [norm_div, Complex.norm_natCast, div_le_one hμpos]
    linarith
  have hroot : ∀ j : Fin d, ∃ y ∈ Metric.closedBall (w₀ j) (1 / 16),
      Complex.exp (Complex.I * y) = 1 + P.eval (y / μ) := by
    intro j
    apply exists_exp_I_mul_eq_one_add (g := fun w => P.eval (w / μ))
    · have := Complex.exp_nat_mul_two_pi_mul_I ((j : ℕ) + 1)
      rw [← this, hw₀]
      congr 1
      push_cast
      ring
    · intro w hw w' hw'
      have h := norm_aeval_sub_aeval_le P (hsmall w (hball j w hw)) (hsmall w' (hball j w' hw'))
      simp only [coe_aeval_eq_eval] at h
      calc ‖P.eval (w / μ) - P.eval (w' / μ)‖ ≤ L * ‖w / μ - w' / μ‖ := h
        _ = L / μ * ‖w - w'‖ := by
          rw [← sub_div, norm_div, Complex.norm_natCast]
          ring
        _ ≤ 1 / 8 * ‖w - w'‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_iff₀ hμpos]
          nlinarith
    · have h := norm_aeval_sub_aeval_le P (hsmall (w₀ j) (by linarith [hw₀n j]))
        (show ‖(0 : ℂ)‖ ≤ 1 by simp)
      simp only [coe_aeval_eq_eval, hP0, sub_zero] at h
      calc ‖P.eval (w₀ j / μ)‖ ≤ L * ‖w₀ j / μ‖ := h
        _ = L * ‖w₀ j‖ / μ := by rw [norm_div, Complex.norm_natCast]; ring
        _ ≤ 1 / 32 := by
          rw [div_le_iff₀ hμpos]
          nlinarith [hw₀n j, mul_le_mul_of_nonneg_left (hw₀n j) hL0]
  choose y hy hyeq using hroot
  have hyw : ∀ j, ‖y j - w₀ j‖ ≤ 1 / 16 := fun j => by
    have := hy j
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  refine ⟨fun j => y j / μ, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    have hyjk : y j = y k := by
      have := hjk
      simp only at this
      rwa [div_left_inj₀ hμne] at this
    by_contra hne
    have hne' : (j : ℕ) ≠ k := Fin.val_ne_of_ne hne
    have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h2 : ‖w₀ j - w₀ k‖ ≤ 1 / 8 := by
      calc ‖w₀ j - w₀ k‖ = ‖(y k - w₀ k) - (y j - w₀ j)‖ := by rw [hyjk]; ring_nf
        _ ≤ ‖y k - w₀ k‖ + ‖y j - w₀ j‖ := norm_sub_le _ _
        _ ≤ 1 / 8 := by linarith [hyw j, hyw k]
    have h3 : ‖w₀ j - w₀ k‖ = 2 * Real.pi * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
      rw [hw₀]
      simp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show 2 * Real.pi * (((j : ℕ) : ℝ) + 1) - 2 * Real.pi * (((k : ℕ) : ℝ) + 1) =
          2 * Real.pi * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) by ring, abs_mul,
        abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  · intro j
    have h := hyeq j
    rw [show (μ : ℂ) * Complex.I * (y j / μ) = Complex.I * y j by field_simp]
    exact h
  · intro j
    rw [norm_div, Complex.norm_natCast, div_le_div_iff_of_pos_right hμpos]
    linarith [hball j (y j) (hy j)]
  · intro j
    rw [Complex.div_natCast_im, mul_div_cancel₀ _ hμpos.ne']
    have h : (y j).im = (y j - w₀ j).im := by
      simp [hw₀]
    rw [h]
    exact (Complex.abs_im_le_norm _).trans (by linarith [hyw j])

/-- `exists_powerDiag`, with distinct eigenvalues `ν_j` (as used by `exists_powerBlock`). -/
theorem exists_powerDiag_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ}
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) (P : ℂ[X]) (hP : P.coeff 0 = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ (ν : Fin d → ℂ) (W : Matrix (Fin d) (Fin d) ℂ),
      Function.Injective ν ∧ IsUnit W ∧ ‖matOp p (W * diagonal ν * W⁻¹ - t)‖ ≤ ε ∧
      (∀ j, Complex.exp ((μ : ℂ) * Complex.I * ν j) = 1 + P.eval (ν j)) ∧
      (∀ j, ‖ν j‖ ≤ 8 * ((d : ℝ) + 1) / μ) ∧ ∀ j, |(μ : ℝ) * (ν j).im| ≤ 1 := by
  obtain ⟨U, U', hU'U, hUU', hL⟩ := exists_conj_strictLower t ht
  set c := ‖matOp p U‖ * ‖matOp p U'‖ with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨μ₀, hμ₀⟩ := exists_powerRoots P hP d
  obtain ⟨μ₁, hμ₁⟩ := exists_nat_gt (8 * ((d : ℝ) + 1) * c / ε)
  refine ⟨max μ₀ μ₁, fun μ hμ => ?_⟩
  obtain ⟨ν, hνinj, hexp, hνR, hνim⟩ := hμ₀ μ (le_of_max_le_left hμ)
  have hμ1 : 8 * ((d : ℝ) + 1) * c / ε < μ :=
    hμ₁.trans_le (by exact_mod_cast le_of_max_le_right hμ)
  have hμpos : (0 : ℝ) < μ := lt_of_le_of_lt (by positivity) hμ1
  obtain ⟨V, hV, hTV⟩ := exists_isUnit_mul_eq_mul_diagonal hL hνinj
  have hU : IsUnit U := ⟨⟨U, U', hUU', hU'U⟩, rfl⟩
  refine ⟨ν, U * V, hνinj, hU.mul hV, ?_, hexp, hνR, hνim⟩
  -- `W diag(ν) W⁻¹ - t = U diag(ν) U'` for `W = U V`
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).1 hV)
  have h1 : U * V * diagonal ν * (V⁻¹ * U') = U * (U' * t * U + diagonal ν) * U' := by
    calc U * V * diagonal ν * (V⁻¹ * U') = U * (V * diagonal ν) * V⁻¹ * U' := by
          simp only [Matrix.mul_assoc]
      _ = U * ((U' * t * U + diagonal ν) * V) * V⁻¹ * U' := by rw [hTV]
      _ = U * (U' * t * U + diagonal ν) * (V * V⁻¹) * U' := by simp only [Matrix.mul_assoc]
      _ = U * (U' * t * U + diagonal ν) * U' := by rw [hVV, Matrix.mul_one]
  have h2 : U * (U' * t * U) * U' = t := by
    rw [show U * (U' * t * U) * U' = U * U' * t * (U * U') by simp only [Matrix.mul_assoc],
      hUU', Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU'U, h1, Matrix.mul_add, Matrix.add_mul, h2,
    add_sub_cancel_left]
  calc ‖matOp p (U * diagonal ν * U')‖
      ≤ ‖matOp p U‖ * ‖matOp p (diagonal ν)‖ * ‖matOp p U'‖ := norm_matOp_conj_le p _ _ _
    _ ≤ ‖matOp p U‖ * (8 * ((d : ℝ) + 1) / μ) * ‖matOp p U'‖ := by
        gcongr
        exact norm_matOp_diagonal_le p (by positivity) hνR
    _ = 8 * ((d : ℝ) + 1) * c / μ := by rw [hc]; ring
    _ ≤ ε := by
        rw [div_le_iff₀ hμpos]
        rw [div_lt_iff₀ hε] at hμ1
        linarith

/-- **Step 1b: a diagonalizable approximant on which `e^{i μ ·} = 1 + P`.** `t + diag ν` in a
triangularizing basis of `t` has distinct eigenvalues `ν_j`, so it is `W diag(ν) W⁻¹`. -/
theorem exists_powerDiag (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : IsNilpotent t) (P : ℂ[X]) (hP : P.coeff 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ (ν : Fin d → ℂ) (W : Matrix (Fin d) (Fin d) ℂ), IsUnit W ∧
      ‖matOp p (W * diagonal ν * W⁻¹ - t)‖ ≤ ε ∧
      (∀ j, Complex.exp ((μ : ℂ) * Complex.I * ν j) = 1 + P.eval (ν j)) ∧
      (∀ j, ‖ν j‖ ≤ 8 * ((d : ℝ) + 1) / μ) ∧ ∀ j, |(μ : ℝ) * (ν j).im| ≤ 1 := by
  obtain ⟨μ₀, hμ₀⟩ := exists_powerDiag_injective p t ht P hP hε
  exact ⟨μ₀, fun μ hμ => by
    obtain ⟨ν, W, -, h⟩ := hμ₀ μ hμ
    exact ⟨ν, W, h⟩⟩

/-- The bound `e^{5/4}` of the block model is below `Cpow`. -/
theorem exp_five_fourths_le_Cpow : Real.exp (5 / 4) ≤ Cpow := by
  have h1 : Real.exp (5 / 4) ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by norm_num)
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos 1
  simp only [Cpow]
  nlinarith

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
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  obtain ⟨N, A, D, hA, hAD, hD, hDexp⟩ := exists_blockForm_exp p hμ' (norm_nonneg ν)
    (ν := fun _ : Unit => ν) (fun a b _ => Subsingleton.elim a b) (fun _ => le_rfl)
    (fun _ => (abs_le.1 hν).1) hξ
  have hdiag : (diagonal fun _ : Unit => ν) = Matrix.of fun _ _ => ν := by
    ext i j
    rw [Subsingleton.elim i j, diagonal_apply_eq, of_apply]
  refine ⟨N, A, D, hA, ?_, ?_, ?_⟩
  · rw [← hdiag, ← lpOp_eq_matOp]
    exact hAD
  · rw [← lpOp_eq_matOp]
    calc ‖lpOp p D‖ ≤ ‖ν‖ + 1 / (4 * μ) := hD
      _ ≤ ‖ν‖ + 1 / μ := by gcongr; linarith
  · rw [← lpOp_eq_matOp]
    exact hDexp.trans exp_five_fourths_le_Cpow

/-- **Step 4: cyclic nilpotents are dense among nilpotents** (conjugate to strictly lower
triangular form and fill the zero subdiagonal entries with small numbers). -/
theorem exists_isCyclicNilpotent_near (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Matrix ι ι ℂ) (hs : IsNilpotent s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s' : Matrix ι ι ℂ, IsCyclicNilpotent s' ∧ ‖matOp p (s' - s)‖ ≤ δ := by
  -- a strictly lower triangular form `C = P' s P` in the coordinates `Fin m`
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨P, P', hP'P, hPP', hC⟩ := exists_conj_strictLower (Matrix.reindex e e s)
    (hs.map (Matrix.reindexAlgEquiv ℂ ℂ e))
  set C := P' * Matrix.reindex e e s * P with hC_def
  -- the change of coordinates back to `ι`
  set W : Matrix ι (Fin (Fintype.card ι)) ℂ := P.submatrix e id with hW
  set W' : Matrix (Fin (Fintype.card ι)) ι ℂ := P'.submatrix id e with hW'
  have h₁ : W' * W = 1 := by
    rw [hW, hW', Matrix.submatrix_mul_equiv P' P id e id, hP'P, submatrix_id_id]
  have h₂ : W * W' = 1 := by
    rw [hW, hW', ← Matrix.submatrix_mul P P' e id e Function.bijective_id, hPP',
      submatrix_one_equiv]
  have hWC : W * C * W' = s := by
    rw [hW, hW', ← submatrix_id_id C, ← Matrix.submatrix_mul P C e id id Function.bijective_id,
      ← Matrix.submatrix_mul (P * C) P' e id e Function.bijective_id, hC_def,
      show P * (P' * Matrix.reindex e e s * P) * P' =
        P * P' * Matrix.reindex e e s * (P * P') by simp only [Matrix.mul_assoc],
      hPP', Matrix.one_mul, Matrix.mul_one, Matrix.reindex_apply, submatrix_submatrix,
      Equiv.symm_comp_self, submatrix_id_id]
  -- fill the zero subdiagonal entries of `C` with a small number `c`
  set F := W * fillMat C * W' with hF
  set c : ℝ := δ / (‖matOp p F‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hS : ShiftLike (C + (c : ℂ) • fillMat C) :=
    hC.shiftLike_add_fill (by exact_mod_cast hc0.ne')
  refine ⟨W * (C + (c : ℂ) • fillMat C) * W', ⟨isNilpotent_conj h₁ h₂ hS.strictLower.isNilpotent,
    W *ᵥ e0 _, span_range_pow_mulVec_eq_top
      (exists_aeval_conj_mulVec h₁ h₂ hS.exists_aeval_mulVec_e0)⟩, ?_⟩
  have hdiff : W * (C + (c : ℂ) • fillMat C) * W' - s = (c : ℂ) • F := by
    rw [Matrix.mul_add, Matrix.add_mul, hWC, Matrix.mul_smul, Matrix.smul_mul, hF,
      add_sub_cancel_left]
  rw [hdiff, matOp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hc,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (matOp p F)]

/-- **The finite power lemma** (§10, (P1)); see the module docstring for the proof plan. -/
theorem exists_powerBlock (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : IsNilpotent t) (P : ℂ[X]) (hP : P.coeff 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ → ∃ (N : ℕ) (s : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ)
      (Z : Matrix (Fin N) (Fin N) ℂ), IsCyclicNilpotent s ∧
      ‖matOp p (s - (fromBlocks t 0 0 0 : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ))‖ ≤ η ∧
      ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
          matOp p (fromBlocks (1 + aeval t P) 0 0 Z)‖ ≤ η ∧
      ‖matOp p Z‖ ≤ Cpow := by
  -- the tolerance `εa` for `‖a - t‖`, chosen so that `‖P(a) - P(t)‖ ≤ η/3`
  set Lp := lipConst P (‖matOp p t‖ + 1)
  have hLp0 : 0 ≤ Lp := lipConst_nonneg P (by positivity)
  set εa := min 1 (η / (3 * (Lp + 1)))
  have hεa0 : 0 < εa := lt_min one_pos (by positivity)
  have hεa1 : εa ≤ 1 := min_le_left _ _
  have hεa2 : εa ≤ η / (3 * (Lp + 1)) := min_le_right _ _
  have hLpεa : Lp * εa ≤ η / 3 := by
    calc Lp * εa ≤ (Lp + 1) * (η / (3 * (Lp + 1))) :=
          mul_le_mul (by linarith) hεa2 hεa0.le (by positivity)
      _ = η / 3 := by field_simp
  have hεaη : εa ≤ η / 3 := by
    calc εa ≤ (Lp + 1) * εa := le_mul_of_one_le_left hεa0.le (by linarith)
      _ ≤ (Lp + 1) * (η / (3 * (Lp + 1))) := by gcongr
      _ = η / 3 := by field_simp
  -- step 1: `a = W diag(ν) W⁻¹` close to `t` with `e^{i μ ν_j} = 1 + P(ν_j)`
  obtain ⟨μ₁, hμ₁⟩ := exists_powerDiag_injective p t ht P hP hεa0
  obtain ⟨μ₂, hμ₂⟩ := exists_nat_gt (3 * (8 * ((d : ℝ) + 1) + 1) / η)
  refine ⟨max μ₁ μ₂, fun μ hμ => ?_⟩
  obtain ⟨ν, W, hνinj, hW, hat, hexp, hνR, hνim⟩ := hμ₁ μ (le_of_max_le_left hμ)
  have hμ2 : 3 * (8 * ((d : ℝ) + 1) + 1) / η < μ :=
    hμ₂.trans_le (by exact_mod_cast le_of_max_le_right hμ)
  have hμpos : (0 : ℝ) < μ := lt_of_le_of_lt (by positivity) hμ2
  set R : ℝ := 8 * ((d : ℝ) + 1) / μ with hR
  have hR0 : 0 ≤ R := by positivity
  have hq0 : 0 < 1 / (4 * (μ : ℝ)) := by positivity
  have hRη : R + 1 / (4 * μ) ≤ η / 3 := by
    have h1 : 1 / (4 * (μ : ℝ)) ≤ 1 / μ := by gcongr; linarith
    have h2 : R + 1 / μ = (8 * ((d : ℝ) + 1) + 1) / μ := by rw [hR]; field_simp
    have h3 : (8 * ((d : ℝ) + 1) + 1) / μ ≤ η / 3 := by
      rw [div_le_div_iff₀ hμpos (by norm_num)]
      rw [div_lt_iff₀ hη] at hμ2
      linarith
    linarith
  set a := W * diagonal ν * W⁻¹ with ha
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
  have hWW' : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
  -- the tolerance `δm` of the block form, chosen after `μ` and `W`
  set cW := max ‖matOp p W‖ 1
  set cW' := max ‖matOp p W⁻¹‖ 1
  have hcW0 : 0 ≤ cW := le_trans zero_le_one (le_max_right _ _)
  have hcW'0 : 0 ≤ cW' := le_trans zero_le_one (le_max_right _ _)
  set C₁ := (μ : ℝ) * (cW * cW' * (R + 1 / (4 * μ) + 1))
  set E₁ := Real.exp (2 * C₁ + 2)
  have hE₁0 : 0 < E₁ := Real.exp_pos _
  set δm := min 1 (η / (3 * (E₁ * μ * (cW * cW') + cW * cW' + 1)))
  have hδm0 : 0 < δm := lt_min one_pos (by positivity)
  have hδm1 : δm ≤ 1 := min_le_left _ _
  have hδm2 : δm ≤ η / (3 * (E₁ * μ * (cW * cW') + cW * cW' + 1)) := min_le_right _ _
  have hδm3 : ∀ X : ℝ, 0 ≤ X → X ≤ E₁ * μ * (cW * cW') + cW * cW' + 1 → X * δm ≤ η / 3 := by
    intro X hX0 hX
    have hY : 0 < E₁ * μ * (cW * cW') + cW * cW' + 1 := by positivity
    calc X * δm ≤ (E₁ * μ * (cW * cW') + cW * cW' + 1) *
          (η / (3 * (E₁ * μ * (cW * cW') + cW * cW' + 1))) :=
          mul_le_mul hX hδm2 hδm0.le (by positivity)
      _ = η / 3 := by rw [mul_div_assoc', mul_comm _ η, mul_div_mul_right η 3 hY.ne']
  -- step 2: the nilpotent `A ≈ diag(ν) ⊕ D` of the block form
  obtain ⟨N, A, D, hA, hAD, hD, hDexp⟩ := exists_blockForm_exp p hμpos hR0 hνinj hνR
    (fun j => (abs_le.1 (hνim j)).1) hδm0
  rw [lpOp_eq_matOp] at hAD hD hDexp
  -- step 3: conjugate by `W ⊕ 1`
  set Wf : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ := fromBlocks W 0 0 1 with hWf
  set Wf' : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ := fromBlocks W⁻¹ 0 0 1 with hWf'
  have hWf₁ : Wf' * Wf = 1 := by
    rw [hWf, hWf', fromBlocks_multiply]
    simp [hWW']
  have hWf₂ : Wf * Wf' = 1 := by
    rw [hWf, hWf', fromBlocks_multiply]
    simp [hWW]
  have hnWf : ‖matOp p Wf‖ ≤ cW :=
    (norm_matOp_fromBlocks_le p W 1).trans (max_le_max le_rfl (norm_matOp_one_le p))
  have hnWf' : ‖matOp p Wf'‖ ≤ cW' :=
    (norm_matOp_fromBlocks_le p W⁻¹ 1).trans (max_le_max le_rfl (norm_matOp_one_le p))
  set F : Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ := fromBlocks (diagonal ν) 0 0 D with hF
  have hWFW : Wf * F * Wf' = fromBlocks a 0 0 D := by
    rw [hWf, hWf', hF, fromBlocks_multiply, fromBlocks_multiply]
    simp [ha]
  set s₀ := Wf * A * Wf' with hs₀
  have hs₀nil : IsNilpotent s₀ := isNilpotent_conj hWf₁ hWf₂ hA
  have hns₀a : ‖matOp p (s₀ - fromBlocks a 0 0 D)‖ ≤ cW * cW' * δm := by
    rw [← hWFW, hs₀, ← Matrix.sub_mul, ← Matrix.mul_sub]
    calc _ ≤ ‖matOp p Wf‖ * ‖matOp p (A - F)‖ * ‖matOp p Wf'‖ := norm_matOp_conj_le p _ _ _
      _ ≤ cW * δm * cW' := by gcongr
      _ = cW * cW' * δm := by ring
  have hnF : ‖matOp p F‖ ≤ R + 1 / (4 * μ) :=
    (norm_matOp_fromBlocks_le p _ _).trans
      (max_le ((norm_matOp_diagonal_le p hR0 hνR).trans (by linarith)) hD)
  have hnaD : ‖matOp p (fromBlocks a 0 0 D)‖ ≤ cW * cW' * (R + 1 / (4 * μ)) := by
    rw [← hWFW]
    calc _ ≤ ‖matOp p Wf‖ * ‖matOp p F‖ * ‖matOp p Wf'‖ := norm_matOp_conj_le p _ _ _
      _ ≤ cW * (R + 1 / (4 * μ)) * cW' := by gcongr
      _ = _ := by ring
  have hns₀ : ‖matOp p s₀‖ ≤ cW * cW' * (R + 1 / (4 * μ) + 1) := by
    calc ‖matOp p s₀‖ = ‖matOp p (fromBlocks a 0 0 D) + matOp p (s₀ - fromBlocks a 0 0 D)‖ := by
          rw [← matOp_add, add_sub_cancel]
      _ ≤ ‖matOp p (fromBlocks a 0 0 D)‖ + ‖matOp p (s₀ - fromBlocks a 0 0 D)‖ :=
          norm_add_le _ _
      _ ≤ cW * cW' * (R + 1 / (4 * μ)) + cW * cW' * δm := add_le_add hnaD hns₀a
      _ ≤ cW * cW' * (R + 1 / (4 * μ) + 1) := by
          have := mul_le_mul_of_nonneg_left hδm1 (mul_nonneg hcW0 hcW'0)
          linarith
  -- step 4: a cyclic nilpotent `s` close to `s₀`, with the tolerance `δc` chosen after `s₀`
  set C₀ := (μ : ℝ) * (‖matOp p s₀‖ + 1)
  set E₀ := Real.exp (2 * C₀ + 2)
  have hE₀0 : 0 < E₀ := Real.exp_pos _
  set δc := min 1 (η / (3 * (E₀ * μ + 1)))
  have hδc0 : 0 < δc := lt_min one_pos (by positivity)
  have hδc1 : δc ≤ 1 := min_le_left _ _
  have hδc2 : δc ≤ η / (3 * (E₀ * μ + 1)) := min_le_right _ _
  have hδc3 : ∀ X : ℝ, 0 ≤ X → X ≤ E₀ * μ + 1 → X * δc ≤ η / 3 := by
    intro X hX0 hX
    have hY : 0 < E₀ * μ + 1 := by positivity
    calc X * δc ≤ (E₀ * μ + 1) * (η / (3 * (E₀ * μ + 1))) :=
          mul_le_mul hX hδc2 hδc0.le (by positivity)
      _ = η / 3 := by rw [mul_div_assoc', mul_comm _ η, mul_div_mul_right η 3 hY.ne']
  obtain ⟨s, hs, hss₀⟩ := exists_isCyclicNilpotent_near p s₀ hs₀nil hδc0
  set Z := (matOpAlgEquiv p).symm (NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p D)) with hZ
  have hZ' : matOp p Z = NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p D) :=
    (matOpAlgEquiv p).apply_symm_apply _
  refine ⟨N, s, Z, hs, ?_, ?_, ?_⟩
  · -- `s - (t ⊕ 0) = (s - s₀) + (s₀ - (a ⊕ D)) + ((a - t) ⊕ D)`
    have hsplit : s - fromBlocks t 0 0 0 =
        (s - s₀) + (s₀ - fromBlocks a 0 0 D) + fromBlocks (a - t) 0 0 D := by
      have : fromBlocks a 0 0 D - fromBlocks t 0 0 0 = fromBlocks (a - t) 0 0 D := by
        ext (i | i) (j | j) <;> simp
      rw [← this]
      abel
    have h3 : ‖matOp p (fromBlocks (a - t) 0 0 D)‖ ≤ η / 3 := by
      rw [norm_matOp_fromBlocks_diag]
      exact max_le (hat.trans hεaη) (hD.trans hRη)
    rw [hsplit, matOp_add, matOp_add]
    calc _ ≤ ‖matOp p (s - s₀)‖ + ‖matOp p (s₀ - fromBlocks a 0 0 D)‖ +
          ‖matOp p (fromBlocks (a - t) 0 0 D)‖ := norm_add₃_le
      _ ≤ η / 3 + η / 3 + η / 3 := by
          gcongr
          · calc ‖matOp p (s - s₀)‖ ≤ 1 * δc := by rw [one_mul]; exact hss₀
              _ ≤ η / 3 := hδc3 1 zero_le_one (by
                  have := mul_nonneg hE₀0.le hμpos.le
                  linarith)
          · calc ‖matOp p (s₀ - fromBlocks a 0 0 D)‖ ≤ cW * cW' * δm := hns₀a
              _ ≤ η / 3 := hδm3 _ (by positivity) (by
                  have := mul_nonneg (mul_nonneg hE₁0.le hμpos.le) (mul_nonneg hcW0 hcW'0)
                  linarith)
      _ = η := by ring
  · -- the exponential, in four pieces
    have hnc : ‖(μ : ℂ) * Complex.I‖ = μ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    -- the exact identity `e^{iμ (a ⊕ D)} = (1 + P(a)) ⊕ Z`
    have hexact : NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p (fromBlocks a 0 0 D)) =
        matOp p (fromBlocks (1 + aeval a P) 0 0 Z) := by
      set Φ : (Fin d → ℂ) →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        (conjAlgHom W W⁻¹ hWW' hWW).comp (diagonalAlgHom ℂ)
      have hΦ' : ∀ x, Φ x = W * diagonal x * W⁻¹ := fun x => rfl
      have h2 : (fun j => Complex.exp ((μ : ℂ) * Complex.I * ν j)) = 1 + aeval ν P := by
        funext j
        simp only [hexp j, Pi.add_apply, Pi.one_apply, aeval_pi_apply, coe_aeval_eq_eval]
      rw [ha, ← hΦ', exp_smul_matOp_fromBlocks p Φ ν D, ← hZ, h2, map_add, map_one,
        ← aeval_algHom_apply]
    have hsplit : NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
        matOp p (fromBlocks (1 + aeval t P) 0 0 Z) =
        (NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
          NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s₀)) +
        (NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s₀) -
          NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p (fromBlocks a 0 0 D))) +
        matOp p (fromBlocks (aeval a P - aeval t P) 0 0 0 :
          Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ) := by
      have : matOp p (fromBlocks (1 + aeval a P) 0 0 Z) -
          matOp p (fromBlocks (1 + aeval t P) 0 0 Z) =
          matOp p (fromBlocks (aeval a P - aeval t P) 0 0 0 :
            Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ) := by
        rw [← matOp_sub]
        congr 1
        ext (i | i) (j | j) <;> simp
      rw [← this, ← hexact]
      abel
    -- the first piece: `‖s - s₀‖ ≤ δc`
    have hA1 : ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
        NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s₀)‖ ≤ η / 3 := by
      have hns : ‖matOp p s‖ ≤ ‖matOp p s₀‖ + 1 := by
        calc ‖matOp p s‖ = ‖matOp p s₀ + matOp p (s - s₀)‖ := by
              rw [← matOp_add, add_sub_cancel]
          _ ≤ ‖matOp p s₀‖ + ‖matOp p (s - s₀)‖ := norm_add_le _ _
          _ ≤ ‖matOp p s₀‖ + 1 := by linarith
      calc _ ≤ E₀ * ‖((μ : ℂ) * Complex.I) • matOp p s -
            ((μ : ℂ) * Complex.I) • matOp p s₀‖ :=
            norm_exp_sub_exp_le (by positivity)
              (by rw [norm_smul, hnc]; exact mul_le_mul_of_nonneg_left hns hμpos.le)
              (by rw [norm_smul, hnc]; exact mul_le_mul_of_nonneg_left (by linarith) hμpos.le)
        _ = (E₀ * μ) * ‖matOp p (s - s₀)‖ := by
            rw [← matOp_smul, ← matOp_smul, ← matOp_sub, ← smul_sub, matOp_smul, norm_smul, hnc]
            ring
        _ ≤ (E₀ * μ) * δc := by gcongr
        _ ≤ η / 3 := by
            have := hδc3 (E₀ * μ) (by positivity) (by linarith)
            linarith
    -- the second piece: `‖s₀ - (a ⊕ D)‖ ≤ ‖W‖ ‖W⁻¹‖ δm`
    have hA2 : ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s₀) -
        NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p (fromBlocks a 0 0 D))‖ ≤ η / 3 := by
      calc _ ≤ E₁ * ‖((μ : ℂ) * Complex.I) • matOp p s₀ -
            ((μ : ℂ) * Complex.I) • matOp p (fromBlocks a 0 0 D)‖ :=
            norm_exp_sub_exp_le (by positivity)
              (by rw [norm_smul, hnc]; exact mul_le_mul_of_nonneg_left hns₀ hμpos.le)
              (by
                rw [norm_smul, hnc]
                refine mul_le_mul_of_nonneg_left (hnaD.trans ?_) hμpos.le
                nlinarith [mul_nonneg hcW0 hcW'0])
        _ = (E₁ * μ) * ‖matOp p (s₀ - fromBlocks a 0 0 D)‖ := by
            rw [← matOp_smul, ← matOp_smul, ← matOp_sub, ← smul_sub, matOp_smul, norm_smul, hnc]
            ring
        _ ≤ (E₁ * μ) * (cW * cW' * δm) := by gcongr
        _ = (E₁ * μ * (cW * cW')) * δm := by ring
        _ ≤ η / 3 := hδm3 _ (by positivity) (by
            have := mul_nonneg hcW0 hcW'0
            linarith)
    -- the third piece: `‖P(a) - P(t)‖ ≤ Lp ‖a - t‖`
    have hA3 : ‖matOp p (fromBlocks (aeval a P - aeval t P) 0 0 0 :
        Matrix (Fin d ⊕ Fin N) (Fin d ⊕ Fin N) ℂ)‖ ≤ η / 3 := by
      rw [norm_matOp_fromBlocks_diag, ← matOpAlgEquiv_apply p (0 : Matrix (Fin N) (Fin N) ℂ),
        map_zero, norm_zero]
      refine max_le ?_ (by positivity)
      have hna : ‖matOp p a‖ ≤ ‖matOp p t‖ + 1 := by
        calc ‖matOp p a‖ = ‖matOp p t + matOp p (a - t)‖ := by
              rw [← matOp_add, add_sub_cancel]
          _ ≤ ‖matOp p t‖ + ‖matOp p (a - t)‖ := norm_add_le _ _
          _ ≤ ‖matOp p t‖ + 1 := by linarith
      calc ‖matOp p (aeval a P - aeval t P)‖ =
            ‖aeval (matOp p a) P - aeval (matOp p t) P‖ := by
            rw [matOp_sub, aeval_matOp, aeval_matOp]
        _ ≤ Lp * ‖matOp p a - matOp p t‖ := norm_aeval_sub_aeval_le P hna (by linarith)
        _ ≤ Lp * εa := by
            rw [← matOp_sub]
            exact mul_le_mul_of_nonneg_left hat hLp0
        _ ≤ η / 3 := hLpεa
    rw [hsplit]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hA1 hA2) hA3
      _ = η := by ring
  · rw [hZ']
    exact hDexp.trans exp_five_fourths_le_Cpow

end TransitiveOperators
