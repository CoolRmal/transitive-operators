module

public import TransitiveOperators.Polynomial.Grading
public import TransitiveOperators.Polynomial.Star

/-!
# The steps of the prime construction (§12, Lemma `idle` and Theorem `prime`)

Section 12 of the manuscript ("A graded intermediate step", "Increasing the grading order",
"Scheduling positive requirements"). The manuscript's rounds consist of intermediate steps
`E ⊕ F ← E` (`S ≈ t ⊕ 0`) and one copying step. The tower of the project only has ordinary
steps (`coordStep`), so one round is one ordinary step, the composite of

1. one intermediate step `exists_idle` per piece of the family scheduled at this round (grading
   order `q`), giving the recovery estimates `‖r(f(S)) - S‖ < ε`;
2. the change of grading order `exists_refine` from `q` to `q'` (`q ∣ q'`);
3. the copying step `exists_gradedCopy` at order `q'`.

The composite is an ordinary step with middle action `0`: the coordinates of `F` in both copies
are roots, and `S_copy ≈ diag (S_int, 0, S_int) ≈ diag (t ⊕ 0, 0, t ⊕ 0) = diag (t, 0, t)`.
The recovery estimates survive the later perturbations because `b = r ∘ f - z` has no constant
term, so `‖b (A ⊕ 0)‖ = ‖b A‖` and `‖b (diag (A, 0, A))‖ = ‖b A‖`, and `b` is Lipschitz on
bounded sets with a constant depending only on the (finite) recovery list and the (compact)
family; the closeness of the later steps is chosen after the list. The lifts of the composite
step are the copy lifts of the canonical representatives (`deg < d`) evaluated at `S_int`, which
are close to `P ⊕ 0` uniformly on the unit ball of the finite-dimensional space of actions
`f(t)`. The grading of the next level satisfies `G' ^ (q'/q) = diag (G, W, G)` with `W` an
isometry on the roots: on the copies `G_int ^ (q'/q) = G ⊕ W_F` (refinement), and the copy
lemma adds a diagonal unimodular middle.

Leaves (difficulty in brackets):

* `exists_nilpotent_near_segment` [medium if the path-lemma agent exposes the model form of
  Lemma `path`, ~150 lines on top of it; otherwise hard]: a nilpotent close to the diagonal
  `diag (λ, c₁ λ, …, c_L λ)`, `cᵢ ∈ [0, 1]`;
* `exists_idle` [hard, ~900 lines]: Lemma `idle`;
* `exists_refine` [medium, ~250 lines]: the change of grading order;
* `exists_prStep` [hard, ~500 lines]: the composite step, assembled as described above and as
  `exists_stepOut` (with `K = {0}` and middle `0`), choosing in addition `r` with
  `r · Λ ≤ ρ` (the recovery requirement of the previous round).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- **Lemma `path` along a segment**, model form: a nilpotent matrix close to the diagonal
matrix with entries `λ` (at the distinguished coordinate `0`) and `cᵢ λ`, `cᵢ ∈ [0, 1]`. -/
theorem exists_nilpotent_near_segment (lam : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (B : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (c : Fin L → ℝ), IsNilpotent B ∧
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖matOp 2 B - matOp 2 (diagonal (Fin.cons lam fun i => (c i : ℂ) * lam :
        Fin (L + 1) → ℂ))‖ < η := by
  sorry

/-- **Lemma `idle`** (a graded intermediate step). For a graded nilpotent `t` of order `q` and a
star family with `q` rays, an enlargement `S ≈ t ⊕ 0` graded by `G ⊕ Wf` (`Wf` unitary) of the
same order, and a finite recovery list for the family at `S`. The two errors are independent. -/
theorem exists_idle {q d D : ℕ} (hq : 0 < q) (hd : 0 < d) {t G : Matrix (Fin d) (Fin d) ℂ}
    {e : Fin d → ℂ} (ht : IsNilpotent t) (hg : IsGraded q t G e) {θ h : ℝ} {𝓕 : Set ℂ[X]}
    (h𝓕 : StarFamily q D θ h 𝓕) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (n : ℕ) (S G' : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℂ) (e' : Fin d ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ) (𝓡 : Finset ℂ[X]),
      IsNilpotent S ∧ IsGraded q S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ ∧
      (∀ r ∈ 𝓡, r.coeff 0 = 0) ∧
      ∀ f ∈ 𝓕, ∃ r ∈ 𝓡, ‖aeval (matOp 2 S) (r.comp f - X)‖ < ε := by
  sorry

/-- **Increasing the grading order.** Append the fewest orthonormal coordinates making the
dimension a multiple of `q'`, join them to the cyclic chain by small links, and grade the chain
by `e^{2πik/q'}`; the `(q'/q)`-th power of the new grading is `G ⊕ Wf` with `Wf` unitary. -/
theorem exists_refine {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q') {ι : Type*}
    [Fintype ι] [DecidableEq ι] {t G : Matrix ι ι ℂ} {e : ι → ℂ} (ht : IsNilpotent t)
    (hg : IsGraded q t G e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (S G' : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℂ) (e' : ι ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotent S ∧ IsGraded q' S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' ^ (q' / q) = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ := by
  sorry

/-- **One round of the prime construction** as one ordinary step for `K = {0}`: middle action
`0`, the grading order passes from `q` to `q'`, the radius meets the recovery requirement
`r · Λ ≤ ρ` of the previous round, and every member of the scheduled family `𝓕` is recovered at
the next level with error `ρ`, with one Lipschitz bound `Λ'` for the next round. -/
theorem exists_prStep {q q' m : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q')
    (st : Stage 2 m) (hd : 0 < st.d) {G : Matrix (Fin st.d) (Fin st.d) ℂ} {e : Fin st.d → ℂ}
    (hg : IsGraded q st.T G e) {𝓕 : Set ℂ[X]} (h𝓕 : FamilyOK q 𝓕) (Λ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (o : StepOut 2 two_ne_top_ennreal {0} st) (G' : Matrix (Fin o.nx.d) (Fin o.nx.d) ℂ)
      (e' : Fin o.nx.d → ℂ) (W : FinLp 2 (Roots o.ch) →L[ℂ] FinLp 2 (Roots o.ch)) (Λ' : ℝ),
      IsGraded q' o.nx.T G' e' ∧ o.V = 0 ∧ o.r * Λ ≤ ρ ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp 2 G' ^ (q' / q) =
        (coordStep 2 two_ne_top_ennreal o.ch).diag (matOp 2 G) W (matOp 2 G) ∧
      ∀ f ∈ 𝓕, ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ‖aeval (matOp 2 o.nx.T) (r.comp f - X)‖ ≤ ρ ∧
        lipConst (r.comp f - X) (5 + 1) ≤ Λ' := by
  sorry

end TransitiveOperators
