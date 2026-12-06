module

public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Polynomial.Twist

/-!
# Cyclic gradings and the graded copying step (§12, Lemma `graded`)

Section 12 of the manuscript ("Keeping a cyclic grading", Lemma `graded`). A *grading of order
`q`* of a matrix `t` is a matrix `G` with `G ^ q = 1` and `G t = ω t G`, `ω = e^{2πi/q}`, together
with a cyclic vector `e` of `t` fixed by `G`, the order dividing the dimension (`IsGraded`). The
gradings need not be unitary (the remark "Compatible finite-order gradings" of the proof of
Theorem `prime`): only the parts added by the steps are isometric.

Leaves (all `sorry`; difficulty in brackets):

* `IsGraded.mulVec_ne_zero` [easy]: a cyclic vector is not killed when the dimension is `≥ 2`;
* `norm_coordStep_diag_apply` [easy]: `diag A W A` is an isometry if `A` and `W` are;
* `exists_initStage` [easy]: the shift on `Fin (2q)` with `G = diag (ω ^ k)` starts the recursion;
* `exists_gradedCopy` [hard, ~600 lines]: Lemma `graded` in the coordinates of a `coordStep`
  (`n = q + 1` interleaved lists of length `2d`, `S = ⊕ sᵢ Aᵢ + τ R`, `Y = R ^ n`, lifts
  `p((S + Y)/2) + h((S - Y)/2)` made linear by canonical representatives as in `lemma2A_op`,
  reach by the leading positions of a strictly lower triangular matrix with nonzero first
  subdiagonal);
* `exists_gradedStep` [medium, ~250 lines]: one step of §7 for `K = {0}` keeping a grading. Its
  proof is that of `exists_stepOut` with the middle block `0` (no path lemma is needed for
  `K = {0}`: `V = 0` meets `res_V`, `eig` and `poly` directly) and `exists_gradedCopy` in place
  of `lemma2A_op`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

theorem two_ne_top_ennreal : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

/-- A grading of order dividing `q` of the matrix `t`, with a cyclic vector `e` of grade zero. -/
structure IsGraded (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (t G : Matrix ι ι ℂ)
    (e : ι → ℂ) : Prop where
  pow_eq_one : G ^ q = 1
  twist : G * t = rootQ q • (t * G)
  fixed : G *ᵥ e = e
  cyclic : Submodule.span ℂ (Set.range fun k : ℕ => (t ^ k) *ᵥ e) = ⊤
  dvd : q ∣ Fintype.card ι

/-- Powers of a twisting element twist by the powers of the scalar. -/
theorem twist_pow {R : Type*} [Ring R] [Algebra ℂ R] {A B : R} {c : ℂ}
    (h : A * B = c • (B * A)) (n : ℕ) : A ^ n * B = c ^ n • (B * A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * B = A ^ n * (A * B) := by rw [pow_succ, mul_assoc]
      _ = c • ((A ^ n * B) * A) := by rw [h, mul_smul_comm, mul_assoc]
      _ = c ^ (n + 1) • (B * A ^ (n + 1)) := by
        rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, pow_succ' c]

theorem pow_mulVec_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    {e : ι → ℂ} (h : G *ᵥ e = e) (n : ℕ) : (G ^ n) *ᵥ e = e := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]

/-- A cyclic vector of a matrix in dimension at least two is not killed by it. -/
theorem IsGraded.mulVec_ne_zero {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t G : Matrix ι ι ℂ} {e : ι → ℂ} (h : IsGraded q t G e) (hd : 1 < Fintype.card ι) :
    t *ᵥ e ≠ 0 := by
  sorry

theorem norm_le_one_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E →L[ℂ] E} (hW : ∀ x, ‖W x‖ = ‖x‖) : ‖W‖ ≤ 1 :=
  W.opNorm_le_bound zero_le_one fun x => by rw [hW, one_mul]

theorem norm_pow_apply_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E →L[ℂ] E} (hW : ∀ x, ‖W x‖ = ‖x‖) (n : ℕ) (x : E) : ‖(W ^ n) x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, hW]

/-- The next stage has at least twice as many coordinates. -/
theorem StepOut.two_mul_d_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤} {K : Set ℂ} {m : ℕ}
    {st : Stage p m} (o : StepOut p hp K st) : 2 * st.d ≤ o.nx.d := by
  have h := Fintype.card_le_of_embedding o.ch
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- `diag A W A` is an isometry when `A` and `W` are. -/
theorem norm_coordStep_diag_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι')
    {A : FinLp p ι →L[ℂ] FinLp p ι} {W : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)}
    (hA : ∀ x, ‖A x‖ = ‖x‖) (hW : ∀ y, ‖W y‖ = ‖y‖) (z : FinLp p ι') :
    ‖(coordStep p hp ch).diag A W A z‖ = ‖z‖ := by
  sorry

/-- **The initial stage.** The shift `e_k ↦ e_{k+1}` on `Fin (2q)`, graded by
`G = diag (ω ^ k)` with cyclic vector `e_0`; `G` is an isometry of `ℓ^p`. -/
theorem exists_initStage (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℕ} (hq : 0 < q) :
    ∃ (st : Stage p 0) (G : Matrix (Fin st.d) (Fin st.d) ℂ) (e : Fin st.d → ℂ),
      1 < st.d ∧ IsGraded q st.T G e ∧ ∀ x, ‖matOp p G x‖ = ‖x‖ := by
  sorry

/-- **Lemma `graded`** (graded enlargement) in the coordinates of an ordinary step. From a
graded nilpotent `t` of order `q`, a nilpotent `S` arbitrarily close to `diag (t, 0, t)` with a
grading `G' = diag (G, W, G)` of the same order (`W` diagonal unimodular on the roots), linear lifts
of pairs of polynomial actions, and reachability of the last copy from the first. -/
theorem exists_gradedCopy (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {q d : ℕ} (hq : 0 < q)
    (hd : 0 < d) {t G : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℂ} (ht : IsNilpotent t)
    (hg : IsGraded q t G e) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ (d' : ℕ) (ch : Fin d × Fin 2 ↪ Fin d') (S G' : Matrix (Fin d') (Fin d') ℂ)
      (e' : Fin d' → ℂ) (W : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)),
      (∃ i, i ∉ Set.range ch) ∧ IsNilpotent S ∧ IsGraded q S G' e' ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp p G' = (coordStep p hp ch).diag (matOp p G) W (matOp p G) ∧
      ‖matOp p S - (coordStep p hp ch).diag (matOp p t) 0 (matOp p t)‖ ≤ θ ∧
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
        ‖aeval (matOp p S) k -
            (coordStep p hp ch).diag (aeval (matOp p t) f) 0 (aeval (matOp p t) g)‖ ≤
          η * (‖aeval (matOp p t) f‖ + ‖aeval (matOp p t) g‖)) ∧
      ∀ z : FinLp p (Fin d'), (coordStep p hp ch).fst z ≠ 0 → ∀ w : FinLp p (Fin d),
        ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval (matOp p S) f z = (coordStep p hp ch).tri 0 0 w := by
  sorry

/-- **One graded step of §7 for `K = {0}`.** The step has middle action `0`, and the next stage
carries a grading of the same order extending the old one by an isometry on the roots. -/
theorem exists_gradedStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {q m : ℕ} (hq : 0 < q)
    (st : Stage p m) (hd : 0 < st.d) {G : Matrix (Fin st.d) (Fin st.d) ℂ} {e : Fin st.d → ℂ}
    (hg : IsGraded q st.T G e) :
    ∃ (o : StepOut p hp {0} st) (G' : Matrix (Fin o.nx.d) (Fin o.nx.d) ℂ) (e' : Fin o.nx.d → ℂ)
      (W : FinLp p (Roots o.ch) →L[ℂ] FinLp p (Roots o.ch)),
      IsGraded q o.nx.T G' e' ∧ o.V = 0 ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp p G' = (coordStep p hp o.ch).diag (matOp p G) W (matOp p G) := by
  sorry

end TransitiveOperators
