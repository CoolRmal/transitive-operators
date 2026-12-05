module

public import TransitiveOperators.Matrix.Lemma2A
public import TransitiveOperators.Tower.Coord

/-!
# Lemma 2A in operator norm on finite `ℓ^p` spaces, with linear lifts

`matOp p A` is the matrix `A` acting on `ℓ^p(ι)`. Lemma 2A is topological (entrywise topology on
matrices); since all norms on a finite-dimensional space are equivalent, its neighbourhoods may be
taken to be operator-norm balls on `ℓ^p`. The manuscript also asserts that the lifts can be chosen
*linearly* in the pair `(P, Q)`, with operator-norm error proportional to `‖P‖ + ‖Q‖`: lift the
pairs `(tⁱ, 0)` and `(0, tʲ)` of a basis of the span of the powers of `t`, then extend linearly;
the error constant is absorbed by the equivalence of norms on that finite-dimensional span.
This is the form used by the construction of §7 (`SpecRecord.lift`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

section matOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix acting on `ℓ^p(ι)`. -/
def matOp (A : Matrix ι ι ℂ) : FinLp p ι →L[ℂ] FinLp p ι :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin p p A)

theorem matOp_apply (A : Matrix ι ι ℂ) (x : FinLp p ι) :
    matOp p A x = WithLp.toLp p (A *ᵥ x.ofLp) := by
  sorry

theorem matOp_one : matOp p (1 : Matrix ι ι ℂ) = 1 := by
  sorry

theorem matOp_mul (A B : Matrix ι ι ℂ) :
    matOp p (A * B) = matOp p A * matOp p B := by
  sorry

theorem matOp_add (A B : Matrix ι ι ℂ) :
    matOp p (A + B) = matOp p A + matOp p B := by
  sorry

theorem matOp_sub (A B : Matrix ι ι ℂ) :
    matOp p (A - B) = matOp p A - matOp p B := by
  sorry

theorem matOp_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    matOp p (c • A) = c • matOp p A := by
  sorry

theorem aeval_matOp (A : Matrix ι ι ℂ) (f : ℂ[X]) :
    aeval (matOp p A) f = matOp p (aeval A f) := by
  sorry

theorem continuous_matOp : Continuous (matOp p : Matrix ι ι ℂ → FinLp p ι →L[ℂ] FinLp p ι) := by
  sorry

theorem matOp_bijective :
    Function.Bijective (matOp p : Matrix ι ι ℂ → FinLp p ι →L[ℂ] FinLp p ι) := by
  sorry

/-- Reindexing a matrix conjugates its action by the coordinate permutation. -/
theorem matOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (x : FinLp p κ) :
    matOp p (Matrix.reindex e e A) x = LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e
      (matOp p A ((LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e).symm x)) := by
  sorry

theorem norm_matOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : ‖matOp p (Matrix.reindex e e A)‖ = ‖matOp p A‖ := by
  sorry

end matOp

/-- **Lemma 2A**, operator-norm form with linear lifts. -/
theorem lemma2A_op (p : ℝ≥0∞) [Fact (1 ≤ p)] {d L : ℕ} (h : 2 * d ≤ L)
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ)
    (hV₁ : IsNilpotent V₁) (hV₂ : IsNilpotent V₂) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ S : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ, IsCyclicNilpotent S ∧
      ‖matOp p S - matOp p (slotBlocks h t V₁ V₂)‖ ≤ θ ∧
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
        ‖matOp p (aeval S k) - matOp p (slotTarget h (aeval t f) (aeval t g))‖ ≤
          η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖)) ∧
      ∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        ∀ w : Fin d → ℂ, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = placeVec (slotLast h) w := by
  sorry

end TransitiveOperators
