module

public import TransitiveOperators.Polynomial.GradedDef

/-!
# Weighted shifts and the root-of-unity grading (§12, Lemma `graded`)

The matrices of the normal form of Lemma `graded` are sums of *weighted shifts*
`shiftBy k w : e_j ↦ w j • e_{j+k}` on `Fin M` (`w : ℕ → ℂ`). They compose like monomials
(`shiftBy_mul_shiftBy`), are strictly lower triangular for `k > 0`, and are twisted by `ωᵏ` by the
diagonal matrix `rootDiag q M = diag (ω ^ i)`, `ω = e^{2πi/q}` (`rootDiag_mul_shiftBy`): a shift by
`k` places raises the grade by `k`. The standard shift is `shiftBy 1 1`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

variable {M : ℕ}

/-- The weighted shift by `k` places: `e_j ↦ w j • e_{j+k}`. -/
def shiftBy (k : ℕ) (w : ℕ → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => if (i : ℕ) = j + k then w j else 0

theorem shiftBy_apply (k : ℕ) (w : ℕ → ℂ) (i j : Fin M) :
    (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) i j = if (i : ℕ) = j + k then w j else 0 :=
  rfl

theorem shiftMat_eq_shiftBy (m : ℕ) : shiftMat m = shiftBy 1 (fun _ => 1) :=
  rfl

theorem shiftBy_congr {k : ℕ} {w v : ℕ → ℂ} (h : ∀ j, w j = v j) :
    (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) = shiftBy k v := by
  rw [funext h]

theorem shiftBy_mul_shiftBy (k l : ℕ) (w v : ℕ → ℂ) :
    (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) * shiftBy l v =
      shiftBy (k + l) (fun j => w (j + l) * v j) := by
  ext i j
  rw [Matrix.mul_apply, shiftBy_apply]
  by_cases hj : (j : ℕ) + l < M
  · rw [Finset.sum_eq_single ⟨j + l, hj⟩]
    · show (if (i : ℕ) = j + l + k then w (j + l) else 0) *
          (if j + l = j + l then v j else 0) = _
      rw [ite_eq_left rfl]
      by_cases h : (i : ℕ) = j + (k + l)
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h, zero_mul]
    · intro m _ hm
      rw [shiftBy_apply, shiftBy_apply, ite_eq_right (fun h => hm (Fin.ext h)), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero, ite_eq_right (by have := i.isLt; omega)]
    intro m _
    rw [shiftBy_apply (M := M) l v m j, ite_eq_right (show ¬ ((m : ℕ) = j + l) by
      have := m.isLt; omega), mul_zero]

theorem shiftBy_add (k : ℕ) (w v : ℕ → ℂ) :
    (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) + shiftBy k v = shiftBy k (fun j => w j + v j) := by
  ext i j
  simp only [Matrix.add_apply, shiftBy_apply]
  split_ifs <;> simp

theorem shiftBy_sub (k : ℕ) (w v : ℕ → ℂ) :
    (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) - shiftBy k v = shiftBy k (fun j => w j - v j) := by
  ext i j
  simp only [Matrix.sub_apply, shiftBy_apply]
  split_ifs <;> simp

theorem smul_shiftBy (c : ℂ) (k : ℕ) (w : ℕ → ℂ) :
    c • (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) = shiftBy k (fun j => c * w j) := by
  ext i j
  simp only [Matrix.smul_apply, shiftBy_apply, smul_eq_mul]
  split_ifs <;> simp

theorem shiftBy_mulVec_of_eq (k : ℕ) (w : ℕ → ℂ) (x : Fin M → ℂ) {i j : Fin M}
    (hij : (i : ℕ) = j + k) : (shiftBy k w *ᵥ x) i = w j * x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [shiftBy_apply, ite_eq_left hij]
  · intro m _ hm
    rw [shiftBy_apply, ite_eq_right (fun h => hm (Fin.ext (by omega))), zero_mul]
  · simp

theorem shiftBy_mulVec_of_lt (k : ℕ) (w : ℕ → ℂ) (x : Fin M → ℂ) {i : Fin M}
    (hi : (i : ℕ) < k) : (shiftBy k w *ᵥ x) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun m _ => by rw [shiftBy_apply, ite_eq_right (by omega), zero_mul]

theorem strictLower_shiftBy {k : ℕ} (hk : 0 < k) (w : ℕ → ℂ) :
    StrictLower (shiftBy k w : Matrix (Fin M) (Fin M) ℂ) := fun i j hij => by
  rw [shiftBy_apply, ite_eq_right (by omega)]

theorem continuous_shiftBy {k : ℕ} {w : ℂ → ℕ → ℂ} (hw : ∀ j, Continuous fun ε => w ε j) :
    Continuous fun ε => (shiftBy k (w ε) : Matrix (Fin M) (Fin M) ℂ) :=
  continuous_matrix fun i j => by
    simp only [shiftBy_apply]
    split_ifs
    · exact hw j
    · exact continuous_const

/-! ### The root-of-unity grading -/

/-- The diagonal matrix `diag (ω ^ i)`, `ω = e^{2πi/q}`. -/
def rootDiag (q M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  diagonal fun i => rootQ q ^ (i : ℕ)

theorem rootQ_pow_self {q : ℕ} (hq : 0 < q) : rootQ q ^ q = 1 :=
  (isPrimitiveRoot_rootQ hq.ne').pow_eq_one

theorem norm_rootQ_pow {q : ℕ} (hq : 0 < q) (k : ℕ) : ‖rootQ q ^ k‖ = 1 := by
  rw [norm_pow, (isPrimitiveRoot_rootQ hq.ne').norm'_eq_one hq.ne', one_pow]

theorem rootQ_pow_mul_self {q : ℕ} (hq : 0 < q) (k : ℕ) : rootQ q ^ (q * k) = 1 := by
  rw [pow_mul, rootQ_pow_self hq, one_pow]

theorem rootQ_pow_succ_mul {q : ℕ} (hq : 0 < q) (k : ℕ) :
    rootQ q ^ ((q + 1) * k) = rootQ q ^ k := by
  rw [pow_mul, pow_succ, rootQ_pow_self hq, one_mul]

theorem rootDiag_pow {q : ℕ} (hq : 0 < q) : rootDiag q M ^ q = 1 := by
  have h : (fun i : Fin M => rootQ q ^ (i : ℕ)) ^ q = fun _ => 1 := funext fun i => by
    rw [Pi.pow_apply, ← pow_mul, mul_comm, rootQ_pow_mul_self hq]
  rw [rootDiag, Matrix.diagonal_pow, h, Matrix.diagonal_one]

theorem rootDiag_mulVec_e0 (q : ℕ) : rootDiag q M *ᵥ e0 M = e0 M := by
  ext i
  rw [rootDiag, Matrix.mulVec_diagonal, e0]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem rootDiag_mul_shiftBy (q k : ℕ) (w : ℕ → ℂ) :
    rootDiag q M * shiftBy k w = rootQ q ^ k • (shiftBy k w * rootDiag q M) := by
  ext i j
  rw [rootDiag, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, shiftBy_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h, pow_add]
    ring
  · simp

theorem norm_matOp_rootDiag_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℕ} (hq : 0 < q)
    (x : FinLp p (Fin M)) : ‖matOp p (rootDiag q M) x‖ = ‖x‖ :=
  norm_matOp_diagonal_apply p (fun _ => norm_rootQ_pow hq _) x

/-- A shift-like matrix graded by `rootDiag` is graded with cyclic vector `e₀`. -/
theorem isGraded_of_shiftLike {q : ℕ} (hq : 0 < q) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : ShiftLike S) (htw : rootDiag q M * S = rootQ q • (S * rootDiag q M)) (hqM : q ∣ M) :
    IsGraded q S (rootDiag q M) (e0 M) where
  pow_eq_one := rootDiag_pow hq
  twist := htw
  fixed := rootDiag_mulVec_e0 q
  cyclic := span_range_pow_mulVec_eq_top hS.exists_aeval_mulVec_e0
  dvd := by rw [Fintype.card_fin]; exact hqM

end TransitiveOperators
