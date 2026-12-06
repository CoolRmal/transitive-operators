module

public import TransitiveOperators.Polynomial.GradedShift

/-!
# The normal form of Lemma `graded` (§12)

The construction of Lemma `graded` for the standard shift `N` on `Fin d`, graded by
`D = diag (ωᵏ)`, `ω = e^{2πi/q}`, with `q ∣ d`. The coordinates are `Fin ((q + 1) (2 d))`: `q + 1`
interleaved *lists* of length `2 d`, place `j` being entry `j / (q + 1)` of list `j % (q + 1)`.
The first copy of `N` sits on the first `d` entries of list `0` (places `(q + 1) k`), the second on
the last `d` entries of list `q` (places `(q + 1) (d + k) + q`); all other places are roots
(`nfCh`).

With weights `A` equal to `1` on the steps inside the first copy, `-1` on those inside the second,
and `ε ≠ 0` on all other steps of the lists, signs `sgn = -1` on list `q` and `1` elsewhere, and
coupling weights `R` with `R (j + q + 1) = R j · A (j + 1) / A j`:

* `S = shiftBy (q + 1) (sgn · A) + τ · shiftBy 1 R` is strictly lower triangular with nonzero
  subdiagonal for `τ ≠ 0` (`shiftLike_nfS`), hence cyclic nilpotent;
* `Y = shiftBy (q + 1) A` commutes with `S` (`commute_nfS_nfY`), hence is a polynomial in `S`;
* `S` is graded by `rootDiag = diag (ωʲ)`, since both shifts raise the grade by `1`
  (`ω ^ (q + 1) = ω`), with cyclic vector `e₀` (`isGraded_nfS`); on the children
  `rootDiag = diag (D, W, D)` because `ω ^ ((q + 1) k) = ω ^ ((q + 1) (d + k) + q) = ωᵏ` for
  `q ∣ d` (`matOp_rootDiag_nf`);
* at `ε = 0`, the shifts `shiftBy (q + 1) w` with `w` supported on the steps of the copies are the
  block matrices `diag (a₀ N, 0, a₁ N)` (`matOp_shiftBy_nf`): this identifies the limits of `S`,
  `(S + Y) / 2` and `(S - Y) / 2` as `ε → 0`, `τ → 0` with `diag (N, 0, N)`, `diag (N, 0, 0)` and
  `diag (0, 0, N)`;
* from any vector with nonzero first copy, every vector of the second copy is reached, since the
  second copy lies after the first one (`nf_reach`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-! ### Places -/

/-- The number of coordinates of the normal form: `q + 1` interleaved lists of length `2 d`. -/
abbrev nfDim (q d : ℕ) : ℕ := (q + 1) * (2 * d)

theorem nf_mod_mul (q k : ℕ) : (q + 1) * k % (q + 1) = 0 := Nat.mul_mod_right _ _

theorem nf_div_mul (q k : ℕ) : (q + 1) * k / (q + 1) = k :=
  Nat.mul_div_cancel_left k (Nat.succ_pos q)

theorem nf_mod_mul_add (q k : ℕ) : ((q + 1) * k + q) % (q + 1) = q := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self q)]

theorem nf_div_mul_add (q k : ℕ) : ((q + 1) * k + q) / (q + 1) = k := by
  rw [Nat.mul_add_div (Nat.succ_pos q), Nat.div_eq_of_lt (Nat.lt_succ_self q), add_zero]

theorem nf_mul_pred (q : ℕ) {k : ℕ} (hk : 0 < k) : (q + 1) * k = (q + 1) * (k - 1) + (q + 1) := by
  rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ k from hk)]

theorem nf_lt_zero {q d k : ℕ} (hk : k < d) : (q + 1) * k < nfDim q d :=
  Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos q)

theorem nf_lt_one {q d k : ℕ} (hk : k < d) : (q + 1) * (d + k) + q < nfDim q d := by
  have h : (q + 1) * (d + k + 1) ≤ (q + 1) * (2 * d) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add_one] at h
  show (q + 1) * (d + k) + q < (q + 1) * (2 * d)
  omega

/-- The children map of the normal form: the first copy on the places `(q + 1) k` (the first `d`
entries of list `0`), the second copy on the places `(q + 1) (d + k) + q` (the last `d` entries
of list `q`). -/
def nfCh (q d : ℕ) (hq : 0 < q) : Fin d × Fin 2 ↪ Fin (nfDim q d) where
  toFun x := if (x.2 : ℕ) = 0 then ⟨(q + 1) * x.1, nf_lt_zero x.1.isLt⟩
    else ⟨(q + 1) * (d + x.1) + q, nf_lt_one x.1.isLt⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    have hv := congrArg Fin.val hij
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at hv
    · rw [Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) hv)]
    · have h : (q + 1) * (i : ℕ) % (q + 1) = ((q + 1) * (d + j) + q) % (q + 1) := by rw [hv]
      rw [nf_mod_mul, nf_mod_mul_add] at h
      omega
    · have h : ((q + 1) * (d + i) + q) % (q + 1) = (q + 1) * (j : ℕ) % (q + 1) := by rw [hv]
      rw [nf_mod_mul, nf_mod_mul_add] at h
      omega
    · have h : ((q + 1) * (d + i) + q) / (q + 1) = ((q + 1) * (d + j) + q) / (q + 1) := by
        rw [hv]
      rw [nf_div_mul_add, nf_div_mul_add] at h
      have hij' : (i : ℕ) = j := by omega
      rw [Fin.ext hij']

theorem nfCh_zero_val {q d : ℕ} (hq : 0 < q) (i : Fin d) :
    (nfCh q d hq (i, 0)).val = (q + 1) * i := rfl

theorem nfCh_one_val {q d : ℕ} (hq : 0 < q) (i : Fin d) :
    (nfCh q d hq (i, 1)).val = (q + 1) * (d + i) + q := rfl

/-- Place `1` is a root. -/
theorem nf_exists_root {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ∃ i, i ∉ Set.range (nfCh q d hq) := by
  have h1 : 1 < nfDim q d := by
    have : 2 ≤ 2 * d := by omega
    have := Nat.mul_le_mul_left (q + 1) this
    show 1 < (q + 1) * (2 * d)
    nlinarith
  refine ⟨⟨1, h1⟩, ?_⟩
  rintro ⟨⟨k, a⟩, hk⟩
  have hv := congrArg Fin.val hk
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
  · rw [nfCh_zero_val hq] at hv
    rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
    · rw [h0, mul_zero] at hv
      exact absurd hv (by simp)
    · have := Nat.le_mul_of_pos_right (q + 1) h0
      simp only at hv
      omega
  · rw [nfCh_one_val hq] at hv
    have := Nat.le_mul_of_pos_right (q + 1) (show 0 < d + k by omega)
    simp only at hv
    omega

/-! ### The weights -/

/-- The weights of the lists of `Y`: `1` on the steps inside the first copy, `-1` on the steps
inside the second copy, `ε` on all other steps. -/
def nfA (q d : ℕ) (ε : ℂ) (j : ℕ) : ℂ :=
  if j % (q + 1) = 0 ∧ j / (q + 1) + 1 < d then 1
  else if j % (q + 1) = q ∧ d ≤ j / (q + 1) then -1 else ε

/-- The signs of the lists: `-1` on list `q`, `1` on the other lists. -/
def nfSgn (q j : ℕ) : ℂ := if j % (q + 1) = q then -1 else 1

/-- The weights of the lists of `S`. -/
def nfσ (q d : ℕ) (ε : ℂ) (j : ℕ) : ℂ := nfSgn q j * nfA q d ε j

/-- The weights of the coupling, with `R (j + (q + 1)) = R j · A (j + 1) / A j`. -/
def nfR (q d : ℕ) (ε : ℂ) (j : ℕ) : ℂ :=
  ∏ m ∈ Finset.range (j / (q + 1)),
    nfA q d ε (j % (q + 1) + (q + 1) * m + 1) / nfA q d ε (j % (q + 1) + (q + 1) * m)

/-- The normal form `S = Σ_lists sgn · A + τ R`. -/
def nfS (q d : ℕ) (ε τ : ℂ) : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ :=
  shiftBy (q + 1) (nfσ q d ε) + τ • shiftBy 1 (nfR q d ε)

/-- `Y = Σ_lists A`. -/
def nfY (q d : ℕ) (ε : ℂ) : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ :=
  shiftBy (q + 1) (nfA q d ε)

variable {q d : ℕ}

theorem nfA_ne_zero {ε : ℂ} (hε : ε ≠ 0) (j : ℕ) : nfA q d ε j ≠ 0 := by
  unfold nfA
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.2 one_ne_zero
  · exact hε

theorem nfR_ne_zero {ε : ℂ} (hε : ε ≠ 0) (j : ℕ) : nfR q d ε j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => div_ne_zero (nfA_ne_zero hε _) (nfA_ne_zero hε _)

theorem nfR_add (ε : ℂ) (j : ℕ) :
    nfR q d ε (j + (q + 1)) = nfR q d ε j * (nfA q d ε (j + 1) / nfA q d ε j) := by
  unfold nfR
  rw [Nat.add_div_right j (Nat.succ_pos q), Nat.add_mod_right, Finset.prod_range_succ,
    Nat.mod_add_div]

theorem nfSgn_add (j : ℕ) : nfSgn q (j + (q + 1)) = nfSgn q j := by
  unfold nfSgn
  rw [Nat.add_mod_right]

theorem continuous_nfA (j : ℕ) : Continuous fun ε => nfA q d ε j := by
  unfold nfA
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

theorem continuous_nfσ (j : ℕ) : Continuous fun ε => nfσ q d ε j :=
  continuous_const.mul (continuous_nfA j)

/-- The steps inside the first copy have weight `1`. -/
theorem nfA_first {ε : ℂ} {k : ℕ} (hk : k + 1 < d) : nfA q d ε ((q + 1) * k) = 1 := by
  rw [nfA, nf_mod_mul, nf_div_mul, ite_eq_left ⟨rfl, hk⟩]

/-- The steps inside the second copy have weight `-1`. -/
theorem nfA_second (hq : 0 < q) {ε : ℂ} (k : ℕ) : nfA q d ε ((q + 1) * (d + k) + q) = -1 := by
  rw [nfA, nf_mod_mul_add, nf_div_mul_add, ite_eq_right (fun h => hq.ne' h.1),
    ite_eq_left ⟨rfl, Nat.le_add_right d k⟩]

theorem nfSgn_first (hq : 0 < q) (k : ℕ) : nfSgn q ((q + 1) * k) = 1 := by
  rw [nfSgn, nf_mod_mul, ite_eq_right (fun h => hq.ne' h.symm)]

theorem nfSgn_second (k : ℕ) : nfSgn q ((q + 1) * k + q) = -1 := by
  rw [nfSgn, nf_mod_mul_add, ite_eq_left rfl]

/-- At `ε = 0` the weights are supported on the steps of the copies. -/
theorem nfA_zero_support {j : ℕ} (h : nfA q d 0 j ≠ 0) :
    (j % (q + 1) = 0 ∧ j / (q + 1) + 1 < d) ∨ (j % (q + 1) = q ∧ d ≤ j / (q + 1)) := by
  unfold nfA at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

/-! ### The normal form -/

theorem shiftLike_nfS (hq : 0 < q) {ε τ : ℂ} (hε : ε ≠ 0) (hτ : τ ≠ 0) :
    ShiftLike (nfS q d ε τ) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [nfS, Matrix.add_apply, Matrix.smul_apply, shiftBy_apply, shiftBy_apply,
      ite_eq_right (show ¬ ((i : ℕ) = j + (q + 1)) by omega),
      ite_eq_right (show ¬ ((i : ℕ) = j + 1) by omega), smul_zero, add_zero]
  · rw [nfS, Matrix.add_apply, Matrix.smul_apply, shiftBy_apply, shiftBy_apply,
      ite_eq_right (show ¬ ((i : ℕ) = j + (q + 1)) by omega), ite_eq_left hij, zero_add,
      smul_eq_mul]
    exact mul_ne_zero hτ (nfR_ne_zero hε _)

theorem commute_nfS_nfY {ε : ℂ} (hε : ε ≠ 0) (τ : ℂ) : Commute (nfS q d ε τ) (nfY q d ε) := by
  rw [Commute, SemiconjBy, nfS, nfY, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    shiftBy_mul_shiftBy, shiftBy_mul_shiftBy, shiftBy_mul_shiftBy, shiftBy_mul_shiftBy,
    add_comm 1 (q + 1)]
  congr 1
  · exact shiftBy_congr fun j => by rw [nfσ, nfσ, nfSgn_add]; ring
  · congr 1
    exact shiftBy_congr fun j => by
      rw [nfR_add, mul_assoc, div_mul_cancel₀ _ (nfA_ne_zero hε j), mul_comm]

theorem rootDiag_mul_nfS (hq : 0 < q) (ε τ : ℂ) :
    rootDiag q (nfDim q d) * nfS q d ε τ = rootQ q • (nfS q d ε τ * rootDiag q (nfDim q d)) := by
  rw [nfS, mul_add, add_mul, mul_smul_comm, rootDiag_mul_shiftBy, rootDiag_mul_shiftBy, pow_one,
    pow_succ, rootQ_pow_self hq, one_mul, smul_mul_assoc, smul_add, smul_comm τ (rootQ q)]

theorem isGraded_nfS (hq : 0 < q) (hdq : q ∣ d) {ε τ : ℂ} (hε : ε ≠ 0) (hτ : τ ≠ 0) :
    IsGraded q (nfS q d ε τ) (rootDiag q (nfDim q d)) (e0 (nfDim q d)) :=
  isGraded_of_shiftLike hq (shiftLike_nfS hq hε hτ) (rootDiag_mul_nfS hq ε τ)
    (Dvd.dvd.mul_left (Dvd.dvd.mul_left hdq 2) (q + 1))

/-! ### Coordinates -/

section coordinates

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hq : 0 < q)

/-- **The block shifts.** A shift by `q + 1` places whose weights are supported on the steps of
the copies, constant on each copy, is the block matrix `diag (a₀ N, 0, a₁ N)`. -/
theorem matOp_shiftBy_nf (hd : 0 < d) (w : ℕ → ℂ) (a₀ a₁ : ℂ)
    (h0 : ∀ k, k + 1 < d → w ((q + 1) * k) = a₀)
    (h1 : ∀ k, k + 1 < d → w ((q + 1) * (d + k) + q) = a₁)
    (hz : ∀ j, w j ≠ 0 → (j % (q + 1) = 0 ∧ j / (q + 1) + 1 < d) ∨
      (j % (q + 1) = q ∧ d ≤ j / (q + 1))) :
    matOp p (shiftBy (q + 1) w : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ) =
      (coordStep p hp (nfCh q d hq)).diag (a₀ • matOp p (shiftMat d)) 0
        (a₁ • matOp p (shiftMat d)) := by
  refine ContinuousLinearMap.ext fun z => PiLp.ext ?_
  refine forall_coord (ch := nfCh q d hq) (fun i => ?_) (fun i => ?_) (fun r => ?_)
  · -- the first copy
    rw [OrdStep.diag_apply, coordStep_tri_apply_zero, _root_.smul_apply, PiLp.smul_apply,
      matOp_apply_apply, matOp_apply_apply, smul_eq_mul, shiftMat_eq_shiftBy]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [shiftBy_mulVec_of_lt _ _ _ (by rw [nfCh_zero_val hq, hi]; omega),
        shiftBy_mulVec_of_lt _ _ _ (by omega : (i : ℕ) < 1), mul_zero]
    · have hi' : (i : ℕ) - 1 < d := by omega
      rw [shiftBy_mulVec_of_eq (j := nfCh q d hq (⟨i - 1, hi'⟩, 0)) _ _ _
          (by rw [nfCh_zero_val hq, nfCh_zero_val hq, nf_mul_pred q hi]),
        shiftBy_mulVec_of_eq (j := ⟨i - 1, hi'⟩) _ _ _ (by simp only; omega), one_mul,
        nfCh_zero_val hq, h0 _ (by simp only; omega)]
      rfl
  · -- the second copy
    rw [OrdStep.diag_apply, coordStep_tri_apply_one, _root_.smul_apply, PiLp.smul_apply,
      matOp_apply_apply, matOp_apply_apply, smul_eq_mul, shiftMat_eq_shiftBy]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hj : (q + 1) * (d - 1) + q < nfDim q d := nf_lt_one (k := 0) hd |>.trans_le' (by
        have := Nat.mul_le_mul_left (q + 1) (show d - 1 ≤ d + 0 by omega)
        omega)
      rw [shiftBy_mulVec_of_eq (j := ⟨(q + 1) * (d - 1) + q, hj⟩) _ _ _
          (by rw [nfCh_one_val hq, hi, add_zero, nf_mul_pred q hd]; simp only; omega),
        shiftBy_mulVec_of_lt _ _ _ (by omega : (i : ℕ) < 1), mul_zero]
      have hw : w ((q + 1) * (d - 1) + q) = 0 := by
        by_contra hne
        rcases hz _ hne with ⟨h1', _⟩ | ⟨_, h2'⟩
        · rw [nf_mod_mul_add] at h1'
          omega
        · rw [nf_div_mul_add] at h2'
          omega
      simp only [hw, zero_mul]
    · have hi' : (i : ℕ) - 1 < d := by omega
      rw [shiftBy_mulVec_of_eq (j := nfCh q d hq (⟨i - 1, hi'⟩, 1)) _ _ _
          (by
            rw [nfCh_one_val hq, nfCh_one_val hq]
            simp only
            rw [show d + (i : ℕ) = (d + (i - 1)) + 1 by omega, mul_add_one]
            omega),
        shiftBy_mulVec_of_eq (j := ⟨i - 1, hi'⟩) _ _ _ (by simp only; omega), one_mul,
        nfCh_one_val hq, h1 _ (by simp only; omega)]
      rfl
  · -- the roots
    rw [OrdStep.diag_apply, coordStep_tri_apply_root, zero_apply, PiLp.zero_apply,
      matOp_apply_apply]
    by_cases hr : (r.1 : ℕ) < q + 1
    · exact shiftBy_mulVec_of_lt _ _ _ hr
    · have hj : (r.1 : ℕ) - (q + 1) < nfDim q d := by have := r.1.isLt; omega
      rw [shiftBy_mulVec_of_eq (j := ⟨(r.1 : ℕ) - (q + 1), hj⟩) _ _ _ (by simp only; omega)]
      have hdm := Nat.div_add_mod ((r.1 : ℕ) - (q + 1)) (q + 1)
      have hw : w ((r.1 : ℕ) - (q + 1)) = 0 := by
        by_contra hne
        rcases hz _ hne with ⟨hm, hdv⟩ | ⟨hm, hdv⟩
        · apply r.2
          refine ⟨(⟨((r.1 : ℕ) - (q + 1)) / (q + 1) + 1, hdv⟩, 0), Fin.ext ?_⟩
          rw [nfCh_zero_val hq]
          simp only
          rw [hm, add_zero] at hdm
          rw [mul_add_one, hdm]
          omega
        · have hlt : ((r.1 : ℕ) - (q + 1)) / (q + 1) + 1 - d < d := by
            have h2 := r.1.isLt
            by_contra hcon
            have h3 : (q + 1) * (2 * d) ≤ (q + 1) * (((r.1 : ℕ) - (q + 1)) / (q + 1) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            rw [mul_add_one] at h3
            simp only [nfDim] at h2
            omega
          apply r.2
          refine ⟨(⟨((r.1 : ℕ) - (q + 1)) / (q + 1) + 1 - d, hlt⟩, 1), Fin.ext ?_⟩
          rw [nfCh_one_val hq]
          simp only
          rw [hm] at hdm
          rw [show d + (((r.1 : ℕ) - (q + 1)) / (q + 1) + 1 - d) =
            ((r.1 : ℕ) - (q + 1)) / (q + 1) + 1 by omega, mul_add_one]
          omega
      rw [hw, zero_mul]

/-- **The grading on the children.** `rootDiag = diag (D, W, D)` with `D = diag (ωᵏ)` on the old
coordinates and `W = diag (ωʲ)` on the roots, since `ω ^ ((q + 1) k) = ωᵏ` and
`ω ^ ((q + 1) (d + k) + q) = ωᵏ` for `q ∣ d`. -/
theorem matOp_rootDiag_nf (hdq : q ∣ d) :
    matOp p (rootDiag q (nfDim q d)) = (coordStep p hp (nfCh q d hq)).diag
      (matOp p (rootDiag q d))
      (matOp p (diagonal fun r : Roots (nfCh q d hq) => rootQ q ^ (r.1 : ℕ)))
      (matOp p (rootDiag q d)) := by
  have hωd : rootQ q ^ d = 1 := by
    obtain ⟨c, hc⟩ := hdq
    rw [hc, rootQ_pow_mul_self hq]
  refine ContinuousLinearMap.ext fun z => PiLp.ext ?_
  refine forall_coord (ch := nfCh q d hq) (fun i => ?_) (fun i => ?_) (fun r => ?_)
  · rw [OrdStep.diag_apply, coordStep_tri_apply_zero, matOp_apply_apply, matOp_apply_apply,
      rootDiag, rootDiag, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, nfCh_zero_val hq,
      rootQ_pow_succ_mul hq]
    rfl
  · rw [OrdStep.diag_apply, coordStep_tri_apply_one, matOp_apply_apply, matOp_apply_apply,
      rootDiag, rootDiag, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, nfCh_one_val hq, pow_add,
      rootQ_pow_succ_mul hq, rootQ_pow_self hq, mul_one, pow_add, hωd, one_mul]
    rfl
  · rw [OrdStep.diag_apply, coordStep_tri_apply_root, matOp_apply_apply, matOp_apply_apply,
      rootDiag, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    rfl

/-- **The limit of `S`.** At `ε = τ = 0`, `S = diag (N, 0, N)`. -/
theorem matOp_nfS_zero (hd : 0 < d) :
    matOp p (nfS q d 0 0) = (coordStep p hp (nfCh q d hq)).diag (matOp p (shiftMat d)) 0
      (matOp p (shiftMat d)) := by
  rw [nfS, zero_smul, add_zero, matOp_shiftBy_nf p hp hq hd (nfσ q d 0) 1 1
    (fun k hk => by rw [nfσ, nfSgn_first hq, nfA_first hk, one_mul])
    (fun k _ => by rw [nfσ, nfSgn_second, nfA_second hq, neg_one_mul, neg_neg])
    (fun j hj => nfA_zero_support
      (right_ne_zero_of_mul (show nfSgn q j * nfA q d 0 j ≠ 0 from hj))), one_smul]

/-- **The limit of `Y`.** At `ε = 0`, `Y = diag (N, 0, -N)`. -/
theorem matOp_nfY_zero (hd : 0 < d) :
    matOp p (nfY q d 0) = (coordStep p hp (nfCh q d hq)).diag (matOp p (shiftMat d)) 0
      ((-1 : ℂ) • matOp p (shiftMat d)) := by
  rw [nfY, matOp_shiftBy_nf p hp hq hd (nfA q d 0) 1 (-1) (fun k hk => nfA_first hk)
    (fun k _ => nfA_second hq k) (fun j hj => nfA_zero_support hj), one_smul]

/-- At `ε = τ = 0`, `(S + Y) / 2 = diag (N, 0, 0)`. -/
theorem matOp_nf_add_zero (hd : 0 < d) :
    matOp p ((1 / 2 : ℂ) • (nfS q d 0 0 + nfY q d 0)) =
      (coordStep p hp (nfCh q d hq)).diag (matOp p (shiftMat d)) 0 (matOp p 0) := by
  rw [matOp_smul, matOp_add, matOp_nfS_zero p hp hq hd, matOp_nfY_zero p hp hq hd,
    OrdStep.diag_add, OrdStep.diag_smul, matOp_zero]
  congr 1 <;> module

/-- At `ε = τ = 0`, `(S - Y) / 2 = diag (0, 0, N)`. -/
theorem matOp_nf_sub_zero (hd : 0 < d) :
    matOp p ((1 / 2 : ℂ) • (nfS q d 0 0 - nfY q d 0)) =
      (coordStep p hp (nfCh q d hq)).diag (matOp p 0) 0 (matOp p (shiftMat d)) := by
  rw [matOp_smul, matOp_sub, matOp_nfS_zero p hp hq hd, matOp_nfY_zero p hp hq hd,
    OrdStep.diag_sub, OrdStep.diag_smul, matOp_zero]
  congr 1 <;> module

/-- **Reachability.** From any vector with nonzero first copy, every vector of the second copy is
reached by a polynomial without constant term in a shift-like matrix: the first nonzero
coordinate comes before the second copy. -/
theorem nf_reach {S : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ} (hS : ShiftLike S)
    (z : FinLp p (Fin (nfDim q d))) (hz : (coordStep p hp (nfCh q d hq)).fst z ≠ 0)
    (w : FinLp p (Fin d)) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval (matOp p S) f z = (coordStep p hp (nfCh q d hq)).tri 0 0 w := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin d, z (nfCh q d hq (k, 0)) ≠ 0 := by
    by_contra hcon
    refine hz (PiLp.ext fun k => ?_)
    rw [coordStep_fst, PiLp.zero_apply]
    by_contra hk
    exact hcon ⟨k, hk⟩
  -- the first nonzero coordinate of `z`
  have hex : ∃ a, ∃ h : a < nfDim q d, z ⟨a, h⟩ ≠ 0 := ⟨_, (nfCh q d hq (k, 0)).isLt, hk⟩
  have ha_le : Nat.find hex ≤ (q + 1) * k := Nat.find_min' hex ⟨_, hk⟩
  obtain ⟨haM, ha⟩ := Nat.find_spec hex
  have hlt : ∀ j : Fin (nfDim q d), (j : ℕ) < Nat.find hex → z j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hex hj ⟨j.isLt, hne⟩
  have heq : ∀ j : Fin (nfDim q d), (j : ℕ) = Nat.find hex → z j ≠ 0 := fun j hj => by
    have hj' : j = ⟨Nat.find hex, haM⟩ := Fin.ext hj
    rw [hj']
    exact ha
  -- the target vanishes up to that coordinate
  have hv : ∀ j : Fin (nfDim q d), (j : ℕ) ≤ Nat.find hex →
      ((coordStep p hp (nfCh q d hq)).tri 0 0 w) j = 0 := by
    refine forall_coord (ch := nfCh q d hq) (fun i _ => ?_) (fun i hi => ?_) (fun r _ => ?_)
    · rw [coordStep_tri_apply_zero, PiLp.zero_apply]
    · exfalso
      rw [nfCh_one_val hq] at hi
      have := Nat.mul_lt_mul_of_pos_left (show (k : ℕ) < d + i by omega) (show 0 < q + 1 by omega)
      omega
    · rw [coordStep_tri_apply_root, PiLp.zero_apply]
  obtain ⟨f, hf0, hf⟩ := hS.exists_poly hlt heq _ hv
  refine ⟨f, hf0, PiLp.ext fun j => ?_⟩
  rw [aeval_matOp, matOp_apply_apply, hf]

end coordinates

end TransitiveOperators
