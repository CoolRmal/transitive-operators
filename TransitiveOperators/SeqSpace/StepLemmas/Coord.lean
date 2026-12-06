module

public import TransitiveOperators.SeqSpace.Tower
public import TransitiveOperators.SeqSpace.Embedding

/-!
# Block coordinates for the coordinate step of the sequence-space recursion

Auxiliary constructions for `exists_seqCoordStep` (`SeqSpace/StepLemmas.lean`):

* `SeqCoord.blk`: the block equivalence `ℓ^p(Fin d) × ℓ^p(Fin e) × ℓ^p(Fin k) ≃ ℓ^p(Fin (d+e+k))`,
  `(x, y, c) ↦ (x, y, c)` written as one tuple (`Fin.append`), and `SeqCoord.norm_blk`: its norm
  is the `p`-combination `pcomb p ‖x‖ ‖y‖ ‖c‖`;
* `SeqCoord.diffEquiv`: the difference coordinates `(u, c, v) ↦ (v, w G (u - v), c)`;
* `SeqCoord.auxEquiv`: the auxiliary coordinates `(u, c, v) ↦ (s G u, s' G v, c)`;
* `SeqCoord.lvlEquiv`, `SeqCoord.auxCLE`: the resulting coordinates of the new level and its
  auxiliary automorphism `G'`;
* `SeqCoord.zeroExt_apply_dite`: the coordinates of extension by zero.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqCoord

variable (p : ℝ≥0∞)

/-- The block equivalence: `(x, y, c)` as one tuple of `ℓ^p(Fin (d + e + k))`. -/
def blk (d e k : ℕ) :
    (FinLp p (Fin d) × FinLp p (Fin e) × FinLp p (Fin k)) ≃ₗ[ℂ] FinLp p (Fin (d + e + k)) where
  toFun q := WithLp.toLp p
    (Fin.append (Fin.append (WithLp.ofLp q.1) (WithLp.ofLp q.2.1)) (WithLp.ofLp q.2.2))
  invFun z := (WithLp.toLp p fun i => z (Fin.castAdd k (Fin.castAdd e i)),
    WithLp.toLp p fun i => z (Fin.castAdd k (Fin.natAdd d i)),
    WithLp.toLp p fun i => z (Fin.natAdd (d + e) i))
  map_add' q q' := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp
    · simp
  map_smul' r q := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp
    · simp
  left_inv q := by
    obtain ⟨x, y, c⟩ := q
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> simp
  right_inv z := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp
    · simp

theorem blk_apply {d e k : ℕ} (x : FinLp p (Fin d)) (y : FinLp p (Fin e))
    (c : FinLp p (Fin k)) :
    blk p d e k (x, y, c) = WithLp.toLp p
      (Fin.append (Fin.append (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp c)) := rfl

variable {p}

/-- `pcomb ∞ a b c = max |a| (max |b| |c|)`. -/
theorem pcomb_top_eq (a b c : ℝ) : pcomb ⊤ a b c = max |a| (max |b| |c|) := by
  refine le_antisymm ?_ (max_le (abs_le_pcomb_left a b c) (max_le (abs_le_pcomb_mid a b c)
    (abs_le_pcomb_right a b c)))
  rw [pcomb, PiLp.norm_toLp]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i <;> simp [Real.norm_eq_abs]

/-- `‖x‖ ^ p = ∑ ‖x i‖ ^ p` for `p < ∞`. -/
theorem norm_rpow_toReal_eq_sum {ι : Type*} [Fintype ι] (hP : 0 < p.toReal) (x : FinLp p ι) :
    ‖x‖ ^ p.toReal = ∑ i, ‖x i‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hP, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => by positivity),
    one_div_mul_cancel hP.ne', Real.rpow_one]

/-- The norm of a block tuple is the `p`-combination of the norms of the blocks. -/
theorem norm_blk [Fact (1 ≤ p)] {d e k : ℕ} (x : FinLp p (Fin d)) (y : FinLp p (Fin e))
    (c : FinLp p (Fin k)) : ‖blk p d e k (x, y, c)‖ = pcomb p ‖x‖ ‖y‖ ‖c‖ := by
  rw [blk_apply]
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [pcomb_top_eq, abs_norm, abs_norm, abs_norm, PiLp.norm_toLp, ← PiLp.norm_ofLp x,
      ← PiLp.norm_ofLp y, ← PiLp.norm_ofLp c]
    set f := Fin.append (Fin.append (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp c)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
        (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)))
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simp only [f, Fin.append_left]
          exact (norm_le_pi_norm _ l).trans (le_max_left _ _)
        · simp only [f, Fin.append_left, Fin.append_right]
          exact (norm_le_pi_norm _ l).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simp only [f, Fin.append_right]
        exact (norm_le_pi_norm _ j).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h := norm_le_pi_norm f (Fin.castAdd k (Fin.castAdd e l))
      simpa only [f, Fin.append_left] using h
    · have h := norm_le_pi_norm f (Fin.castAdd k (Fin.natAdd d l))
      simpa only [f, Fin.append_left, Fin.append_right] using h
    · have h := norm_le_pi_norm f (Fin.natAdd (d + e) l)
      simpa only [f, Fin.append_right] using h
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [pcomb, PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP, Fin.sum_univ_three]
    congr 1
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, abs_norm, norm_rpow_toReal_eq_sum hP]

variable {d k : ℕ}

/-- The difference coordinates `(u, c, v) ↦ (v, w G (u - v), c)`. -/
def diffEquiv {w : ℝ} (hw : w ≠ 0) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    (FinLp p (Fin d) × FinLp p (Fin k) × FinLp p (Fin d)) ≃ₗ[ℂ]
      (FinLp p (Fin d) × FinLp p (Fin d) × FinLp p (Fin k)) where
  toFun q := (q.2.2, (w : ℂ) • G (q.1 - q.2.2), q.2.1)
  invFun q := (q.1 + (w : ℂ)⁻¹ • G.symm q.2.1, q.2.2, q.1)
  map_add' q q' := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm, map_add, smul_add]
  map_smul' r q := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, map_smul, RingHom.id_apply,
      smul_comm (w : ℂ) r]
  left_inv q := by
    obtain ⟨u, c, v⟩ := q
    change (v + (w : ℂ)⁻¹ • G.symm ((w : ℂ) • G (u - v)), c, v) = (u, c, v)
    rw [map_smul, ContinuousLinearEquiv.symm_apply_apply,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hw), add_sub_cancel]
  right_inv q := by
    obtain ⟨x, y, c⟩ := q
    change (x, (w : ℂ) • G (x + (w : ℂ)⁻¹ • G.symm y - x), c) = (x, y, c)
    rw [add_sub_cancel_left, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hw)]

/-- The auxiliary coordinates `(u, c, v) ↦ (s G u, s' G v, c)`. -/
def auxEquiv {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    (FinLp p (Fin d) × FinLp p (Fin k) × FinLp p (Fin d)) ≃ₗ[ℂ]
      (FinLp p (Fin d) × FinLp p (Fin d) × FinLp p (Fin k)) where
  toFun q := ((s : ℂ) • G q.1, (s' : ℂ) • G q.2.2, q.2.1)
  invFun q := ((s : ℂ)⁻¹ • G.symm q.1, q.2.2, (s' : ℂ)⁻¹ • G.symm q.2.1)
  map_add' q q' := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.fst_add, map_add, smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
  map_smul' r q := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.smul_fst, map_smul, RingHom.id_apply, smul_comm (s : ℂ) r]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
        smul_comm (s' : ℂ) r]
  left_inv q := by
    obtain ⟨u, c, v⟩ := q
    change ((s : ℂ)⁻¹ • G.symm ((s : ℂ) • G u), c, (s' : ℂ)⁻¹ • G.symm ((s' : ℂ) • G v)) =
      (u, c, v)
    rw [map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hs),
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hs')]
  right_inv q := by
    obtain ⟨x, y, c⟩ := q
    change ((s : ℂ) • G ((s : ℂ)⁻¹ • G.symm x), (s' : ℂ) • G ((s' : ℂ)⁻¹ • G.symm y), c) =
      (x, y, c)
    rw [map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hs),
      smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hs')]

variable (p)

/-- The coordinates `(u, c, v)` of the new level `ℓ^p(Fin (d + d + k))`. -/
def lvlEquiv {w : ℝ} (hw : w ≠ 0) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    FinLp p (Fin (d + d + k)) ≃ₗ[ℂ] (FinLp p (Fin d) × FinLp p (Fin k) × FinLp p (Fin d)) :=
  (blk p d d k).symm.trans (diffEquiv hw G).symm

/-- The auxiliary automorphism `G'` of the new level. -/
def auxCLE [Fact (1 ≤ p)] {w s s' : ℝ} (hw : w ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    FinLp p (Fin (d + d + k)) ≃L[ℂ] FinLp p (Fin (d + d + k)) :=
  (((lvlEquiv p hw G).trans (auxEquiv hs hs' G)).trans (blk p d d k)).toContinuousLinearEquiv

variable {p}

theorem lvlEquiv_symm_apply {w : ℝ} (hw : w ≠ 0) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d))
    (u : FinLp p (Fin d)) (c : FinLp p (Fin k)) (v : FinLp p (Fin d)) :
    (lvlEquiv p hw G).symm (u, c, v) = blk p d d k (v, (w : ℂ) • G (u - v), c) := rfl

theorem auxCLE_apply [Fact (1 ≤ p)] {w s s' : ℝ} (hw : w ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) (z : FinLp p (Fin (d + d + k))) :
    auxCLE p hw hs hs' G z = blk p d d k ((s : ℂ) • G (lvlEquiv p hw G z).1,
      (s' : ℂ) • G (lvlEquiv p hw G z).2.2, (lvlEquiv p hw G z).2.1) := rfl

/-- The coordinates of `zeroExt p x`. -/
theorem zeroExt_apply_dite {a b : ℕ} (x : FinLp p (Fin a)) (j : Fin b) :
    zeroExt p (b := b) x j = if hj : (j : ℕ) < a then x ⟨j, hj⟩ else 0 := by
  change (if h : (j : ℕ) < a then LinearMap.proj ⟨j, h⟩ else
    (0 : (Fin a → ℂ) →ₗ[ℂ] ℂ)) (WithLp.ofLp x) = _
  split_ifs <;> rfl

end SeqCoord

end TransitiveOperators
