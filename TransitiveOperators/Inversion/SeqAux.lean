module

public import TransitiveOperators.SeqSpace.StepMiddle

/-!
# Functionals and the middle action on sequence-space steps

For a sequence-space step `E' ≅ E × M × E` with `J v = (v, 0, v)`:

* `SeqStep.retr f = f ∘ lst` has `retr f ∘ J = f`, vanishes on the middle and has norm at most
  `‖f‖` (`‖lst z‖ ≤ ‖z‖`); this is the retraction of §8 for the sequence-space towers;
* `SeqStep.midFun g = g ∘ mid` has norm at most `‖g‖` and vanishes on `J`;
* `‖(0, c, 0)‖ = ‖c‖`, and `1 + diag A W B = diag (1 + A) (1 + W) (1 + B)`.

For the middle action `midOp U` (`U` on lists `1` and `3`) the vectors of list `1`
(`midIn`) are invariant: `midOp U (midIn y) = midIn (U y)`, `midIn` is isometric and
`midOut = row 1` is a contractive left inverse; inverse powers intertwine accordingly.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

/-- Inverse powers intertwine with an intertwining map. -/
theorem inverse_pow_apply_of_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ι : E →L[ℂ] F) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsUnit A) (hB : IsUnit B) (h : ∀ y, B (ι y) = ι (A y)) (n : ℕ) (y : E) :
    (Ring.inverse B ^ n) (ι y) = ι ((Ring.inverse A ^ n) y) := by
  have h1 : ∀ y, Ring.inverse B (ι y) = ι (Ring.inverse A y) := by
    intro y
    have e : ι y = B (ι (Ring.inverse A y)) := by
      rw [h, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA, one_apply_eq_self]
    rw [e, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hB, one_apply_eq_self]
  induction n generalizing y with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, h1, ih, ← mul_apply_eq_comp, ← pow_succ]

namespace SeqStep

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {a w : ℝ} {E M E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {ny : E → ℝ}
  {ny' : E' → ℝ} (S : SeqStep p a w E M E' ny ny')

set_option linter.unusedSectionVars false

theorem norm_lst_le (z : E') : ‖S.lst z‖ ≤ ‖z‖ := by
  rw [S.norm_eq' z]
  simpa using abs_le_pcomb_left (p := p) ‖S.lst z‖ (w * ny (S.fst z - S.lst z)) ‖S.mid z‖

theorem norm_mid_le (z : E') : ‖S.mid z‖ ≤ ‖z‖ := by
  rw [S.norm_eq' z]
  simpa using abs_le_pcomb_right (p := p) ‖S.lst z‖ (w * ny (S.fst z - S.lst z)) ‖S.mid z‖

/-- The middle coordinate as a continuous linear map. -/
def midCL : E' →L[ℂ] M :=
  LinearMap.toContinuousLinearMap
    (LinearMap.fst ℂ M E ∘ₗ LinearMap.snd ℂ E (M × E) ∘ₗ S.equiv.toLinearMap)

theorem midCL_apply (z : E') : S.midCL z = S.mid z := rfl

/-- `retr f = f ∘ lst`. -/
def retr (f : E →L[ℂ] ℂ) : E' →L[ℂ] ℂ := f ∘L S.lstL

theorem retr_apply (f : E →L[ℂ] ℂ) (z : E') : S.retr f z = f (S.lst z) := rfl

theorem retr_Jlin (f : E →L[ℂ] ℂ) (v : E) : S.retr f (S.Jlin v) = f v := by
  rw [retr_apply, lst_Jlin]

theorem retr_tri_zero (f : E →L[ℂ] ℂ) (c : M) : S.retr f (S.tri 0 c 0) = 0 := by
  rw [retr_apply, lst_tri, map_zero]

theorem norm_retr_le (f : E →L[ℂ] ℂ) : ‖S.retr f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_lst_le z) (norm_nonneg _))

/-- `midFun g = g ∘ mid`. -/
def midFun (g : M →L[ℂ] ℂ) : E' →L[ℂ] ℂ := g ∘L S.midCL

theorem midFun_apply (g : M →L[ℂ] ℂ) (z : E') : S.midFun g z = g (S.mid z) := rfl

theorem midFun_Jlin (g : M →L[ℂ] ℂ) (v : E) : S.midFun g (S.Jlin v) = 0 := by
  rw [midFun_apply, mid_Jlin, map_zero]

theorem midFun_tri (g : M →L[ℂ] ℂ) (c : M) : S.midFun g (S.tri 0 c 0) = g c := by
  rw [midFun_apply, mid_tri]

theorem norm_midFun_le (g : M →L[ℂ] ℂ) : ‖S.midFun g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_mid_le z) (norm_nonneg _))

theorem norm_tri_zero_mid (hny : ny 0 = 0) (c : M) : ‖S.tri 0 c 0‖ = ‖c‖ := by
  rw [S.norm_tri, sub_zero, hny, mul_zero, norm_zero, pcomb_right, abs_norm]

theorem one_add_diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    1 + S.diag A W B = S.diag (1 + A) (1 + W) (1 + B) := by
  rw [← S.diag_add, diag_one]

theorem inverse_diag_pow {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) (k : ℕ) :
    Ring.inverse (S.diag A W B) ^ k =
      S.diag (Ring.inverse A ^ k) (Ring.inverse W ^ k) (Ring.inverse B ^ k) := by
  rw [(S.inverse_diag hA hW hB).2, diag_pow]

end SeqStep

section midOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {L : ℕ}

/-- Vectors placed on list `1` of `Fin 4 × Fin L`. -/
def placeOne : FinLp p (Fin L) →L[ℂ] FinLp p (Fin 4 × Fin L) :=
  (LinearIsometry.piLpExtendByZero p ℂ ℂ (slotList L 1)).toContinuousLinearMap

/-- Vectors of list `1` as vectors of the middle. -/
def midIn : FinLp p (Fin L) →L[ℂ] FinLp p (Fin (4 * L - 2 * d)) := midL p d ∘L placeOne p

/-- Row `1` of the middle. -/
def midOut : FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin L) := rowL p 1 ∘L extL p d L

variable {p d}

theorem placeOne_apply (y : FinLp p (Fin L)) (o : Fin 4) (s : Fin L) :
    placeOne p y (o, s) = if o = 1 then y s else 0 := by
  by_cases ho : o = 1
  · subst ho
    rw [ite_eq_left rfl]
    change LinearIsometry.piLpExtendByZero p ℂ ℂ (slotList L 1) y (slotList L 1 s) = y s
    simp [(slotList L 1).injective.extend_apply]
  · rw [ite_eq_right ho]
    refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ y
    rintro ⟨t, ht⟩
    rw [slotList_apply] at ht
    exact ho (congrArg Prod.fst ht).symm

theorem norm_placeOne (y : FinLp p (Fin L)) : ‖placeOne p y‖ = ‖y‖ :=
  LinearIsometry.norm_map _ y

variable (h : 2 * d ≤ L)
include h

theorem placeOne_supp (y : FinLp p (Fin L)) :
    ∀ i, i ∉ Set.range (midEmb d L) → placeOne p y i = 0 := by
  rintro ⟨o, s⟩ hi
  rw [placeOne_apply, ite_eq_right_iff]
  intro ho
  exact (hi (mem_range_midEmb_of_fst h (Or.inl ho))).elim

theorem norm_midIn (y : FinLp p (Fin L)) : ‖midIn p d y‖ = ‖y‖ := by
  change ‖midL p d (placeOne p y)‖ = _
  rw [norm_midL_of_supp (placeOne_supp h y), norm_placeOne]

theorem midOut_midIn (y : FinLp p (Fin L)) : midOut p d (midIn p d y) = y := by
  change rowL p 1 (extL p d L (midL p d (placeOne p y))) = y
  rw [extL_midL_of_supp (placeOne_supp h y)]
  ext s
  rw [rowL_apply, rowSlice_apply, placeOne_apply, ite_eq_left rfl]

omit h in
theorem norm_midOut_le (c : FinLp p (Fin (4 * L - 2 * d))) : ‖midOut p d c‖ ≤ ‖c‖ := by
  change ‖rowL p 1 (extL p d L c)‖ ≤ ‖c‖
  rw [← norm_extL (L := L) c]
  exact norm_comp_embedding_le (slotList L 1) _

theorem midOp_midIn (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) (y : FinLp p (Fin L)) :
    midOp p d U (midIn p d y) = midIn p d (U y) := by
  have hU : ∀ v, U v = toLp p ((matOpAlgEquiv p).symm U *ᵥ ofLp v) := fun v =>
    (congrArg (fun T => T v) ((matOpAlgEquiv p).apply_symm_apply U)).symm.trans
      (matOp_apply p _ v)
  change midOp p d U (midL p d (placeOne p y)) = midL p d (placeOne p (U y))
  rw [← midL_matOp_midMat h]
  congr 1
  ext ⟨o, s⟩
  rw [matOp_apply_apply, midMat_mulVec_apply, placeOne_apply]
  by_cases h1 : o = 1
  · subst h1
    have hrow : ofLp (placeOne p y) ∘ slotList L 1 = ofLp y := by
      funext t
      exact (placeOne_apply y 1 t).trans (ite_eq_left rfl)
    rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, hrow, hU y]
  · by_cases h3 : o = 3
    · subst h3
      have hrow : ofLp (placeOne p y) ∘ slotList L 3 = 0 := by
        funext t
        exact (placeOne_apply y 3 t).trans (ite_eq_right (by decide))
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide), hrow, mulVec_zero]
      rfl
    · rw [ite_eq_right (by tauto), ite_eq_right h1]

/-- Inverse powers of `1 + midOp U` on list `1`. -/
theorem inverse_one_add_midOp_pow_midIn (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L))
    (hU : IsUnit (1 + U)) (hV : IsUnit (1 + midOp p d U)) (n : ℕ) (y : FinLp p (Fin L)) :
    (Ring.inverse (1 + midOp p d U) ^ n) (midIn p d y) =
      midIn p d ((Ring.inverse (1 + U) ^ n) y) :=
  inverse_pow_apply_of_intertwine (midIn p d) hU hV (fun y => by
    rw [add_apply, add_apply, one_apply_eq_self, one_apply_eq_self, midOp_midIn h, map_add]) n y

/-- `midOp U` is nilpotent with `U`. -/
theorem isNilpotent_midOp {U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)} (hU : IsNilpotent U) :
    IsNilpotent (midOp p d U) := by
  obtain ⟨n, hn⟩ := hU
  refine ⟨n + 1, ?_⟩
  have h1 := norm_aeval_midOp_le h U (f := X ^ (n + 1)) (by simp)
  rw [map_pow, map_pow, aeval_X, aeval_X, pow_succ U n, hn, zero_mul, norm_zero] at h1
  exact norm_le_zero_iff.1 h1

end midOp

end TransitiveOperators
