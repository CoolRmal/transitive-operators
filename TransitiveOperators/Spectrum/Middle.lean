module

public import TransitiveOperators.Tower.CoordStep
public import TransitiveOperators.Matrix.Lemma2AOp

/-!
# The middle block of a step of §7, in coordinates

At step `m` of the construction of §7 the new level has the coordinates `Fin 4 × Fin L` of
Lemma 2A, numbered by `finProdFinEquiv : Fin 4 × Fin L ≃ Fin (4 * L)`. The children of a
coordinate `i` of the old level are its places in the first slot (list `0`) and in the last slot
(list `2`) (`slotCh`); the other coordinates are the new roots, i.e. the middle of the ordinary
step `coordStep p hp (slotCh h)`. Inside the middle, lists `1` and `3` are again the two outer
components of an ordinary step (`midStep`, children `midCh`), whose own middle is the rest of
lists `0` and `2`. The middle action is `midStep.diag U 0 U`: the path nilpotent `U` on lists `1`
and `3`, zero elsewhere.

* `OrdStep.norm_aeval_diag_zero_le`, `OrdStep.isUnit_algebraMap_sub_diag_zero`,
  `OrdStep.exists_norm_diag_zero_sub_smul_le`: polynomials, resolvents and approximate
  eigenvectors of `diag U 0 U` are controlled by those of `U`.
* `diag_matOp_midStep`: in the numbered coordinates, `diag P (midStep.diag A 0 B) Q` is the
  matrix with `P` on the first slot, `A` on list `1`, `Q` on the last slot and `B` on list `3`;
  in particular `diag t V t` is `slotBlocks h t U U` and `diag P 0 Q` is `slotTarget h P Q`.
* `reach_slotCh`: the reachability statement of Lemma 2A in the language of `OrdStep`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-! ### Middle actions `diag U 0 U` of an ordinary step -/

namespace OrdStep

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

theorem norm_tri_zero_zero_left (u : E) : ‖S.tri u 0 0‖ = ‖u‖ := by
  have ht := S.toReal_pos
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne', S.norm_tri_rpow, norm_zero,
    norm_zero, Real.zero_rpow ht.ne', add_zero, add_zero]

/-- Polynomials without constant term: `‖f(diag U 0 U)‖ ≤ ‖f(U)‖`. -/
theorem norm_aeval_diag_zero_le (U : E →L[ℂ] E) {f : ℂ[X]} (hf : f.coeff 0 = 0) :
    ‖aeval (S.diag U 0 U) f‖ ≤ ‖aeval U f‖ := by
  have h0 : aeval (0 : M →L[ℂ] M) f = 0 := by
    rw [← coeff_zero_eq_aeval_zero', hf, map_zero]
  rw [aeval_diag, h0]
  refine (S.norm_diag_le _ _ _).trans ?_
  rw [norm_zero, max_eq_right (norm_nonneg _), max_self]

theorem norm_diag_zero_le (U : E →L[ℂ] E) : ‖S.diag U 0 U‖ ≤ ‖U‖ := by
  have := S.norm_aeval_diag_zero_le U (f := X) (by simp)
  rwa [aeval_X, aeval_X] at this

/-- `Ring.inverse (w • 1) = w⁻¹ • 1` for `w ≠ 0`. -/
theorem inverse_algebraMap {A : Type*} [Ring A] [Algebra ℂ A] {w : ℂ} (hw : w ≠ 0) :
    IsUnit (algebraMap ℂ A w) ∧ Ring.inverse (algebraMap ℂ A w) = algebraMap ℂ A w⁻¹ := by
  have h1 : algebraMap ℂ A w * algebraMap ℂ A w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hw, map_one]
  have h2 : algebraMap ℂ A w⁻¹ * algebraMap ℂ A w = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  exact ⟨(⟨_, _, h1, h2⟩ : Aˣ).isUnit, Ring.inverse_unit (⟨_, _, h1, h2⟩ : Aˣ)⟩

theorem norm_algebraMap_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (w : ℂ) :
    ‖algebraMap ℂ (V →L[ℂ] V) w‖ ≤ ‖w‖ := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine (norm_smul_le _ _).trans ?_
  calc ‖w‖ * ‖(1 : V →L[ℂ] V)‖ ≤ ‖w‖ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ = ‖w‖ := mul_one _

/-- Resolvents: `(w - diag U 0 U)⁻¹ = diag ((w - U)⁻¹) (w⁻¹) ((w - U)⁻¹)`. -/
theorem isUnit_algebraMap_sub_diag_zero (U : E →L[ℂ] E) {w : ℂ} (hw : w ≠ 0)
    (hU : IsUnit (algebraMap ℂ (E →L[ℂ] E) w - U)) :
    IsUnit (algebraMap ℂ (E' →L[ℂ] E') w - S.diag U 0 U) ∧
      ‖Ring.inverse (algebraMap ℂ (E' →L[ℂ] E') w - S.diag U 0 U)‖ ≤
        max ‖Ring.inverse (algebraMap ℂ (E →L[ℂ] E) w - U)‖ ‖w‖⁻¹ := by
  have hsplit : algebraMap ℂ (E' →L[ℂ] E') w - S.diag U 0 U =
      S.diag (algebraMap ℂ _ w - U) (algebraMap ℂ _ w - 0) (algebraMap ℂ _ w - U) := by
    rw [← S.diag_algebraMap, diag_sub]
  obtain ⟨hM, hMinv⟩ := inverse_algebraMap (A := M →L[ℂ] M) hw
  rw [sub_zero] at hsplit
  rw [hsplit]
  refine ⟨S.isUnit_diag hU hM hU, ?_⟩
  rw [S.inverse_diag hU hM hU, hMinv]
  refine (S.norm_diag_le _ _ _).trans (max_le (le_max_left _ _) (max_le ?_ (le_max_left _ _)))
  exact (norm_algebraMap_le _).trans (by rw [norm_inv]; exact le_max_right _ _)

/-- Approximate eigenvectors of `U` give approximate eigenvectors of `diag U 0 U`. -/
theorem exists_norm_diag_zero_sub_smul_le (U : E →L[ℂ] E) {μ : ℂ} {c : ℝ} {e : E}
    (he : ‖e‖ = 1) (hUe : ‖U e - μ • e‖ ≤ c) :
    ∃ x : E', ‖x‖ = 1 ∧ ‖S.diag U 0 U x - μ • x‖ ≤ c := by
  refine ⟨S.tri e 0 0, by rw [S.norm_tri_zero_zero_left, he], ?_⟩
  have hx : S.diag U 0 U (S.tri e 0 0) - μ • S.tri e 0 0 = S.tri (U e - μ • e) 0 0 := by
    rw [diag_tri, ← tri_smul, ← tri_sub]
    simp
  rw [hx, S.norm_tri_zero_zero_left]
  exact hUe

end OrdStep

/-! ### Coordinates of `coordStep` -/

section coordStep

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι')

theorem coordStep_tri_apply_zero (u : FinLp p ι) (c : FinLp p (Roots ch)) (v : FinLp p ι)
    (i : ι) : (coordStep p hp ch).tri u c v (ch (i, 0)) = u i := by
  rw [← coordStep_fst p hp ch, OrdStep.fst_tri]

theorem coordStep_tri_apply_one (u : FinLp p ι) (c : FinLp p (Roots ch)) (v : FinLp p ι)
    (i : ι) : (coordStep p hp ch).tri u c v (ch (i, 1)) = v i := by
  rw [← coordStep_lst p hp ch, OrdStep.lst_tri]

theorem coordStep_tri_apply_root (u : FinLp p ι) (c : FinLp p (Roots ch)) (v : FinLp p ι)
    (r : Roots ch) : (coordStep p hp ch).tri u c v r.1 = c r := by
  rw [← coordStep_mid p hp ch, OrdStep.mid_tri]

omit [Fact (1 ≤ p)] [DecidableEq ι] [Fintype ι'] in
variable {p ch} in
/-- Every coordinate of `ι'` is a first child, a second child or a root. -/
theorem forall_coord {P : ι' → Prop} (h0 : ∀ i, P (ch (i, 0))) (h1 : ∀ i, P (ch (i, 1)))
    (hr : ∀ r : Roots ch, P r.1) : ∀ i', P i' := by
  intro i'
  by_cases hi : i' ∈ Set.range ch
  · obtain ⟨⟨i, k⟩, rfl⟩ := hi
    fin_cases k
    · exact h0 i
    · exact h1 i
  · exact hr ⟨i', hi⟩

end coordStep

/-! ### Placed matrices and vectors -/

section place

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι)

theorem placeVec_apply_self (w : κ → ℂ) (k : κ) : placeVec f w (f k) = w k := by
  rw [placeVec, Finset.sum_eq_single k (fun b _ hb => ite_eq_right (f.injective.ne hb))
    (fun hk => (hk (Finset.mem_univ k)).elim), ite_eq_left rfl]

theorem placeVec_apply_of_notMem (w : κ → ℂ) {i : ι} (hi : i ∉ Set.range f) :
    placeVec f w i = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun h => (hi ⟨k, h⟩).elim

theorem placeMat_mulVec [Fintype ι] (A : Matrix κ κ ℂ) (y : ι → ℂ) :
    placeMat f A *ᵥ y = placeVec f (A *ᵥ (y ∘ f)) := by
  ext i
  simp only [mulVec, dotProduct, placeMat, placeVec, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (f l)]
    · simp [hk]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ => ?_
    simp [hk]

end place

/-! ### `matOp` and reindexing -/

section matOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

theorem matOp_apply_apply (A : Matrix ι ι ℂ) (x : FinLp p ι) (i : ι) :
    matOp p A x i = (A *ᵥ x.ofLp) i := by
  rw [matOp_apply]

omit [DecidableEq ι] in
theorem matOp_reindex_apply (e : ι ≃ κ) (A : Matrix ι ι ℂ) (x : FinLp p κ) (k : κ) :
    matOp p (reindex e e A) x k = (A *ᵥ fun i => x (e i)) (e.symm k) := by
  rw [matOp_apply_apply, reindex_apply, submatrix_mulVec_equiv]
  rfl

theorem matOp_zero : matOp p (0 : Matrix ι ι ℂ) = 0 := by
  rw [← sub_self (0 : Matrix ι ι ℂ), matOp_sub, sub_self]

theorem matOp_pow (A : Matrix ι ι ℂ) (n : ℕ) : matOp p (A ^ n) = matOp p A ^ n := by
  have h := aeval_matOp p A (X ^ n)
  rw [aeval_X_pow, aeval_X_pow] at h
  exact h.symm

theorem isNilpotent_matOp_iff (A : Matrix ι ι ℂ) : IsNilpotent (matOp p A) ↔ IsNilpotent A := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (matOp_bijective p).1 ?_⟩
    rw [matOp_pow, hn, matOp_zero]
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← matOp_pow, hn, matOp_zero]⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem reindex_sub (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    reindex e e (A - B) = reindex e e A - reindex e e B := by
  ext
  simp

theorem isNilpotent_reindex (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : IsNilpotent A) :
    IsNilpotent (reindex e e A) := by
  have h := hA.map (reindexAlgEquiv ℂ ℂ e)
  simpa using h

end matOp

/-! ### The slots of a step of §7 -/

section slots

variable {d L : ℕ} (h : 2 * d ≤ L)

theorem slotFirst_fst (i : Fin d) : (slotFirst h i).1 = 0 := rfl

theorem slotLast_fst (i : Fin d) : (slotLast h i).1 = 2 := rfl

theorem slotList_fst (k : Fin 4) (j : Fin L) : (slotList L k j).1 = k := rfl

/-- A place outside list `a` is not in the range of an embedding into list `a`. -/
theorem notMem_range_of_fst_ne {κ : Type*} {f : κ ↪ Fin 4 × Fin L} {a : Fin 4}
    (hf : ∀ k, (f k).1 = a) {x : Fin 4 × Fin L} (hx : x.1 ≠ a) : x ∉ Set.range f := by
  rintro ⟨k, rfl⟩
  exact hx (hf k)

/-- The children of a coordinate of the old level: its places in the first slot and in the last
slot, numbered by `finProdFinEquiv`. -/
def slotCh : Fin d × Fin 2 ↪ Fin (4 * L) where
  toFun x := finProdFinEquiv (if x.2 = 0 then slotFirst h x.1 else slotLast h x.1)
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hij
    have hij' := finProdFinEquiv.injective hij
    fin_cases k <;> fin_cases l <;> simp [slotFirst, slotLast, Fin.ext_iff] at hij' ⊢ <;> omega

theorem slotCh_zero (i : Fin d) : slotCh h (i, 0) = finProdFinEquiv (slotFirst h i) := rfl

theorem slotCh_one (i : Fin d) : slotCh h (i, 1) = finProdFinEquiv (slotLast h i) := rfl

theorem symm_slotCh_zero (i : Fin d) : finProdFinEquiv.symm (slotCh h (i, 0)) = slotFirst h i :=
  Equiv.symm_apply_apply _ _

theorem symm_slotCh_one (i : Fin d) : finProdFinEquiv.symm (slotCh h (i, 1)) = slotLast h i :=
  Equiv.symm_apply_apply _ _

/-- The places of lists `1` and `3` are new roots. -/
theorem list_notMem_range_slotCh {k : Fin 4} (hk : k = 1 ∨ k = 3) (j : Fin L) :
    finProdFinEquiv (k, j) ∉ Set.range (slotCh h) := by
  rintro ⟨⟨i, l⟩, hil⟩
  have h' := congrArg Prod.fst (finProdFinEquiv.injective hil)
  fin_cases l <;> rcases hk with rfl | rfl <;> simp [slotFirst, slotLast] at h'

/-- A root of the step whose place is in the first or the last slot is impossible. -/
theorem symm_root_notMem_slotFirst (r : Roots (slotCh h)) :
    finProdFinEquiv.symm r.1 ∉ Set.range (slotFirst h) := by
  rintro ⟨i, hi⟩
  exact r.2 ⟨(i, 0), by rw [slotCh_zero, hi, Equiv.apply_symm_apply]⟩

theorem symm_root_notMem_slotLast (r : Roots (slotCh h)) :
    finProdFinEquiv.symm r.1 ∉ Set.range (slotLast h) := by
  rintro ⟨i, hi⟩
  exact r.2 ⟨(i, 1), by rw [slotCh_one, hi, Equiv.apply_symm_apply]⟩

/-- Inside the middle, lists `1` and `3` are the two outer components of an ordinary step. -/
def midCh : Fin L × Fin 2 ↪ Roots (slotCh h) where
  toFun x := ⟨finProdFinEquiv (if x.2 = 0 then 1 else 3, x.1),
    list_notMem_range_slotCh h (by split_ifs <;> simp) x.1⟩
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hij
    have hij' := finProdFinEquiv.injective (congrArg Subtype.val hij)
    fin_cases k <;> fin_cases l <;> simp_all

theorem midCh_zero_val (j : Fin L) : (midCh h (j, 0)).1 = finProdFinEquiv (1, j) := rfl

theorem midCh_one_val (j : Fin L) : (midCh h (j, 1)).1 = finProdFinEquiv (3, j) := rfl

theorem symm_root_notMem_list (r : Roots (midCh h)) {k : Fin 4} (hk : k = 1 ∨ k = 3) :
    finProdFinEquiv.symm r.1.1 ∉ Set.range (slotList L k) := by
  rintro ⟨j, hj⟩
  rcases hk with rfl | rfl
  · exact r.2 ⟨(j, 0), Subtype.ext ((Equiv.eq_symm_apply _).1 hj)⟩
  · exact r.2 ⟨(j, 1), Subtype.ext ((Equiv.eq_symm_apply _).1 hj)⟩

end slots

/-! ### The action of a step of §7 in the numbered coordinates -/

section identities

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {d L : ℕ} (h : 2 * d ≤ L)

/-- The middle of the step as an ordinary step: list `1`, the rest of lists `0` and `2`, list
`3`. -/
abbrev midStep :
    OrdStep p (FinLp p (Fin L)) (FinLp p (Roots (midCh h))) (FinLp p (Roots (slotCh h))) :=
  coordStep p hp (midCh h)

/-- `P` on the first slot, `A` on list `1`, `Q` on the last slot, `B` on list `3`. -/
def slotMat (P Q : Matrix (Fin d) (Fin d) ℂ) (A B : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ :=
  placeMat (slotFirst h) P + placeMat (slotList L 1) A + placeMat (slotLast h) Q +
    placeMat (slotList L 3) B

theorem slotMat_mulVec (P Q : Matrix (Fin d) (Fin d) ℂ) (A B : Matrix (Fin L) (Fin L) ℂ)
    (y : Fin 4 × Fin L → ℂ) :
    slotMat h P Q A B *ᵥ y = placeVec (slotFirst h) (P *ᵥ (y ∘ slotFirst h)) +
      placeVec (slotList L 1) (A *ᵥ (y ∘ slotList L 1)) +
      placeVec (slotLast h) (Q *ᵥ (y ∘ slotLast h)) +
      placeVec (slotList L 3) (B *ᵥ (y ∘ slotList L 3)) := by
  simp only [slotMat, add_mulVec, placeMat_mulVec]

theorem slotMat_eq_slotBlocks (t : Matrix (Fin d) (Fin d) ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    slotMat h t t U U = slotBlocks h t U U := rfl

theorem slotMat_zero_eq_slotTarget (P Q : Matrix (Fin d) (Fin d) ℂ) :
    slotMat h P Q 0 0 = slotTarget h P Q := by
  simp [slotMat, slotTarget, placeMat_zero]

/-- In the numbered coordinates, `diag P (midStep.diag A 0 B) Q` is `slotMat h P Q A B`. -/
theorem diag_matOp_midStep (P Q : Matrix (Fin d) (Fin d) ℂ) (A B : Matrix (Fin L) (Fin L) ℂ) :
    (coordStep p hp (slotCh h)).diag (matOp p P)
        ((midStep p hp h).diag (matOp p A) 0 (matOp p B)) (matOp p Q) =
      matOp p (reindex finProdFinEquiv finProdFinEquiv (slotMat h P Q A B)) := by
  refine ContinuousLinearMap.ext fun z => PiLp.ext ?_
  have hfst : ((coordStep p hp (slotCh h)).fst z).ofLp =
      (fun x => z (finProdFinEquiv x)) ∘ slotFirst h :=
    funext fun j => coordStep_fst p hp _ z j
  have hlst : ((coordStep p hp (slotCh h)).lst z).ofLp =
      (fun x => z (finProdFinEquiv x)) ∘ slotLast h :=
    funext fun j => coordStep_lst p hp _ z j
  have hfst' : ((midStep p hp h).fst ((coordStep p hp (slotCh h)).mid z)).ofLp =
      (fun x => z (finProdFinEquiv x)) ∘ slotList L 1 := by
    funext j
    change (midStep p hp h).fst _ j = _
    rw [coordStep_fst, coordStep_mid]
    rfl
  have hlst' : ((midStep p hp h).lst ((coordStep p hp (slotCh h)).mid z)).ofLp =
      (fun x => z (finProdFinEquiv x)) ∘ slotList L 3 := by
    funext j
    change (midStep p hp h).lst _ j = _
    rw [coordStep_lst, coordStep_mid]
    rfl
  have h01 : ∀ x : Fin 4 × Fin L, x.1 = 0 → x ∉ Set.range (slotList L 1) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 1 j) (by rw [hx]; decide)
  have h02 : ∀ x : Fin 4 × Fin L, x.1 = 0 → x ∉ Set.range (slotLast h) := fun x hx =>
    notMem_range_of_fst_ne (slotLast_fst h) (by rw [hx]; decide)
  have h03 : ∀ x : Fin 4 × Fin L, x.1 = 0 → x ∉ Set.range (slotList L 3) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 3 j) (by rw [hx]; decide)
  have h20 : ∀ x : Fin 4 × Fin L, x.1 = 2 → x ∉ Set.range (slotFirst h) := fun x hx =>
    notMem_range_of_fst_ne (slotFirst_fst h) (by rw [hx]; decide)
  have h21 : ∀ x : Fin 4 × Fin L, x.1 = 2 → x ∉ Set.range (slotList L 1) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 1 j) (by rw [hx]; decide)
  have h23 : ∀ x : Fin 4 × Fin L, x.1 = 2 → x ∉ Set.range (slotList L 3) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 3 j) (by rw [hx]; decide)
  have h10 : ∀ x : Fin 4 × Fin L, x.1 = 1 → x ∉ Set.range (slotFirst h) := fun x hx =>
    notMem_range_of_fst_ne (slotFirst_fst h) (by rw [hx]; decide)
  have h12 : ∀ x : Fin 4 × Fin L, x.1 = 1 → x ∉ Set.range (slotLast h) := fun x hx =>
    notMem_range_of_fst_ne (slotLast_fst h) (by rw [hx]; decide)
  have h13 : ∀ x : Fin 4 × Fin L, x.1 = 1 → x ∉ Set.range (slotList L 3) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 3 j) (by rw [hx]; decide)
  have h30 : ∀ x : Fin 4 × Fin L, x.1 = 3 → x ∉ Set.range (slotFirst h) := fun x hx =>
    notMem_range_of_fst_ne (slotFirst_fst h) (by rw [hx]; decide)
  have h31 : ∀ x : Fin 4 × Fin L, x.1 = 3 → x ∉ Set.range (slotList L 1) := fun x hx =>
    notMem_range_of_fst_ne (fun j => slotList_fst 1 j) (by rw [hx]; decide)
  have h32 : ∀ x : Fin 4 × Fin L, x.1 = 3 → x ∉ Set.range (slotLast h) := fun x hx =>
    notMem_range_of_fst_ne (slotLast_fst h) (by rw [hx]; decide)
  refine forall_coord (ch := slotCh h) (fun i => ?_) (fun i => ?_) (fun r => ?_)
  · rw [OrdStep.diag_apply, coordStep_tri_apply_zero, matOp_reindex_apply, symm_slotCh_zero,
      slotMat_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (h01 _ rfl), placeVec_apply_of_notMem _ _ (h02 _ rfl),
      placeVec_apply_of_notMem _ _ (h03 _ rfl), matOp_apply_apply, hfst]
    simp
  · rw [OrdStep.diag_apply, coordStep_tri_apply_one, matOp_reindex_apply, symm_slotCh_one,
      slotMat_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (h20 _ rfl), placeVec_apply_of_notMem _ _ (h21 _ rfl),
      placeVec_apply_of_notMem _ _ (h23 _ rfl), matOp_apply_apply, hlst]
    simp
  revert r
  refine forall_coord (ch := midCh h) (fun j => ?_) (fun j => ?_) (fun r => ?_)
  · rw [OrdStep.diag_apply, coordStep_tri_apply_root, OrdStep.diag_apply,
      coordStep_tri_apply_zero, matOp_reindex_apply, midCh_zero_val, Equiv.symm_apply_apply,
      slotMat_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      show ((1 : Fin 4), j) = slotList L 1 j from rfl, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (h10 _ rfl), placeVec_apply_of_notMem _ _ (h12 _ rfl),
      placeVec_apply_of_notMem _ _ (h13 _ rfl), matOp_apply_apply, hfst']
    simp
  · rw [OrdStep.diag_apply, coordStep_tri_apply_root, OrdStep.diag_apply,
      coordStep_tri_apply_one, matOp_reindex_apply, midCh_one_val, Equiv.symm_apply_apply,
      slotMat_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      show ((3 : Fin 4), j) = slotList L 3 j from rfl, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (h30 _ rfl), placeVec_apply_of_notMem _ _ (h31 _ rfl),
      placeVec_apply_of_notMem _ _ (h32 _ rfl), matOp_apply_apply, hlst']
    simp
  · rw [OrdStep.diag_apply, coordStep_tri_apply_root, OrdStep.diag_apply,
      coordStep_tri_apply_root, matOp_reindex_apply, slotMat_mulVec, Pi.add_apply,
      Pi.add_apply, Pi.add_apply,
      placeVec_apply_of_notMem _ _ (symm_root_notMem_slotFirst h r.1),
      placeVec_apply_of_notMem _ _ (symm_root_notMem_list h r (Or.inl rfl)),
      placeVec_apply_of_notMem _ _ (symm_root_notMem_slotLast h r.1),
      placeVec_apply_of_notMem _ _ (symm_root_notMem_list h r (Or.inr rfl))]
    simp

/-- `diag t V t` with the middle action `V = midStep.diag U 0 U` is the block matrix
`slotBlocks h t U U` of Lemma 2A. -/
theorem diag_matOp_slotBlocks (t : Matrix (Fin d) (Fin d) ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    (coordStep p hp (slotCh h)).diag (matOp p t)
        ((midStep p hp h).diag (matOp p U) 0 (matOp p U)) (matOp p t) =
      matOp p (reindex finProdFinEquiv finProdFinEquiv (slotBlocks h t U U)) :=
  diag_matOp_midStep p hp h t t U U

/-- `diag P 0 Q` is the target `slotTarget h P Q` of the lifts of Lemma 2A. -/
theorem diag_matOp_zero (P Q : Matrix (Fin d) (Fin d) ℂ) :
    (coordStep p hp (slotCh h)).diag (matOp p P) 0 (matOp p Q) =
      matOp p (reindex finProdFinEquiv finProdFinEquiv (slotTarget h P Q)) := by
  have h' := diag_matOp_midStep p hp h P Q 0 0
  rwa [matOp_zero, OrdStep.diag_zero, slotMat_zero_eq_slotTarget] at h'

/-- The reachability statement of Lemma 2A in the language of `OrdStep`: from a vector with
nonzero first slot, every vector of the last slot is reached. -/
theorem reach_slotCh {S : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ}
    (hS : ∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) → ∀ w : Fin d → ℂ,
      ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = placeVec (slotLast h) w)
    (z : FinLp p (Fin (4 * L))) (hz : (coordStep p hp (slotCh h)).fst z ≠ 0)
    (w : FinLp p (Fin d)) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval (matOp p (reindex finProdFinEquiv finProdFinEquiv S)) f z =
        (coordStep p hp (slotCh h)).tri 0 0 w := by
  have hz' : ∃ j, z (finProdFinEquiv (slotFirst h j)) ≠ 0 := by
    by_contra hcon
    refine hz (PiLp.ext fun j => ?_)
    rw [coordStep_fst, PiLp.zero_apply]
    by_contra hj
    exact hcon ⟨j, hj⟩
  obtain ⟨f, hf0, hf⟩ := hS (fun x => z (finProdFinEquiv x)) hz' w.ofLp
  refine ⟨f, hf0, ?_⟩
  rw [aeval_matOp, aeval_reindex]
  refine PiLp.ext (forall_coord (ch := slotCh h) (fun i => ?_) (fun i => ?_) (fun r => ?_))
  · rw [matOp_reindex_apply, hf, coordStep_tri_apply_zero, symm_slotCh_zero,
      placeVec_apply_of_notMem _ _
        (notMem_range_of_fst_ne (slotLast_fst h) (by rw [slotFirst_fst]; decide))]
    rfl
  · rw [matOp_reindex_apply, hf, coordStep_tri_apply_one, symm_slotCh_one, placeVec_apply_self]
  · rw [matOp_reindex_apply, hf, coordStep_tri_apply_root,
      placeVec_apply_of_notMem _ _ (symm_root_notMem_slotLast h r)]
    rfl

/-- Every step of §7 creates new roots. -/
theorem exists_notMem_range_slotCh (hL : 0 < L) : ∃ i, i ∉ Set.range (slotCh h) :=
  ⟨finProdFinEquiv (1, ⟨0, hL⟩), list_notMem_range_slotCh h (Or.inl rfl) _⟩

end identities

end TransitiveOperators
