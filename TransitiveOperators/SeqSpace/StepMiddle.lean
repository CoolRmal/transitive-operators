module

public import TransitiveOperators.SeqSpace.StepAux
public import TransitiveOperators.Spectrum.Middle
public import TransitiveOperators.Path.LpBlock
public import TransitiveOperators.Matrix.Lemma2ARange
public import TransitiveOperators.Spectrum.ConstructionStep

/-!
# The middle block of a sequence step and the coupling of Lemma 2A

Lemma 2A (`lemma2A_range`) lives on `ℓ^p(Fin 4 × Fin L)`: the first slot is the first `d` places
of list `0`, the last slot the last `d` places of list `2`. A sequence step `S` presents the next
level by coordinates `(u, c, v)`; here `u` is the first slot, `v` the last slot and the middle
`c ∈ ℓ^p(Fin (4 L - 2 d))` collects the other places (`midEmb`: list `1`, list `3`, the rest of
list `0`, the rest of list `2`). This gives a fixed linear isomorphism
`Ψ : ℓ^p(Fin 4 × Fin L) ≃ E'` (`slotEquiv` followed by the coordinates of `S`), for every `p`,
also `p = ∞` (the ordinary steps of `Spectrum/Middle.lean` need `p < ∞`).

* `midOp U`: the middle action, `U` on lists `1` and `3` and `0` on the other places of the
  middle. It is a block operator on the rows of `Fin 4 × Fin L`, which gives its norm, its
  polynomial values, its resolvents and its approximate eigenvectors from those of `U`
  (`norm_midOp_le`, `norm_aeval_midOp_le`, `isUnit_sub_midOp`, `exists_norm_midOp_sub_smul_le`).
* `Ψ` carries `slotBlocks t U U` to `S.diag t (midOp U) t` and `slotTarget P Q` to
  `S.diag P 0 Q`; hence the nilpotent of Lemma 2A, transported by `Ψ`, is close to
  `S.diag t (midOp U) t` in both norms, and its lift and range conditions become those of
  `exists_liftField` and `exists_newField` (`exists_seqCoupling`).
* `exists_seqMiddle`: the path lemma (`exists_pathNilpotent`, any `p`) on `Fin L`,
  `L ≥ 3 d + 1`, gives the middle action of a sequence step with the bounds of `SeqStepOut`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WithLp
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### The places of the middle -/

section places

/-- The places of `Fin 4 × Fin L` outside the two slots: list `1`, list `3`, the rest of list
`0`, the rest of list `2`. -/
def midPlace (d L : ℕ) (a : Fin (4 * L - 2 * d)) : Fin 4 × Fin L :=
  if h1 : (a : ℕ) < L then (1, ⟨a, h1⟩)
  else if h3 : (a : ℕ) < 2 * L then (3, ⟨a - L, by omega⟩)
  else if h0 : (a : ℕ) < 3 * L - d then (0, ⟨a - 2 * L + d, by omega⟩)
  else (2, ⟨a - (3 * L - d), by have := a.isLt; omega⟩)

theorem midPlace_injective (d L : ℕ) : Function.Injective (midPlace d L) := by
  intro a b hab
  apply Fin.ext
  unfold midPlace at hab
  split_ifs at hab <;> simp [Prod.ext_iff, Fin.ext_iff] at hab <;> omega

/-- The places of the middle, as an embedding. -/
def midEmb (d L : ℕ) : Fin (4 * L - 2 * d) ↪ Fin 4 × Fin L :=
  ⟨midPlace d L, midPlace_injective d L⟩

variable {d L : ℕ} (h : 2 * d ≤ L)

theorem slotList_apply (k : Fin 4) (j : Fin L) : slotList L k j = (k, j) := rfl

include h in
theorem midEmb_one (j : Fin L) : midEmb d L ⟨j, by omega⟩ = slotList L 1 j := by
  rw [slotList_apply]
  change midPlace d L ⟨j, _⟩ = _
  unfold midPlace
  rw [dite_eq_left j.isLt]

include h in
theorem midEmb_three (j : Fin L) : midEmb d L ⟨L + j, by omega⟩ = slotList L 3 j := by
  rw [slotList_apply]
  change midPlace d L ⟨L + j, _⟩ = _
  unfold midPlace
  rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
  simp

theorem midEmb_ne_slotFirst (a : Fin (4 * L - 2 * d)) (j : Fin d) :
    midEmb d L a ≠ slotFirst h j := by
  intro hc
  simp only [midEmb, midPlace, slotFirst, Function.Embedding.coeFn_mk] at hc
  have := j.isLt
  split_ifs at hc <;> simp [Prod.ext_iff, Fin.ext_iff] at hc
  omega

theorem midEmb_ne_slotLast (a : Fin (4 * L - 2 * d)) (j : Fin d) :
    midEmb d L a ≠ slotLast h j := by
  intro hc
  simp only [midEmb, midPlace, slotLast, Function.Embedding.coeFn_mk] at hc
  have := j.isLt
  have := a.isLt
  split_ifs at hc <;> simp [Prod.ext_iff, Fin.ext_iff] at hc
  omega

theorem slotFirst_notMem_range_midEmb (j : Fin d) :
    slotFirst h j ∉ Set.range (midEmb d L) := by
  rintro ⟨a, ha⟩
  exact midEmb_ne_slotFirst h a j ha

theorem slotLast_notMem_range_midEmb (j : Fin d) :
    slotLast h j ∉ Set.range (midEmb d L) := by
  rintro ⟨a, ha⟩
  exact midEmb_ne_slotLast h a j ha

theorem midEmb_notMem_range_slotFirst (a : Fin (4 * L - 2 * d)) :
    midEmb d L a ∉ Set.range (slotFirst h) := by
  rintro ⟨j, hj⟩
  exact midEmb_ne_slotFirst h a j hj.symm

theorem midEmb_notMem_range_slotLast (a : Fin (4 * L - 2 * d)) :
    midEmb d L a ∉ Set.range (slotLast h) := by
  rintro ⟨j, hj⟩
  exact midEmb_ne_slotLast h a j hj.symm

theorem slotFirst_notMem_range_slotLast (j : Fin d) :
    slotFirst h j ∉ Set.range (slotLast h) :=
  notMem_range_of_fst_ne (slotLast_fst h) (by rw [slotFirst_fst]; decide)

theorem slotLast_notMem_range_slotFirst (j : Fin d) :
    slotLast h j ∉ Set.range (slotFirst h) :=
  notMem_range_of_fst_ne (slotFirst_fst h) (by rw [slotLast_fst]; decide)

include h in
/-- The places of lists `1` and `3` are places of the middle. -/
theorem mem_range_midEmb_of_fst {x : Fin 4 × Fin L} (hx : x.1 = 1 ∨ x.1 = 3) :
    x ∈ Set.range (midEmb d L) := by
  obtain ⟨o, j⟩ := x
  rcases hx with hx | hx
  · exact ⟨_, (midEmb_one h j).trans (by simp only at hx; rw [hx]; rfl)⟩
  · exact ⟨_, (midEmb_three h j).trans (by simp only at hx; rw [hx]; rfl)⟩

end places

/-! ### Placed vectors on the lists -/

section placeVec

variable {L : ℕ}

theorem placeVec_slotList_apply (k : Fin 4) (w : Fin L → ℂ) (x : Fin 4 × Fin L) :
    placeVec (slotList L k) w x = if x.1 = k then w x.2 else 0 := by
  obtain ⟨o, s⟩ := x
  change (∑ j : Fin L, if ((k, j) : Fin 4 × Fin L) = (o, s) then w j else 0) = _
  simp only [Prod.mk.injEq]
  by_cases ho : o = k
  · subst ho
    simp
  · simp [Ne.symm ho, ho]

theorem placeVec_zero {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι) :
    placeVec f (0 : κ → ℂ) = 0 := by
  ext i
  simp [placeVec]

end placeVec

/-! ### Slot coordinates -/

section slotCoords

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {d L : ℕ} (h : 2 * d ≤ L)

/-- The slot coordinates `(u, c, v)` of a vector of `ℓ^p(Fin 4 × Fin L)`: first slot, the
places of the middle, last slot. -/
def slotSplit : FinLp p (Fin 4 × Fin L) →ₗ[ℂ]
    FinLp p (Fin d) × FinLp p (Fin (4 * L - 2 * d)) × FinLp p (Fin d) where
  toFun x := (toLp p fun j => x (slotFirst h j), toLp p fun a => x (midEmb d L a),
    toLp p fun j => x (slotLast h j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector with slot coordinates `(u, c, v)`. -/
def slotJoin (y : FinLp p (Fin d) × FinLp p (Fin (4 * L - 2 * d)) × FinLp p (Fin d)) :
    FinLp p (Fin 4 × Fin L) :=
  toLp p (placeVec (slotFirst h) (ofLp y.1) + placeVec (midEmb d L) (ofLp y.2.1) +
    placeVec (slotLast h) (ofLp y.2.2))

omit [Fact (1 ≤ p)] in
theorem slotSplit_slotJoin
    (y : FinLp p (Fin d) × FinLp p (Fin (4 * L - 2 * d)) × FinLp p (Fin d)) :
    slotSplit p h (slotJoin p h y) = y := by
  obtain ⟨u, c, v⟩ := y
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j
    change (placeVec (slotFirst h) (ofLp u) + placeVec (midEmb d L) (ofLp c) +
      placeVec (slotLast h) (ofLp v)) (slotFirst h j) = u j
    rw [Pi.add_apply, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (slotFirst_notMem_range_midEmb h j),
      placeVec_apply_of_notMem _ _ (slotFirst_notMem_range_slotLast h j), add_zero, add_zero]
  · ext a
    change (placeVec (slotFirst h) (ofLp u) + placeVec (midEmb d L) (ofLp c) +
      placeVec (slotLast h) (ofLp v)) (midEmb d L a) = c a
    rw [Pi.add_apply, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (midEmb_notMem_range_slotFirst h a),
      placeVec_apply_of_notMem _ _ (midEmb_notMem_range_slotLast h a), zero_add, add_zero]
  · ext j
    change (placeVec (slotFirst h) (ofLp u) + placeVec (midEmb d L) (ofLp c) +
      placeVec (slotLast h) (ofLp v)) (slotLast h j) = v j
    rw [Pi.add_apply, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (slotLast_notMem_range_slotFirst h j),
      placeVec_apply_of_notMem _ _ (slotLast_notMem_range_midEmb h j), zero_add, zero_add]

omit [Fact (1 ≤ p)] in
theorem finrank_finLp (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (FinLp p ι) = Fintype.card ι := by
  rw [(WithLp.linearEquiv p ℂ (ι → ℂ)).finrank_eq, Module.finrank_fintype_fun_eq_card]

omit [Fact (1 ≤ p)] in
theorem slotSplit_bijective : Function.Bijective (slotSplit p h) := by
  have hsurj : Function.Surjective (slotSplit p h) := fun y =>
    ⟨slotJoin p h y, slotSplit_slotJoin p h y⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  simp only [Module.finrank_prod, finrank_finLp, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The slot coordinates as a linear isomorphism. -/
def slotEquiv : FinLp p (Fin 4 × Fin L) ≃ₗ[ℂ]
    FinLp p (Fin d) × FinLp p (Fin (4 * L - 2 * d)) × FinLp p (Fin d) :=
  LinearEquiv.ofBijective (slotSplit p h) (slotSplit_bijective p h)

omit [Fact (1 ≤ p)] in
theorem slotEquiv_apply (x : FinLp p (Fin 4 × Fin L)) : slotEquiv p h x = slotSplit p h x :=
  rfl

omit [Fact (1 ≤ p)] in
theorem slotEquiv_symm_apply
    (y : FinLp p (Fin d) × FinLp p (Fin (4 * L - 2 * d)) × FinLp p (Fin d)) :
    (slotEquiv p h).symm y = slotJoin p h y := by
  apply (slotEquiv p h).injective
  rw [LinearEquiv.apply_symm_apply, slotEquiv_apply, slotSplit_slotJoin]

end slotCoords

/-! ### The middle action -/

section midOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {L : ℕ}

/-- The middle coordinates of a vector of `ℓ^p(Fin 4 × Fin L)`. -/
def midL : FinLp p (Fin 4 × Fin L) →L[ℂ] FinLp p (Fin (4 * L - 2 * d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp p fun a => x (midEmb d L a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable (L) in
/-- Extension of the middle coordinates by zero. -/
def extL : FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin 4 × Fin L) :=
  (LinearIsometry.piLpExtendByZero p ℂ ℂ (midEmb d L)).toContinuousLinearMap

/-- Row `o` of a vector of `ℓ^p(Fin 4 × Fin L)`. -/
def rowL (o : Fin 4) : FinLp p (Fin 4 × Fin L) →L[ℂ] FinLp p (Fin L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => rowSlice x o
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- `U` on lists `1` and `3`, zero elsewhere. -/
def midMat (U : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ :=
  placeMat (slotList L 1) U + placeMat (slotList L 3) U

/-- The middle action: `U` on lists `1` and `3`, zero on the other places of the middle. -/
def midOp (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) :
    FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin (4 * L - 2 * d)) :=
  midL p d ∘L matOp p (midMat ((matOpAlgEquiv p).symm U)) ∘L extL p d L

variable {p d}

theorem midL_apply (x : FinLp p (Fin 4 × Fin L)) (a : Fin (4 * L - 2 * d)) :
    midL p d x a = x (midEmb d L a) :=
  rfl

theorem rowL_apply (o : Fin 4) (x : FinLp p (Fin 4 × Fin L)) : rowL p o x = rowSlice x o :=
  rfl

theorem extL_apply_midEmb (c : FinLp p (Fin (4 * L - 2 * d))) (a : Fin (4 * L - 2 * d)) :
    extL p d L c (midEmb d L a) = c a := by
  simp [extL, (midEmb d L).injective.extend_apply]

theorem extL_apply_of_notMem (c : FinLp p (Fin (4 * L - 2 * d))) {i : Fin 4 × Fin L}
    (hi : i ∉ Set.range (midEmb d L)) : extL p d L c i = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero hi c

theorem norm_extL (c : FinLp p (Fin (4 * L - 2 * d))) : ‖extL p d L c‖ = ‖c‖ :=
  LinearIsometry.norm_map _ c

theorem midL_extL (c : FinLp p (Fin (4 * L - 2 * d))) : midL p d (extL p d L c) = c := by
  ext a
  rw [midL_apply, extL_apply_midEmb]

theorem norm_midL_le (x : FinLp p (Fin 4 × Fin L)) : ‖midL p d x‖ ≤ ‖x‖ :=
  norm_comp_embedding_le (midEmb d L) x

theorem norm_midL_of_supp {x : FinLp p (Fin 4 × Fin L)}
    (hx : ∀ i, i ∉ Set.range (midEmb d L) → x i = 0) : ‖midL p d x‖ = ‖x‖ :=
  norm_comp_embedding (midEmb d L) x hx

theorem extL_midL_of_supp {x : FinLp p (Fin 4 × Fin L)}
    (hx : ∀ i, i ∉ Set.range (midEmb d L) → x i = 0) : extL p d L (midL p d x) = x := by
  ext i
  by_cases hi : i ∈ Set.range (midEmb d L)
  · obtain ⟨a, rfl⟩ := hi
    rw [extL_apply_midEmb, midL_apply]
  · rw [extL_apply_of_notMem _ hi, hx i hi]

theorem midMat_mulVec_apply (U : Matrix (Fin L) (Fin L) ℂ) (y : Fin 4 × Fin L → ℂ)
    (x : Fin 4 × Fin L) :
    (midMat U *ᵥ y) x = if x.1 = 1 ∨ x.1 = 3 then (U *ᵥ (y ∘ slotList L x.1)) x.2 else 0 := by
  rw [midMat, add_mulVec, placeMat_mulVec, placeMat_mulVec, Pi.add_apply, placeVec_slotList_apply,
    placeVec_slotList_apply]
  obtain ⟨o, s⟩ := x
  by_cases h1 : o = 1
  · subst h1
    simp
  · by_cases h3 : o = 3
    · subst h3
      simp
    · simp [h1, h3]

theorem matOp_midMat_apply_eq_zero (U : Matrix (Fin L) (Fin L) ℂ) (x : FinLp p (Fin 4 × Fin L))
    {i : Fin 4 × Fin L} (hi : ¬(i.1 = 1 ∨ i.1 = 3)) : matOp p (midMat U) x i = 0 := by
  rw [matOp_apply_apply, midMat_mulVec_apply, ite_eq_right hi]

theorem rowL_matOp_midMat' (Um : Matrix (Fin L) (Fin L) ℂ) (o : Fin 4)
    (x : FinLp p (Fin 4 × Fin L)) :
    rowL p o (matOp p (midMat Um) x) = (if o = 1 ∨ o = 3 then matOp p Um else 0) (rowL p o x) := by
  ext s
  rw [rowL_apply, rowSlice_apply, matOp_apply_apply, midMat_mulVec_apply]
  split_ifs with ho
  · rw [matOp_apply_apply]
    rfl
  · rfl

/-- The rows of the middle action. -/
theorem rowL_matOp_midMat (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) (o : Fin 4)
    (x : FinLp p (Fin 4 × Fin L)) :
    rowL p o (matOp p (midMat ((matOpAlgEquiv p).symm U)) x) =
      (if o = 1 ∨ o = 3 then U else 0) (rowL p o x) := by
  have hU : matOp p ((matOpAlgEquiv p).symm U) = U := (matOpAlgEquiv p).apply_symm_apply U
  have h1 := rowL_matOp_midMat' ((matOpAlgEquiv p).symm U) o x
  rwa [hU] at h1

variable (h : 2 * d ≤ L)
include h

/-- The outputs of the middle action live on lists `1` and `3`, inside the middle. -/
theorem matOp_midMat_supp (U : Matrix (Fin L) (Fin L) ℂ) (x : FinLp p (Fin 4 × Fin L))
    (i : Fin 4 × Fin L) (hi : i ∉ Set.range (midEmb d L)) : matOp p (midMat U) x i = 0 :=
  matOp_midMat_apply_eq_zero U x fun h' => hi (mem_range_midEmb_of_fst h h')

/-- The middle action reads only lists `1` and `3`: `midL ∘ B = midOp ∘ midL`. -/
theorem midL_matOp_midMat (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L))
    (x : FinLp p (Fin 4 × Fin L)) :
    midL p d (matOp p (midMat ((matOpAlgEquiv p).symm U)) x) = midOp p d U (midL p d x) := by
  change _ = midL p d (matOp p (midMat ((matOpAlgEquiv p).symm U)) (extL p d L (midL p d x)))
  congr 1
  ext i
  rw [matOp_apply_apply, matOp_apply_apply, midMat_mulVec_apply, midMat_mulVec_apply]
  split_ifs with hi
  · have hrow : ofLp x ∘ slotList L i.1 = ofLp (extL p d L (midL p d x)) ∘ slotList L i.1 := by
      funext t
      obtain ⟨a, ha⟩ := mem_range_midEmb_of_fst h (x := (i.1, t)) hi
      change x (slotList L i.1 t) = extL p d L (midL p d x) (slotList L i.1 t)
      rw [slotList_apply, ← ha, extL_apply_midEmb, midL_apply]
    rw [hrow]
  · rfl

/-- Polynomials in the middle action: for `f(0) = 0`, `‖f(midOp U)‖ ≤ ‖f(U)‖`. -/
theorem norm_aeval_midOp_le (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) {f : ℂ[X]}
    (hf : f.coeff 0 = 0) : ‖aeval (midOp p d U) f‖ ≤ ‖aeval U f‖ := by
  set B := matOp p (midMat ((matOpAlgEquiv p).symm U))
  -- the polynomial in `B` acts row by row
  have hB : ∀ y, ‖aeval B f y‖ ≤ ‖aeval U f‖ * ‖y‖ := by
    intro y
    refine norm_le_mul_of_rows (norm_nonneg _) fun o => ?_
    have h1 := comp_aeval_eq_aeval_comp (rowL p o) (X := B)
      (Y := if o = 1 ∨ o = 3 then U else 0) (rowL_matOp_midMat U o) f y
    rw [rowL_apply, rowL_apply] at h1
    rw [h1]
    split_ifs with ho
    · exact (aeval U f).le_opNorm _
    · rw [aeval_def, eval₂_at_zero, hf, map_zero, zero_apply, norm_zero]
      positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
  have h2 := comp_aeval_eq_aeval_comp (midL p d) (X := B) (Y := midOp p d U)
    (midL_matOp_midMat h U) f (extL p d L c)
  rw [midL_extL] at h2
  rw [← h2]
  calc ‖midL p d (aeval B f (extL p d L c))‖ ≤ ‖aeval B f (extL p d L c)‖ := norm_midL_le _
    _ ≤ ‖aeval U f‖ * ‖extL p d L c‖ := hB _
    _ = ‖aeval U f‖ * ‖c‖ := by rw [norm_extL]

theorem norm_midOp_le (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) : ‖midOp p d U‖ ≤ ‖U‖ := by
  simpa using norm_aeval_midOp_le h U (f := X) coeff_X_zero

/-- Resolvents of the middle action: those of `U`, and `w⁻¹` on the other places. -/
theorem isUnit_sub_midOp (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) {w : ℂ} {M : ℝ}
    (hM : 0 < M) (hw0 : w ≠ 0) (hw : ‖w‖⁻¹ ≤ M)
    (hU : IsUnit (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U))
    (hUinv : ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U)‖ ≤ M) :
    IsUnit (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin (4 * L - 2 * d))) w -
        midOp p d U) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * d)) →L[ℂ]
        FinLp p (Fin (4 * L - 2 * d))) w - midOp p d U)‖ ≤ M := by
  set B := matOp p (midMat ((matOpAlgEquiv p).symm U))
  have hMinv : 0 < M⁻¹ := inv_pos.2 hM
  -- the lower bound of `w - U`
  have hlowU : ∀ y, M⁻¹ * ‖y‖ ≤ ‖(algebraMap ℂ _ w - U) y‖ := by
    intro y
    have h1 : y = Ring.inverse (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U)
        ((algebraMap ℂ _ w - U) y) := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hU, one_apply_eq_self]
    have h2 : ‖y‖ ≤ M * ‖(algebraMap ℂ _ w - U) y‖ := by
      conv_lhs => rw [h1]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hUinv (norm_nonneg _)))
    rw [inv_mul_le_iff₀ hM]
    exact h2
  have hwle : M⁻¹ ≤ ‖w‖ := by
    rw [inv_le_comm₀ hM (norm_pos_iff.2 hw0)]
    exact hw
  -- the lower bound of `w - B`, row by row
  have hlowB : ∀ y, M⁻¹ * ‖y‖ ≤ ‖w • y - B y‖ := by
    intro y
    refine mul_norm_le_of_blocks Prod.fst hMinv fun o => ?_
    rw [norm_coordProj_fst, norm_coordProj_fst]
    have h1 : rowSlice (w • y - B y) o = w • rowSlice y o - rowL p o (B y) := rfl
    rw [h1, rowL_matOp_midMat, rowL_apply]
    split_ifs with ho
    · have h2 := hlowU (rowSlice y o)
      rwa [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at h2
    · rw [zero_apply, sub_zero, norm_smul]
      exact mul_le_mul_of_nonneg_right hwle (norm_nonneg _)
  refine isUnit_and_norm_inverse_le_of_lowerBound hMinv (fun c => ?_) |>.imp id
    (fun h' => by rwa [inv_inv] at h')
  have h1 : (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin (4 * L - 2 * d))) w -
      midOp p d U) c = midL p d (w • extL p d L c - B (extL p d L c)) := by
    rw [map_sub, map_smul, midL_extL, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self]
    rfl
  have hsupp : ∀ i, i ∉ Set.range (midEmb d L) → (w • extL p d L c - B (extL p d L c)) i = 0 := by
    intro i hi
    rw [PiLp.sub_apply, PiLp.smul_apply, extL_apply_of_notMem _ hi,
      matOp_midMat_supp h _ _ i hi, smul_zero, sub_zero]
  rw [h1, norm_midL_of_supp hsupp, ← norm_extL c]
  exact hlowB _

/-- Approximate eigenvectors of the middle action: those of `U`, placed on list `1`. -/
theorem exists_norm_midOp_sub_smul_le (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) (μ : ℂ)
    {e : FinLp p (Fin L)} (he : ‖e‖ = 1) :
    ∃ c : FinLp p (Fin (4 * L - 2 * d)), ‖c‖ = 1 ∧ ‖midOp p d U c - μ • c‖ ≤ ‖U e - μ • e‖ := by
  have hU : ∀ v, U v = toLp p ((matOpAlgEquiv p).symm U *ᵥ ofLp v) := fun v =>
    (congrArg (fun T => T v) ((matOpAlgEquiv p).apply_symm_apply U)).symm.trans
      (matOp_apply p _ v)
  -- vectors placed on list `1`
  have hplace : ∀ v : FinLp p (Fin L), ∃ x : FinLp p (Fin 4 × Fin L),
      (∀ i, x i = if i.1 = 1 then v i.2 else 0) ∧ ‖x‖ = ‖v‖ := by
    intro v
    refine ⟨toLp p (placeVec (slotList L 1) (ofLp v)),
      fun i => placeVec_slotList_apply 1 (ofLp v) i, ?_⟩
    rw [← norm_comp_embedding (slotList L 1) _ fun i hi => ?_]
    · congr 1
      ext j
      exact placeVec_apply_self (slotList L 1) (ofLp v) j
    · exact placeVec_apply_of_notMem _ _ hi
  obtain ⟨x, hx, hxnorm⟩ := hplace e
  obtain ⟨y, hy, hynorm⟩ := hplace (U e - μ • e)
  have hxsupp : ∀ i, i ∉ Set.range (midEmb d L) → x i = 0 := by
    intro i hi
    rw [hx, ite_eq_right fun h1 => hi (mem_range_midEmb_of_fst h (Or.inl h1))]
  refine ⟨midL p d x, by rw [norm_midL_of_supp hxsupp, hxnorm, he], ?_⟩
  have hxy : matOp p (midMat ((matOpAlgEquiv p).symm U)) x - μ • x = y := by
    ext ⟨o, s⟩
    rw [PiLp.sub_apply, PiLp.smul_apply, hy, hx, matOp_apply_apply, midMat_mulVec_apply]
    by_cases h1 : o = 1
    · subst h1
      have hrow : ofLp x ∘ slotList L 1 = ofLp e := by
        funext t
        exact (hx (1, t)).trans (ite_eq_left rfl)
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_left rfl, hrow, PiLp.sub_apply,
        PiLp.smul_apply, hU e]
    · by_cases h3 : o = 3
      · subst h3
        have hrow : ofLp x ∘ slotList L 3 = 0 := by
          funext t
          exact (hx (3, t)).trans (ite_eq_right (show (3 : Fin 4) ≠ 1 by decide))
        simp [hrow]
      · simp [h1, h3]
  have h1 : midOp p d U (midL p d x) - μ • midL p d x =
      midL p d (matOp p (midMat ((matOpAlgEquiv p).symm U)) x - μ • x) := by
    rw [map_sub, map_smul]
    change midL p d (matOp p _ (extL p d L (midL p d x))) - _ = _
    rw [extL_midL_of_supp hxsupp]
  rw [h1, hxy, ← hynorm]
  exact norm_midL_le _

end midOp

/-! ### The coordinate change and the coupling -/

section coupling

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {d L : ℕ} (h : 2 * d ≤ L) {a w : ℝ} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {ny : FinLp p (Fin d) → ℝ} {ny' : E' → ℝ}
  (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin (4 * L - 2 * d))) E' ny ny')

/-- The change from slot coordinates to the coordinates of `S`. -/
def seqPsi : FinLp p (Fin 4 × Fin L) ≃L[ℂ] E' :=
  ((slotEquiv p h).trans S.equiv.symm).toContinuousLinearEquiv

omit [FiniteDimensional ℂ E'] in
theorem seqPsi_apply (x : FinLp p (Fin 4 × Fin L)) :
    seqPsi p h S x = S.tri (slotSplit p h x).1 (slotSplit p h x).2.1 (slotSplit p h x).2.2 :=
  rfl

omit [FiniteDimensional ℂ E'] in
theorem seqPsi_symm_apply (z : E') :
    (seqPsi p h S).symm z = slotJoin p h (S.fst z, S.mid z, S.lst z) := by
  change (slotEquiv p h).symm (S.equiv z) = _
  rw [slotEquiv_symm_apply]
  rfl

omit [FiniteDimensional ℂ E'] in
theorem slotSplit_seqPsi_symm (z : E') :
    slotSplit p h ((seqPsi p h S).symm z) = (S.fst z, S.mid z, S.lst z) := by
  rw [seqPsi_symm_apply, slotSplit_slotJoin]

/-- Matrices on the slot coordinates, as operators on `E'`. -/
def seqConj : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ ≃ₐ[ℂ] (E' →L[ℂ] E') :=
  (matOpAlgEquiv p).trans (seqPsi p h S).conjContinuousAlgEquiv.toAlgEquiv

omit [FiniteDimensional ℂ E'] in
theorem seqConj_apply (A : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ) (z : E') :
    seqConj p h S A z = seqPsi p h S (matOp p A ((seqPsi p h S).symm z)) :=
  rfl

omit [FiniteDimensional ℂ E'] in
theorem norm_seqConj_le (A : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ) :
    ‖seqConj p h S A‖ ≤
      ‖(seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E')‖ *
        ‖((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))‖ * ‖matOp p A‖ := by
  have h1 : seqConj p h S A = (seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E') ∘L
      (matOp p A ∘L ((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))) := rfl
  rw [h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc, mul_comm ‖((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))‖]
  gcongr
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `slotTarget P Q` is `diag P 0 Q` in the coordinates of `S`. -/
theorem seqConj_slotTarget (P Q : Matrix (Fin d) (Fin d) ℂ) :
    seqConj p h S (slotTarget h P Q) = S.diag (matOp p P) 0 (matOp p Q) := by
  ext1 z
  rw [seqConj_apply, seqPsi_apply, S.diag_apply]
  have hx := slotSplit_seqPsi_symm p h S z
  have hT : ∀ i, matOp p (slotTarget h P Q) ((seqPsi p h S).symm z) i =
      (placeVec (slotFirst h) (P *ᵥ (ofLp ((seqPsi p h S).symm z) ∘ slotFirst h)) +
        placeVec (slotLast h) (Q *ᵥ (ofLp ((seqPsi p h S).symm z) ∘ slotLast h))) i := by
    intro i
    rw [matOp_apply_apply, slotTarget, add_mulVec, placeMat_mulVec, placeMat_mulVec]
  have h1 : ofLp ((seqPsi p h S).symm z) ∘ slotFirst h = ofLp (S.fst z) :=
    congrArg (fun y => ofLp y.1) hx
  have h3 : ofLp ((seqPsi p h S).symm z) ∘ slotLast h = ofLp (S.lst z) :=
    congrArg (fun y => ofLp y.2.2) hx
  congr 1
  · ext j
    change matOp p (slotTarget h P Q) ((seqPsi p h S).symm z) (slotFirst h j) = _
    rw [hT, Pi.add_apply, placeVec_apply_self,
      placeVec_apply_of_notMem _ _ (slotFirst_notMem_range_slotLast h j), add_zero, h1,
      matOp_apply_apply]
  · ext a
    change matOp p (slotTarget h P Q) ((seqPsi p h S).symm z) (midEmb d L a) =
      (0 : FinLp p (Fin (4 * L - 2 * d)) →L[ℂ] FinLp p (Fin (4 * L - 2 * d))) (S.mid z) a
    rw [hT, Pi.add_apply, placeVec_apply_of_notMem _ _ (midEmb_notMem_range_slotFirst h a),
      placeVec_apply_of_notMem _ _ (midEmb_notMem_range_slotLast h a), add_zero, zero_apply,
      PiLp.zero_apply]
  · ext j
    change matOp p (slotTarget h P Q) ((seqPsi p h S).symm z) (slotLast h j) = _
    rw [hT, Pi.add_apply, placeVec_apply_of_notMem _ _ (slotLast_notMem_range_slotFirst h j),
      placeVec_apply_self, zero_add, h3, matOp_apply_apply]

/-- The middle action is `diag 0 (midOp U) 0` in the coordinates of `S`. -/
theorem seqConj_midMat (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) :
    seqConj p h S (midMat ((matOpAlgEquiv p).symm U)) = S.diag 0 (midOp p d U) 0 := by
  ext1 z
  rw [seqConj_apply, seqPsi_apply, S.diag_apply]
  have hx := slotSplit_seqPsi_symm p h S z
  have h2 : midL p d ((seqPsi p h S).symm z) = S.mid z := congrArg (fun y => y.2.1) hx
  congr 1
  · ext j
    change matOp p (midMat _) ((seqPsi p h S).symm z) (slotFirst h j) =
      (0 : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) (S.fst z) j
    rw [matOp_midMat_apply_eq_zero _ _ (by rw [slotFirst_fst]; decide), zero_apply,
      PiLp.zero_apply]
  · change midL p d (matOp p (midMat _) ((seqPsi p h S).symm z)) = midOp p d U (S.mid z)
    rw [midL_matOp_midMat h, h2]
  · ext j
    change matOp p (midMat _) ((seqPsi p h S).symm z) (slotLast h j) =
      (0 : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) (S.lst z) j
    rw [matOp_midMat_apply_eq_zero _ _ (by rw [slotLast_fst]; decide), zero_apply,
      PiLp.zero_apply]

omit [Fact (1 ≤ p)] in
theorem slotBlocks_eq (t : Matrix (Fin d) (Fin d) ℂ) (Um : Matrix (Fin L) (Fin L) ℂ) :
    slotBlocks h t Um Um = slotTarget h t t + midMat Um := by
  unfold slotBlocks slotTarget midMat
  abel

/-- `slotBlocks t U U` is `diag t (midOp U) t` in the coordinates of `S`. -/
theorem seqConj_slotBlocks (t : Matrix (Fin d) (Fin d) ℂ)
    (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) :
    seqConj p h S (slotBlocks h t ((matOpAlgEquiv p).symm U) ((matOpAlgEquiv p).symm U)) =
      S.diag (matOp p t) (midOp p d U) (matOp p t) := by
  rw [slotBlocks_eq, map_add, seqConj_slotTarget, seqConj_midMat, S.diag_add, add_zero,
    zero_add]

include h in
/-- **The coupling of a sequence step** (Lemma 2A transported to the coordinates of `S`): a
cyclic nilpotent `T'` close to `diag T (midOp U) T` in both norms, a linear lift of the pairs of
polynomial actions of `T` into the polynomial actions of `T'`, close to `diag · 0 ·`, and the
range conditions of `exists_newField`. -/
theorem exists_seqCoupling (hL : 3 * d ≤ L) (G' : E' ≃L[ℂ] E')
    {T : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)} (hT : IsNilpotent T)
    {U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)} (hU : IsNilpotent U) {θ η : ℝ} (hθ : 0 < θ)
    (hη : 0 < η) :
    ∃ T' : E' →L[ℂ] E', IsNilpotent T' ∧
      (∃ e : E', Submodule.span ℂ (Set.range fun j : ℕ => (T' ^ j) e) = ⊤) ∧
      ‖T' - S.diag T (midOp p d U) T‖ ≤ θ ∧
      (∀ z, ‖G' ((T' - S.diag T (midOp p d U) T) z)‖ ≤ θ * ‖G' z‖) ∧
      (∃ Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))
          →ₗ[ℂ] (E' →L[ℂ] E'),
        ∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
          (∃ k : ℂ[X], k.coeff 0 = 0 ∧ Λ (aeval T f, aeval T g) = aeval T' k) ∧
          ‖Λ (aeval T f, aeval T g) - S.diag (aeval T f) 0 (aeval T g)‖ ≤
            η * (‖aeval T f‖ + ‖aeval T g‖)) ∧
      (∀ z, S.fst z ≠ 0 → z ∉ LinearMap.range ((T' ^ (4 * d) : E' →L[ℂ] E') : E' →ₗ[ℂ] E')) ∧
      ∀ v, S.tri 0 0 v ∈ LinearMap.range ((T' ^ (8 * d) : E' →L[ℂ] E') : E' →ₗ[ℂ] E') := by
  classical
  obtain ⟨t, htT⟩ := (matOp_bijective p).2 T
  have ht : IsNilpotent t := (isNilpotent_matOp_iff p t).1 (htT ▸ hT)
  have hUm : IsNilpotent ((matOpAlgEquiv p).symm U) := hU.map (matOpAlgEquiv p).symm
  have hTf : ∀ f : ℂ[X], aeval T f = matOp p (aeval t f) := fun f => by
    rw [← htT, aeval_matOp]
  -- the constants of the coordinate change
  obtain ⟨c₁, hc₁def⟩ : ∃ c, c = ‖(seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E')‖ *
      ‖((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))‖ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂def⟩ : ∃ c, c = ‖(G' : E' →L[ℂ] E')‖ * ‖(G'.symm : E' →L[ℂ] E')‖ := ⟨_, rfl⟩
  have hc₁ : 0 ≤ c₁ := hc₁def ▸ by positivity
  have hc₂ : 0 ≤ c₂ := hc₂def ▸ by positivity
  have hD : 0 < c₁ + c₁ * c₂ + 1 := by positivity
  obtain ⟨Smat, hScyc, hSinc, ⟨Λm, hΛm⟩, hfirst, hlast⟩ :=
    lemma2A_range p h hL t ht _ _ hUm hUm (θ := θ / (c₁ + c₁ * c₂ + 1)) (η := η / (c₁ + 1))
      (div_pos hθ hD) (div_pos hη (by positivity))
  have hdiag : S.diag T (midOp p d U) T = seqConj p h S
      (slotBlocks h t ((matOpAlgEquiv p).symm U) ((matOpAlgEquiv p).symm U)) := by
    rw [seqConj_slotBlocks, htT]
  have hnorm : ∀ A, ‖seqConj p h S A‖ ≤ c₁ * ‖matOp p A‖ := fun A =>
    hc₁def ▸ norm_seqConj_le p h S A
  refine ⟨seqConj p h S Smat, hScyc.1.map (seqConj p h S), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cyclicity
    obtain ⟨e₀, he₀⟩ := hScyc.2
    let F : (Fin 4 × Fin L → ℂ) →ₗ[ℂ] E' := (seqPsi p h S : FinLp p (Fin 4 × Fin L) →ₗ[ℂ] E').comp
      (WithLp.linearEquiv p ℂ (Fin 4 × Fin L → ℂ)).symm.toLinearMap
    have hF0 : ∀ v, F v = seqPsi p h S (toLp p v) := fun v => rfl
    refine ⟨F e₀, ?_⟩
    have hF : ∀ j : ℕ, (seqConj p h S Smat ^ j) (F e₀) = F ((Smat ^ j) *ᵥ e₀) := by
      intro j
      rw [← map_pow, seqConj_apply, hF0, hF0, ContinuousLinearEquiv.symm_apply_apply,
        matOp_apply]
    have hrange : Set.range (fun j : ℕ => (seqConj p h S Smat ^ j) (F e₀)) =
        F '' Set.range (fun j : ℕ => (Smat ^ j) *ᵥ e₀) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hF)
    rw [hrange, Submodule.span_image, he₀, Submodule.map_top, LinearMap.range_eq_top]
    intro z
    refine ⟨ofLp ((seqPsi p h S).symm z), ?_⟩
    rw [hF0, WithLp.toLp_ofLp, ContinuousLinearEquiv.apply_symm_apply]
  · -- closeness in the norm of the level
    rw [hdiag, ← map_sub]
    refine (hnorm _).trans ?_
    rw [matOp_sub]
    calc c₁ * ‖matOp p Smat - matOp p (slotBlocks h t _ _)‖
        ≤ c₁ * (θ / (c₁ + c₁ * c₂ + 1)) := by gcongr
      _ ≤ θ := by
        rw [← mul_div_assoc, div_le_iff₀ hD]
        nlinarith [mul_nonneg hc₁ hc₂]
  · -- closeness in the auxiliary norm
    intro z
    rw [hdiag, ← map_sub, seqConj_apply]
    have hz : ‖z‖ ≤ ‖(G'.symm : E' →L[ℂ] E')‖ * ‖G' z‖ := by
      calc ‖z‖ = ‖(G'.symm : E' →L[ℂ] E') (G' z)‖ := by simp
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    have hS' := hSinc
    rw [← matOp_sub] at hS'
    calc ‖G' (seqPsi p h S (matOp p (Smat - slotBlocks h t _ _) ((seqPsi p h S).symm z)))‖
        ≤ ‖(G' : E' →L[ℂ] E')‖ * (‖(seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E')‖ *
          (‖matOp p (Smat - slotBlocks h t _ _)‖ *
            (‖((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))‖ * ‖z‖))) := by
          refine ((G' : E' →L[ℂ] E').le_opNorm _).trans ?_
          gcongr
          refine ((seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E').le_opNorm _).trans ?_
          gcongr
          refine ((matOp p (Smat - slotBlocks h t ((matOpAlgEquiv p).symm U)
            ((matOpAlgEquiv p).symm U))).le_opNorm _).trans ?_
          gcongr
          exact ((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L)).le_opNorm _
      _ ≤ ‖(G' : E' →L[ℂ] E')‖ * (‖(seqPsi p h S : FinLp p (Fin 4 × Fin L) →L[ℂ] E')‖ *
          (θ / (c₁ + c₁ * c₂ + 1) *
            (‖((seqPsi p h S).symm : E' →L[ℂ] FinLp p (Fin 4 × Fin L))‖ *
              (‖(G'.symm : E' →L[ℂ] E')‖ * ‖G' z‖)))) := by
          gcongr _ * (_ * (?_ * (_ * ?_)))
      _ = c₁ * c₂ * (θ / (c₁ + c₁ * c₂ + 1)) * ‖G' z‖ := by rw [hc₁def, hc₂def]; ring
      _ ≤ θ * ‖G' z‖ := by
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hD]
        nlinarith [mul_nonneg hc₁ hc₂]
  · -- the lift
    let Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))
        →ₗ[ℂ] (E' →L[ℂ] E') :=
      (aeval (seqConj p h S Smat)).toLinearMap ∘ₗ Λm ∘ₗ
        LinearMap.prodMap (matOpAlgEquiv p).symm.toLinearMap (matOpAlgEquiv p).symm.toLinearMap
    refine ⟨Λ, fun f g hf hg => ?_⟩
    have hsymm : ∀ f : ℂ[X], (matOpAlgEquiv p).symm (aeval T f) = aeval t f := fun f => by
      rw [hTf]
      exact (matOpAlgEquiv p).symm_apply_apply _
    have hΛ : Λ (aeval T f, aeval T g) =
        aeval (seqConj p h S Smat) (Λm (aeval t f, aeval t g)) := by
      simp only [Λ, LinearMap.coe_comp, Function.comp_apply, LinearMap.prodMap_apply,
        AlgEquiv.toLinearMap_apply, hsymm, AlgHom.toLinearMap_apply]
    obtain ⟨hk0, hk⟩ := hΛm f g hf hg
    refine ⟨⟨_, hk0, hΛ⟩, ?_⟩
    rw [hΛ, aeval_algHom_apply, hTf f, hTf g, ← seqConj_slotTarget p h S, ← map_sub]
    refine (hnorm _).trans ?_
    rw [matOp_sub]
    have hs : 0 ≤ ‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖ := by positivity
    calc c₁ * ‖matOp p (aeval Smat (Λm (aeval t f, aeval t g))) -
          matOp p (slotTarget h (aeval t f) (aeval t g))‖
        ≤ c₁ * (η / (c₁ + 1) * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖)) := by gcongr
      _ = c₁ / (c₁ + 1) * η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖) := by ring
      _ ≤ 1 * η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖) := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
      _ = η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖) := by ring
  · -- vectors with a nonzero first slot avoid the range of `T'^(4d)`
    intro z hz hmem
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hmem
    rw [ContinuousLinearMap.coe_coe, ← map_pow, seqConj_apply] at hy
    have h1 : (seqPsi p h S).symm z = matOp p (Smat ^ (4 * d)) ((seqPsi p h S).symm y) := by
      rw [← hy, ContinuousLinearEquiv.symm_apply_apply]
    refine hfirst (ofLp ((seqPsi p h S).symm z)) ?_
      (LinearMap.mem_range.2 ⟨ofLp ((seqPsi p h S).symm y), ?_⟩)
    · by_contra hcon
      push Not at hcon
      apply hz
      have h2 := congrArg (fun q => q.1) (slotSplit_seqPsi_symm p h S z)
      simp only at h2
      rw [← h2]
      ext j
      exact hcon j
    · rw [Matrix.mulVecLin_apply, h1, matOp_apply, WithLp.ofLp_toLp]
  · -- the last slot is in the range of `T'^(8d)`
    intro v
    obtain ⟨y₀, hy₀⟩ := LinearMap.mem_range.1 (hlast (ofLp v))
    rw [Matrix.mulVecLin_apply] at hy₀
    refine LinearMap.mem_range.2 ⟨seqPsi p h S (toLp p y₀), ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← map_pow, seqConj_apply,
      ContinuousLinearEquiv.symm_apply_apply, matOp_apply, WithLp.ofLp_toLp, hy₀,
      ← (seqPsi p h S).apply_symm_apply (S.tri 0 0 v), seqPsi_symm_apply, S.fst_tri,
      S.mid_tri, S.lst_tri]
    congr 1
    simp [slotJoin, placeVec_zero]

end coupling

/-! ### The middle block of a sequence step -/

/-- **The middle block of a sequence step** (step 3 of `exists_seqStepOut`): the path lemma on
`Fin L`, `L ≥ 3 d + 1`, with `κ = 1/(m+1)` and `ρ, η` below the requests `ρ₀, η₀` and below
`1/(m+1)`, `1/(8(m+1))`, gives `V = midOp U` with `‖V‖ ≤ 4`, the resolvent bounds on the zones
`j ≤ m`, approximate eigenvectors for `K` and the polynomial bounds of the requests. -/
theorem exists_seqMiddle {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m d : ℕ) {ρ₀ η₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hη₀ : 0 < η₀) (D₀ : ℕ) (A₀ : ℝ) :
    ∃ (L : ℕ) (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)), 2 * d ≤ L ∧ 3 * d ≤ L ∧
      IsNilpotent U ∧ ‖midOp p d U‖ ≤ 4 ∧
      (∀ j ≤ m, ∀ w ∈ resolventZone K j,
        IsUnit (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * d)) →L[ℂ]
          FinLp p (Fin (4 * L - 2 * d))) w - midOp p d U) ∧
        ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * d)) →L[ℂ]
          FinLp p (Fin (4 * L - 2 * d))) w - midOp p d U)‖ ≤ 2 * ((j : ℝ) + 1)) ∧
      (∀ μ ∈ K, ∃ c : FinLp p (Fin (4 * L - 2 * d)), ‖c‖ = 1 ∧
        ‖midOp p d U c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)) ∧
      ∀ q : ℂ[X], q.coeff 0 = 0 → q.natDegree < D₀ → coeffSum q ≤ A₀ →
        ∀ s : ℝ, (∀ z, Metric.infDist z K ≤ ρ₀ → ‖q.eval z‖ ≤ s) →
          ‖aeval (midOp p d U) q‖ ≤ 2 * s + η₀ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm1]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨ρP, hρPdef⟩ : ∃ x : ℝ, x = min ρ₀ (1 / ((m : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨ηP, hηPdef⟩ : ∃ x : ℝ, x = min η₀ (1 / (8 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hρP : 0 < ρP := hρPdef ▸ lt_min hρ₀ (by positivity)
  have hηP : 0 < ηP := hηPdef ▸ lt_min hη₀ (by positivity)
  have hρP_le : ρP ≤ ρ₀ := hρPdef ▸ min_le_left _ _
  have hρP_le' : ρP ≤ 1 / ((m : ℝ) + 1) := hρPdef ▸ min_le_right _ _
  have hηP_le : ηP ≤ η₀ := hηPdef ▸ min_le_left _ _
  have hηP_le' : ηP ≤ 1 / (8 * ((m : ℝ) + 1)) := hηPdef ▸ min_le_right _ _
  have hηP_le'' : ηP ≤ 1 / ((m : ℝ) + 1) :=
    hηP_le'.trans (one_div_le_one_div_of_le hm1 (by linarith))
  obtain ⟨L, U, hL, hUnil, hUnorm, hUeig, hUpoly, hUres⟩ :=
    exists_pathNilpotent hK hKc h0 p (κ := 1 / ((m : ℝ) + 1)) (by positivity) hρP hηP D₀ A₀
      (3 * d + 1)
  have h : 2 * d ≤ L := by omega
  have hUle : ‖U‖ ≤ 4 := by
    refine (hUnorm 2 fun z hz => norm_le_two_of_mem hK1 hz).trans ?_
    have : ηP ≤ 1 := hηP_le''.trans hinv1
    linarith
  refine ⟨L, U, h, by omega, hUnil, (norm_midOp_le h U).trans hUle, ?_, ?_, ?_⟩
  · intro j hj w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone h0 hw
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hjm : 1 / ((m : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hj1 (by exact_mod_cast Nat.add_le_add_right hj 1)
    have h4 : 4 * ηP < 1 / ((j : ℝ) + 1) := by
      have h' : 4 * (1 / (8 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) / 2 := by
        field_simp; ring
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨hu, hinv⟩ := hUres (1 / ((j : ℝ) + 1)) w (hρP_le'.trans hjm) h4 hw.2
    have hinv' : ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U)‖ ≤
        2 * ((j : ℝ) + 1) := by
      calc _ ≤ 2 / (1 / ((j : ℝ) + 1)) := hinv
        _ = 2 * ((j : ℝ) + 1) := by field_simp
    exact isUnit_sub_midOp h U (by positivity) hw0 (hwinv.trans (by linarith)) hu hinv'
  · intro μ hμ
    obtain ⟨e, he, hUe⟩ := hUeig μ hμ
    obtain ⟨c, hc, hcle⟩ := exists_norm_midOp_sub_smul_le h U μ he
    refine ⟨c, hc, hcle.trans (hUe.trans ?_)⟩
    calc 1 / ((m : ℝ) + 1) + ηP ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by linarith
      _ = 2 / ((m : ℝ) + 1) := by ring
  · intro q hq0 hqd hqA s hs
    refine (norm_aeval_midOp_le h U hq0).trans ?_
    refine (hUpoly q hqd hqA s fun z hz => hs z (hz.trans hρP_le)).trans ?_
    linarith

end TransitiveOperators
