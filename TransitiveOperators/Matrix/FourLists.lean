module

public import TransitiveOperators.Matrix.Embed

/-!
# Two rounds of the binary operation, and the four lists of Lemma 2A

`binop₂` applies the binary operation of `TransitiveOperators.Matrix.BinOp` twice: first to
`(C₀, C₁)` and to `(C₂, C₃)`, lifting pairs `(p, 0)` and `(q, 0)`, then to the two results. The
outcome is a matrix with nonzero subdiagonal (hence cyclic) close to
`ilv (ilv C₀ C₁) (ilv C₂ C₃)`, a polynomial of which is close to
`ilv (ilv (p(C₀)) 0) (ilv (q(C₂)) 0)`.

The coordinates `Fin 4 × Fin L` of Lemma 2A consist of four lists of length `L`. `listEquiv L`
identifies them with the interleaved order of `binop₂`: list `k` sits at the positions
`4 i + 3, 4 i + 1, 4 i + 2, 4 i` for `k = 0, 1, 2, 3`. In particular the beginning of list `0`
comes before the end of list `2`, which is what makes vectors of the first slot reach the last
slot.

* `diag4 R` acts as `R k` on list `k`;
* `listConj R = diag4 R * E` and `listConj' R' = Eᵀ * diag4 R'`, where `E` is the permutation
  matrix of `listEquiv L`, change coordinates from the interleaved order back to the lists.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix Filter Topology

namespace TransitiveOperators

/-! ### Two rounds of the binary operation -/

/-- An open neighbourhood of `ilv A B` contains `ilv X Y` for all `X` near `A` and `Y` near
`B`. -/
theorem exists_nhds_ilv_subset {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {O : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)} (hO : IsOpen O) (hAB : ilv A B ∈ O) :
    ∃ O₁ ∈ 𝓝 A, ∃ O₂ ∈ 𝓝 B, ∀ X ∈ O₁, ∀ Y ∈ O₂, ilv X Y ∈ O := by
  have h := (continuous_ilv.continuousAt (x := (A, B))).preimage_mem_nhds (hO.mem_nhds hAB)
  rw [nhds_prod_eq] at h
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := Filter.mem_prod_iff.1 h
  exact ⟨O₁, hO₁, O₂, hO₂, fun X hX Y hY => hsub (Set.mk_mem_prod hX hY)⟩

/-- Two rounds of the binary operation: first on `(C₀, C₁)` and `(C₂, C₃)` lifting `(p, 0)` and
`(q, 0)`, then on the two results. -/
theorem binop₂ {n : ℕ} {C₀ C₁ C₂ C₃ : Matrix (Fin n) (Fin n) ℂ} (h₀ : StrictLower C₀)
    (h₁ : StrictLower C₁) (h₂ : StrictLower C₂) (h₃ : StrictLower C₃) {ι : Type*} [Finite ι]
    (p q : ι → ℂ[X]) (hp : ∀ i, (p i).coeff 0 = 0) (hq : ∀ i, (q i).coeff 0 = 0)
    {U : Set (Matrix (Fin (2 * (2 * n))) (Fin (2 * (2 * n))) ℂ)}
    (hU : U ∈ 𝓝 (ilv (ilv C₀ C₁) (ilv C₂ C₃)))
    {G : ι → Set (Matrix (Fin (2 * (2 * n))) (Fin (2 * (2 * n))) ℂ)}
    (hG : ∀ i, G i ∈ 𝓝 (ilv (ilv (aeval C₀ (p i)) 0) (ilv (aeval C₂ (q i)) 0))) :
    ∃ S ∈ U, ShiftLike S ∧ ∀ i, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f ∈ G i := by
  -- open neighbourhoods of the base point and of the targets, split along `ilv`
  obtain ⟨O, hOU, hO, hmem⟩ := mem_nhds_iff.1 hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := exists_nhds_ilv_subset hO hmem
  choose O' hO'G hO' hmem' using fun i => mem_nhds_iff.1 (hG i)
  choose G₁ hG₁ G₂ hG₂ hG₁₂ using fun i => exists_nhds_ilv_subset (hO' i) (hmem' i)
  -- the two inner binary operations
  obtain ⟨S₁, hS₁U, hS₁, hS₁G⟩ := binop h₀ h₁ p (fun _ => 0) hp (fun _ => coeff_zero 0) hU₁
    (G := G₁) fun i => by simpa only [map_zero] using hG₁ i
  obtain ⟨S₂, hS₂U, hS₂, hS₂G⟩ := binop h₂ h₃ q (fun _ => 0) hq (fun _ => coeff_zero 0) hU₂
    (G := G₂) fun i => by simpa only [map_zero] using hG₂ i
  choose f hf0 hf using hS₁G
  choose g hg0 hg using hS₂G
  -- the outer binary operation
  obtain ⟨S, hSO, hS, hSG⟩ := binop hS₁.strictLower hS₂.strictLower f g hf0 hg0
    (hO.mem_nhds (hU₁₂ S₁ hS₁U S₂ hS₂U)) (G := O')
    fun i => (hO' i).mem_nhds (hG₁₂ i _ (hf i) _ (hg i))
  refine ⟨S, hOU hSO, hS, fun i => ?_⟩
  obtain ⟨F, hF0, hF⟩ := hSG i
  exact ⟨F, hF0, hO'G i hF⟩

/-- Reachability for a matrix with nonzero subdiagonal: from a vector with a nonzero coordinate
before position `b`, every vector vanishing before position `b` is reached by a polynomial without
constant term. -/
theorem ShiftLike.exists_poly_of_lt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ} (hS : ShiftLike S)
    {b : ℕ} {z v : Fin m → ℂ} (hz : ∃ j : Fin m, (j : ℕ) < b ∧ z j ≠ 0)
    (hv : ∀ j : Fin m, (j : ℕ) < b → v j = 0) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = v := by
  classical
  obtain ⟨j₀, hj₀b, hj₀⟩ := hz
  have hex : ∃ a, ∃ j : Fin m, (j : ℕ) = a ∧ z j ≠ 0 := ⟨j₀, j₀, rfl, hj₀⟩
  have hmin : Nat.find hex ≤ j₀ := Nat.find_min' hex ⟨j₀, rfl, hj₀⟩
  have hlt : ∀ j : Fin m, (j : ℕ) < Nat.find hex → z j = 0 := fun j hj => by
    by_contra hzj
    exact Nat.find_min hex hj ⟨j, rfl, hzj⟩
  have heq : ∀ j : Fin m, (j : ℕ) = Nat.find hex → z j ≠ 0 := fun j hj => by
    obtain ⟨j', hj', hzj'⟩ := Nat.find_spec hex
    rwa [Fin.ext (hj.trans hj'.symm)]
  exact hS.exists_poly hlt heq v fun j hj => hv j (by omega)

/-- For a matrix with nonzero subdiagonal, every vector vanishing at the indices `< k` lies in
the range of `S ^ k`. (Conversely, `StrictLower.pow_mulVec_eq_zero`: the range of `S ^ k`
vanishes there.) -/
theorem ShiftLike.mem_range_pow {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ} (hS : ShiftLike S)
    {k : ℕ} {v : Fin m → ℂ} (hv : ∀ j : Fin m, (j : ℕ) < k → v j = 0) :
    v ∈ LinearMap.range (Matrix.mulVecLin (S ^ k)) := by
  rw [LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  rcases k with _ | k
  · exact ⟨v, by simp⟩
  have h0 : ∀ j : Fin m, (j : ℕ) < 0 → e0 m j = 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  -- `S ^ k e₀` has its first nonzero coordinate at index `k`
  obtain ⟨f, hf0, hf⟩ := hS.exists_poly (a := k) (z := (S ^ k) *ᵥ e0 m)
    (fun j hj => hS.strictLower.pow_mulVec_eq_zero h0 k j (by omega))
    (fun j hj => hS.pow_mulVec_ne_zero h0 (fun j hj => by simp [e0, hj]) k j (by omega))
    v (fun j hj => hv j (by omega))
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf0
  have hc : S ^ (k + 1) * aeval S g = S * aeval S g * S ^ k := by
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc,
      (aeval_commute ((Commute.refl S).pow_right k) g).eq]
  refine ⟨aeval S g *ᵥ e0 m, ?_⟩
  rw [← hf, map_mul, aeval_X, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]

/-! ### The four lists -/

variable {L : ℕ}

/-- The first `d` places of a list of length `L`. -/
def headEmb {d : ℕ} (h : d ≤ L) : Fin d ↪ Fin L where
  toFun j := ⟨j, by omega⟩
  inj' := by
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext hij

/-- The last `d` places of a list of length `L`. -/
def tailEmb {d : ℕ} (h : d ≤ L) : Fin d ↪ Fin L where
  toFun j := ⟨L - d + j, by omega⟩
  inj' := by
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

@[simp] theorem headEmb_val {d : ℕ} (h : d ≤ L) (j : Fin d) : (headEmb h j : ℕ) = j := rfl

@[simp] theorem tailEmb_val {d : ℕ} (h : d ≤ L) (j : Fin d) :
    (tailEmb h j : ℕ) = L - d + j := rfl

/-- `Fin 4 × Fin L` as `(list 0 ⊕ list 1) ⊕ (list 2 ⊕ list 3)`. -/
def fourEquiv (L : ℕ) : Fin 4 × Fin L ≃ (Fin L ⊕ Fin L) ⊕ (Fin L ⊕ Fin L) where
  toFun x := if x.1 = 0 then .inl (.inl x.2) else if x.1 = 1 then .inl (.inr x.2)
    else if x.1 = 2 then .inr (.inl x.2) else .inr (.inr x.2)
  invFun := Sum.elim (Sum.elim ((0, ·)) ((1, ·))) (Sum.elim ((2, ·)) ((3, ·)))
  left_inv := by
    rintro ⟨k, i⟩
    fin_cases k <;> rfl
  right_inv := by
    rintro ((i | i) | (i | i)) <;> rfl

/-- The interleaved order of the four lists produced by `binop₂`. -/
def listEquiv (L : ℕ) : Fin 4 × Fin L ≃ Fin (2 * (2 * L)) :=
  (fourEquiv L).trans ((Equiv.sumCongr (intlv L) (intlv L)).trans (intlv (2 * L)))

theorem listEquiv_zero_val (i : Fin L) :
    ((listEquiv L (0, i) : Fin (2 * (2 * L))) : ℕ) = 4 * i + 3 := by
  have : listEquiv L (0, i) = intlv (2 * L) (.inl (intlv L (.inl i))) := rfl
  rw [this, intlv_inl, intlv_inl]
  ring

theorem listEquiv_two_val (i : Fin L) :
    ((listEquiv L (2, i) : Fin (2 * (2 * L))) : ℕ) = 4 * i + 2 := by
  have : listEquiv L (2, i) = intlv (2 * L) (.inr (intlv L (.inl i))) := rfl
  rw [this, intlv_inr, intlv_inl]
  ring

/-- The block diagonal matrix acting as `R k` on list `k`. -/
def diag4 (R : Fin 4 → Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then R x.1 x.2 y.2 else 0

theorem diag4_apply (R : Fin 4 → Matrix (Fin L) (Fin L) ℂ) (k l : Fin 4) (i j : Fin L) :
    diag4 R (k, i) (l, j) = if k = l then R k i j else 0 := rfl

theorem diag4_mul (R R' : Fin 4 → Matrix (Fin L) (Fin L) ℂ) :
    diag4 R * diag4 R' = diag4 fun k => R k * R' k := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · by_cases hkl : k = l
    · subst hkl
      simp [diag4_apply, Matrix.mul_apply]
    · simp [diag4_apply, hkl]
  · intro k' _ hk'
    simp [diag4_apply, Ne.symm hk']
  · simp

theorem diag4_one : diag4 (fun _ => (1 : Matrix (Fin L) (Fin L) ℂ)) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [diag4_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = l <;> simp [hk]

theorem diag4_mulVec_apply (R : Fin 4 → Matrix (Fin L) (Fin L) ℂ) (y : Fin 4 × Fin L → ℂ)
    (k : Fin 4) (i : Fin L) : (diag4 R *ᵥ y) (k, i) = (R k *ᵥ fun j => y (k, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, diag4_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- In the coordinates of the four lists, the interleaved block matrix is block diagonal. -/
theorem reindex_listEquiv_ilv (A B C D : Matrix (Fin L) (Fin L) ℂ) :
    reindex (listEquiv L).symm (listEquiv L).symm (ilv (ilv A B) (ilv C D)) =
      diag4 ![A, B, C, D] := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, diag4_apply]
  fin_cases k <;> fin_cases l <;> simp [listEquiv, fourEquiv, ilv_apply]

/-! ### Changing coordinates from the interleaved order back to the lists -/

/-- From the interleaved order back to the four lists, followed by `R k` on list `k`. -/
def listConj (R : Fin 4 → Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin 4 × Fin L) (Fin (2 * (2 * L))) ℂ :=
  diag4 R * embMat (listEquiv L).symm.toEmbedding

/-- `R' k` on list `k`, followed by the passage to the interleaved order. -/
def listConj' (R' : Fin 4 → Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin (2 * (2 * L))) (Fin 4 × Fin L) ℂ :=
  (embMat (listEquiv L).symm.toEmbedding)ᵀ * diag4 R'

theorem listConj'_mul_listConj {R₀ R₁ R₂ R₃ R₀' R₁' R₂' R₃' : Matrix (Fin L) (Fin L) ℂ}
    (h₀ : R₀' * R₀ = 1) (h₁ : R₁' * R₁ = 1) (h₂ : R₂' * R₂ = 1) (h₃ : R₃' * R₃ = 1) :
    listConj' ![R₀', R₁', R₂', R₃'] * listConj ![R₀, R₁, R₂, R₃] = 1 := by
  have h : (fun k => ![R₀', R₁', R₂', R₃'] k * ![R₀, R₁, R₂, R₃] k) = fun _ => 1 := by
    funext k
    fin_cases k
    exacts [h₀, h₁, h₂, h₃]
  rw [listConj', listConj, Matrix.mul_assoc, ← Matrix.mul_assoc (diag4 _), diag4_mul, h,
    diag4_one, Matrix.one_mul, embMat_transpose_mul_self]

theorem listConj_mul_listConj' {R₀ R₁ R₂ R₃ R₀' R₁' R₂' R₃' : Matrix (Fin L) (Fin L) ℂ}
    (h₀ : R₀ * R₀' = 1) (h₁ : R₁ * R₁' = 1) (h₂ : R₂ * R₂' = 1) (h₃ : R₃ * R₃' = 1) :
    listConj ![R₀, R₁, R₂, R₃] * listConj' ![R₀', R₁', R₂', R₃'] = 1 := by
  have h : (fun k => ![R₀, R₁, R₂, R₃] k * ![R₀', R₁', R₂', R₃'] k) = fun _ => 1 := by
    funext k
    fin_cases k
    exacts [h₀, h₁, h₂, h₃]
  rw [listConj, listConj', Matrix.mul_assoc, ← Matrix.mul_assoc (embMat _),
    embMat_mul_transpose_equiv, Matrix.one_mul, diag4_mul, h, diag4_one]

theorem listConj_mul_ilv_mul (R₀ R₁ R₂ R₃ R₀' R₁' R₂' R₃' A B C D : Matrix (Fin L) (Fin L) ℂ) :
    listConj ![R₀, R₁, R₂, R₃] * ilv (ilv A B) (ilv C D) * listConj' ![R₀', R₁', R₂', R₃'] =
      diag4 ![R₀ * A * R₀', R₁ * B * R₁', R₂ * C * R₂', R₃ * D * R₃'] := by
  have h : listConj ![R₀, R₁, R₂, R₃] * ilv (ilv A B) (ilv C D) *
      listConj' ![R₀', R₁', R₂', R₃'] = diag4 ![R₀, R₁, R₂, R₃] *
        reindex (listEquiv L).symm (listEquiv L).symm (ilv (ilv A B) (ilv C D)) *
          diag4 ![R₀', R₁', R₂', R₃'] := by
    rw [reindex_eq_embMat, listConj, listConj']
    simp only [Matrix.mul_assoc]
  rw [h, reindex_listEquiv_ilv, diag4_mul, diag4_mul]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem listConj'_mulVec_apply (R' : Fin 4 → Matrix (Fin L) (Fin L) ℂ)
    (y : Fin 4 × Fin L → ℂ) (k : Fin 4) (i : Fin L) :
    (listConj' R' *ᵥ y) (listEquiv L (k, i)) = (R' k *ᵥ fun j => y (k, j)) i := by
  rw [listConj', ← Matrix.mulVec_mulVec, embMat_transpose_mulVec]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  exact diag4_mulVec_apply R' y k i

end TransitiveOperators
