module

public import TransitiveOperators.Matrix.BinOp

/-!
# Matrices of embeddings and changes of coordinates

For an embedding `f : κ ↪ ι` of index types, `embMat f : Matrix ι κ ℂ` is the `0/1` matrix whose
`k`-th column is the basis vector `e_{f k}`. Placing a matrix `A` on the image of `f` is
`embMat f * A * (embMat f)ᵀ`, and `(embMat f)ᵀ * embMat f = 1`.

* `slotConj f R` acts as `R` on the image of `f` and as the identity elsewhere; it is
  multiplicative in `R`.
* For rectangular `W`, `W'` with `W' W = 1` and `W W' = 1`, the change of coordinates
  `X ↦ W X W'` is an algebra homomorphism (`conjAlgHom`), so it commutes with polynomial
  evaluation and transports nilpotency, cyclic vectors and reachability.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix

namespace TransitiveOperators

variable {ι κ ν : Type*} [DecidableEq ι]

/-! ### Matrices of embeddings -/

/-- The `0/1` matrix of an embedding `f : κ ↪ ι`: its `k`-th column is `e_{f k}`. -/
def embMat (f : κ ↪ ι) : Matrix ι κ ℂ := Matrix.of fun i k => if f k = i then 1 else 0

theorem embMat_apply (f : κ ↪ ι) (i : ι) (k : κ) : embMat f i k = if f k = i then 1 else 0 :=
  rfl

theorem embMat_transpose_mul_self [Fintype ι] [DecidableEq κ] (f : κ ↪ ι) :
    (embMat f)ᵀ * embMat f = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (f k)]
  · simp [embMat_apply, f.injective.eq_iff, eq_comm]
  · intro i _ hi
    simp [embMat_apply, Ne.symm hi]
  · simp

theorem embMat_trans [Fintype ν] [DecidableEq ν] (f : κ ↪ ν) (g : ν ↪ ι) :
    embMat (f.trans g) = embMat g * embMat f := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)]
  · simp [embMat_apply]
  · intro j _ hj
    simp [embMat_apply, Ne.symm hj]
  · simp

theorem embMat_mul_transpose_equiv [Fintype κ] (e : κ ≃ ι) :
    embMat e.toEmbedding * (embMat e.toEmbedding)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm i)]
  · simp [embMat_apply]
  · intro k _ hk
    have : e k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [embMat_apply, this]
  · simp

theorem reindex_eq_embMat [Fintype κ] (e : κ ≃ ι) (M : Matrix κ κ ℂ) :
    reindex e e M = embMat e.toEmbedding * M * (embMat e.toEmbedding)ᵀ := by
  ext i j
  rw [reindex_apply, submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
    · simp [embMat_apply]
    · intro k _ hk
      have : e k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [embMat_apply, this]
    · simp
  · intro k _ hk
    have : e k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [embMat_apply, this]
  · simp

theorem embMat_conj_apply [Fintype κ] (f : κ ↪ ι) (A : Matrix κ κ ℂ) (i j : ι) :
    (embMat f * A * (embMat f)ᵀ) i j = ∑ k, ∑ l, if f k = i ∧ f l = j then A k l else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, embMat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

theorem embMat_mulVec_apply [Fintype κ] (f : κ ↪ ι) (w : κ → ℂ) (i : ι) :
    (embMat f *ᵥ w) i = ∑ k, if f k = i then w k else 0 := by
  simp only [Matrix.mulVec, dotProduct, embMat_apply, ite_mul, one_mul, zero_mul]

theorem embMat_transpose_mulVec [Fintype ι] (f : κ ↪ ι) (z : ι → ℂ) :
    (embMat f)ᵀ *ᵥ z = fun k => z (f k) := by
  ext k
  simp [Matrix.mulVec, dotProduct, embMat_apply]

theorem embMat_mulVec_apply_of_forall_ne [Fintype κ] (f : κ ↪ ι) (w : κ → ℂ) {i : ι}
    (hi : ∀ k, f k ≠ i) : (embMat f *ᵥ w) i = 0 := by
  simp [Matrix.mulVec, dotProduct, embMat_apply, hi]

/-- Polynomials without constant term commute with placing a matrix on the image of `f`. -/
theorem aeval_embMat_conj [Fintype ι] [Fintype κ] [DecidableEq κ] (f : κ ↪ ι)
    (A : Matrix κ κ ℂ) {p : ℂ[X]} (hp : p.coeff 0 = 0) :
    aeval (embMat f * A * (embMat f)ᵀ) p = embMat f * aeval A p * (embMat f)ᵀ := by
  have hpow : ∀ k, 0 < k →
      (embMat f * A * (embMat f)ᵀ) ^ k = embMat f * A ^ k * (embMat f)ᵀ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp
      · rw [pow_succ, ih hk', pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (embMat f)ᵀ (embMat f), embMat_transpose_mul_self, Matrix.one_mul]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hp]
  · rw [hpow k hk, Matrix.mul_smul, Matrix.smul_mul]

/-- A strictly lower triangular matrix placed along an order-preserving embedding stays strictly
lower triangular. -/
theorem StrictLower.embMat_conj {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : StrictLower A)
    (f : Fin d ↪ Fin m) (hf : ∀ a b : Fin d, (a : ℕ) < b → (f a : ℕ) < f b) :
    StrictLower (embMat f * A * (embMat f)ᵀ) := by
  intro i j hij
  rw [embMat_conj_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact hA a b (not_lt.1 fun hba => not_le.2 (hf b a hba) hij)

/-! ### Acting on one slot -/

section Slot

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The matrix acting as `R` on the coordinates in the image of `f` and as the identity
elsewhere. -/
def slotConj (f : κ ↪ ι) (R : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  1 + embMat f * (R - 1) * (embMat f)ᵀ

theorem slotConj_mul_embMat (f : κ ↪ ι) (R : Matrix κ κ ℂ) :
    slotConj f R * embMat f = embMat f * R := by
  simp only [slotConj, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    embMat_transpose_mul_self, Matrix.mul_one, Matrix.mul_sub]
  abel

theorem embMat_transpose_mul_slotConj (f : κ ↪ ι) (R : Matrix κ κ ℂ) :
    (embMat f)ᵀ * slotConj f R = R * (embMat f)ᵀ := by
  simp only [slotConj, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    embMat_transpose_mul_self, Matrix.one_mul, Matrix.sub_mul]
  abel

theorem slotConj_mul_slotConj (f : κ ↪ ι) (R R' : Matrix κ κ ℂ) :
    slotConj f R * slotConj f R' = slotConj f (R * R') := by
  have key : embMat f * (R - 1) * (embMat f)ᵀ * (embMat f * (R' - 1) * (embMat f)ᵀ) =
      embMat f * ((R - 1) * (R' - 1)) * (embMat f)ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (embMat f)ᵀ (embMat f), embMat_transpose_mul_self, Matrix.one_mul]
  have hR : R * R' - 1 = (R - 1) + (R' - 1) + (R - 1) * (R' - 1) := by noncomm_ring
  rw [slotConj, slotConj, slotConj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, key, hR, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  abel

omit [Fintype ι] in
theorem slotConj_one (f : κ ↪ ι) : slotConj f 1 = 1 := by
  simp [slotConj]

theorem slotConj_conj_embMat (f : κ ↪ ι) (R A R' : Matrix κ κ ℂ) :
    slotConj f R * (embMat f * A * (embMat f)ᵀ) * slotConj f R' =
      embMat f * (R * A * R') * (embMat f)ᵀ := by
  calc slotConj f R * (embMat f * A * (embMat f)ᵀ) * slotConj f R'
      = (slotConj f R * embMat f) * A * ((embMat f)ᵀ * slotConj f R') := by
        simp only [Matrix.mul_assoc]
    _ = embMat f * (R * A * R') * (embMat f)ᵀ := by
        rw [slotConj_mul_embMat, embMat_transpose_mul_slotConj]
        simp only [Matrix.mul_assoc]

theorem slotConj_mulVec_apply_self (f : κ ↪ ι) (R : Matrix κ κ ℂ) (v : ι → ℂ) (k : κ) :
    (slotConj f R *ᵥ v) (f k) = (R *ᵥ fun l => v (f l)) k := by
  have h := congrArg (fun M => (M *ᵥ v) k) (embMat_transpose_mul_slotConj f R)
  simp only [← Matrix.mulVec_mulVec, embMat_transpose_mulVec] at h
  exact h

theorem slotConj_mulVec_embMat_mulVec (f : κ ↪ ι) (R : Matrix κ κ ℂ) (w : κ → ℂ) :
    slotConj f R *ᵥ (embMat f *ᵥ w) = embMat f *ᵥ (R *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, slotConj_mul_embMat, ← Matrix.mulVec_mulVec]

end Slot

/-! ### Changes of coordinates -/

section Conj

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {W : Matrix ι κ ℂ} {W' : Matrix κ ι ℂ}

/-- The change of coordinates `X ↦ W X W'` for `W' W = 1` and `W W' = 1`, as an algebra
homomorphism. -/
def conjAlgHom (W : Matrix ι κ ℂ) (W' : Matrix κ ι ℂ) (h₁ : W' * W = 1) (h₂ : W * W' = 1) :
    Matrix κ κ ℂ →ₐ[ℂ] Matrix ι ι ℂ where
  toFun X := W * X * W'
  map_one' := by rw [Matrix.mul_one, h₂]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W' W, h₁, Matrix.one_mul]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, h₂]

theorem conjAlgHom_apply (h₁ : W' * W = 1) (h₂ : W * W' = 1) (X : Matrix κ κ ℂ) :
    conjAlgHom W W' h₁ h₂ X = W * X * W' := rfl

theorem aeval_conj (h₁ : W' * W = 1) (h₂ : W * W' = 1) (X : Matrix κ κ ℂ) (f : ℂ[X]) :
    aeval (W * X * W') f = W * aeval X f * W' := by
  rw [← conjAlgHom_apply h₁ h₂, aeval_algHom_apply, conjAlgHom_apply]

theorem isNilpotent_conj (h₁ : W' * W = 1) (h₂ : W * W' = 1) {X : Matrix κ κ ℂ}
    (hX : IsNilpotent X) : IsNilpotent (W * X * W') := by
  rw [← conjAlgHom_apply h₁ h₂]
  exact hX.map _

theorem exists_aeval_conj_mulVec (h₁ : W' * W = 1) (h₂ : W * W' = 1) {X : Matrix κ κ ℂ}
    {e : κ → ℂ} (hcyc : ∀ v, ∃ g : ℂ[X], aeval X g *ᵥ e = v) (v : ι → ℂ) :
    ∃ g : ℂ[X], aeval (W * X * W') g *ᵥ (W *ᵥ e) = v := by
  obtain ⟨g, hg⟩ := hcyc (W' *ᵥ v)
  refine ⟨g, ?_⟩
  rw [aeval_conj h₁ h₂, Matrix.mulVec_mulVec, Matrix.mul_assoc, h₁, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hg, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]

theorem aeval_conj_mulVec_eq (h₁ : W' * W = 1) (h₂ : W * W' = 1) {X : Matrix κ κ ℂ}
    {z v : ι → ℂ} {f : ℂ[X]} (hf : aeval X f *ᵥ (W' *ᵥ z) = W' *ᵥ v) :
    aeval (W * X * W') f *ᵥ z = v := by
  rw [aeval_conj h₁ h₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf,
    Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]

theorem conj_pow (h₁ : W' * W = 1) (h₂ : W * W' = 1) (X : Matrix κ κ ℂ) (k : ℕ) :
    (W * X * W') ^ k = W * X ^ k * W' := by
  rw [← conjAlgHom_apply h₁ h₂, ← map_pow, conjAlgHom_apply]

/-- The change of coordinates carries the ranges of the powers of `X` to those of `W X W'`. -/
theorem mem_range_conj_pow_iff (h₁ : W' * W = 1) (h₂ : W * W' = 1) (X : Matrix κ κ ℂ)
    (k : ℕ) (v : ι → ℂ) :
    v ∈ LinearMap.range (Matrix.mulVecLin ((W * X * W') ^ k)) ↔
      W' *ᵥ v ∈ LinearMap.range (Matrix.mulVecLin (X ^ k)) := by
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, conj_pow h₁ h₂]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨W' *ᵥ u, ?_⟩
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  · rintro ⟨u, hu⟩
    refine ⟨W *ᵥ u, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (W * X ^ k), h₁, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]

end Conj

/-- A vector from which every vector is reached by a polynomial in `S` is a cyclic vector. -/
theorem span_range_pow_mulVec_eq_top [Fintype ι] {S : Matrix ι ι ℂ} {e : ι → ℂ}
    (h : ∀ v, ∃ g : ℂ[X], aeval S g *ᵥ e = v) :
    Submodule.span ℂ (Set.range fun k : ℕ => (S ^ k) *ᵥ e) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro v -
  obtain ⟨g, rfl⟩ := h v
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end TransitiveOperators
