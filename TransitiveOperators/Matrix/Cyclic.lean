module

public import Mathlib

/-!
# Triangular cyclic nilpotent matrices

Facts about square matrices on `Fin m` (with the standard order of `Fin m`) used in Section 2 of
the manuscript.

* `ShiftLike S`: `S` is strictly lower triangular with nonzero subdiagonal. If the first nonzero
  coordinate of `z` is at index `a`, every vector supported on the indices `> a` is `f(S) z` for a
  polynomial `f` without constant term (`ShiftLike.exists_poly`); in particular `S` is nilpotent
  and every vector is `h(S) e₀` (`ShiftLike.exists_aeval_mulVec_e0`).
* The Krylov matrix of a `ShiftLike` matrix `A` (columns `Aᵏ e₀`) is lower triangular, invertible
  with lower triangular inverse, and conjugates `A` to the standard shift
  (`ShiftLike.exists_krylov`).
* Conjugation by a lower triangular invertible matrix preserves `ShiftLike` (`ShiftLike.conj`).
* The commutant of a cyclic matrix consists of polynomials in it, without constant term for
  nilpotent elements (`exists_eq_aeval_coeff_zero`).
* Every nilpotent matrix is similar to a strictly lower triangular one
  (`exists_conj_strictLower`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix

namespace TransitiveOperators

variable {m : ℕ}

/-- `S` is strictly lower triangular for the standard order of `Fin m`. -/
def StrictLower (S : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ i j : Fin m, (i : ℕ) ≤ j → S i j = 0

/-- `S` is lower triangular for the standard order of `Fin m`. -/
def LowerTri (S : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ i j : Fin m, (i : ℕ) < j → S i j = 0

/-- `S` is strictly lower triangular with nonzero subdiagonal entries `S (j+1) j`. -/
def ShiftLike (S : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  StrictLower S ∧ ∀ i j : Fin m, (i : ℕ) = j + 1 → S i j ≠ 0

/-- The first standard basis vector of `Fin m → ℂ` (the zero vector if `m = 0`). -/
def e0 (m : ℕ) : Fin m → ℂ := fun j => if (j : ℕ) = 0 then 1 else 0

/-- The standard shift `e_j ↦ e_{j+1}`. -/
def shiftMat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := fun i j => if (i : ℕ) = j + 1 then 1 else 0

/-- The Krylov matrix of `A`: its `k`-th column is `Aᵏ e₀`. -/
def krylov (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i k => ((A ^ (k : ℕ)) *ᵥ e0 m) i

theorem ShiftLike.strictLower {S : Matrix (Fin m) (Fin m) ℂ} (hS : ShiftLike S) :
    StrictLower S := hS.1

theorem shiftLike_shiftMat : ShiftLike (shiftMat m) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · simp only [shiftMat]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · simp [shiftMat, hij]

/-! ### Supports of iterates -/

section Support

variable {S : Matrix (Fin m) (Fin m) ℂ}

theorem StrictLower.mulVec_eq_zero (hS : StrictLower S) {a : ℕ} {z : Fin m → ℂ}
    (hz : ∀ j : Fin m, (j : ℕ) < a → z j = 0) (j : Fin m) (hj : (j : ℕ) < a + 1) :
    (S *ᵥ z) j = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < a
  · rw [hz l hl, mul_zero]
  · rw [hS j l (by omega), zero_mul]

theorem StrictLower.mulVec_apply_of_eq (hS : StrictLower S) {a : ℕ} {z : Fin m → ℂ}
    (hz : ∀ j : Fin m, (j : ℕ) < a → z j = 0) {i l : Fin m} (hi : (i : ℕ) = a + 1)
    (hl : (l : ℕ) = a) : (S *ᵥ z) i = S i l * z l := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single l (fun l' _ hl' => ?_) (by simp)
  by_cases h : (l' : ℕ) < a
  · rw [hz l' h, mul_zero]
  · have : (l' : ℕ) ≠ a := fun h' => hl' (Fin.ext (by omega))
    rw [hS i l' (by omega), zero_mul]

theorem StrictLower.pow_mulVec_eq_zero (hS : StrictLower S) {a : ℕ} {z : Fin m → ℂ}
    (hz : ∀ j : Fin m, (j : ℕ) < a → z j = 0) (k : ℕ) (j : Fin m) (hj : (j : ℕ) < a + k) :
    ((S ^ k) *ᵥ z) j = 0 := by
  induction k generalizing j with
  | zero => simpa using hz j (by simpa using hj)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hS.mulVec_eq_zero ih j (by omega)

theorem StrictLower.pow_eq_zero (hS : StrictLower S) : S ^ m = 0 := by
  ext i j
  have := hS.pow_mulVec_eq_zero (a := 0) (z := Pi.single j 1)
    (fun _ h => absurd h (Nat.not_lt_zero _)) m i (by have := i.isLt; omega)
  simpa [Matrix.mulVec_single_one] using this

theorem StrictLower.isNilpotent (hS : StrictLower S) : IsNilpotent S := ⟨m, hS.pow_eq_zero⟩

theorem ShiftLike.pow_mulVec_ne_zero (hS : ShiftLike S) {a : ℕ} {z : Fin m → ℂ}
    (hz : ∀ j : Fin m, (j : ℕ) < a → z j = 0) (ha : ∀ j : Fin m, (j : ℕ) = a → z j ≠ 0)
    (k : ℕ) (j : Fin m) (hj : (j : ℕ) = a + k) : ((S ^ k) *ᵥ z) j ≠ 0 := by
  induction k generalizing j with
  | zero => simpa using ha j (by simpa using hj)
  | succ k ih =>
    have hl : a + k < m := by have := j.isLt; omega
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      hS.1.mulVec_apply_of_eq (hS.1.pow_mulVec_eq_zero hz k) (l := ⟨a + k, hl⟩) (by omega) rfl]
    exact mul_ne_zero (hS.2 j _ (by simp only; omega)) (ih _ rfl)

/-- **Reachability.** If the first nonzero coordinate of `z` is at index `a`, every vector
supported on the indices `> a` is `f(S) z` for a polynomial `f` without constant term. -/
theorem ShiftLike.exists_poly (hS : ShiftLike S) {a : ℕ} {z : Fin m → ℂ}
    (hz : ∀ j : Fin m, (j : ℕ) < a → z j = 0) (ha : ∀ j : Fin m, (j : ℕ) = a → z j ≠ 0)
    (v : Fin m → ℂ) (hv : ∀ j : Fin m, (j : ℕ) ≤ a → v j = 0) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = v := by
  suffices H : ∀ c : ℕ, ∀ v : Fin m → ℂ, (∀ j : Fin m, (j : ℕ) ≤ a → v j = 0) →
      (∀ j : Fin m, (j : ℕ) < m - c → v j = 0) →
      ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = v from
    H m v hv (fun j hj => by omega)
  intro c
  induction c with
  | zero =>
    intro v _ hv
    refine ⟨0, by simp, ?_⟩
    ext j
    simp [hv j (by have := j.isLt; omega)]
  | succ c ih =>
    intro v hva hvc
    by_cases hb : m - (c + 1) ≤ a ∨ m ≤ c
    · refine ih v hva fun j hj => ?_
      by_cases h : (j : ℕ) ≤ a
      · exact hva j h
      · exact hvc j (by omega)
    · rw [not_or, not_le, not_le] at hb
      obtain ⟨hba, hcm⟩ := hb
      have hbm : m - (c + 1) < m := by omega
      set b := m - (c + 1) with hbdef
      set w := (S ^ (b - a)) *ᵥ z with hw
      have hw0 : ∀ j : Fin m, (j : ℕ) < b → w j = 0 := fun j hj =>
        hS.1.pow_mulVec_eq_zero hz (b - a) j (by omega)
      have hwb : w ⟨b, hbm⟩ ≠ 0 := hS.pow_mulVec_ne_zero hz ha (b - a) _ (by simp only; omega)
      set r := v ⟨b, hbm⟩ / w ⟨b, hbm⟩ with hr
      have h1 : ∀ j : Fin m, (j : ℕ) ≤ a → (v - r • w) j = 0 := fun j hj => by
        simp [hva j hj, hw0 j (by omega)]
      have h2 : ∀ j : Fin m, (j : ℕ) < m - c → (v - r • w) j = 0 := fun j hj => by
        by_cases hjb : (j : ℕ) < b
        · simp [hvc j (by omega), hw0 j hjb]
        · have hj : j = ⟨b, hbm⟩ := Fin.ext (by simp only; omega)
          subst hj
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr]
          field_simp
          ring
      obtain ⟨f, hf0, hf⟩ := ih (v - r • w) h1 h2
      refine ⟨f + C r * X ^ (b - a), ?_, ?_⟩
      · have : b - a ≠ 0 := by omega
        simp only [coeff_add, hf0, coeff_C_mul, coeff_X_pow, zero_add]
        rw [ite_eq_right_iff.2 fun h => absurd h.symm this, mul_zero]
      · rw [map_add, Matrix.add_mulVec, hf, map_mul, aeval_C, map_pow, aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
          ← hw, sub_add_cancel]

end Support

/-! ### Cyclicity -/

section Cyclic

variable {S : Matrix (Fin m) (Fin m) ℂ}

/-- A `ShiftLike` matrix is cyclic with cyclic vector `e₀`. -/
theorem ShiftLike.exists_aeval_mulVec_e0 (hS : ShiftLike S) (v : Fin m → ℂ) :
    ∃ h : ℂ[X], aeval S h *ᵥ e0 m = v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, funext fun j => j.elim0⟩
  · set c := v ⟨0, hm⟩ with hc
    have h1 : ∀ j : Fin m, (j : ℕ) ≤ 0 → (v - c • e0 m) j = 0 := fun j hj => by
      have : j = ⟨0, hm⟩ := Fin.ext (by simp only; omega)
      subst this
      simp [e0, hc]
    obtain ⟨f, -, hf⟩ := hS.exists_poly (a := 0) (z := e0 m)
      (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj => by simp [e0, hj])
      (v - c • e0 m) h1
    refine ⟨f + C c, ?_⟩
    rw [map_add, Matrix.add_mulVec, hf, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_add_cancel]

theorem aeval_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {S Y : Matrix ι ι ℂ}
    (hY : Commute S Y) (p : ℂ[X]) : Commute (aeval S p) Y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c Y).mul_left (hY.pow_left n)

/-- The commutant of a cyclic matrix consists of polynomials in it. -/
theorem exists_eq_aeval_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Y : Matrix ι ι ℂ} {e : ι → ℂ} (hcyc : ∀ v : ι → ℂ, ∃ h : ℂ[X], aeval S h *ᵥ e = v)
    (hY : Commute S Y) : ∃ g : ℂ[X], Y = aeval S g := by
  obtain ⟨g, hg⟩ := hcyc (Y *ᵥ e)
  refine ⟨g, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  obtain ⟨h, rfl⟩ := hcyc v
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  calc Y *ᵥ (aeval S h *ᵥ e) = aeval S h *ᵥ (Y *ᵥ e) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (aeval_commute hY h).eq]
    _ = aeval S h *ᵥ (aeval S g *ᵥ e) := by rw [hg]
    _ = aeval S g *ᵥ (aeval S h *ᵥ e) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_comm]

/-- The commutant of a cyclic nilpotent matrix: a nilpotent matrix commuting with it is a
polynomial in it without constant term. -/
theorem exists_eq_aeval_coeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Y : Matrix ι ι ℂ} {e : ι → ℂ} (hcyc : ∀ v : ι → ℂ, ∃ h : ℂ[X], aeval S h *ᵥ e = v)
    (hY : Commute S Y) (hS : IsNilpotent S) (hYn : IsNilpotent Y) :
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ Y = aeval S g := by
  obtain ⟨g, rfl⟩ := exists_eq_aeval_of_commute hcyc hY
  refine ⟨g - C (g.coeff 0), by simp, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  · have hcomm : ∀ p q : ℂ[X], Commute (aeval S p) (aeval S q) := fun p q => by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    have hsplit : aeval S g = aeval S (divX g * X) + algebraMap ℂ (Matrix ι ι ℂ) (g.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add g]
      rw [map_add, aeval_C]
    have hN : IsNilpotent (aeval S (divX g * X)) := by
      rw [map_mul, aeval_X]
      exact (aeval_commute (Commute.refl S) (divX g)).isNilpotent_mul_left hS
    have hc : IsNilpotent (algebraMap ℂ (Matrix ι ι ℂ) (g.coeff 0)) := by
      have : algebraMap ℂ (Matrix ι ι ℂ) (g.coeff 0) = aeval S g - aeval S (divX g * X) := by
        rw [hsplit]; abel
      rw [this]
      exact (hcomm g (divX g * X)).isNilpotent_sub hYn hN
    have h0 : g.coeff 0 = 0 :=
      ((IsNilpotent.map_iff (algebraMap ℂ (Matrix ι ι ℂ)).injective).1 hc).eq_zero
    simp [h0]

end Cyclic

/-! ### Krylov matrices and lower triangular conjugation -/

section Krylov

variable {A : Matrix (Fin m) (Fin m) ℂ}

theorem LowerTri.isLowerTriangular {P : Matrix (Fin m) (Fin m) ℂ} (h : LowerTri P) :
    P.IsLowerTriangular := fun i j hij => h i j (Fin.lt_def.1 (OrderDual.toDual_lt_toDual.1 hij))

theorem lowerTri_of_isLowerTriangular {P : Matrix (Fin m) (Fin m) ℂ}
    (h : P.IsLowerTriangular) : LowerTri P := fun _ _ hij =>
  h (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 hij))

theorem LowerTri.isUnit_det {P : Matrix (Fin m) (Fin m) ℂ} (h : LowerTri P)
    (hd : ∀ i, P i i ≠ 0) : IsUnit P.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular P h.isLowerTriangular]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hd i

theorem LowerTri.inv {P : Matrix (Fin m) (Fin m) ℂ} (h : LowerTri P) (hd : IsUnit P.det) :
    LowerTri P⁻¹ := by
  have := Matrix.invertibleOfIsUnitDet P hd
  exact lowerTri_of_isLowerTriangular
    (Matrix.blockTriangular_inv_of_blockTriangular h.isLowerTriangular)

/-- If `Q` and `Q'` are lower triangular and `Q' * Q = 1`, their diagonal entries are nonzero. -/
theorem LowerTri.diag_ne_zero {Q Q' : Matrix (Fin m) (Fin m) ℂ} (hQ : LowerTri Q)
    (hQ' : LowerTri Q') (h : Q' * Q = 1) (i : Fin m) : Q i i ≠ 0 ∧ Q' i i ≠ 0 := by
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at this
  · exact ⟨right_ne_zero_of_mul_eq_one this, left_ne_zero_of_mul_eq_one this⟩
  · intro k _ hk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
    · rw [hQ k i h, mul_zero]
    · rw [hQ' i k h, zero_mul]
  · simp

/-- Conjugation by a lower triangular invertible matrix preserves `ShiftLike`. -/
theorem ShiftLike.conj {M Q Q' : Matrix (Fin m) (Fin m) ℂ} (hM : ShiftLike M)
    (hQ : LowerTri Q) (hQ' : LowerTri Q') (h : Q' * Q = 1) : ShiftLike (Q * M * Q') := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (i : ℕ) < l
    · rw [hQ i l h1]; ring
    by_cases h2 : (l : ℕ) ≤ k
    · rw [hM.1 l k h2]; ring
    · rw [hQ' k j (by omega)]; ring
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · exact mul_ne_zero (mul_ne_zero (hQ.diag_ne_zero hQ' h i).1 (hM.2 i j hij))
          (hQ.diag_ne_zero hQ' h j).2
      · intro l _ hl
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with h1 | h1
        · rw [hM.1 l j (by omega)]; ring
        · rw [hQ i l h1]; ring
      · simp
    · intro k _ hk
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h1 | h1
      · rw [hQ' k j h1]; ring
      · by_cases h2 : (i : ℕ) < l
        · rw [hQ i l h2]; ring
        · rw [hM.1 l k (by omega)]; ring
    · simp

theorem StrictLower.mul_krylov (hA : StrictLower A) : A * krylov A = krylov A * shiftMat m := by
  ext i k
  have lhs : (A * krylov A) i k = ((A ^ ((k : ℕ) + 1)) *ᵥ e0 m) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, krylov]
  rw [lhs, Matrix.mul_apply]
  by_cases hk : (k : ℕ) + 1 < m
  · rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
    · simp [shiftMat, krylov]
    · intro l _ hl
      simp only [shiftMat]
      rw [ite_eq_right_iff.2 fun h => absurd (Fin.ext h) hl, mul_zero]
    · simp
  · have hk' : (k : ℕ) + 1 = m := by have := k.isLt; omega
    rw [hk', hA.pow_eq_zero, Matrix.zero_mulVec, Pi.zero_apply]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [shiftMat]
    rw [ite_eq_right_iff.2 fun h => absurd h (by have := l.isLt; omega), mul_zero]

theorem StrictLower.krylov_lowerTri (hA : StrictLower A) : LowerTri (krylov A) := fun i k hik =>
  hA.pow_mulVec_eq_zero (a := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) k i (by omega)

theorem ShiftLike.krylov_apply_self_ne_zero (hA : ShiftLike A) (i : Fin m) :
    krylov A i i ≠ 0 :=
  hA.pow_mulVec_ne_zero (a := 0) (z := e0 m) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j hj => by simp [e0, hj]) i i (by omega)

/-- A `ShiftLike` matrix is conjugate to the standard shift by a lower triangular invertible
matrix (its Krylov matrix) whose inverse is lower triangular. -/
theorem ShiftLike.exists_krylov (hA : ShiftLike A) : ∃ P P' : Matrix (Fin m) (Fin m) ℂ,
    P' * P = 1 ∧ P * P' = 1 ∧ LowerTri P ∧ LowerTri P' ∧ A * P = P * shiftMat m := by
  have hP := hA.1.krylov_lowerTri
  have hdet := hP.isUnit_det hA.krylov_apply_self_ne_zero
  exact ⟨krylov A, (krylov A)⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
    hP, hP.inv hdet, hA.1.mul_krylov⟩

end Krylov

/-! ### Nilpotent matrices are similar to strictly lower triangular ones -/

section Triangularize

open Module

universe u

/-- A nilpotent endomorphism of a finite-dimensional space has a basis in which each basis vector
is mapped into the span of the later ones. -/
theorem exists_basis_strictLower (K : Type*) [Field K] (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ f : V →ₗ[K] V, IsNilpotent f →
        ∃ b : Basis (Fin n) K V, ∀ j : Fin n, f (b j) ∈ Submodule.span K (b '' {k | j < k}) := by
  induction n with
  | zero =>
    intro V _ _ _ hV f _
    exact ⟨Module.finBasisOfFinrankEq K V hV, fun j => j.elim0⟩
  | succ n ih =>
    intro V _ _ _ hV f hf
    have hlt : LinearMap.range f < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop => ?_
      have hinj : Function.Injective f :=
        LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 htop)
      obtain ⟨k, hk⟩ := hf
      have hinjk : Function.Injective (f ^ k) := by
        rw [FunLike.coe_pow_eq_iterate]; exact hinj.iterate k
      rw [hk] at hinjk
      have : Subsingleton V := ⟨fun x y => hinjk (by simp)⟩
      have := Module.finrank_zero_of_subsingleton (R := K) (M := V)
      omega
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra h
      exact hφ0 (LinearMap.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
    have hWrank : finrank K (LinearMap.ker φ) = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun c =>
        ⟨(c / φ y) • y, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hy]⟩
      rw [h2, finrank_top, Module.finrank_self] at h1
      omega
    have hmaps : Set.MapsTo f (LinearMap.ker φ) (LinearMap.ker φ) := fun v _ =>
      hφ (LinearMap.mem_range_self f v)
    obtain ⟨bW, hbW⟩ := ih (LinearMap.ker φ) hWrank (f.restrict hmaps)
      (Module.End.isNilpotent.restrict hmaps hf)
    have hli : ∀ (c : K), ∀ x ∈ LinearMap.ker φ, c • y + x = 0 → c = 0 := by
      intro c x hx h
      have := congrArg φ h
      rw [map_add, map_smul, LinearMap.mem_ker.1 hx, add_zero, map_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hy
    have hsp : ∀ z : V, ∃ c : K, z + c • y ∈ LinearMap.ker φ := by
      intro z
      refine ⟨-(φ z / φ y), ?_⟩
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hy,
        add_neg_cancel]
    set b := Basis.mkFinCons y bW hli hsp with hb
    have hb0 : b 0 = y := by simp [hb]
    have hbs : ∀ k : Fin n, b k.succ = (bW k : V) := fun k => by simp [hb]
    have hmem : ∀ (w : LinearMap.ker φ) (s : Set (Fin n)), w ∈ Submodule.span K (bW '' s) →
        (w : V) ∈ Submodule.span K (b '' (Fin.succ '' s)) := by
      intro w s hw
      have := Submodule.mem_map_of_mem (f := (LinearMap.ker φ).subtype) hw
      rw [Submodule.map_span, Set.image_image] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k.succ, ⟨k, hk, rfl⟩, hbs k⟩
    refine ⟨b, fun j => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [hb0]
      have hfy : f y ∈ LinearMap.ker φ := hφ (LinearMap.mem_range_self f y)
      have h1 : (⟨f y, hfy⟩ : LinearMap.ker φ) ∈ Submodule.span K (bW '' Set.univ) := by
        rw [Set.image_univ, bW.span_eq]; trivial
      refine Submodule.span_mono (Set.image_mono ?_) (hmem _ _ h1)
      rintro _ ⟨k, -, rfl⟩
      exact Fin.succ_pos k
    · rw [hbs k]
      have h1 := hmem _ _ (hbW k)
      refine Submodule.span_mono (Set.image_mono ?_) h1
      rintro _ ⟨l, hl, rfl⟩
      exact Fin.succ_lt_succ_iff.2 hl

/-- Every nilpotent matrix is similar to a strictly lower triangular one. -/
theorem exists_conj_strictLower {d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) :
    ∃ P P' : Matrix (Fin d) (Fin d) ℂ, P' * P = 1 ∧ P * P' = 1 ∧ StrictLower (P' * t * P) := by
  have hnil : IsNilpotent (Matrix.toLin' t) := ht.map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d))
  obtain ⟨b, hb⟩ := exists_basis_strictLower ℂ d (Fin d → ℂ) (by simp) _ hnil
  refine ⟨(Pi.basisFun ℂ (Fin d)).toMatrix b, b.toMatrix (Pi.basisFun ℂ (Fin d)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have key : b.toMatrix (Pi.basisFun ℂ (Fin d)) * t * (Pi.basisFun ℂ (Fin d)).toMatrix b =
      LinearMap.toMatrix b b (Matrix.toLin' t) := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b (Pi.basisFun ℂ (Fin d)) b
      (Pi.basisFun ℂ (Fin d)), LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply',
      Matrix.toMatrix'_mulVecLin]
  rw [key]
  intro i j hij
  rw [LinearMap.toMatrix_apply]
  by_contra hne
  have := (b.mem_span_image).1 (hb j) (Finsupp.mem_support_iff.2 hne)
  simp only [Set.mem_ofPred_eq, Fin.lt_def] at this
  omega

end Triangularize

end TransitiveOperators
