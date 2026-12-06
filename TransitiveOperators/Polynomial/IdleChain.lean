module

public import TransitiveOperators.Polynomial.Grading

/-!
# Graded chains for Lemma `idle` (§12)

The last paragraph of the proof of Lemma `idle` ("Join the chains in grade order"). Let `A` be
a cyclic nilpotent on `ℂ^κ` with chain `b_0, …, b_{L-1}` (`A b_l = b_{l+1}`, `A b_{L-1} = 0`),
`L ≡ 1 mod q`. On `ℂ^q ⊗ ℂ^κ` put `B = diag(ω^k) ⊗ A` and `H = H₀ ⊗ 1`, `H₀ u_k = u_{k-1}`, so
that `H B = ω B H`. The vectors `w_m = Σ_k ω^{km} u_k ⊗ b_{m mod L}`, `m < qL`, form a basis
(finite Fourier transform), `H w_m = ω^m w_m`, and `B w_m = w_{m+1}` except at the ends of the
`q` chains `L ∣ m + 1`, where `B w_m = 0`. Sending these chain ends to `c w_{m+1}` (`c ≠ 0`)
gives a cyclic nilpotent `B + c E`, graded by `H` with cyclic vector `w_0` of grade `0`
(`exists_gradedChain`). The perturbation `E` does not depend on `c`.

Gradings are carried along changes of coordinates between index types of the same size
(`IsGraded.conj_of_card_eq`) and along reindexings (`IsGraded.reindex`), and the standard shift
is graded by `diag(ω^m)` (`isGraded_shift`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix

namespace TransitiveOperators

section Conj

variable {q : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A change of coordinates `X ↦ P X P'` between index types of the same size carries gradings to
gradings. -/
theorem IsGraded.conj_of_card_eq {t G : Matrix ι ι ℂ} {e : ι → ℂ} (h : IsGraded q t G e)
    {P : Matrix κ ι ℂ} {P' : Matrix ι κ ℂ} (h₁ : P' * P = 1) (h₂ : P * P' = 1)
    (hcard : Fintype.card κ = Fintype.card ι) :
    IsGraded q (P * t * P') (P * G * P') (P *ᵥ e) where
  pow_eq_one := by rw [conj_pow h₁ h₂, h.pow_eq_one, Matrix.mul_one, h₂]
  twist := by
    rw [← conjAlgHom_apply h₁ h₂ G, ← conjAlgHom_apply h₁ h₂ t, ← map_mul, h.twist, map_smul,
      map_mul]
  fixed := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h₁, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      h.fixed]
  cyclic := by
    have key : ∀ k : ℕ, (P * t * P') ^ k *ᵥ (P *ᵥ e) = Matrix.mulVecLin P (t ^ k *ᵥ e) := by
      intro k
      rw [conj_pow h₁ h₂, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, h₁,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
    simp_rw [key]
    rw [show (Set.range fun k : ℕ => Matrix.mulVecLin P (t ^ k *ᵥ e)) =
        Matrix.mulVecLin P '' Set.range fun k : ℕ => t ^ k *ᵥ e from Set.range_comp _ _,
      Submodule.span_image, h.cyclic, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨P' *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]⟩
  dvd := by rw [hcard]; exact h.dvd

/-- Gradings are carried along reindexings. -/
theorem IsGraded.reindex {t G : Matrix ι ι ℂ} {e : ι → ℂ} (h : IsGraded q t G e) (σ : κ ≃ ι) :
    IsGraded q (t.submatrix σ σ) (G.submatrix σ σ) (e ∘ σ) := by
  have h₁ : (1 : Matrix ι ι ℂ).submatrix id σ * (1 : Matrix ι ι ℂ).submatrix σ id = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ id σ id, Matrix.mul_one, submatrix_id_id]
  have h₂ : (1 : Matrix ι ι ℂ).submatrix σ id * (1 : Matrix ι ι ℂ).submatrix id σ = 1 := by
    rw [← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id, Matrix.mul_one,
      submatrix_one_equiv]
  have hconj : ∀ M : Matrix ι ι ℂ,
      (1 : Matrix ι ι ℂ).submatrix σ id * M * (1 : Matrix ι ι ℂ).submatrix id σ =
        M.submatrix σ σ := by
    intro M
    rw [← submatrix_id_id M, ← Matrix.submatrix_mul _ _ σ id id Function.bijective_id,
      Matrix.one_mul, ← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id, Matrix.mul_one,
      submatrix_id_id]
  have h' := h.conj_of_card_eq h₁ h₂ (Fintype.card_congr σ)
  rwa [hconj, hconj, show (1 : Matrix ι ι ℂ).submatrix σ id *ᵥ e = e ∘ σ by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]] at h'

end Conj

section Shift

variable {q : ℕ}

/-- `z ^ n = z ^ (n % q)` if `z ^ q = 1`. -/
theorem pow_eq_pow_mod_of_pow_eq_one {z : ℂ} (hz : z ^ q = 1) (n : ℕ) : z ^ n = z ^ (n % q) := by
  conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hz, one_pow, one_mul]

theorem rootQ_pow_eq_pow_iff (hq : 0 < q) {a b : ℕ} :
    rootQ q ^ a = rootQ q ^ b ↔ a ≡ b [MOD q] := by
  rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨q, hq, rootQ_pow_self hq⟩).pow_eq_pow_iff_modEq,
    ← (isPrimitiveRoot_rootQ hq.ne').eq_orderOf]

/-- **Finite Fourier orthogonality.** -/
theorem sum_pow_eq_ite {z : ℂ} (hz : z ^ q = 1) :
    ∑ k : Fin q, z ^ (k : ℕ) = if z = 1 then (q : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
  split_ifs with h1
  · simp [h1]
  · have h := geom_sum_mul z q
    rw [hz, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 h1)

/-- **The standard shift is graded** by `diag(ω^m)` with cyclic vector `e₀`. -/
theorem isGraded_shift (hq : 0 < q) {N : ℕ} (hN : q ∣ N) :
    IsGraded q (shiftMat N) (diagonal fun m : Fin N => rootQ q ^ (m : ℕ)) (e0 N) := by
  have htw := rootDiag_mul_shiftBy (M := N) q 1 fun _ => 1
  rw [pow_one, ← shiftMat_eq_shiftBy] at htw
  exact isGraded_of_shiftLike hq shiftLike_shiftMat htw hN

end Shift

section Chain

variable {q L : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The cyclic permutation `u_k ↦ u_{k-1}` of `ℂ^q`. -/
def cycMat (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  fun k k' => if (k' : ℕ) = ((k : ℕ) + 1) % q then 1 else 0

/-- The basis `w_m = Σ_k ω^{km} u_k ⊗ b_{m mod L}` of `ℂ^q ⊗ ℂ^κ`, `b_l` the columns of `P`. -/
def chainMat (q L : ℕ) (P : Matrix κ (Fin L) ℂ) : Matrix (Fin q × κ) (Fin (q * L)) ℂ :=
  fun x m => (rootQ q ^ (m : ℕ)) ^ (x.1 : ℕ) * P x.2 m.modNat

/-- The inverse of `chainMat` (finite Fourier inversion). -/
def chainInv (q L : ℕ) (P' : Matrix (Fin L) κ ℂ) : Matrix (Fin (q * L)) (Fin q × κ) ℂ :=
  fun m x => (q : ℂ)⁻¹ * ((rootQ q ^ (m : ℕ)) ^ (x.1 : ℕ))⁻¹ * P' m.modNat x.2

/-- The chains without their links: `w_m ↦ w_{m+1}` unless `L ∣ m + 1`. -/
def chainShift (q L : ℕ) : Matrix (Fin (q * L)) (Fin (q * L)) ℂ :=
  fun m' m => if (m' : ℕ) = m + 1 ∧ ¬ L ∣ (m' : ℕ) then 1 else 0

/-- The links between consecutive chains: `w_m ↦ w_{m+1}` if `L ∣ m + 1`. -/
def chainLink (q L : ℕ) : Matrix (Fin (q * L)) (Fin (q * L)) ℂ :=
  fun m' m => if (m' : ℕ) = m + 1 ∧ L ∣ (m' : ℕ) then 1 else 0

theorem rootQ_ne_zero : rootQ q ≠ 0 := Complex.exp_ne_zero _

/-- Two positions with the same place in their chains and the same grade agree. -/
theorem eq_of_modNat_eq (hL : L % q = 1 % q) {m m' : Fin (q * L)}
    (h₂ : m.modNat = m'.modNat) (hmod : (m : ℕ) ≡ m' [MOD q]) : m = m' := by
  have hr : (m : ℕ) % L = (m' : ℕ) % L := by
    rw [← Fin.coe_modNat, ← Fin.coe_modNat, h₂]
  have hLpos : 0 < L := Nat.pos_of_mul_pos_left m.pos
  have ha : (m : ℕ) / L < q := (Nat.div_lt_iff_lt_mul hLpos).2 m.isLt
  have ha' : (m' : ℕ) / L < q := (Nat.div_lt_iff_lt_mul hLpos).2 m'.isLt
  have e1 := Nat.div_add_mod (m : ℕ) L
  have e2 := Nat.div_add_mod (m' : ℕ) L
  have hmod' : L * ((m : ℕ) / L) ≡ L * ((m' : ℕ) / L) [MOD q] := by
    refine Nat.ModEq.add_right_cancel' ((m : ℕ) % L) ?_
    rw [e1, hr, e2]
    exact hmod
  have h1 : L * ((m : ℕ) / L) ≡ (m : ℕ) / L [MOD q] := by
    simpa using Nat.ModEq.mul_right ((m : ℕ) / L) (show L ≡ 1 [MOD q] from hL)
  have h2 : L * ((m' : ℕ) / L) ≡ (m' : ℕ) / L [MOD q] := by
    simpa using Nat.ModEq.mul_right ((m' : ℕ) / L) (show L ≡ 1 [MOD q] from hL)
  have hdiv : (m : ℕ) / L = (m' : ℕ) / L := by
    have := (h1.symm.trans hmod').trans h2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
  ext
  rw [← e1, ← e2, hdiv, hr]

omit [DecidableEq κ] in
/-- **Fourier inversion** for the chain basis. -/
theorem chainInv_mul_chainMat (hq : 0 < q) (hL : L % q = 1 % q) {P : Matrix κ (Fin L) ℂ}
    {P' : Matrix (Fin L) κ ℂ} (h₁ : P' * P = 1) : chainInv q L P' * chainMat q L P = 1 := by
  ext m m'
  set z := (rootQ q ^ (m : ℕ))⁻¹ * rootQ q ^ (m' : ℕ) with hz_def
  have hz : z ^ q = 1 := by
    rw [hz_def, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (m : ℕ), mul_comm (m' : ℕ),
      pow_mul, pow_mul, rootQ_pow_self hq, one_pow, one_pow, inv_one, one_mul]
  have key : (chainInv q L P' * chainMat q L P) m m' =
      ((q : ℂ)⁻¹ * ∑ k : Fin q, z ^ (k : ℕ)) * (P' * P) m.modNat m'.modNat := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      Finset.mul_sum _ (fun k : Fin q => z ^ (k : ℕ)), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [chainInv, chainMat]
    rw [hz_def, mul_pow, inv_pow]
    ring
  rw [key, sum_pow_eq_ite hz, h₁]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  by_cases hmm : m = m'
  · subst hmm
    have : z = 1 := inv_mul_cancel₀ (pow_ne_zero _ rootQ_ne_zero)
    rw [ite_eq_left this, Matrix.one_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ hq0, one_mul]
  · rw [Matrix.one_apply_ne hmm]
    by_cases h₂ : m.modNat = m'.modNat
    · have hz1 : z ≠ 1 := by
        intro hz1
        have hpow : rootQ q ^ (m : ℕ) = rootQ q ^ (m' : ℕ) := by
          rw [hz_def] at hz1
          exact (inv_mul_eq_one₀ (pow_ne_zero _ rootQ_ne_zero)).1 hz1
        exact hmm (eq_of_modNat_eq hL h₂ ((rootQ_pow_eq_pow_iff hq).1 hpow))
      rw [ite_eq_right hz1, mul_zero, zero_mul]
    · rw [Matrix.one_apply_ne h₂, mul_zero]

theorem chainMat_mul_chainInv (hq : 0 < q) (hL : L % q = 1 % q) (hκ : Fintype.card κ = L)
    {P : Matrix κ (Fin L) ℂ} {P' : Matrix (Fin L) κ ℂ} (h₁ : P' * P = 1) :
    chainMat q L P * chainInv q L P' = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hκ).symm))).1
    (chainInv_mul_chainMat hq hL h₁)

theorem mod_add_one_of_not_dvd {m : ℕ} (hL : 0 < L) (h : ¬ L ∣ m + 1) :
    (m + 1) % L = m % L + 1 ∧ m % L + 1 < L := by
  have hlt := Nat.mod_lt m hL
  have hne : m % L + 1 ≠ L := by
    intro heq
    apply h
    refine ⟨m / L + 1, ?_⟩
    have := Nat.div_add_mod m L
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlt' : m % L + 1 < L := by omega
  refine ⟨?_, hlt'⟩
  conv_lhs => rw [← Nat.div_add_mod m L, Nat.add_assoc, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlt'

theorem mod_add_one_eq_of_dvd {m : ℕ} (hL : 0 < L) (h : L ∣ m + 1) : m % L + 1 = L := by
  have hlt := Nat.mod_lt m hL
  by_contra hne
  have hlt' : m % L + 1 < L := by omega
  have : (m + 1) % L = m % L + 1 := by
    conv_lhs => rw [← Nat.div_add_mod m L, Nat.add_assoc, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hlt'
  rw [Nat.mod_eq_zero_of_dvd h] at this
  omega

omit [Fintype κ] [DecidableEq κ] in
theorem mul_shiftMat_apply (P : Matrix κ (Fin L) ℂ) (i : κ) (l : Fin L) :
    (P * shiftMat L) i l = if h : (l : ℕ) + 1 < L then P i ⟨l + 1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l + 1, h⟩]
    · simp [shiftMat]
    · intro l' _ hl'
      simp only [shiftMat]
      rw [ite_eq_right fun h' => hl' (Fin.ext h'), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun l' _ => ?_
    simp only [shiftMat]
    rw [ite_eq_right fun (h' : (l' : ℕ) = l + 1) => h (h' ▸ l'.isLt), mul_zero]

theorem mul_chainShift_apply {α : Type*} (M : Matrix α (Fin (q * L)) ℂ) (x : α)
    (m : Fin (q * L)) : (M * chainShift q L) x m =
      if h : (m : ℕ) + 1 < q * L ∧ ¬ L ∣ (m : ℕ) + 1 then M x ⟨m + 1, h.1⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m + 1, h.1⟩]
    · simp [chainShift, h.2]
    · intro m' _ hm'
      simp only [chainShift]
      rw [ite_eq_right fun h' => hm' (Fin.ext h'.1), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun m' _ => ?_
    simp only [chainShift]
    rw [ite_eq_right ?_, mul_zero]
    rintro ⟨h1, h2⟩
    exact h ⟨h1 ▸ m'.isLt, h1 ▸ h2⟩

omit [DecidableEq κ] in
/-- `B w_m = w_{m+1}` along the chains, `B = diag(ω^k) ⊗ A`. -/
theorem kron_mul_chainMat {A : Matrix κ κ ℂ} {P : Matrix κ (Fin L) ℂ}
    (hA : A * P = P * shiftMat L) :
    kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ)) A * chainMat q L P =
      chainMat q L P * chainShift q L := by
  classical
  ext x m
  have hLpos : 0 < L := Nat.pos_of_mul_pos_left m.pos
  have lhs : (kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ)) A *
      chainMat q L P) x m =
        (rootQ q ^ ((m : ℕ) + 1)) ^ (x.1 : ℕ) * (P * shiftMat L) x.2 m.modNat := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← hA, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_eq_single x.1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [kroneckerMap_apply, diagonal_apply_eq, chainMat]
      rw [pow_succ, mul_pow]
      ring
    · intro k _ hk
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [kroneckerMap_apply]
      rw [diagonal_apply_ne _ fun h => hk h.symm]
      ring
    · simp
  rw [lhs, mul_chainShift_apply, mul_shiftMat_apply]
  by_cases hd : L ∣ (m : ℕ) + 1
  · have h1 := mod_add_one_eq_of_dvd hLpos hd
    rw [dite_eq_right (by rw [Fin.coe_modNat]; omega), dite_eq_right (fun h => h.2 hd), mul_zero]
  · obtain ⟨h1, h2⟩ := mod_add_one_of_not_dvd hLpos hd
    have hlt : (m : ℕ) + 1 < q * L := by
      rcases Nat.lt_or_ge ((m : ℕ) + 1) (q * L) with h | h
      · exact h
      · exfalso
        have heq : (m : ℕ) + 1 = q * L := le_antisymm m.isLt h
        exact hd (by rw [heq]; exact dvd_mul_left L q)
    rw [dite_eq_left (by rw [Fin.coe_modNat]; exact h2), dite_eq_left ⟨hlt, hd⟩]
    simp only [chainMat]
    congr 2
    ext
    simp only [Fin.coe_modNat]
    exact h1.symm

omit [DecidableEq κ] in
/-- `H w_m = ω^m w_m`, `H = H₀ ⊗ 1`. -/
theorem kron_cycMat_mul_chainMat (hq : 0 < q) (P : Matrix κ (Fin L) ℂ) [DecidableEq κ] :
    kroneckerMap (· * ·) (cycMat q) (1 : Matrix κ κ ℂ) * chainMat q L P =
      chainMat q L P * diagonal fun m : Fin (q * L) => rootQ q ^ (m : ℕ) := by
  ext x m
  have hz : (rootQ q ^ (m : ℕ)) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, rootQ_pow_self hq, one_pow]
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single ⟨((x.1 : ℕ) + 1) % q, Nat.mod_lt _ hq⟩]
  · rw [Finset.sum_eq_single x.2]
    · simp only [kroneckerMap_apply, cycMat, one_apply_eq, chainMat, ↓reduceIte]
      rw [← pow_eq_pow_mod_of_pow_eq_one hz, pow_succ]
      ring
    · intro i _ hi
      simp only [kroneckerMap_apply]
      rw [one_apply_ne fun h => hi h.symm]
      ring
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [kroneckerMap_apply, cycMat]
    rw [ite_eq_right fun h => hk (Fin.ext h)]
    ring
  · simp

/-- Rescaling the chains by `c^{⌊m/L⌋}` turns the standard shift into the chains with links
of size `c`. -/
theorem chainScale_conj {c : ℂ} (hc : c ≠ 0) :
    diagonal (fun m : Fin (q * L) => c ^ ((m : ℕ) / L)) * shiftMat (q * L) *
      diagonal (fun m : Fin (q * L) => (c ^ ((m : ℕ) / L))⁻¹) =
      chainShift q L + c • chainLink q L := by
  ext m' m
  rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [shiftMat, chainShift, chainLink]
  by_cases h : (m' : ℕ) = m + 1
  · rw [h, Nat.succ_div]
    have hpow : c ^ ((m : ℕ) / L) ≠ 0 := pow_ne_zero _ hc
    by_cases hd : L ∣ (m : ℕ) + 1
    · simp only [hd, ↓reduceIte, not_true_eq_false, and_false, and_true, zero_add, mul_one,
        pow_add, pow_one]
      field_simp
    · simp only [hd, ↓reduceIte, not_false_eq_true, and_true, and_false, add_zero, mul_zero,
        mul_one]
      field_simp
  · simp [h]

/-- **Joining the chains in grade order.** For a cyclic nilpotent `A = P J P'` of size
`L ≡ 1 mod q`, the matrix `diag(ω^k) ⊗ A` plus `c E` (`c ≠ 0`, `E` independent of `c`) is a
cyclic nilpotent graded by `H₀ ⊗ 1`, with a fixed cyclic vector `v`. -/
theorem exists_gradedChain (hq : 0 < q) (hκ : Fintype.card κ = L) (hL : L % q = 1 % q)
    {P : Matrix κ (Fin L) ℂ} {P' : Matrix (Fin L) κ ℂ} (h₁ : P' * P = 1) :
    ∃ (E : Matrix (Fin q × κ) (Fin q × κ) ℂ) (v : Fin q × κ → ℂ), ∀ c : ℂ, c ≠ 0 →
      IsNilpotent (kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
          (P * shiftMat L * P') + c • E) ∧
      IsGraded q (kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
          (P * shiftMat L * P') + c • E) (kroneckerMap (· * ·) (cycMat q) 1) v := by
  have hQ₁ : chainInv q L P' * chainMat q L P = 1 := chainInv_mul_chainMat hq hL h₁
  have hQ₂ : chainMat q L P * chainInv q L P' = 1 := chainMat_mul_chainInv hq hL hκ h₁
  have hA : P * shiftMat L * P' * P = P * shiftMat L := by
    rw [Matrix.mul_assoc (P * shiftMat L), h₁, Matrix.mul_one]
  have hB := kron_mul_chainMat (q := q) hA
  have hH := kron_cycMat_mul_chainMat (q := q) hq P
  set Q := chainMat q L P with hQ
  set Q' := chainInv q L P' with hQ'
  set Ω : Matrix (Fin (q * L)) (Fin (q * L)) ℂ := diagonal fun m => rootQ q ^ (m : ℕ) with hΩ
  replace hB : kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
      (P * shiftMat L * P') = Q * chainShift q L * Q' := by
    rw [← hB, Matrix.mul_assoc _ Q Q', hQ₂, Matrix.mul_one]
  replace hH : kroneckerMap (· * ·) (cycMat q) (1 : Matrix κ κ ℂ) = Q * Ω * Q' := by
    rw [← hH, Matrix.mul_assoc _ Q Q', hQ₂, Matrix.mul_one]
  refine ⟨Q * chainLink q L * Q', Q *ᵥ e0 (q * L), fun c hc => ?_⟩
  set D : Matrix (Fin (q * L)) (Fin (q * L)) ℂ := diagonal fun m => c ^ ((m : ℕ) / L) with hD
  set D' : Matrix (Fin (q * L)) (Fin (q * L)) ℂ :=
    diagonal fun m => (c ^ ((m : ℕ) / L))⁻¹ with hD'
  have hDD' : D * D' = 1 := by
    rw [hD, hD', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext m
    exact mul_inv_cancel₀ (pow_ne_zero _ hc)
  have hD'D : D' * D = 1 := by
    rw [hD, hD', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext m
    exact inv_mul_cancel₀ (pow_ne_zero _ hc)
  have hP₁ : D' * Q' * (Q * D) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ₁, Matrix.one_mul, hD'D]
  have hP₂ : Q * D * (D' * Q') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD', Matrix.one_mul, hQ₂]
  have hconj : kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
      (P * shiftMat L * P') + c • (Q * chainLink q L * Q') =
      Q * D * shiftMat (q * L) * (D' * Q') := by
    have hre : Q * D * shiftMat (q * L) * (D' * Q') = Q * (D * shiftMat (q * L) * D') * Q' := by
      simp only [Matrix.mul_assoc]
    rw [hB, hre, chainScale_conj hc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hcard : Fintype.card (Fin q × κ) = Fintype.card (Fin (q * L)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hκ]
  have hgr := (isGraded_shift hq (dvd_mul_right q L)).conj_of_card_eq hP₁ hP₂ hcard
  have hΩD : Q * D * Ω * (D' * Q') = Q * Ω * Q' := by
    have hcomm : D * Ω = Ω * D := by
      rw [hD, hΩ, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext m
      ring
    calc Q * D * Ω * (D' * Q') = Q * (D * Ω) * (D' * Q') := by rw [Matrix.mul_assoc Q D Ω]
      _ = Q * (Ω * D) * (D' * Q') := by rw [hcomm]
      _ = Q * Ω * (D * D') * Q' := by simp only [Matrix.mul_assoc]
      _ = Q * Ω * Q' := by rw [hDD', Matrix.mul_one]
  have he : (Q * D) *ᵥ e0 (q * L) = Q *ᵥ e0 (q * L) := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext m
    rw [hD, mulVec_diagonal]
    simp only [e0]
    split_ifs with hm
    · rw [hm, Nat.zero_div, pow_zero, one_mul]
    · rw [mul_zero]
  rw [hconj, hH]
  rw [hΩD, he] at hgr
  exact ⟨isNilpotent_conj hP₁ hP₂ shiftLike_shiftMat.strictLower.isNilpotent, hgr⟩

end Chain

end TransitiveOperators
