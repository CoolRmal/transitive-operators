module

public import TransitiveOperators.Polynomial.Star
public import TransitiveOperators.Polynomial.IdleChain
public import TransitiveOperators.Hypercyclic.PowerLemma.MatOp
public import TransitiveOperators.Path.PathLemma

/-!
# Recovery estimates and block bookkeeping for Lemma `idle` (§12)

Tools for the assembly of Lemma `idle` (`exists_idle`):

* uniform Lipschitz bounds for the recovery errors `b = r ∘ f - z`, `r` in a finite recovery
  list and `f` in a compact star family (`norm_aeval_comp_sub_X_sub_le`,
  `StarFamily.exists_lipConst_le`), and the estimate `‖b(B)‖ ≤ ε₁ + Λ η` for `B` within `η` of
  a diagonal matrix with entries on the star (`norm_aeval_recover_le`);
* `diag(a) ⊗ Y` has norm at most `‖Y‖` on `ℓ²` when `|a_k| ≤ 1`;
* the cyclic permutation `cycMat q ⊗ 1` is unitary;
* the coordinates `idleEquiv` of the idle step (old coordinates first, then the new ones in
  grade order) and the block form of the grading in them;
* the closeness estimate for `(W ⊕ 1) Y (W' ⊕ 1) - t ⊕ 0` (`norm_matOp_conj_sub_le`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

section Lipschitz

/-- `aeval` of a diagonal matrix evaluates on the diagonal. -/
theorem aeval_diagonal_eq {τ : Type*} [Fintype τ] [DecidableEq τ] (z : τ → ℂ) (f : ℂ[X]) :
    aeval (diagonal z) f = diagonal fun i => f.eval (z i) := by
  have h : diagonal z = diagonalAlgHom ℂ z := rfl
  rw [h, aeval_algHom_apply, aeval_pi_apply]
  simp only [coe_aeval_eq_eval]
  rfl

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Without constant term, `‖f(a)‖ ≤ lipConst f C ‖a‖` for `‖a‖ ≤ C`. -/
theorem norm_aeval_le_of_coeff_zero {f : ℂ[X]} (hf : f.coeff 0 = 0) {C : ℝ} {a : A}
    (ha : ‖a‖ ≤ C) : ‖aeval a f‖ ≤ lipConst f C * ‖a‖ := by
  have h0 : aeval (0 : A) f = 0 := by rw [← coeff_zero_eq_aeval_zero', hf, map_zero]
  have hC : ‖(0 : A)‖ ≤ C := by rw [norm_zero]; exact (norm_nonneg _).trans ha
  simpa [h0] using norm_aeval_sub_aeval_le f ha hC

/-- The recovery error `r ∘ f - z` is Lipschitz on bounded sets. -/
theorem norm_aeval_comp_sub_X_sub_le (r f : ℂ[X]) {R₁ R₂ : ℝ} {a b : A} (ha : ‖a‖ ≤ R₁)
    (hb : ‖b‖ ≤ R₁) (hfa : ‖aeval a f‖ ≤ R₂) (hfb : ‖aeval b f‖ ≤ R₂) :
    ‖aeval a (r.comp f - X) - aeval b (r.comp f - X)‖ ≤
      (lipConst r R₂ * lipConst f R₁ + 1) * ‖a - b‖ := by
  have hr0 : 0 ≤ lipConst r R₂ := lipConst_nonneg r ((norm_nonneg _).trans hfa)
  rw [map_sub, map_sub, aeval_comp, aeval_comp, aeval_X, aeval_X,
    show ∀ x y z w : A, x - y - (z - w) = (x - z) - (y - w) from fun _ _ _ _ => by abel]
  calc ‖aeval (aeval a f) r - aeval (aeval b f) r - (a - b)‖
      ≤ ‖aeval (aeval a f) r - aeval (aeval b f) r‖ + ‖a - b‖ := norm_sub_le _ _
    _ ≤ lipConst r R₂ * ‖aeval a f - aeval b f‖ + ‖a - b‖ := by
        gcongr
        exact norm_aeval_sub_aeval_le r hfa hfb
    _ ≤ lipConst r R₂ * (lipConst f R₁ * ‖a - b‖) + ‖a - b‖ := by
        gcongr
        exact norm_aeval_sub_aeval_le f ha hb
    _ = (lipConst r R₂ * lipConst f R₁ + 1) * ‖a - b‖ := by ring

end Lipschitz

section Family

variable {q D : ℕ} {θ h : ℝ} {𝓕 : Set ℂ[X]}

/-- The coefficients of a star family are uniformly bounded (compactness). -/
theorem StarFamily.exists_coeff_le (h𝓕 : StarFamily q D θ h 𝓕) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ 𝓕, ∀ i, ‖f.coeff i‖ ≤ M := by
  obtain ⟨C, hC⟩ := h𝓕.2.1.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun f hf i => ?_⟩
  by_cases hi : i ≤ D
  · calc ‖f.coeff i‖ = ‖coeffVec D f ⟨i, Nat.lt_succ_of_le hi⟩‖ := rfl
      _ ≤ ‖coeffVec D f‖ := norm_le_pi_norm _ _
      _ ≤ C := hC _ ⟨f, hf, rfl⟩
      _ ≤ max C 0 := le_max_left _ _
  · rw [coeff_eq_zero_of_natDegree_lt ((h𝓕.2.2 f hf).2.1.trans_lt (not_le.1 hi)), norm_zero]
    exact le_max_right _ _

/-- A uniform Lipschitz constant for a star family on the ball of radius `C ≥ 1`. -/
theorem StarFamily.exists_lipConst_le (h𝓕 : StarFamily q D θ h 𝓕) {C : ℝ} (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ 𝓕, lipConst f C ≤ L := by
  obtain ⟨M, hM0, hM⟩ := h𝓕.exists_coeff_le
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨((D + 1 : ℕ) : ℝ) * C ^ (D + 1) * (((D + 1 : ℕ) : ℝ) * M), by positivity,
    fun f hf => ?_⟩
  have hdeg : f.natDegree < D + 1 := Nat.lt_succ_of_le (h𝓕.2.2 f hf).2.1
  refine (lipConst_le_of_natDegree_lt f hC hdeg).trans ?_
  gcongr
  calc ∑ i ∈ f.support, ‖f.coeff i‖ ≤ ∑ i ∈ Finset.range (D + 1), ‖f.coeff i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range hdeg)
          fun _ _ _ => norm_nonneg _
    _ ≤ ∑ _i ∈ Finset.range (D + 1), M := Finset.sum_le_sum fun i _ => hM f hf i
    _ = ((D + 1 : ℕ) : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The points of the star `star q θ h` have modulus at most `h`. -/
theorem norm_le_of_mem_star {q : ℕ} {θ h : ℝ} {z : ℂ} (hz : z ∈ star q θ h) : ‖z‖ ≤ h := by
  obtain ⟨k, hk, s, hs, rfl⟩ := hz
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    norm_rootQ_pow (Nat.zero_lt_of_lt hk), mul_one, mul_one, Real.norm_of_nonneg hs.1]
  exact hs.2

/-- **The recovery estimate near a diagonal model.** If `B` is within `η ≤ 1` of a diagonal
matrix whose entries `z_x` have modulus at most `h` and satisfy `|r(f(z_x)) - z_x| ≤ ε₁`, then
`‖r(f(B)) - B‖ ≤ ε₁ + (L_r L_f + 1) η` for Lipschitz bounds `L_f` of `f` on the ball of radius
`h + 1` and `L_r` of `r` on the ball of radius `L_f (h + 1)`. -/
theorem norm_aeval_recover_le {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    {z : ι → ℂ} {r f : ℂ[X]} (hf0 : f.coeff 0 = 0) {h η ε₁ Lf Lr : ℝ} (hh : 0 ≤ h)
    (hη : η ≤ 1) (hz : ∀ x, ‖z x‖ ≤ h) (hBz : ‖matOp 2 (B - diagonal z)‖ ≤ η)
    (hε₁ : 0 ≤ ε₁) (hrf : ∀ x, ‖(r.comp f).eval (z x) - z x‖ ≤ ε₁)
    (hLf : lipConst f (h + 1) ≤ Lf) (hLr : lipConst r (Lf * (h + 1)) ≤ Lr) :
    ‖aeval (matOp 2 B) (r.comp f - X)‖ ≤ ε₁ + (Lr * Lf + 1) * η := by
  have hLf0 : 0 ≤ lipConst f (h + 1) := lipConst_nonneg f (by linarith)
  have hR₂ : 0 ≤ Lf * (h + 1) := mul_nonneg (hLf0.trans hLf) (by linarith)
  have hLr0 : 0 ≤ lipConst r (Lf * (h + 1)) := lipConst_nonneg r hR₂
  have hD : ‖matOp 2 (diagonal z)‖ ≤ h := norm_matOp_diagonal_le 2 hh hz
  have hDR : ‖matOp 2 (diagonal z)‖ ≤ h + 1 := by linarith
  have hBR : ‖matOp 2 B‖ ≤ h + 1 := by
    have hsplit : matOp 2 B = matOp 2 (diagonal z) + matOp 2 (B - diagonal z) := by
      rw [← matOp_add, add_sub_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hfB : ‖aeval (matOp 2 B) f‖ ≤ Lf * (h + 1) :=
    (norm_aeval_le_of_coeff_zero hf0 hBR).trans
      (mul_le_mul hLf hBR (norm_nonneg _) (hLf0.trans hLf))
  have hfD : ‖aeval (matOp 2 (diagonal z)) f‖ ≤ Lf * (h + 1) :=
    (norm_aeval_le_of_coeff_zero hf0 hDR).trans
      (mul_le_mul hLf hDR (norm_nonneg _) (hLf0.trans hLf))
  have hdiag : ‖aeval (matOp 2 (diagonal z)) (r.comp f - X)‖ ≤ ε₁ := by
    rw [aeval_matOp, aeval_diagonal_eq]
    refine norm_matOp_diagonal_le 2 hε₁ fun x => ?_
    rw [eval_sub, eval_X]
    exact hrf x
  have hlip := norm_aeval_comp_sub_X_sub_le r f hBR hDR hfB hfD
  rw [← matOp_sub] at hlip
  have hΛ : lipConst r (Lf * (h + 1)) * lipConst f (h + 1) + 1 ≤ Lr * Lf + 1 := by
    have := mul_le_mul hLr hLf hLf0 (hLr0.trans hLr)
    linarith
  calc ‖aeval (matOp 2 B) (r.comp f - X)‖
      = ‖aeval (matOp 2 (diagonal z)) (r.comp f - X) + (aeval (matOp 2 B) (r.comp f - X) -
          aeval (matOp 2 (diagonal z)) (r.comp f - X))‖ := by rw [add_sub_cancel]
    _ ≤ ε₁ + (lipConst r (Lf * (h + 1)) * lipConst f (h + 1) + 1) *
          ‖matOp 2 (B - diagonal z)‖ := (norm_add_le _ _).trans (add_le_add hdiag hlip)
    _ ≤ ε₁ + (Lr * Lf + 1) * η := by
        have h0 : 0 ≤ Lr * Lf + 1 := by
          have := mul_nonneg (hLr0.trans hLr) (hLf0.trans hLf)
          linarith
        have := mul_le_mul hΛ hBz (norm_nonneg _) h0
        linarith

end Family

section Kron

variable {o κ : Type*} [Fintype o] [DecidableEq o] [Fintype κ] [DecidableEq κ]

/-- `diag(a) ⊗ Y` acts blockwise by `a_k Y`, so its norm on `ℓ²` is at most `‖Y‖` when all
`|a_k| ≤ 1`. -/
theorem norm_matOp_kron_diagonal_le {a : o → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (Y : Matrix κ κ ℂ) :
    ‖matOp 2 (kroneckerMap (· * ·) (diagonal a) Y)‖ ≤ ‖matOp 2 Y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set xs : o → FinLp 2 κ := fun k => toLp 2 fun j => x (k, j) with hxs
  have happ : ∀ k j, matOp 2 (kroneckerMap (· * ·) (diagonal a) Y) x (k, j) =
      a k * matOp 2 Y (xs k) j := by
    intro k j
    simp only [matOp_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, diagonal_apply, hxs]
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      rw [ite_eq_left (rfl : k = k)]
      ring
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [ite_eq_right (Ne.symm hk')]
      ring
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hsq : ‖matOp 2 (kroneckerMap (· * ·) (diagonal a) Y) x‖ ^ 2 ≤
      (‖matOp 2 Y‖ * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ∑ j, ‖matOp 2 (kroneckerMap (· * ·) (diagonal a) Y) x (k, j)‖ ^ 2 =
        ‖a k‖ ^ 2 * ‖matOp 2 Y (xs k)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (matOp 2 Y (xs k)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [happ, norm_mul, mul_pow]
    have h2 : ∑ j, ‖x (k, j)‖ ^ 2 = ‖xs k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [h1, h2]
    calc ‖a k‖ ^ 2 * ‖matOp 2 Y (xs k)‖ ^ 2 ≤ 1 * (‖matOp 2 Y‖ * ‖xs k‖) ^ 2 := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) (ha k)
          · exact (matOp 2 Y).le_opNorm (xs k)
      _ = ‖matOp 2 Y‖ ^ 2 * ‖xs k‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Kron

section Cyc

theorem cycMat_succ_apply {q : ℕ} (k k' : Fin (q + 1)) :
    cycMat (q + 1) k k' = if k' = k + 1 then 1 else 0 := by
  have h : ((k + 1 : Fin (q + 1)) : ℕ) = ((k : ℕ) + 1) % (q + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [cycMat, Fin.ext_iff, h]

/-- The cyclic permutation matrix is unitary. -/
theorem conjTranspose_cycMat_mul_self {q : ℕ} (hq : 0 < q) : (cycMat q)ᴴ * cycMat q = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, cycMat_succ_apply]
  have hsum := Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 1)))
    (fun k => Star.star (if a = k + 1 then (1 : ℂ) else 0) * if b = k + 1 then 1 else 0)
    (fun m => Star.star (if a = m then (1 : ℂ) else 0) * if b = m then 1 else 0) fun k => rfl
  rw [hsum]
  simp only [apply_ite (Star.star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact if_congr eq_comm rfl rfl

/-- `cycMat q ⊗ 1`, read through an equivalence, is unitary. -/
theorem kron_cycMat_submatrix_mem_unitaryGroup {q N : ℕ} (hq : 0 < q) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ρ : ι ≃ Fin q × Fin N) :
    (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix ρ ρ ∈
      Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one, Matrix.submatrix_mul_equiv _ _ _ ρ _,
    ← mul_kronecker_mul, conjTranspose_cycMat_mul_self hq, Matrix.one_mul, one_kronecker_one,
    submatrix_one_equiv]

end Cyc

section Coord

variable {q d D₀ : ℕ}

/-- The coordinates of the idle step: the old coordinates through `σ₀`, then the new ones in
grade order. -/
def idleEquiv (N : ℕ) (σ₀ : Fin d ≃ Fin q × Fin D₀) :
    Fin d ⊕ Fin (q * N) ≃ Fin q × (Fin D₀ ⊕ Fin N) :=
  (Equiv.sumCongr σ₀ finProdFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _).symm

theorem idleEquiv_inl (N : ℕ) (σ₀ : Fin d ≃ Fin q × Fin D₀) (i : Fin d) :
    idleEquiv N σ₀ (Sum.inl i) = ((σ₀ i).1, Sum.inl (σ₀ i).2) := rfl

theorem idleEquiv_inr (N : ℕ) (σ₀ : Fin d ≃ Fin q × Fin D₀) (i : Fin (q * N)) :
    idleEquiv N σ₀ (Sum.inr i) =
      ((finProdFinEquiv.symm i).1, Sum.inr (finProdFinEquiv.symm i).2) := rfl

/-- In the coordinates of the idle step the grading `cycMat q ⊗ 1` is block diagonal. -/
theorem kron_cycMat_submatrix_idleEquiv (N : ℕ) (σ₀ : Fin d ≃ Fin q × Fin D₀) :
    (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin D₀ ⊕ Fin N) (Fin D₀ ⊕ Fin N) ℂ)).submatrix
      (idleEquiv N σ₀) (idleEquiv N σ₀) =
    fromBlocks ((kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).submatrix
      σ₀ σ₀) 0 0 ((kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [idleEquiv_inl, idleEquiv_inr, Matrix.one_apply]

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq ι] in
theorem fromBlocks_conj_fromBlocks (W W' A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    fromBlocks W 0 0 1 * fromBlocks A 0 0 B * fromBlocks W' 0 0 1 =
      fromBlocks (W * A * W') 0 0 B := by
  simp [fromBlocks_multiply]

theorem norm_matOp_conj_fromBlocks_le (W W' : Matrix ι ι ℂ) (Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :
    ‖matOp p (fromBlocks W 0 0 (1 : Matrix κ κ ℂ) * Y *
      fromBlocks W' 0 0 (1 : Matrix κ κ ℂ))‖ ≤
      max ‖matOp p W‖ 1 * max ‖matOp p W'‖ 1 * ‖matOp p Y‖ := by
  have hU : ‖matOp p (fromBlocks W 0 0 (1 : Matrix κ κ ℂ))‖ ≤ max ‖matOp p W‖ 1 :=
    (norm_matOp_fromBlocks_le p _ _).trans (max_le_max le_rfl (norm_matOp_one_le p))
  have hU' : ‖matOp p (fromBlocks W' 0 0 (1 : Matrix κ κ ℂ))‖ ≤ max ‖matOp p W'‖ 1 :=
    (norm_matOp_fromBlocks_le p _ _).trans (max_le_max le_rfl (norm_matOp_one_le p))
  calc ‖matOp p (fromBlocks W 0 0 (1 : Matrix κ κ ℂ) * Y *
          fromBlocks W' 0 0 (1 : Matrix κ κ ℂ))‖
      ≤ ‖matOp p (fromBlocks W 0 0 (1 : Matrix κ κ ℂ))‖ * ‖matOp p Y‖ *
          ‖matOp p (fromBlocks W' 0 0 (1 : Matrix κ κ ℂ))‖ := norm_matOp_conj_le p _ _ _
    _ ≤ max ‖matOp p W‖ 1 * ‖matOp p Y‖ * max ‖matOp p W'‖ 1 := by gcongr
    _ = max ‖matOp p W‖ 1 * max ‖matOp p W'‖ 1 * ‖matOp p Y‖ := by ring

/-- **The closeness estimate of the idle step.** If `Y` is within `a` of `Δ_E ⊕ Δ_F` and
`W Δ_E W' - t` and `Δ_F` have norm at most `b`, then `(W ⊕ 1) Y (W' ⊕ 1)` is within
`κ a + b` of `t ⊕ 0`, `κ = max (‖W‖, 1) max (‖W'‖, 1)`. -/
theorem norm_matOp_conj_sub_le {W W' t ΔE : Matrix ι ι ℂ} {ΔF : Matrix κ κ ℂ}
    {Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {a b : ℝ}
    (hY : ‖matOp p (Y - fromBlocks ΔE 0 0 ΔF)‖ ≤ a) (hE : ‖matOp p (W * ΔE * W' - t)‖ ≤ b)
    (hF : ‖matOp p ΔF‖ ≤ b) :
    ‖matOp p (fromBlocks W 0 0 (1 : Matrix κ κ ℂ) * Y * fromBlocks W' 0 0 (1 : Matrix κ κ ℂ) -
      fromBlocks t 0 0 (0 : Matrix κ κ ℂ))‖ ≤
      max ‖matOp p W‖ 1 * max ‖matOp p W'‖ 1 * a + b := by
  have hsplit : fromBlocks W 0 0 (1 : Matrix κ κ ℂ) * Y * fromBlocks W' 0 0 (1 : Matrix κ κ ℂ) -
      fromBlocks t 0 0 (0 : Matrix κ κ ℂ) =
      fromBlocks W 0 0 (1 : Matrix κ κ ℂ) * (Y - fromBlocks ΔE 0 0 ΔF) *
        fromBlocks W' 0 0 (1 : Matrix κ κ ℂ) + fromBlocks (W * ΔE * W' - t) 0 0 ΔF := by
    rw [Matrix.mul_sub, Matrix.sub_mul, fromBlocks_conj_fromBlocks]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  have hκ : 0 ≤ max ‖matOp p W‖ 1 * max ‖matOp p W'‖ 1 := by positivity
  rw [hsplit, matOp_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_matOp_fromBlocks_le p _ _).trans
    (max_le hE hF)))
  exact (norm_matOp_conj_fromBlocks_le p W W' _).trans (mul_le_mul_of_nonneg_left hY hκ)

end Coord

end TransitiveOperators
