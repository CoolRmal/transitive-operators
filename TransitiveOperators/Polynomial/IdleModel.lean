module

public import TransitiveOperators.Hypercyclic.PowerLemma.MatOp
public import TransitiveOperators.Matrix.BinOp

/-!
# Nilpotents near diagonal models (§12, Lemmas `path` and `idle`)

The paragraph "Replace the eigenvalues by nilpotent blocks" of the proof of Lemma `idle`.

* `exists_nilpotent_near_diag`: for distinct points `ν_j` of a connected `K ∋ 0` there is a
  nilpotent `δ`-close to `diag(ν) ⊕ diag(δv)` with all `δv_i ∈ K`: the block form of the chain
  construction (`exists_blockForm`) with every block of the model replaced by its centre, which
  costs at most the block width;
* `exists_shiftConj_near`: cyclic nilpotents conjugate to the standard shift are dense among the
  nilpotents (strictly lower triangular form, small nonzero subdiagonal fill, Krylov matrix);
* `exists_shiftConj_model`: both together, after padding with zeros so that the size is
  `1 mod q`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A diagonal matrix that is constant on a block acts there as a scalar. -/
theorem lpOp_diagonal_apply_of_block {ι β : Type*} [Fintype ι] [DecidableEq ι] (π : ι → β)
    (lam : β → ℂ) (b : β) (y : FinLp p ι) (hy : ∀ i, π i ≠ b → y i = 0) :
    lpOp p (diagonal fun i => lam (π i)) y = lam b • y := by
  ext i
  rw [lpOp_apply_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ fun h => hj h.symm,
    zero_mul]) (by simp), diagonal_apply_eq]
  by_cases hi : π i = b
  · rw [hi]
  · rw [hy i hi, mul_zero, mul_zero]

/-- **Nilpotents near diagonal models.** For distinct points `ν_j` of a connected `K ∋ 0` and
`η > 0` there is a nilpotent `A` on `τ ⊕ Fin N` with `‖A - diag(ν) ⊕ diag(δv)‖ ≤ η` and all
`δv_i ∈ K`. -/
theorem exists_nilpotent_near_diag {K : Set ℂ} (hK : IsPreconnected K) (h0 : (0 : ℂ) ∈ K)
    {τ : Type*} [Fintype τ] [DecidableEq τ] {ν : τ → ℂ} (hν : Function.Injective ν)
    (hνK : ∀ j, ν j ∈ K) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (A : Matrix (τ ⊕ Fin N) (τ ⊕ Fin N) ℂ) (δv : Fin N → ℂ), IsNilpotent A ∧
      (∀ i, δv i ∈ K) ∧ ‖matOp p (A - fromBlocks (diagonal ν) 0 0 (diagonal δv))‖ ≤ η := by
  obtain ⟨N, A, D, β, π, lam, hA, hAD, hD⟩ :=
    exists_blockForm p hK h0 (half_pos hη) hν hνK (half_pos hη)
  refine ⟨N, A, fun i => lam (π i), hA, fun i => hD.mem _, ?_⟩
  have hdiag : IsBlockDiag π (diagonal fun i => lam (π i)) := by
    intro i j hij
    rw [diagonal_apply_ne]
    rintro rfl
    exact hij rfl
  have hDΔ : ‖lpOp p (D - diagonal fun i => lam (π i))‖ ≤ η / 2 := by
    refine norm_lpOp_le_of_blocks (hD.diag.sub hdiag) (half_pos hη).le fun b y hy => ?_
    have h1 : lpOp p (D - diagonal fun i => lam (π i)) y =
        lpOp p (D - algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) (lam b)) y := by
      rw [map_sub, _root_.sub_apply, lpOp_diagonal_apply_of_block p π lam b y hy,
        lpOp_sub_algebraMap_apply]
    rw [h1]
    exact hD.near b y hy
  set Δ : Matrix (Fin N) (Fin N) ℂ := diagonal fun i => lam (π i) with hΔ
  set Z : Matrix (τ ⊕ Fin N) (τ ⊕ Fin N) ℂ := fromBlocks (0 : Matrix τ τ ℂ) 0 0 (D - Δ) with hZ
  have hsplit : A - fromBlocks (diagonal ν) 0 0 Δ = (A - fromBlocks (diagonal ν) 0 0 D) + Z := by
    rw [hZ]
    ext (i | i) (j | j) <;> simp
  have hZn : ‖lpOp p Z‖ ≤ η / 2 := by
    rw [hZ, lpOp_eq_matOp]
    refine (norm_matOp_fromBlocks_le p _ _).trans (max_le ?_ ?_)
    · rw [← lpOp_eq_matOp, map_zero, norm_zero]
      exact (half_pos hη).le
    · rw [← lpOp_eq_matOp]
      exact hDΔ
  rw [← lpOp_eq_matOp, hsplit, map_add]
  calc ‖lpOp p (A - fromBlocks (diagonal ν) 0 0 D) + lpOp p Z‖
      ≤ ‖lpOp p (A - fromBlocks (diagonal ν) 0 0 D)‖ + ‖lpOp p Z‖ := norm_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hAD hZn
    _ = η := add_halves η

/-- The coordinates `Unit ⊕ Fin N` as `Fin (N + 1)`, with the unit coordinate first. -/
def unitSumFinEquiv (N : ℕ) : Unit ⊕ Fin N ≃ Fin (N + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (_ | i) <;> simp
  right_inv := fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem unitSumFinEquiv_symm_zero (N : ℕ) : (unitSumFinEquiv N).symm 0 = Sum.inl () := rfl

theorem unitSumFinEquiv_symm_succ {N : ℕ} (i : Fin N) :
    (unitSumFinEquiv N).symm i.succ = Sum.inr i := rfl

/-- The points of the segment `[0, λ]` are the `c λ`, `c ∈ [0, 1]`. -/
theorem exists_eq_mul_of_mem_segment {lam z : ℂ} (hz : z ∈ segment ℝ 0 lam) :
    ∃ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 ∧ z = (c : ℂ) * lam := by
  rw [segment_eq_image] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  exact ⟨c, hc, by simp [Complex.real_smul]⟩

/-- **Cyclic nilpotents conjugate to the shift are dense among nilpotents**: conjugate to
strictly lower triangular form, fill the zero subdiagonal entries with a small number, and
conjugate the resulting `ShiftLike` matrix to the shift by its Krylov matrix. -/
theorem exists_shiftConj_near {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Matrix ι ι ℂ)
    (hs : IsNilpotent s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : Matrix ι (Fin (Fintype.card ι)) ℂ) (P' : Matrix (Fin (Fintype.card ι)) ι ℂ),
      P' * P = 1 ∧ P * P' = 1 ∧ ‖matOp p (P * shiftMat (Fintype.card ι) * P' - s)‖ ≤ δ := by
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨P, P', hP'P, hPP', hC⟩ := exists_conj_strictLower (Matrix.reindex e e s)
    (hs.map (Matrix.reindexAlgEquiv ℂ ℂ e))
  set C := P' * Matrix.reindex e e s * P with hC_def
  set W : Matrix ι (Fin (Fintype.card ι)) ℂ := P.submatrix e id with hW
  set W' : Matrix (Fin (Fintype.card ι)) ι ℂ := P'.submatrix id e with hW'
  have h₁ : W' * W = 1 := by
    rw [hW, hW', Matrix.submatrix_mul_equiv P' P id e id, hP'P, submatrix_id_id]
  have h₂ : W * W' = 1 := by
    rw [hW, hW', ← Matrix.submatrix_mul P P' e id e Function.bijective_id, hPP',
      submatrix_one_equiv]
  have hWC : W * C * W' = s := by
    rw [hW, hW', ← submatrix_id_id C, ← Matrix.submatrix_mul P C e id id Function.bijective_id,
      ← Matrix.submatrix_mul (P * C) P' e id e Function.bijective_id, hC_def,
      show P * (P' * Matrix.reindex e e s * P) * P' =
        P * P' * Matrix.reindex e e s * (P * P') by simp only [Matrix.mul_assoc],
      hPP', Matrix.one_mul, Matrix.mul_one, Matrix.reindex_apply, submatrix_submatrix,
      Equiv.symm_comp_self, submatrix_id_id]
  set F := W * fillMat C * W' with hF
  set c : ℝ := δ / (‖matOp p F‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hS : ShiftLike (C + (c : ℂ) • fillMat C) :=
    hC.shiftLike_add_fill (by exact_mod_cast hc0.ne')
  obtain ⟨K, K', hK₁, hK₂, -, -, hK⟩ := hS.exists_krylov
  refine ⟨W * K, K' * W', ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W', h₁, Matrix.one_mul, hK₁]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc K, hK₂, Matrix.one_mul, h₂]
  have hshift : W * K * shiftMat (Fintype.card ι) * (K' * W') =
      W * (C + (c : ℂ) • fillMat C) * W' := by
    rw [show W * K * shiftMat (Fintype.card ι) * (K' * W') =
        W * (K * shiftMat (Fintype.card ι) * K') * W' by simp only [Matrix.mul_assoc],
      ← hK, Matrix.mul_assoc _ K K', hK₂, Matrix.mul_one]
  have hdiff : W * (C + (c : ℂ) • fillMat C) * W' - s = (c : ℂ) • F := by
    rw [Matrix.mul_add, Matrix.add_mul, hWC, Matrix.mul_smul, Matrix.smul_mul, hF,
      add_sub_cancel_left]
  rw [hshift, hdiff, matOp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hc,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (matOp p F)]

/-- **Cyclic nilpotents near diagonal models**, of size `1 mod q`: a nilpotent `P J P'`
(`J` the standard shift, `P' P = 1`, `P P' = 1`) on `Fin D₀ ⊕ Fin N` with
`‖P J P' - diag(ν) ⊕ diag(δv)‖ ≤ η`, all `δv_i ∈ K`, and `D₀ + N ≡ 1 mod q`. -/
theorem exists_shiftConj_model {q : ℕ} (hq : 0 < q) {K : Set ℂ} (hK : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) {D₀ : ℕ} {ν : Fin D₀ → ℂ} (hν : Function.Injective ν)
    (hνK : ∀ j, ν j ∈ K) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (P : Matrix (Fin D₀ ⊕ Fin N) (Fin (Fintype.card (Fin D₀ ⊕ Fin N))) ℂ)
      (P' : Matrix (Fin (Fintype.card (Fin D₀ ⊕ Fin N))) (Fin D₀ ⊕ Fin N) ℂ) (δv : Fin N → ℂ),
      Fintype.card (Fin D₀ ⊕ Fin N) % q = 1 % q ∧ P' * P = 1 ∧ P * P' = 1 ∧
      (∀ i, δv i ∈ K) ∧
      ‖matOp p (P * shiftMat (Fintype.card (Fin D₀ ⊕ Fin N)) * P' -
        fromBlocks (diagonal ν) 0 0 (diagonal δv))‖ ≤ η := by
  obtain ⟨N₁, A₁, δv₁, hA₁, hδv₁, hA₁δ⟩ :=
    exists_nilpotent_near_diag p hK h0 hν hνK (half_pos hη)
  set r := (q - 1) * (D₀ + N₁) + 1 with hr
  -- the padded coordinates, the special ones first
  set f : Fin D₀ ⊕ Fin (N₁ + r) ≃ (Fin D₀ ⊕ Fin N₁) ⊕ Fin r :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.sumAssoc _ _ _).symm
    with hf
  have hfl : ∀ j, f (Sum.inl j) = Sum.inl (Sum.inl j) := fun j => rfl
  set g : (Fin D₀ ⊕ Fin N₁) ⊕ Fin r → ℂ := Sum.elim (Sum.elim ν δv₁) 0 with hg
  set δv : Fin (N₁ + r) → ℂ := g ∘ f ∘ Sum.inr with hδv
  set A₂ := (fromBlocks A₁ 0 0 (0 : Matrix (Fin r) (Fin r) ℂ)).submatrix f f with hA₂
  have hA₂nil : IsNilpotent A₂ := by
    obtain ⟨k, hk⟩ := hA₁
    have hpair : IsNilpotent ((A₁, 0) : Matrix _ _ ℂ × Matrix (Fin r) (Fin r) ℂ) :=
      ⟨k + 1, Prod.ext (by rw [Prod.pow_fst, pow_succ, hk, zero_mul]; rfl)
        (by rw [Prod.pow_snd, zero_pow (Nat.succ_ne_zero k)]; rfl)⟩
    have h := (hpair.map (fromBlocksAlgHom _ _)).map (Matrix.reindexAlgEquiv ℂ ℂ f.symm)
    rwa [fromBlocksAlgHom_apply, Matrix.coe_reindexAlgEquiv, reindex_apply,
      Equiv.symm_symm] at h
  have hmodel : (fromBlocks (fromBlocks (diagonal ν) 0 0 (diagonal δv₁)) 0 0
      (0 : Matrix (Fin r) (Fin r) ℂ)).submatrix f f =
        fromBlocks (diagonal ν) 0 0 (diagonal δv) := by
    rw [fromBlocks_diagonal, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv,
      fromBlocks_diagonal]
    congr 1
    funext x
    rcases x with j | i <;> rfl
  have hA₂δ : ‖matOp p (A₂ - fromBlocks (diagonal ν) 0 0 (diagonal δv))‖ ≤ η / 2 := by
    have hre : A₂ - fromBlocks (diagonal ν) 0 0 (diagonal δv) = Matrix.reindex f.symm f.symm
        (fromBlocks (A₁ - fromBlocks (diagonal ν) 0 0 (diagonal δv₁)) 0 0
          (0 : Matrix (Fin r) (Fin r) ℂ)) := by
      rw [← hmodel, hA₂, reindex_apply, Equiv.symm_symm]
      ext i j
      simp only [submatrix_apply, Matrix.sub_apply]
      rcases f i with i' | i' <;> rcases f j with j' | j' <;> simp
    rw [hre, norm_matOp_reindex]
    refine (norm_matOp_fromBlocks_le p _ _).trans (max_le hA₁δ ?_)
    rw [← lpOp_eq_matOp, map_zero, norm_zero]
    exact (half_pos hη).le
  obtain ⟨P, P', h₁, h₂, hPδ⟩ := exists_shiftConj_near p A₂ hA₂nil (half_pos hη)
  refine ⟨N₁ + r, P, P', δv, ?_, h₁, h₂, ?_, ?_⟩
  · have hM : (q - 1) * (D₀ + N₁) + (D₀ + N₁) = q * (D₀ + N₁) := by
      conv_rhs => rw [← Nat.sub_add_cancel hq]
      rw [Nat.add_mul, Nat.one_mul]
    have hcard : Fintype.card (Fin D₀ ⊕ Fin (N₁ + r)) = q * (D₀ + N₁) + 1 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hr]
      linarith
    rw [hcard, Nat.mul_add_mod]
  · intro i
    simp only [hδv, Function.comp_apply, hg]
    rcases f (Sum.inr i) with (j | j) | j
    · exact hνK j
    · exact hδv₁ j
    · exact h0
  · set T := P * shiftMat (Fintype.card (Fin D₀ ⊕ Fin (N₁ + r))) * P' with hT
    set M := fromBlocks (diagonal ν) 0 0 (diagonal δv) with hM
    calc ‖matOp p (T - M)‖ = ‖matOp p (T - A₂) + matOp p (A₂ - M)‖ := by
          rw [← matOp_add, sub_add_sub_cancel]
      _ ≤ ‖matOp p (T - A₂)‖ + ‖matOp p (A₂ - M)‖ := norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hPδ hA₂δ
      _ = η := add_halves η

end TransitiveOperators
