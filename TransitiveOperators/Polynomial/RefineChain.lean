module

public import TransitiveOperators.Polynomial.IdleChain

/-!
# Increasing the grading order (§12)

Section 12 of the manuscript, "Increasing the grading order". Let `t` be a graded nilpotent of
order `q` on `ℂ^ι`, `d = |ι|`. In its Krylov basis `t` is the standard shift of `Fin d` and the
grading is `diag (ω_q ^ k)` (`IsGraded.exists_krylov`). Append `n = (q' - 1) d` coordinates, so
that `q' ∣ d + n`, and continue the chain through them with a small weight `c`: the weighted shift
`chain d n c` on `Fin (d + n)` has weight `1` on the old chain and `c` on the link and on the new
coordinates. For `c ≠ 0` it is graded of order `q'` by `diag (ω_{q'} ^ k)` (`isGraded_chain`),
and `diag (ω_{q'} ^ k) ^ (q' / q) = diag (ω_q ^ k)` is the old grading on the old coordinates and a
unimodular diagonal on the new ones. For `c = 0` the chain is `shift ⊕ 0`, so the new nilpotent is
within `|c|` times a constant of `t ⊕ 0` (`exists_refinement`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix

namespace TransitiveOperators

namespace RefineChain

variable {d n : ℕ}

/-- The weights of the joined chain: `1` on the old chain, `c` on the link and on the new
coordinates. -/
def weight (d : ℕ) (c : ℂ) : ℕ → ℂ := fun j => if j + 1 < d then 1 else c

/-- The joined chain on `Fin (d + n)`. -/
def chain (d n : ℕ) (c : ℂ) : Matrix (Fin (d + n)) (Fin (d + n)) ℂ :=
  shiftBy 1 (weight d c)

/-- The direction of the perturbation: the link and the new coordinates. -/
def link (d n : ℕ) : Matrix (Fin (d + n)) (Fin (d + n)) ℂ :=
  shiftBy 1 fun j => if j + 1 < d then 0 else 1

theorem chain_sub_chain_zero (c : ℂ) : chain d n c - chain d n 0 = c • link d n := by
  rw [chain, chain, link, shiftBy_sub, smul_shiftBy]
  refine shiftBy_congr fun j => ?_
  simp only [weight]
  split_ifs <;> ring

theorem submatrix_chain_sub (c : ℂ) :
    (chain d n c).submatrix finSumFinEquiv finSumFinEquiv -
      (chain d n 0).submatrix finSumFinEquiv finSumFinEquiv =
      c • (link d n).submatrix finSumFinEquiv finSumFinEquiv := by
  ext i j
  have h := congrFun (congrFun (chain_sub_chain_zero (d := d) (n := n) c) (finSumFinEquiv i))
    (finSumFinEquiv j)
  simpa only [Matrix.sub_apply, Matrix.smul_apply, submatrix_apply] using h

theorem isNilpotent_chain (c : ℂ) : IsNilpotent (chain d n c) :=
  (strictLower_shiftBy one_pos _).isNilpotent

/-- For `c ≠ 0` the joined chain is graded of order `q'` by `diag (ω_{q'} ^ k)`. -/
theorem isGraded_chain {q' : ℕ} (hq' : 0 < q') (hM : q' ∣ d + n) {c : ℂ} (hc : c ≠ 0) :
    IsGraded q' (chain d n c) (rootDiag q' (d + n)) (e0 (d + n)) := by
  refine isGraded_of_shiftLike hq' ⟨strictLower_shiftBy one_pos _, fun i j hij => ?_⟩ ?_ hM
  · rw [chain, shiftBy_apply, ite_eq_left hij, weight]
    split_ifs
    · exact one_ne_zero
    · exact hc
  · have h := rootDiag_mul_shiftBy (M := d + n) q' 1 (weight d c)
    rwa [pow_one] at h

/-- For `c = 0` the joined chain is the old shift on the old coordinates and `0` elsewhere. -/
theorem submatrix_chain_zero :
    (chain d n 0).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (shiftMat d) 0 0 0 := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, chain,
      shiftBy_apply, Fin.val_castAdd, Fin.val_natAdd, weight, shiftMat] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- A diagonal matrix with unimodular entries is unitary. -/
theorem diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ = 1) : diagonal w ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', hw, Complex.ofReal_one, one_pow]

/-- **Increasing the grading order**, with the conclusion of `exists_refine`. -/
theorem exists_refinement {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q') {ι : Type*}
    [Fintype ι] [DecidableEq ι] {t G : Matrix ι ι ℂ} {e : ι → ℂ} (ht : IsNilpotent t)
    (hg : IsGraded q t G e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (S G' : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℂ) (e' : ι ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotent S ∧ IsGraded q' S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' ^ (q' / q) = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ := by
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card ι = d := ⟨_, rfl⟩
  let σ : ι ≃ Fin d := (Fintype.equivFin ι).trans (finCongr hd)
  -- the Krylov basis `B` of `t`, read in `ι`
  have ht₁ : IsNilpotent (t.submatrix σ.symm σ.symm) := by
    have h1 := ht.map (Matrix.reindexAlgEquiv ℂ ℂ σ)
    rwa [Matrix.coe_reindexAlgEquiv, reindex_apply] at h1
  obtain ⟨B, B', hBB', hB'B, htB, hGB, -⟩ := (hg.reindex σ.symm).exists_krylov ht₁
  have hconj : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      (B * X * B').submatrix σ σ = B.submatrix σ id * X * B'.submatrix id σ := by
    intro X
    rw [Matrix.submatrix_mul _ _ σ id σ Function.bijective_id,
      Matrix.submatrix_mul _ _ σ id id Function.bijective_id, submatrix_id_id]
  have hback : ∀ X : Matrix ι ι ℂ, (X.submatrix σ.symm σ.symm).submatrix σ σ = X := by
    intro X
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have htσ : t = B.submatrix σ id * shiftMat d * B'.submatrix id σ := by
    rw [← hconj, ← htB, hback]
  have hGσ : G = B.submatrix σ id * diagonal (fun k : Fin d => rootQ q ^ (k : ℕ)) *
      B'.submatrix id σ := by
    rw [← hconj, ← hGB, hback]
  have hσ₁ : B'.submatrix id σ * B.submatrix σ id = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ id σ id, hB'B, submatrix_id_id]
  have hσ₂ : B.submatrix σ id * B'.submatrix id σ = 1 := by
    rw [← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id, hBB', submatrix_one_equiv]
  -- `n = (q' - 1) d` new coordinates
  obtain ⟨k, rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, n = k * d := ⟨_, rfl⟩
  have hM : k + 1 ∣ d + n := ⟨d, by rw [hn]; ring⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (ι ⊕ Fin n) (Fin d ⊕ Fin n) ℂ,
      Q = fromBlocks (B.submatrix σ id) 0 0 1 := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Matrix (Fin d ⊕ Fin n) (ι ⊕ Fin n) ℂ,
      Q' = fromBlocks (B'.submatrix id σ) 0 0 1 := ⟨_, rfl⟩
  have hQ₁ : Q' * Q = 1 := by
    rw [hQ, hQ', fromBlocks_multiply]
    simp [hσ₁]
  have hQ₂ : Q * Q' = 1 := by
    rw [hQ, hQ', fromBlocks_multiply]
    simp [hσ₂]
  have hcard : Fintype.card (ι ⊕ Fin n) = Fintype.card (Fin d ⊕ Fin n) := by
    simp [hd]
  -- the size of the perturbation
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℂ,
      Y = Q * (link d n).submatrix finSumFinEquiv finSumFinEquiv * Q' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ / (2 * (‖matOp 2 Y‖ + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcY : c * ‖matOp 2 Y‖ < δ := by
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (matOp 2 Y)]
  refine ⟨n, Q * (chain d n c).submatrix finSumFinEquiv finSumFinEquiv * Q',
    Q * (rootDiag (k + 1) (d + n)).submatrix finSumFinEquiv finSumFinEquiv * Q',
    Q *ᵥ (e0 (d + n) ∘ finSumFinEquiv), diagonal fun i : Fin n => rootQ q ^ (d + (i : ℕ)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine isNilpotent_conj hQ₁ hQ₂ ?_
    have h1 := (isNilpotent_chain (d := d) (n := n) (c : ℂ)).map
      (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv.symm)
    rwa [Matrix.coe_reindexAlgEquiv, reindex_apply, Equiv.symm_symm] at h1
  · exact ((isGraded_chain hq' hM (by exact_mod_cast hc0.ne')).reindex
      finSumFinEquiv).conj_of_card_eq hQ₁ hQ₂ hcard
  · exact diagonal_mem_unitaryGroup fun i => norm_rootQ_pow hq _
  · have hR : (rootDiag (k + 1) (d + n)).submatrix finSumFinEquiv finSumFinEquiv =
        diagonal fun x => rootQ (k + 1) ^ ((finSumFinEquiv x : Fin (d + n)) : ℕ) := by
      rw [rootDiag, submatrix_diagonal_equiv]
      rfl
    have hD : (fun x => rootQ (k + 1) ^ ((finSumFinEquiv x : Fin (d + n)) : ℕ)) ^ ((k + 1) / q) =
        Sum.elim (fun i : Fin d => rootQ q ^ (i : ℕ))
          (fun i : Fin n => rootQ q ^ (d + (i : ℕ))) := by
      funext x
      rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, rootQ_pow_div hq' hqq']
      rcases x with i | i <;> simp
    rw [conj_pow hQ₁ hQ₂, hR, diagonal_pow, hD, ← fromBlocks_diagonal, hQ, hQ',
      fromBlocks_multiply, fromBlocks_multiply, hGσ]
    simp
  · have h0 : Q * (chain d n 0).submatrix finSumFinEquiv finSumFinEquiv * Q' =
        fromBlocks t 0 0 0 := by
      rw [submatrix_chain_zero, hQ, hQ', fromBlocks_multiply, fromBlocks_multiply, htσ]
      simp
    have hdiff : Q * (chain d n c).submatrix finSumFinEquiv finSumFinEquiv * Q' -
        fromBlocks t 0 0 0 = (c : ℂ) • Y := by
      rw [← h0, ← Matrix.sub_mul, ← Matrix.mul_sub, submatrix_chain_sub, Matrix.mul_smul,
        Matrix.smul_mul, hY]
    rw [← matOp_sub, hdiff, matOp_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc0.le]
    exact hcY

end RefineChain

end TransitiveOperators
