module

public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Universal.GradedSimilarity
public import TransitiveOperators.Universal.JordanModel

/-! # Grading a Hilbert basis by finitely many levels -/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal

namespace TransitiveOperators

variable {H κ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HilbertBasisGrading

variable [DecidableEq ι] (b : HilbertBasis κ ℂ H) (grade : κ → ι)

/-- The projection onto the closed span of the basis vectors in grade `i`. -/
def projection (i : ι) : H →L[ℂ] H :=
  diagonalOp b fun k => if grade k = i then 1 else 0

omit [CompleteSpace H] in
theorem projection_apply_basis (i : ι) (k : κ) :
    projection b grade i (b k) = if grade k = i then b k else 0 := by
  have hbd : Memℓp (fun k => if grade k = i then (1 : ℂ) else 0) ∞ :=
    memℓp_infty_of_norm_le (M := 1) fun k => by split <;> simp
  rw [projection, diagonalOp_apply_basis b hbd]
  split <;> simp

omit [CompleteSpace H] in
theorem norm_projection_le (i : ι) : ‖projection b grade i‖ ≤ 1 :=
  norm_diagonalOp_le b zero_le_one fun k => by split <;> simp

omit [CompleteSpace H] in
theorem projection_mul (i j : ι) :
    projection b grade i * projection b grade j =
      if i = j then projection b grade i else 0 := by
  apply ext_hilbertBasis_end b
  intro k
  rw [mul_apply_eq_comp, projection_apply_basis]
  by_cases hij : i = j
  · subst j
    by_cases hi : grade k = i <;> simp [hi, projection_apply_basis]
  · by_cases hj : grade k = j
    · simp [hj, hij, Ne.symm hij, projection_apply_basis]
    · simp [hj, hij]

omit [CompleteSpace H] in
theorem sum_projection [Fintype ι] : ∑ i, projection b grade i = 1 := by
  classical
  apply ext_hilbertBasis_end b
  intro k
  simp [projection_apply_basis]

end HilbertBasisGrading

omit [CompleteSpace H] in
/-- When the images of an orthonormal basis are mutually orthogonal, their individual
bounds imply the same operator norm bound. -/
theorem opNorm_le_of_orthogonal_apply_hilbertBasis (b : HilbertBasis κ ℂ H) {T : H →L[ℂ] H}
    {r : ℝ} (hr : 0 ≤ r) (horth : Pairwise fun i j => ⟪T (b i), T (b j)⟫_ℂ = 0)
    (hbound : ∀ i, ‖T (b i)‖ ≤ r) : ‖T‖ ≤ r := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  have hc : IsClosed {x : H | ‖T x‖ ≤ r * ‖x‖} :=
    isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
  refine (denseRange_linearCombination_hilbertBasis b).induction_on x hc ?_
  intro c
  have hmap : T (Finsupp.linearCombination ℂ b c) =
      Finsupp.linearCombination ℂ (fun i => T (b i)) c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [hmap, mul_pow, norm_linearCombination_sq horth,
    norm_linearCombination_sq (fun _ _ hij => b.orthonormal.2 hij), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [b.orthonormal.1 i, one_pow, mul_one, mul_comm (r ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound i) _) (sq_nonneg _)

open HilbertBasisGrading in
/-- A finite grading separates the moves of a partial shift from all the blocks which a
monotone diagonal similarity can only shrink. -/
theorem exists_similarity_close_to_basisShift [Fintype ι] [LinearOrder ι]
    (b : HilbertBasis κ ℂ H) (grade : κ → ι) (σ : κ → Option κ)
    (hσ : ∀ k j l, σ k = some l → σ j = some l → k = j)
    (hg : ∀ k l, σ k = some l → grade k < grade l)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hwm : Monotone w)
    (T : H →L[ℂ] H) {ε : ℝ} (hε : 0 ≤ ε) (hT : ‖T‖ ≤ ε)
    (c : κ → ℂ)
    (hupper : ∀ k i, grade k < i →
      projection b grade i (T (b k)) = c k • projection b grade i (shiftVec b σ k))
    (hnear : ∀ k l, σ k = some l →
      ‖((w (grade l) / w (grade k) : ℝ) : ℂ) * c k - 1‖ ≤ ε) :
    ∃ T' ∈ similarityOrbit T,
      ‖T' - basisMap b (shiftVec b σ)‖ ≤ (Fintype.card ι : ℝ)^2 * ε := by
  classical
  set P := projection b grade
  set J := basisMap b (shiftVec b σ)
  have hP (i k) : P i (b k) = if grade k = i then b k else 0 :=
    projection_apply_basis b grade i k
  have hJ (k) : J (b k) = shiftVec b σ k := basisMap_shiftVec_apply hσ k
  have hsmall (i j) : ‖P i * T * P j‖ ≤ ε := by
    calc
      _ ≤ ‖P i‖ * ‖T‖ * ‖P j‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ε * 1 := by gcongr <;> exact norm_projection_le b grade _
      _ = ε := by simp
  have hzero : ∀ i j, i ≤ j → P i * J * P j = 0 := by
    intro i j hij
    apply ext_hilbertBasis_end b
    intro k
    simp only [mul_apply_eq_comp, hP, zero_apply]
    by_cases hkj : grade k = j
    · rw [ite_eq_left hkj, hJ]
      cases hs : σ k with
      | none => simp [shiftVec, hs]
      | some l =>
        have hli : grade l ≠ i := ne_of_gt (hij.trans_lt (hkj ▸ hg k l hs))
        simp [shiftVec, hs, hP, hli]
    · simp [hkj]
  have hnear' : ∀ i j, j < i →
      ‖((w i / w j : ℝ) : ℂ) • (P i * T * P j) - P i * J * P j‖ ≤ ε := by
    intro i j hji
    set E := (((w i / w j : ℝ) : ℂ) • (P i * T * P j) - P i * J * P j)
    let a (k : κ) : ℂ := if grade k = j ∧ (σ k).map grade = some i
      then ((w i / w j : ℝ) : ℂ) * c k - 1 else 0
    have hE (k : κ) : E (b k) = a k • shiftVec b σ k := by
      simp only [E, sub_apply, smul_apply, mul_apply_eq_comp, hP]
      by_cases hk : grade k = j
      · rw [ite_eq_left hk, hJ, hupper k i (hk ▸ hji)]
        cases hs : σ k with
        | none => simp [a, shiftVec, hs]
        | some l =>
          by_cases hl : grade l = i
          · simp [a, shiftVec, hk, hs, hP, hl, smul_smul, sub_smul]
          · simp [a, shiftVec, hk, hs, hP, hl]
      · simp [a, hk]
    apply opNorm_le_of_orthogonal_apply_hilbertBasis b hε
    · intro k l hkl
      rw [hE, hE, inner_smul_left, inner_smul_right,
        pairwise_inner_shiftVec b hσ hkl, mul_zero, mul_zero]
    · intro k
      rw [hE, norm_smul]
      by_cases hk : grade k = j
      · cases hs : σ k with
        | none => simp [a, hs, shiftVec, hε]
        | some l =>
          by_cases hl : grade l = i
          · simpa [a, hs, hk, hl, shiftVec, b.orthonormal.1] using hnear k l hs
          · simp [a, hs, hk, hl, hε]
      · simp [a, hk, hε]
  obtain ⟨V, hV⟩ := exists_similarity_norm_sub_le_of_grading P
    (projection_mul b grade) (sum_projection b grade) w hw hwm
    (fun i j _ => hsmall i j) hzero hnear'
  exact ⟨(V : H →L[ℂ] H) * T * (↑V⁻¹ : H →L[ℂ] H), ⟨V, rfl⟩, hV⟩

end TransitiveOperators
