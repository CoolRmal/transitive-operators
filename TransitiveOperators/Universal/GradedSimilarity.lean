module

public import TransitiveOperators.Approx.Similarity

/-!
# Similarities from finite orthogonal gradings

Conjugation by a positive scalar on each grade multiplies the block from grade `j` to
grade `i` by the ratio of the two scalars. Monotone scalars contract the blocks in one
triangle. In the other triangle the individual amplified errors can be estimated separately.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TransitiveOperators

section FiniteGrading

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι]

private theorem weighted_sum_mul (P : ι → A) [DecidableEq ι]
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (u v : ι → ℂ) :
    (∑ i, u i • P i) * (∑ j, v j • P j) = ∑ i, (u i * v i) • P i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hP, ite_eq_left rfl]
  · intro j _ hji
    rw [smul_mul_assoc, mul_smul_comm, hP, ite_eq_right (Ne.symm hji), smul_zero, smul_zero]
  · simp

/-- The block formula for conjugation by an invertible operator scalar on each grade. -/
theorem sum_smul_blocks_mem_similarityOrbit [DecidableEq ι]
    (P : ι → A) (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (hsum : ∑ i, P i = 1) (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) (T : A) :
    ∃ V : Aˣ, (V : A) * T * (↑V⁻¹ : A) =
      ∑ i, ∑ j, (w i / w j) • (P i * T * P j) := by
  let V : Aˣ :=
    { val := ∑ i, w i • P i
      inv := ∑ i, (w i)⁻¹ • P i
      val_inv := by
        rw [weighted_sum_mul P hP]
        simp [hw, hsum]
      inv_val := by
        rw [weighted_sum_mul P hP]
        simp [hw, hsum] }
  refine ⟨V, ?_⟩
  change (∑ i, w i • P i) * T * (∑ j, (w j)⁻¹ • P j) = _
  calc
    _ = ∑ i, ((w i • P i) * T) * (∑ j, (w j)⁻¹ • P j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := by
      simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, div_eq_mul_inv]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm ((w j)⁻¹)]

end FiniteGrading

/-- If the blocks in the lower-weight triangle have norm at most `ε`, and the other
blocks approximate those of `J` to within `ε` after rescaling, then a conjugate of `T`
is within `(Fintype.card ι)^2 * ε` of `J`. Here `J` has no blocks in the lower-weight
triangle. -/
theorem exists_similarity_norm_sub_le_of_grading {A ι : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [Fintype ι] [LinearOrder ι] (P : ι → A)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0)
    (hsum : ∑ i, P i = 1) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hwmono : Monotone w)
    {T J : A} {ε : ℝ}
    (hsmall : ∀ i j, i ≤ j → ‖P i * T * P j‖ ≤ ε)
    (hzero : ∀ i j, i ≤ j → P i * J * P j = 0)
    (hnear : ∀ i j, j < i →
      ‖((w i / w j : ℝ) : ℂ) • (P i * T * P j) - P i * J * P j‖ ≤ ε) :
    ∃ V : Aˣ, ‖(V : A) * T * (↑V⁻¹ : A) - J‖ ≤ (Fintype.card ι : ℝ)^2 * ε := by
  obtain ⟨V, hV⟩ := sum_smul_blocks_mem_similarityOrbit P hP hsum
    (fun i => (w i : ℂ)) (fun i => by exact_mod_cast (hw i).ne') T
  have hJ : (∑ i, ∑ j, P i * J * P j) = J := by
    simp only [← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul, one_mul]
  refine ⟨V, ?_⟩
  rw [hV, ← hJ, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← Complex.ofReal_div]
  calc
    _ ≤ ∑ i, ∑ j, ‖((w i / w j : ℝ) : ℂ) • (P i * T * P j) - P i * J * P j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rcases le_or_gt i j with hij | hij
      · rw [hzero i j hij, sub_zero, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (hw i).le (hw j).le)]
        calc
          _ ≤ 1 * ε := mul_le_mul
            ((div_le_one (hw j)).mpr (hwmono hij)) (hsmall i j hij) (norm_nonneg _) zero_le_one
          _ = ε := one_mul _
      · exact hnear i j hij
    _ = _ := by simp [pow_two, mul_assoc]

end TransitiveOperators
