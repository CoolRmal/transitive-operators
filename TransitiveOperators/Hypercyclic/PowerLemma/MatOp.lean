module

public import TransitiveOperators.Matrix.Lemma2AOp
public import TransitiveOperators.Path.BlockForm

/-!
# Matrices on `ℓ^p`: norms of block matrices, exponentials, diagonalization

Tools for the finite power lemma (`Hypercyclic/PowerLemma.lean`):

* norm bounds for `matOp p` of products, of diagonal matrices and of block diagonal matrices
  `fromBlocks A 0 0 B` (the norm of a block sum is at least the norm of each block);
* `algHom_exp`: algebra homomorphisms out of finite-dimensional algebras commute with the
  exponential. With `fromBlocksAlgHom` it computes the exponential of `Φ(ν) ⊕ D` for an algebra
  homomorphism `Φ` on `ℂ^τ`, such as `ν ↦ W diag(ν) W⁻¹` (`exp_smul_matOp_fromBlocks`): the
  exponential acts on `ν` coordinatewise and on `D` blockwise;
* `exists_isUnit_mul_eq_mul_diagonal`: a lower triangular matrix with distinct diagonal entries
  is diagonalizable.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

section Norm

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

theorem lpOp_eq_matOp (A : Matrix ι ι ℂ) : lpOp p A = matOp p A := rfl

theorem norm_matOp_mul_le (A B : Matrix ι ι ℂ) :
    ‖matOp p (A * B)‖ ≤ ‖matOp p A‖ * ‖matOp p B‖ := by
  rw [matOp_mul]
  exact norm_mul_le _ _

theorem norm_matOp_conj_le (W X W' : Matrix ι ι ℂ) :
    ‖matOp p (W * X * W')‖ ≤ ‖matOp p W‖ * ‖matOp p X‖ * ‖matOp p W'‖ :=
  (norm_matOp_mul_le p _ _).trans (by gcongr; exact norm_matOp_mul_le p _ _)

theorem norm_matOp_one_le : ‖matOp p (1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [matOp_one]
  exact ContinuousLinearMap.norm_id_le

/-- A diagonal matrix is bounded by the largest of its entries. -/
theorem norm_matOp_diagonal_le {ν : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖ν i‖ ≤ M) :
    ‖matOp p (diagonal ν)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  calc ‖matOp p (diagonal ν) x‖ ≤ ‖(M : ℂ) • x‖ := norm_le_norm_of_norm_apply_le fun i => ?_
    _ = M * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
  rw [matOp_apply, PiLp.toLp_apply, mulVec_diagonal, PiLp.smul_apply, norm_mul, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

/-- A block diagonal matrix is bounded by the larger of the norms of its blocks. -/
theorem norm_matOp_fromBlocks_le (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ‖matOp p (fromBlocks A 0 0 B)‖ ≤ max ‖matOp p A‖ ‖matOp p B‖ :=
  norm_lpOp_fromBlocks_le A B (le_max_left _ _) (le_max_right _ _)

theorem norm_matOp_le_fromBlocks_left (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ‖matOp p A‖ ≤ ‖matOp p (fromBlocks A 0 0 B)‖ := by
  rw [← lpOp_eq_matOp, ← lpOp_eq_matOp]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨y, hy, hxy⟩ : ∃ y : FinLp p (ι ⊕ κ), (∀ j, y (Sum.inr j) = 0) ∧ leftPart y = x :=
    ⟨toLp p (Sum.elim (ofLp x) 0), fun j => rfl, rfl⟩
  have h := norm_lpOp_fromBlocks_apply_inl A B y hy
  have h2 := norm_leftPart y hy
  have h3 := ContinuousLinearMap.le_opNorm (lpOp p (fromBlocks A 0 0 B)) y
  rw [hxy] at h h2
  rw [← h, h2]
  exact h3

theorem norm_matOp_le_fromBlocks_right (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ‖matOp p B‖ ≤ ‖matOp p (fromBlocks A 0 0 B)‖ := by
  rw [← lpOp_eq_matOp, ← lpOp_eq_matOp]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨y, hy, hxy⟩ : ∃ y : FinLp p (ι ⊕ κ), (∀ i, y (Sum.inl i) = 0) ∧ rightPart y = x :=
    ⟨toLp p (Sum.elim 0 (ofLp x)), fun i => rfl, rfl⟩
  have h := norm_lpOp_fromBlocks_apply_inr A B y hy
  have h2 := norm_rightPart y hy
  have h3 := ContinuousLinearMap.le_opNorm (lpOp p (fromBlocks A 0 0 B)) y
  rw [hxy] at h h2
  rw [← h, h2]
  exact h3

end Norm

section Exp

variable (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block diagonal matrices, as an algebra homomorphism. -/
def fromBlocksAlgHom : Matrix ι ι ℂ × Matrix κ κ ℂ →ₐ[ℂ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun X := fromBlocks X.1 0 0 X.2
  map_one' := fromBlocks_one
  map_mul' X Y := by simp [fromBlocks_multiply]
  map_zero' := by simp
  map_add' X Y := by simp [fromBlocks_add]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one]
    conv_rhs => rw [← fromBlocks_one]
    rw [fromBlocks_smul, smul_zero, smul_zero]

theorem fromBlocksAlgHom_apply (X : Matrix ι ι ℂ × Matrix κ κ ℂ) :
    fromBlocksAlgHom ι κ X = fromBlocks X.1 0 0 X.2 := rfl

variable {ι κ}

/-- An algebra homomorphism out of a finite-dimensional algebra commutes with the exponential
(it is continuous). -/
theorem algHom_exp {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A] [NormedRing B] [NormedAlgebra ℂ B] (Φ : A →ₐ[ℂ] B) (x : A) :
    Φ (NormedSpace.exp x) = NormedSpace.exp (Φ x) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  exact NormedSpace.map_exp Φ Φ.toLinearMap.continuous_of_finiteDimensional x

/-- **The exponential of `Φ(ν) ⊕ D`** for an algebra homomorphism `Φ` on `ℂ^ι`: it is
`Φ(e^{c ν}) ⊕ e^{c D}`, the exponential acting coordinatewise on `ν`. -/
theorem exp_smul_matOp_fromBlocks (p : ℝ≥0∞) [Fact (1 ≤ p)] (Φ : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ)
    (ν : ι → ℂ) (D : Matrix κ κ ℂ) (c : ℂ) :
    NormedSpace.exp (c • matOp p (fromBlocks (Φ ν) 0 0 D)) =
      matOp p (fromBlocks (Φ fun j => Complex.exp (c * ν j)) 0 0
        ((matOpAlgEquiv p).symm (NormedSpace.exp (c • matOp p D)))) := by
  let Ψ : (ι → ℂ) × (FinLp p κ →L[ℂ] FinLp p κ) →ₐ[ℂ]
      (FinLp p (ι ⊕ κ) →L[ℂ] FinLp p (ι ⊕ κ)) :=
    (matOpAlgEquiv p).toAlgHom.comp
      ((fromBlocksAlgHom ι κ).comp (Φ.prodMap (matOpAlgEquiv p).symm.toAlgHom))
  have hΨ : ∀ x, Ψ x = matOp p (fromBlocks (Φ x.1) 0 0 ((matOpAlgEquiv p).symm x.2)) :=
    fun x => rfl
  have h1 : c • matOp p (fromBlocks (Φ ν) 0 0 D) = Ψ (c • (ν, matOp p D)) := by
    rw [map_smul, hΨ]
    congr
    exact ((matOpAlgEquiv p).symm_apply_apply D).symm
  have key := algHom_exp Ψ (c • (ν, matOp p D))
  let +nondep : NormedAlgebra ℚ (FinLp p κ →L[ℂ] FinLp p κ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [h1, ← key, hΨ, Prod.fst_exp, Prod.snd_exp, Prod.smul_fst, Prod.smul_snd, Pi.exp_def]
  congr 3
  funext j
  rw [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

end Exp

/-- **Triangular matrices with distinct eigenvalues are diagonalizable.** If `L` is strictly lower
triangular and the `ν_j` are distinct, the eigenvectors of `L + diag(ν)` form an invertible
matrix `V` with `(L + diag(ν)) V = V diag(ν)`. -/
theorem exists_isUnit_mul_eq_mul_diagonal {d : ℕ} {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : StrictLower L) {ν : Fin d → ℂ} (hν : Function.Injective ν) :
    ∃ V : Matrix (Fin d) (Fin d) ℂ, IsUnit V ∧ (L + diagonal ν) * V = V * diagonal ν := by
  -- an eigenvector for each `ν j`: `L + diag(ν) - ν j` is triangular with a zero on the diagonal
  have hev : ∀ j, ∃ v : Fin d → ℂ, v ≠ 0 ∧ (L + diagonal ν) *ᵥ v = ν j • v := by
    intro j
    have hdet : (L + diagonal ν - ν j • (1 : Matrix (Fin d) (Fin d) ℂ)).det = 0 := by
      rw [Matrix.det_of_isLowerTriangular _ ?_]
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hL j j le_rfl]
      · intro i k hik
        have hik' : i < k := hik
        simp [hL i k hik'.le, Matrix.one_apply_ne hik'.ne, diagonal_apply_ne _ hik'.ne]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨v, hv0, ?_⟩
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  choose v hv0 hv using hev
  -- eigenvectors for distinct eigenvalues are independent
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin (L + diagonal ν)) ν hν v
      fun j => Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.mulVecLin_apply]; exact hv j), hv0 j⟩
  refine ⟨Matrix.of fun i j => v j i, Matrix.linearIndependent_col_iff_isUnit.1 hli, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have h := congrFun (hv j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [h, mul_comm]

end TransitiveOperators
