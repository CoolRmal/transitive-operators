module

public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Approx.SpectralFeedback

/-!
# A Hilbert basis for a finite orthogonal sum of copies

The basis vectors are supported in a single summand. Hence an operator acting as a scalar on
each summand is diagonal in this basis.
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {H κ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- A vector supported in one orthogonal summand tests the corresponding coordinate. -/
theorem inner_piLp_single_left [DecidableEq ι] (i : ι) (y : H)
    (x : PiLp 2 fun _ : ι ↦ H) :
    ⟪PiLp.single 2 i y, x⟫_ℂ = ⟪y, x i⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, inner_zero_left]
  · simp

open scoped Classical in
private theorem orthonormal_piLp_basisVector (b : HilbertBasis κ ℂ H) :
    Orthonormal ℂ (fun p : ι × κ ↦ (PiLp.single 2 p.1 (b p.2) : PiLp 2 fun _ : ι ↦ H)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [inner_piLp_single_left]
  by_cases h : i = i'
  · subst i'
    rw [PiLp.single_eq_same]
    simpa only [Prod.mk.injEq, true_and] using orthonormal_iff_ite.mp b.orthonormal j j'
  · simp [h]

open scoped Classical in
private theorem orthogonal_piLp_basisVector_eq_bot (b : HilbertBasis κ ℂ H) :
    (Submodule.span ℂ (range fun p : ι × κ ↦
      (PiLp.single 2 p.1 (b p.2) : PiLp 2 fun _ : ι ↦ H)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply PiLp.ext
  intro i
  change x i = 0
  apply b.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply, map_zero]
  have h := (Submodule.mem_orthogonal _ _).mp hx _
    (Submodule.subset_span (mem_range_self (i, j)))
  simpa only [inner_piLp_single_left, lp.coeFn_zero, Pi.zero_apply] using h

variable [CompleteSpace H]

open scoped Classical in
/-- The Hilbert basis obtained by taking a copy of the given basis in each summand. -/
@[no_expose] def piLpHilbertBasis (ι : Type*) [Fintype ι] (b : HilbertBasis κ ℂ H) :
    HilbertBasis (ι × κ) ℂ (PiLp 2 fun _ : ι ↦ H) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_piLp_basisVector b)
    (orthogonal_piLp_basisVector_eq_bot b)

open scoped Classical in
@[simp]
theorem piLpHilbertBasis_apply (b : HilbertBasis κ ℂ H) (j : ι × κ) :
    piLpHilbertBasis ι b j = PiLp.single 2 j.1 (b j.2) := by
  change HilbertBasis.mkOfOrthogonalEqBot (orthonormal_piLp_basisVector b)
    (orthogonal_piLp_basisVector_eq_bot b) j = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- A scalar block operator is the diagonal operator with the corresponding repeated entries. -/
theorem scalarBlockDiagonal_eq_diagonalOp (b : HilbertBasis κ ℂ H) (d : ι → ℂ) :
    scalarBlockDiagonal (H := H) d = diagonalOp (piLpHilbertBasis ι b) (fun j ↦ d j.1) := by
  classical
  apply (eq_diagonalOp_iff _ (memℓp_infty_comp_of_finite d Prod.fst)).mpr
  rintro ⟨i, j⟩
  rw [piLpHilbertBasis_apply]
  apply PiLp.ext
  intro k
  rw [scalarBlockDiagonal_apply, PiLp.smul_apply]
  by_cases hk : k = i
  · subst k
    rw [PiLp.single_eq_same]
  · rw [PiLp.single_eq_of_ne 2 hk, smul_zero, smul_zero]

end TransitiveOperators
