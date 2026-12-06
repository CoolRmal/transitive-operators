module

public import TransitiveOperators.Approx.AbsorptionReserve
public import TransitiveOperators.Approx.SpectralReserveCells

/-!
# Absorption of a diagonal reserve on an orthogonal sum
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace
open TopologicalSpace

namespace TransitiveOperators

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private def reserveInl : X →ₗᵢ[ℂ] WithLp 2 (X × Y) where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' a x := by simp [← WithLp.toLp_smul]
  norm_map' := WithLp.norm_toLp_fst _ _ _

private def reserveInr : Y →ₗᵢ[ℂ] WithLp 2 (X × Y) where
  toFun y := WithLp.toLp 2 (0, y)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' a x := by simp [← WithLp.toLp_smul]
  norm_map' := WithLp.norm_toLp_snd _ _ _

private theorem range_reserveInr_orthogonal :
    (LinearMap.range (reserveInr (X := X) (Y := Y)).toLinearMap)ᗮ =
      LinearMap.range reserveInl.toLinearMap := by
  ext x
  constructor
  · intro hx
    have h := Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self (reserveInr (X := X) (Y := Y)).toLinearMap x.snd) hx
    change ⟪(WithLp.toLp 2 ((0 : X), x.snd) : WithLp 2 (X × Y)), x⟫_ℂ = 0 at h
    have h0 : x.snd = 0 := by simpa [WithLp.prod_inner_apply] using h
    exact ⟨x.fst, by
      change WithLp.toLp 2 (x.fst, (0 : Y)) = x
      rw [← h0]
      rfl⟩
  · rintro ⟨u, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v, rfl⟩
    change ⟪(WithLp.toLp 2 ((0 : X), v) : WithLp 2 (X × Y)), WithLp.toLp 2 (u, 0)⟫_ℂ = 0
    simp [WithLp.prod_inner_apply]

/-- The orthogonal product of separable Hilbert spaces is separable. -/
theorem separableSpace_hilbertProd [SeparableSpace X] [SeparableSpace Y] :
    SeparableSpace (WithLp 2 (X × Y)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toHomeomorph.isQuotientMap.separableSpace

/-- A countable Hilbert basis implies separability. -/
theorem separableSpace_of_countable_hilbertBasis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ X) : SeparableSpace X := by
  have h := ((Set.countable_range (b : ι → X)).isSeparable.span (R := ℂ)).closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at h
  exact isSeparable_univ_iff.mp h

variable [CompleteSpace X] [CompleteSpace Y]

/-- The nilpotent approximation bound with the algebraic and diagonal summands given in
coordinates on an orthogonal product. -/
theorem exists_nilpotent_close_of_algebraic_and_diagonal_prod
    [SeparableSpace X] [SeparableSpace Y]
    (b : HilbertBasis ℕ ℂ Y) {A : X →L[ℂ] X} (hA : IsIntegral ℂ A)
    {d : ℕ → ℂ} (hd : Memℓp d ∞) (hmul : ∀ i, {j | d j = d i}.Infinite)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (hKd : closure (Set.range d) = K) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ a ∈ spectrum ℂ A, ∃ z ∈ K, ‖a - z‖ ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y), IsNilpotent N ∧
      ‖hilbertUpperTriangularOp A 0 (diagonalOp b d) - N‖ ≤ r + δ := by
  let : SeparableSpace (WithLp 2 (X × Y)) := separableSpace_hilbertProd
  let V := reserveInr (X := X) (Y := Y)
  let U := reserveInl (X := X) (Y := Y)
  let E := LinearMap.range V.toLinearMap
  let : CompleteSpace E := V.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  let eY : Y ≃ₗᵢ[ℂ] E := V.equivRange
  let eX : X ≃ₗᵢ[ℂ] Eᗮ := U.equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ range_reserveInr_orthogonal.symm)
  have heY (y : Y) : (eY y : WithLp 2 (X × Y)) = WithLp.toLp 2 (0, y) := rfl
  have heX (x : X) : (eX x : WithLp 2 (X × Y)) = WithLp.toLp 2 (x, 0) := rfl
  have hdecomp (x : WithLp 2 (X × Y)) :
      E.orthogonalDecomposition x = WithLp.toLp 2 (eY x.snd, eX x.fst) := by
    apply E.orthogonalDecomposition.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, Submodule.orthogonalDecomposition_symm_apply]
    change x = (eY x.snd : WithLp 2 (X × Y)) + (eX x.fst : WithLp 2 (X × Y))
    rw [heY, heX, ← WithLp.toLp_add]
    rw [Prod.mk_add_mk, zero_add, add_zero]
    exact (WithLp.toLp_ofLp 2 x).symm
  have hprojY (x : WithLp 2 (X × Y)) : E.orthogonalProjectionOnto x = eY x.snd := by
    simpa using congrArg WithLp.fst (hdecomp x)
  have hprojX (x : WithLp 2 (X × Y)) : Eᗮ.orthogonalProjectionOnto x = eX x.fst := by
    simpa using congrArg WithLp.snd (hdecomp x)
  let b' : HilbertBasis ℕ ℂ E := HilbertBasis.ofRepr (eY.symm.trans b.repr)
  let A' := eX.conjStarAlgEquiv A
  have hA' : IsIntegral ℂ A' := IsIntegral.map eX.conjStarAlgEquiv.toAlgHom hA
  have ha' : ∀ a ∈ spectrum ℂ A', ∃ z ∈ K, ‖a - z‖ ≤ r := by
    simpa only [A', spectrum_conjStarAlgEquiv] using ha
  have hb' (i : ℕ) : eY (b i) = b' ((Equiv.refl ℕ) i) := rfl
  have hD' : eY.conjStarAlgEquiv (diagonalOp b d) = diagonalOp b' d :=
    conj_diagonalOp b b' (Equiv.refl ℕ) eY hb' hd
  have hblock : liftFrom Eᗮ A' + liftFrom E (diagonalOp b' d) =
      hilbertUpperTriangularOp A 0 (diagonalOp b d) := by
    apply ContinuousLinearMap.ext
    intro x
    change (A' (Eᗮ.orthogonalProjectionOnto x) : WithLp 2 (X × Y)) +
      (diagonalOp b' d (E.orthogonalProjectionOnto x) : WithLp 2 (X × Y)) = _
    rw [hprojX, hprojY, ← hD', hilbertUpperTriangularOp_zero_apply]
    simp only [A', LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply, heY, heX, ← WithLp.toLp_add, Prod.mk_add_mk,
      add_zero, zero_add]
  simpa only [hblock] using
    exists_nilpotent_close_of_algebraic_and_diagonal E b' hA' hd hmul hKc hK hK0 hKd hr ha' hδ

end TransitiveOperators
