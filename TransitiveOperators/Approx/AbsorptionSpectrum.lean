module

public import TransitiveOperators.Approx.AbsorptionReserve
public import Mathlib.RingTheory.Artinian.Algebra

/-!
# Spectral control in diagonal absorption
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A surjective scalar shift of an algebraic operator is injective. -/
theorem injective_sub_scalar_of_isIntegral_of_surjective {A : H →L[ℂ] H} (hA : IsIntegral ℂ A)
    (z : ℂ) (hS : Function.Surjective (A - algebraMap ℂ (H →L[ℂ] H) z)) :
    Function.Injective (A - algebraMap ℂ (H →L[ℂ] H) z) := by
  let R := H →L[ℂ] H
  let D := Algebra.adjoin ℂ ({A} : Set R)
  let a : D := ⟨A, Algebra.self_mem_adjoin_singleton ℂ A⟩
  let s : D := a - algebraMap ℂ D z
  let _ : Module.Finite ℂ D := Algebra.finite_adjoin_simple_of_isIntegral hA
  let _ : IsArtinianRing D := isArtinian_of_tower ℂ inferInstance
  have hright (p : D) (hp : p * s = 0) : p = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := hS x
    exact congrArg (fun B : D ↦ (B : R) y) hp
  have hleft (p : D) (hp : s * p = 0) : p = 0 := by
    have hc : Commute A (p : R) := Algebra.commute_of_mem_adjoin_self p.property
    have hcomm : Commute s p := by
      apply Subtype.ext
      change Commute (A - algebraMap ℂ R z) (p : R)
      exact hc.sub_left (Algebra.commutes z _)
    exact hright _ (hcomm.eq.symm.trans hp)
  have hu : IsUnit s := IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    ((mem_nonZeroDivisors_iff).mpr ⟨hleft, hright⟩)
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp (hu.map D.subtype)).injective

omit [CompleteSpace H] in
/-- A surjective scalar shift of a diagonal operator is injective. -/
theorem injective_sub_scalar_of_diagonalOp_of_surjective {ι : Type*} (b : HilbertBasis ι ℂ H)
    {d : ι → ℂ} (hd : Memℓp d ∞) (z : ℂ)
    (hS : Function.Surjective (diagonalOp b d - algebraMap ℂ (H →L[ℂ] H) z)) :
    Function.Injective (diagonalOp b d - algebraMap ℂ (H →L[ℂ] H) z) := by
  classical
  let c : ι → ℂ := d - fun _ ↦ z
  have hc : Memℓp c ∞ := hd.sub (memℓp_infty_of_norm_le (M := ‖z‖) fun _ ↦ le_rfl)
  have hEq : diagonalOp b d - algebraMap ℂ (H →L[ℂ] H) z = diagonalOp b c := by
    rw [← diagonalOp_const, ← diagonalOp_sub b hd
      (memℓp_infty_of_norm_le (M := ‖z‖) fun _ ↦ le_rfl)]
  have hsur : Function.Surjective (diagonalOp b c) := hEq ▸ hS
  have hne (i : ι) : c i ≠ 0 := by
    obtain ⟨x, hx⟩ := hsur (b i)
    have hi := (repr_diagonalOp b hc x i).symm
    rw [hx, b.repr_self, lp.single_apply, Pi.single_eq_same] at hi
    intro h0
    rw [h0, zero_mul] at hi
    exact zero_ne_one hi
  rw [hEq, injective_iff_map_eq_zero]
  intro x hx
  apply b.repr.injective
  ext i
  have hi := repr_diagonalOp b hc x i
  rw [hx, map_zero, lp.coeFn_zero, Pi.zero_apply] at hi
  simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using
    (mul_eq_zero.mp hi.symm).resolve_left (hne i)


section Reducing

variable (E : Submodule ℂ H) [CompleteSpace E]

omit [CompleteSpace H] in
/-- Conjugation by the orthogonal splitting identifies the sum of extensions by zero
with a block-diagonal operator on the product. -/
theorem conj_liftFrom_add_liftFrom (A : Eᗮ →L[ℂ] Eᗮ) (D : E →L[ℂ] E) :
    (E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal).symm.conjContinuousAlgEquiv
      (liftFrom Eᗮ A + liftFrom E D) = upperTriangularOp D 0 A := by
  let e := E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal
  have he (x : H) :
      e.symm x = (E.orthogonalProjectionOnto x, Eᗮ.orthogonalProjectionOnto x) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (E.starProjection_add_starProjection_orthogonal x).symm
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  change e.symm ((liftFrom Eᗮ A + liftFrom E D) ((x : H) + (y : H))) = _
  have hx : Eᗮ.orthogonalProjectionOnto (x : H) = 0 :=
    E.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property
  have hy : E.orthogonalProjectionOnto (y : H) = 0 :=
    (E.orthogonalProjectionOnto_eq_zero_iff).mpr y.property
  have hAy : E.orthogonalProjectionOnto (A y : H) = 0 :=
    (E.orthogonalProjectionOnto_eq_zero_iff).mpr (A y).property
  have hDx : Eᗮ.orthogonalProjectionOnto (D x : H) = 0 :=
    E.orthogonalProjectionOnto_orthogonal_apply_eq_zero (D x).property
  simp [he, liftFrom, hx, hy, hAy, hDx, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem spectrum_liftFrom_add_liftFrom (A : Eᗮ →L[ℂ] Eᗮ) (D : E →L[ℂ] E)
    (hA : ∀ z, Function.Surjective (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z) →
      Function.Injective (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z)) :
    spectrum ℂ (liftFrom Eᗮ A + liftFrom E D) = spectrum ℂ D ∪ spectrum ℂ A := by
  let e := E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal
  rw [← AlgEquiv.spectrum_eq e.symm.conjContinuousAlgEquiv, conj_liftFrom_add_liftFrom]
  exact spectrum_upperTriangularOp_eq_union _ _ _ hA

omit [CompleteSpace H] in
theorem injective_sub_scalar_liftFrom_add_liftFrom
    {A : Eᗮ →L[ℂ] Eᗮ} {D : E →L[ℂ] E} {z : ℂ}
    (hA : Function.Surjective (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z) → Function.Injective (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z))
    (hD : Function.Surjective (D - algebraMap ℂ (E →L[ℂ] E) z) → Function.Injective (D - algebraMap ℂ (E →L[ℂ] E) z))
    (h : Function.Surjective ((liftFrom Eᗮ A + liftFrom E D) - algebraMap ℂ (H →L[ℂ] H) z)) :
    Function.Injective ((liftFrom Eᗮ A + liftFrom E D) - algebraMap ℂ (H →L[ℂ] H) z) := by
  let B := liftFrom Eᗮ A + liftFrom E D
  let e := E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal
  let Q := B - algebraMap ℂ (H →L[ℂ] H) z
  have he : e.symm.conjContinuousAlgEquiv Q =
      upperTriangularOp (D - algebraMap ℂ (E →L[ℂ] E) z) 0 (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z) := by
    have hz : e.symm.conjContinuousAlgEquiv (algebraMap ℂ (H →L[ℂ] H) z) =
        algebraMap ℂ ((E × Eᗮ) →L[ℂ] (E × Eᗮ)) z := e.symm.conjContinuousAlgEquiv.commutes z
    rw [show Q = B - algebraMap ℂ (H →L[ℂ] H) z by rfl, map_sub, hz,
      show e.symm.conjContinuousAlgEquiv B = upperTriangularOp D 0 A from
        conj_liftFrom_add_liftFrom E A D, upperTriangularOp_sub_scalar]
  have hsur : Function.Surjective (e.symm.conjContinuousAlgEquiv Q) :=
    e.symm.surjective.comp (h.comp e.surjective)
  rw [he] at hsur
  have h₁ : Function.Surjective (D - algebraMap ℂ (E →L[ℂ] E) z) := fun x ↦ by
    obtain ⟨⟨u, v⟩, hv⟩ := hsur (x, 0)
    exact ⟨u, by simpa using congrArg Prod.fst hv⟩
  have h₂ : Function.Surjective (A - algebraMap ℂ (Eᗮ →L[ℂ] Eᗮ) z) := fun y ↦ by
    obtain ⟨⟨u, v⟩, hv⟩ := hsur (0, y)
    exact ⟨v, congrArg Prod.snd hv⟩
  have hinj : Function.Injective (e.symm.conjContinuousAlgEquiv Q) := by
    rw [he]
    exact (bijective_upperTriangularOp 0 ⟨hD h₁, h₁⟩ ⟨hA h₂, h₂⟩).injective
  intro x y hxy
  apply e.symm.injective
  apply hinj
  change e.symm (Q (e (e.symm x))) = e.symm (Q (e (e.symm y)))
  rw [e.apply_symm_apply, e.apply_symm_apply, hxy]


omit [CompleteSpace H] in
private theorem exists_replace_diagonal_corners_eq {R : H →L[ℂ] H}
    (hR : ∀ x ∈ E, R x ∈ E) (A : E →L[ℂ] E) (D : Eᗮ →L[ℂ] Eᗮ) :
    ∃ B : H →L[ℂ] H, (∀ x ∈ E, B x ∈ E) ∧ compressTo E B = A ∧
      compressTo Eᗮ B = D ∧
      R - B = liftFrom E (compressTo E R - A) + liftFrom Eᗮ (compressTo Eᗮ R - D) := by
  let P := liftFrom E (compressTo E R - A)
  let Q := liftFrom Eᗮ (compressTo Eᗮ R - D)
  let B := R - (P + Q)
  have hB₁ (x : E) : B x = A x := by
    have hp : E.starProjection (R x) = R x := E.starProjection_eq_self_iff.mpr (hR x x.property)
    simp [B, P, Q, liftFrom, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      E.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property,
      Submodule.coe_orthogonalProjectionOnto_apply, hp]
  refine ⟨B, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · exact hB₁ ⟨x, hx⟩ ▸ (A ⟨x, hx⟩).property
  · apply ContinuousLinearMap.ext
    intro x
    rw [compressTo_apply, hB₁, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · apply ContinuousLinearMap.ext
    intro x
    have hx : E.orthogonalProjectionOnto (x : H) = 0 :=
      E.orthogonalProjectionOnto_eq_zero_iff.mpr x.property
    simp [B, P, Q, liftFrom, hx, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      E.orthogonalProjectionOnto_orthogonal_apply_eq_zero (E.starProjection_apply_mem _)]
  · simp [B, P, Q]

/-- Replace the diagonal compressions without changing the upper off-diagonal block,
with norm error at most the larger of the two diagonal errors. -/
theorem exists_replace_diagonal_corners_norm_sub_le_max {R : H →L[ℂ] H}
    (hR : ∀ x ∈ E, R x ∈ E) (A : E →L[ℂ] E) (D : Eᗮ →L[ℂ] Eᗮ) :
    ∃ B : H →L[ℂ] H, (∀ x ∈ E, B x ∈ E) ∧ compressTo E B = A ∧
      compressTo Eᗮ B = D ∧ ‖R - B‖ ≤ max ‖compressTo E R - A‖ ‖compressTo Eᗮ R - D‖ := by
  obtain ⟨B, hB, hA, hD, hn⟩ := exists_replace_diagonal_corners_eq E hR A D
  refine ⟨B, hB, hA, hD, ?_⟩
  have horth : E.starProjection * Eᗮ.starProjection = 0 := by
    rw [Submodule.starProjection_orthogonal', mul_sub, mul_one,
      isStarProjection_starProjection.isIdempotentElem.eq, sub_self]
  rw [hn]
  exact (norm_add_le_max_of_isStarProjection isStarProjection_starProjection
    isStarProjection_starProjection horth (liftFrom_supported E _) (liftFrom_supported Eᗮ _)).trans
    (max_le_max (norm_liftFrom_le E _) (norm_liftFrom_le Eᗮ _))

omit [CompleteSpace H] in
theorem exists_replace_diagonal_corners {R : H →L[ℂ] H}
    (hR : ∀ x ∈ E, R x ∈ E) (A : E →L[ℂ] E) (D : Eᗮ →L[ℂ] Eᗮ) :
    ∃ B : H →L[ℂ] H, (∀ x ∈ E, B x ∈ E) ∧ compressTo E B = A ∧
      compressTo Eᗮ B = D ∧ ‖R - B‖ ≤ ‖compressTo E R - A‖ + ‖compressTo Eᗮ R - D‖ := by
  obtain ⟨B, hB, hA, hD, hn⟩ := exists_replace_diagonal_corners_eq E hR A D
  refine ⟨B, hB, hA, hD, ?_⟩
  rw [hn]
  exact (norm_add_le _ _).trans (add_le_add (norm_liftFrom_le E _) (norm_liftFrom_le Eᗮ _))

end Reducing


variable [TopologicalSpace.SeparableSpace H]

namespace TwoBlockModel

variable {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
  (M : TwoBlockModel T d (star d) ε)

local instance : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

omit [TopologicalSpace.SeparableSpace H] in
/-- Recombine residuals with their diagonal reserves. If surjective scalar shifts of the
residuals are injective, the resulting operator's spectrum contains both residual spectra. -/
theorem exists_operator_with_spectra_of_residuals
    (hd : Memℓp d ∞) (hε : Summable ε) {η : ℝ}
    {A₁ : (closedSpan M.eCorner)ᗮ →L[ℂ] (closedSpan M.eCorner)ᗮ}
    {A₂ : (closedSpan M.fCorner)ᗮ →L[ℂ] (closedSpan M.fCorner)ᗮ}
    (hA₁ : ∀ z : ℂ,
      let S : (closedSpan M.eCorner)ᗮ →L[ℂ] (closedSpan M.eCorner)ᗮ := A₁ - algebraMap ℂ _ z
      Function.Surjective S → Function.Injective S)
    (hA₂ : ∀ z : ℂ,
      let S : (closedSpan M.fCorner)ᗮ →L[ℂ] (closedSpan M.fCorner)ᗮ := A₂ - algebraMap ℂ _ z
      Function.Surjective S → Function.Injective S)
    (h₁ : ‖compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T') - A₁‖ ≤ η)
    (h₂ : ‖compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T') - A₂‖ ≤ η) :
    ∃ B : H →L[ℂ] H, ‖T - B‖ ≤ 6 * (∑' k, ε k) + 2 * η ∧
      spectrum ℂ A₁ ∪ spectrum ℂ A₂ ⊆ spectrum ℂ B := by
  obtain ⟨b₁, hb₁⟩ := M.exists_diagonal_corner_e hd hε
  obtain ⟨b₂, hb₂⟩ := M.exists_diagonal_corner_f hd hε
  let E₁ := closedSpan M.eCorner
  let E₂ := closedSpan M.fCorner
  let C₁ := compressTo M.H₁ M.T'
  let C₂ := compressTo M.H₁ᗮ M.T'
  let D₁ := liftFrom E₁ (diagonalOp b₁ d)
  let D₂ := liftFrom E₂ (diagonalOp b₂ d)
  let S₁ := liftFrom E₁ᗮ A₁ + D₁
  let S₂ := liftFrom E₂ᗮ A₂ + D₂
  have hS₁ : ‖C₁ - S₁‖ ≤ (∑' k, ε k) + η :=
    norm_sub_liftFrom_add_liftFrom_le E₁ hb₁ h₁
  have hS₂ : ‖C₂ - S₂‖ ≤ (∑' k, ε k) + η :=
    norm_sub_liftFrom_add_liftFrom_le E₂ hb₂ h₂
  obtain ⟨B, hB, hB₁, hB₂, hn⟩ := exists_replace_diagonal_corners M.H₁
    (fun _ hx ↦ M.apply_mem_H₁ hx) S₁ S₂
  refine ⟨B, ?_, ?_⟩
  · change ‖C₁ - S₁‖ + ‖C₂ - S₂‖ ≥ ‖M.T' - B‖ at hn
    rw [show T - B = (T - M.T') + (M.T' - B) by abel]
    exact (norm_add_le _ _).trans (add_le_add M.norm_sub_le
      (hn.trans (add_le_add hS₁ hS₂))) |>.trans (by linarith)
  · have hspec := spectrum_eq_union_compressTo hB (fun z ↦ by
      rw [compressTo_sub_scalar, hB₂]
      exact injective_sub_scalar_liftFrom_add_liftFrom E₂
        (hA₂ z)
        (injective_sub_scalar_of_diagonalOp_of_surjective b₂ hd z))
    rw [hspec, hB₁, hB₂]
    change spectrum ℂ A₁ ∪ spectrum ℂ A₂ ⊆ spectrum ℂ S₁ ∪ spectrum ℂ S₂
    rw [show spectrum ℂ S₁ = _ from spectrum_liftFrom_add_liftFrom E₁ A₁ (diagonalOp b₁ d)
      hA₁,
      show spectrum ℂ S₂ = _ from spectrum_liftFrom_add_liftFrom E₂ A₂ (diagonalOp b₂ d)
        hA₂]
    exact Set.union_subset_union Set.subset_union_right Set.subset_union_right

omit [TopologicalSpace.SeparableSpace H] in
/-- Algebraic residuals have the scalar shift property used in spectral recombination. -/
theorem exists_operator_with_spectra_of_algebraic_residuals
    (hd : Memℓp d ∞) (hε : Summable ε) {η : ℝ}
    {A₁ : (closedSpan M.eCorner)ᗮ →L[ℂ] (closedSpan M.eCorner)ᗮ}
    {A₂ : (closedSpan M.fCorner)ᗮ →L[ℂ] (closedSpan M.fCorner)ᗮ}
    (hA₁ : IsIntegral ℂ A₁) (hA₂ : IsIntegral ℂ A₂)
    (h₁ : ‖compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T') - A₁‖ ≤ η)
    (h₂ : ‖compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T') - A₂‖ ≤ η) :
    ∃ B : H →L[ℂ] H, ‖T - B‖ ≤ 6 * (∑' k, ε k) + 2 * η ∧
      spectrum ℂ A₁ ∪ spectrum ℂ A₂ ⊆ spectrum ℂ B :=
  M.exists_operator_with_spectra_of_residuals hd hε
    (injective_sub_scalar_of_isIntegral_of_surjective hA₁)
    (injective_sub_scalar_of_isIntegral_of_surjective hA₂) h₁ h₂

end TwoBlockModel

local instance {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
    (M : TwoBlockModel T d (star d) ε) : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

/-- AFV's near-spectrum step, conditional on the norm approximation of the two finite-block
residuals by algebraic operators. Spectral control of those approximants follows from
upper hemicontinuity of the spectrum at the original operator. -/
theorem exists_nilpotent_close_of_algebraic_residual_approximation
    {T : H →L[ℂ] H} (hQT : IsLocallyQuasitriangular T)
    (hQT' : IsLocallyQuasitriangular (T†))
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    {d : ℕ → ℂ} (hKd : closure (Set.range d) = K) (hmul : ∀ i, {j | d j = d i}.Infinite)
    (hd₁ : ∀ n, d n ∈ leftEssentialSpectrum T)
    (hd₂ : ∀ n, star (d n) ∈ leftEssentialSpectrum (T†))
    (hApprox : ∀ {ε : ℕ → ℝ} (M : TwoBlockModel T d (star d) ε) (η : ℝ), 0 < η →
      ∃ (A₁ : (closedSpan M.eCorner)ᗮ →L[ℂ] (closedSpan M.eCorner)ᗮ)
        (A₂ : (closedSpan M.fCorner)ᗮ →L[ℂ] (closedSpan M.fCorner)ᗮ),
        IsIntegral ℂ A₁ ∧ IsIntegral ℂ A₂ ∧
          ‖compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T') - A₁‖ ≤ η ∧
          ‖compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T') - A₂‖ ≤ η)
    {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (hσ : ∀ w ∈ spectrum ℂ T, ∃ z ∈ K, ‖w - z‖ < r) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ < ρ := by
  let U := ⋃ z ∈ K, Metric.ball z r
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hTU : spectrum ℂ T ⊆ U := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hσ w hw
    exact Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
  have hnb := (upperHemicontinuous_spectrum ℂ (H →L[ℂ] H)).forall_isOpen T U hU hTU
  obtain ⟨θ, hθ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  let s := min θ (ρ - r) / 20
  have hs : 0 < s := div_pos (lt_min hθ (sub_pos.mpr hρ)) (by norm_num)
  have hsθ : 20 * s ≤ θ := by
    dsimp [s]
    linarith [min_le_left θ (ρ - r)]
  have hsρ : 20 * s ≤ ρ - r := by
    dsimp [s]
    linarith [min_le_right θ (ρ - r)]
  let ε (n : ℕ) := (s / 2) * (1 / 2 : ℝ) ^ n
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hεsum : Summable ε := summable_geometric_two.mul_left _
  have hsum : (∑' n, ε n) = s := by
    dsimp only [ε]
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  obtain ⟨M⟩ := nonempty_twoBlockModel hQT hQT' hd₁ hd₂ hε hεsum
  obtain ⟨A₁, A₂, hA₁, hA₂, h₁, h₂⟩ := hApprox M s hs
  have hb : Memℓp d ∞ := by
    obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    exact memℓp_infty_of_norm_le (fun i ↦ hL (d i) (hKd ▸ subset_closure (Set.mem_range_self i)))
  obtain ⟨C, hTC, hAC⟩ :=
    M.exists_operator_with_spectra_of_algebraic_residuals hb hεsum hA₁ hA₂ h₁ h₂
  have hCU : spectrum ℂ C ⊆ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    rw [hsum] at hTC
    linarith
  have hNear : ∀ w ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, ∃ z ∈ K, ‖w - z‖ ≤ r := by
    intro w hw
    obtain ⟨z, hz, hd⟩ := Set.mem_iUnion₂.mp (hCU (hAC hw))
    refine ⟨z, hz, ?_⟩
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hd).le
  obtain ⟨N, hN, hn⟩ := M.exists_nilpotent_close_of_algebraic_residuals hb hmul hεsum
    hKc hK hK0 hKd hr.le hs hA₁ hA₂ h₁ h₂ (fun _ hw ↦ hNear _ (Or.inl hw))
    (fun _ hw ↦ hNear _ (Or.inr hw))
  rw [hsum] at hn
  exact ⟨N, hN, by linarith⟩

end TransitiveOperators
