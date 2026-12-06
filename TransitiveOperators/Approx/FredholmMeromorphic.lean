module

public import TransitiveOperators.Approx.FredholmPencil

/-!
# Meromorphic inverses of analytic Fredholm pencils

A local invertible finite-rank correction expresses the inverse of the original
pencil through an adjugate and a scalar determinant.
-/

@[expose] public section

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped Matrix.Norms.Elementwise

namespace TransitiveOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [CompleteSpace E] in
private theorem analyticAt_comp_maps {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {R : ℂ → (G →L[ℂ] D)} {S : ℂ → (E →L[ℂ] G)} {z : ℂ}
    (hR : AnalyticAt ℂ R z) (hS : AnalyticAt ℂ S z) :
    AnalyticAt ℂ (fun w => (R w).comp (S w)) z :=
  ((ContinuousLinearMap.compL ℂ E G D).analyticAt_bilinear _).comp (hR.prod hS)

private theorem analyticAt_matrix_det_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} {z : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => A w i j) z) :
    AnalyticAt ℂ (fun w => (A w).det) z := by
  simp_rw [Matrix.det_apply]
  have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
      AnalyticAt ℂ (fun w => ∏ i ∈ s, A w (σ i) i) z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (h (σ a) a).mul ih
  generalize (Finset.univ : Finset (Equiv.Perm ι)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert σ s hs ih =>
    simp only [Finset.sum_insert hs]
    refine AnalyticAt.add ?_ ih
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul (hprod σ Finset.univ)

private theorem exists_analytic_adjugate {A : ℂ → (F →L[ℂ] F)} {z : ℂ}
    (hA : AnalyticAt ℂ A z) :
    ∃ C : ℂ → (F →L[ℂ] F), AnalyticAt ℂ C z ∧
      ∀ w, A w * C w = (A w).det • (1 : F →L[ℂ] F) := by
  classical
  let b := Module.finBasis ℂ F
  let e := LinearMap.toMatrixAlgEquiv b
  let M : ℂ → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ :=
    fun w => e (A w).toLinearMap
  let L : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ →L[ℂ]
      (F →L[ℂ] F) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap
  have hentry (i j : Fin (Module.finrank ℂ F)) :
      AnalyticAt ℂ (fun w => M w i j) z := by
    have hi := ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ F (b j))).analyticAt (A z)
    simpa only [M, e, LinearMap.toMatrixAlgEquiv_apply, comp_apply, ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Function.comp_def,
      ContinuousLinearMap.coe_coe] using hi.comp hA
  have hadj : AnalyticAt ℂ (fun w => (M w).adjugate) z := by
    change AnalyticAt ℂ (fun w => (show Fin (Module.finrank ℂ F) →
      Fin (Module.finrank ℂ F) → ℂ from (M w).adjugate)) z
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    simp_rw [Matrix.adjugate_apply]
    apply analyticAt_matrix_det_entries
    intro k l
    by_cases hkj : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact analyticAt_const (v := (Pi.single i (1 : ℂ) : Fin (Module.finrank ℂ F) → ℂ) l)
    · simpa only [Matrix.updateRow_ne hkj] using hentry k l
  let C := fun w => L (M w).adjugate
  refine ⟨C, (L.analyticAt _).comp hadj, fun w => ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply e.injective
  change e ((A w).toLinearMap * e.symm ((M w).adjugate)) =
    e ((A w).det • (1 : F →ₗ[ℂ] F))
  rw [map_mul, e.apply_symm_apply, map_smul, map_one, Matrix.mul_adjugate]
  rw [show (M w).det = (A w).det from LinearMap.det_toMatrix b (A w).toLinearMap]

omit [CompleteSpace E] [FiniteDimensional ℂ F] in
private theorem inverse_eq_of_correction {A B : E →L[ℂ] E} (hA : IsUnit A) (hB : IsUnit B)
    (U : F →L[ℂ] E) (V : E →L[ℂ] F) (hAB : A = B - U.comp V)
    {C : F →L[ℂ] F} {d : ℂ}
    (hC : (1 - V.comp ((Ring.inverse B).comp U) : F →L[ℂ] F) * C = d • 1)
    (hd : d ≠ 0) :
    Ring.inverse A = Ring.inverse B +
      d⁻¹ • (((Ring.inverse B).comp U).comp (C.comp (V.comp (Ring.inverse B)))) := by
  let R := Ring.inverse B
  let W := R.comp U
  have hBR (x : E) : B (R x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel B hB) x
  have hAR (x : E) : A (R x) = x - U (V (R x)) := by
    rw [hAB, sub_apply, hBR, comp_apply]
  have hAC (x : F) : A (W (C x)) = d • U x := by
    change A (R (U (C x))) = d • U x
    rw [hAR, ← map_sub]
    have hx := DFunLike.congr_fun hC x
    change C x - V (R (U (C x))) = d • x at hx
    rw [hx, map_smul]
  set S := R + d⁻¹ • W.comp (C.comp (V.comp R))
  have hAS : A * S = 1 := by
    ext x
    change A (R x + d⁻¹ • W (C (V (R x)))) = x
    rw [map_add, map_smul, hAR, hAC, ← mul_smul, inv_mul_cancel₀ hd, one_smul,
      sub_add_cancel]
  change Ring.inverse A = S
  calc
    Ring.inverse A = Ring.inverse A * (A * S) := by rw [hAS, mul_one]
    _ = S := by rw [← mul_assoc, Ring.inverse_mul_cancel A hA, one_mul]

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] in
/-- An analytic pencil admitting an invertible finite-rank correction has a meromorphic
inverse at a point where the original pencil is invertible on a punctured neighborhood. -/
theorem meromorphicAt_inverse_of_finiteRank_correction {A : ℂ → (E →L[ℂ] E)} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (K : E →L[ℂ] E) (hK : FiniteDimensional ℂ K.range)
    (hAK : IsUnit (A z + K)) (he : ∀ᶠ w in 𝓝[≠] z, IsUnit (A w)) :
    MeromorphicAt (fun w => Ring.inverse (A w)) z := by
  let B := fun w => A w + K
  let : FiniteDimensional ℂ K.range := hK
  let R := fun w => Ring.inverse (B w)
  let U : K.range →L[ℂ] E := K.range.subtypeL
  let V : E →L[ℂ] K.range := K.codRestrict K.range fun x => ⟨x, rfl⟩
  have hAB (w : ℂ) : A w = B w - U.comp V := (add_sub_cancel_right (A w) K).symm
  let D := fun w => (1 - V.comp ((R w).comp U) : K.range →L[ℂ] K.range)
  let d := fun w => (D w).det
  have hB : AnalyticAt ℂ B z := hA.add analyticAt_const
  have hR : AnalyticAt ℂ R z := by
    have hi : AnalyticAt ℂ (Ring.inverse : (E →L[ℂ] E) → (E →L[ℂ] E)) (B z) := by
      change AnalyticAt ℂ Ring.inverse (A z + K)
      rw [← hAK.unit_spec]
      exact analyticAt_inverse (𝕜 := ℂ) hAK.unit
    exact hi.comp hB
  have hW := analyticAt_comp_maps (S := fun _ => U) hR analyticAt_const
  have hVW := analyticAt_comp_maps (R := fun _ => V) analyticAt_const hW
  have hD : AnalyticAt ℂ D z := analyticAt_const.sub hVW
  have hd : AnalyticAt ℂ d z := (analyticAt_finiteDimensional_det _).comp hD
  obtain ⟨C, hC, hDC⟩ := exists_analytic_adjugate hD
  have hVR := analyticAt_comp_maps (R := fun _ => V) analyticAt_const hR
  have hCVR := analyticAt_comp_maps hC hVR
  have hN := analyticAt_comp_maps hW hCVR
  refine (hR.meromorphicAt.fun_add
    (hd.meromorphicAt.fun_inv.fun_smul hN.meromorphicAt)).congr ?_
  have hbe : ∀ᶠ w in 𝓝 z, IsUnit (B w) :=
    hB.continuousAt.eventually (Units.isOpen.mem_nhds hAK)
  filter_upwards [he, hbe.filter_mono nhdsWithin_le_nhds] with w hAw hBw
  have hdn : d w ≠ 0 :=
    (isUnit_sub_comp_iff_fredholmDet_ne_zero hBw U V).mp (hAB w ▸ hAw)
  exact (inverse_eq_of_correction hAw hBw U V (hAB w) (hDC w) hdn).symm

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The inverse of an analytic pencil with finite-rank corrections is meromorphic on a
connected parameter set if the pencil is invertible at one point. -/
theorem meromorphicOn_inverse_of_pencil_of_exists_isUnit {A : ℂ → (E →L[ℂ] E)}
    {S : Set ℂ} (hS : IsPreconnected S) (hA : AnalyticOnNhd ℂ A S)
    (hcorrect : ∀ z ∈ S, ∃ K : E →L[ℂ] E, FiniteDimensional ℂ K.range ∧ IsUnit (A z + K))
    (hpt : ∃ z ∈ S, IsUnit (A z)) :
    MeromorphicOn (fun w => Ring.inverse (A w)) S := by
  intro z hz
  obtain ⟨K, hK, hAK⟩ := hcorrect z hz
  exact meromorphicAt_inverse_of_finiteRank_correction (hA z hz) K hK hAK
    (eventually_isUnit_of_pencil_of_exists_isUnit hS hA hcorrect hpt hz)

omit [CompleteSpace E] in
/-- Applying a fixed continuous linear map to a meromorphic function preserves
meromorphicity. -/
theorem meromorphicAt_apply_continuousLinearMap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℂ → E} {z : ℂ}
    (hf : MeromorphicAt f z) (L : E →L[ℂ] G) :
    MeromorphicAt (fun w => L (f w)) z := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp hn⟩

end TransitiveOperators
