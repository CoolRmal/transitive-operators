module

public import Mathlib

/-!
# Finite-dimensional reduction of an analytic Fredholm pencil

A finite-rank correction that makes a pencil invertible at a base point yields a local
finite-dimensional determinant test. The test uses the factorization of the correction
through a finite-dimensional space.
-/

@[expose] public section

noncomputable section

open Filter Topology ContinuousLinearMap

namespace TransitiveOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem bijective_one_sub_comp (U : F →L[ℂ] E) (V : E →L[ℂ] F)
    (h : Function.Bijective (1 - V.comp U : F →L[ℂ] F)) :
    Function.Bijective (1 - U.comp V : E →L[ℂ] E) := by
  constructor
  · apply (injective_iff_map_eq_zero (1 - U.comp V)).mpr
    intro x hx
    change x - U (V x) = 0 at hx
    have hV : (1 - V.comp U : F →L[ℂ] F) (V x) = 0 := by
      change V x - V (U (V x)) = 0
      rw [← map_sub, hx, map_zero]
    have hzero := h.1 (hV.trans (map_zero _).symm)
    rw [hzero, map_zero, sub_zero] at hx
    exact hx
  · intro y
    obtain ⟨w, hw⟩ := h.2 (V y)
    change w - V (U w) = V y at hw
    refine ⟨y + U w, ?_⟩
    change (y + U w) - U (V (y + U w)) = y
    rw [map_add V, ← sub_eq_iff_eq_add.mp hw, add_sub_cancel_right]

/-- The rectangular versions of a rank perturbation of the identity are simultaneously
invertible. -/
theorem isUnit_one_sub_comp_iff (U : F →L[ℂ] E) (V : E →L[ℂ] F) :
    IsUnit (1 - U.comp V : E →L[ℂ] E) ↔ IsUnit (1 - V.comp U : F →L[ℂ] F) := by
  simp only [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨bijective_one_sub_comp V U, bijective_one_sub_comp U V⟩

variable [FiniteDimensional ℂ F]

private theorem isUnit_iff_det_ne_zero (A : F →L[ℂ] F) : IsUnit A ↔ A.det ≠ 0 := by
  change IsUnit A ↔ LinearMap.det A.toLinearMap ≠ 0
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
  constructor
  · exact fun h => h.map ContinuousLinearMap.toLinearMapRingHom
  · intro h
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    obtain ⟨u, hu⟩ := h
    have h1 : ((u : F →ₗ[ℂ] F) * ↑u⁻¹ : F →ₗ[ℂ] F) = 1 := u.mul_inv
    have h2 : ((↑u⁻¹ : F →ₗ[ℂ] F) * u : F →ₗ[ℂ] F) = 1 := u.inv_mul
    rw [hu] at h1 h2
    have hr x : A ((↑u⁻¹ : F →ₗ[ℂ] F) x) = x := DFunLike.congr_fun h1 x
    have hl x : (↑u⁻¹ : F →ₗ[ℂ] F) (A x) = x := DFunLike.congr_fun h2 x
    exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

/-- Removing a finite-rank term from an invertible operator reduces invertibility to a
determinant on the finite-dimensional space through which that term factors. -/
theorem isUnit_sub_comp_iff_fredholmDet_ne_zero {A : E →L[ℂ] E} (hA : IsUnit A)
    (U : F →L[ℂ] E) (V : E →L[ℂ] F) :
    IsUnit (A - U.comp V) ↔ (1 - V.comp ((Ring.inverse A).comp U) : F →L[ℂ] F).det ≠ 0 := by
  have e : A - U.comp V = A * (1 - ((Ring.inverse A).comp U).comp V) := by
    have h := Ring.mul_inverse_cancel A hA
    ext x
    simp only [sub_apply, mul_apply_eq_comp, one_apply_eq_self, comp_apply, map_sub]
    rw [show A (Ring.inverse A (U (V x))) = U (V x) from
      DFunLike.congr_fun h (U (V x))]
  rw [e, ← isUnit_iff_det_ne_zero, ← isUnit_one_sub_comp_iff]
  constructor
  · intro h
    have hm : IsUnit ((↑hA.unit⁻¹ : E →L[ℂ] E) *
        ((↑hA.unit : E →L[ℂ] E) * (1 - ((Ring.inverse A).comp U).comp V))) :=
      hA.unit⁻¹.isUnit.mul (hA.unit_spec.symm ▸ h)
    rw [← mul_assoc, Units.inv_mul, one_mul] at hm
    exact hm
  · exact hA.mul

omit [FiniteDimensional ℂ F] [CompleteSpace E] [CompleteSpace F] in
/-- Restriction of the two factor maps gives inverse linear equivalences of the two kernels. -/
def ker_one_sub_comp_equiv (U : F →L[ℂ] E) (V : E →L[ℂ] F) :
    (1 - U.comp V : E →L[ℂ] E).ker ≃ₗ[ℂ] (1 - V.comp U : F →L[ℂ] F).ker :=
  let hUV (x : (1 - U.comp V : E →L[ℂ] E).ker) : U (V (x : E)) = (x : E) :=
    (sub_eq_zero.mp x.2).symm
  let hVU (y : (1 - V.comp U : F →L[ℂ] F).ker) : V (U (y : F)) = (y : F) :=
    (sub_eq_zero.mp y.2).symm
  { toFun := fun x => ⟨V x, by change V x - V (U (V x)) = 0; rw [hUV, sub_self]⟩
    invFun := fun y => ⟨U y, by change U y - U (V (U y)) = 0; rw [hVU, sub_self]⟩
    left_inv := fun x => Subtype.ext (hUV x)
    right_inv := fun y => Subtype.ext (hVU y)
    map_add' := fun x y => Subtype.ext (map_add V (x : E) (y : E))
    map_smul' := fun c x => Subtype.ext (map_smul V c (x : E)) }

omit [FiniteDimensional ℂ F] [CompleteSpace E] [CompleteSpace F] in
/-- An invertible correction identifies the kernel of the original pencil with the kernel of
the endomorphism entering the finite-dimensional determinant. -/
def ker_sub_comp_equiv_fredholmMatrix {A : E →L[ℂ] E} (hA : IsUnit A)
    (U : F →L[ℂ] E) (V : E →L[ℂ] F) :
    (A - U.comp V).ker ≃ₗ[ℂ] (1 - V.comp ((Ring.inverse A).comp U) : F →L[ℂ] F).ker := by
  refine (LinearEquiv.ofEq _ _ ?_).trans (ker_one_sub_comp_equiv ((Ring.inverse A).comp U) V)
  ext x
  change A x - U (V x) = 0 ↔ x - Ring.inverse A (U (V x)) = 0
  have h₁ : ∀ x : E, Ring.inverse A (A x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel A hA)
  have h₂ : ∀ x : E, A (Ring.inverse A x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel A hA)
  rw [sub_eq_zero, sub_eq_zero]
  exact ⟨fun h => by rw [← h, h₁], fun h => by nth_rw 1 [h]; rw [h₂]⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- If the nullity equals the rank of the correction space, the inverse of the corrected pencil
maps the full correction space into the original kernel, with a fixed left inverse. -/
theorem inverse_comp_apply_mem_ker_of_finrank_eq {A : E →L[ℂ] E} (hA : IsUnit A)
    (U : F →L[ℂ] E) (V : E →L[ℂ] F)
    (hdim : Module.finrank ℂ (A - U.comp V).ker = Module.finrank ℂ F)
    (y : F) :
    Ring.inverse A (U y) ∈ (A - U.comp V).ker ∧ V (Ring.inverse A (U y)) = y := by
  let W := (Ring.inverse A).comp U
  let D : F →L[ℂ] F := 1 - V.comp W
  have he := (ker_sub_comp_equiv_fredholmMatrix hA U V).finrank_eq
  have hD : D.ker = ⊤ := Submodule.eq_top_of_finrank_eq (he.symm.trans hdim)
  have hy : y ∈ D.ker := by simp [hD]
  have h₁ : y - V (Ring.inverse A (U y)) = 0 := hy
  have h₂ := (sub_eq_zero.mp h₁).symm
  refine ⟨?_, h₂⟩
  change A (Ring.inverse A (U y)) - U (V (Ring.inverse A (U y))) = 0
  rw [h₂, show A (Ring.inverse A (U y)) = U y from
    DFunLike.congr_fun (Ring.mul_inverse_cancel A hA) (U y), sub_self]

omit [CompleteSpace F] in
/-- The determinant is analytic on the endomorphisms of a finite-dimensional complex
normed space. -/
theorem analyticAt_finiteDimensional_det (A : F →L[ℂ] F) :
    AnalyticAt ℂ (fun B : F →L[ℂ] F => B.det) A := by
  classical
  let b := Module.finBasis ℂ F
  change AnalyticAt ℂ (fun B : F →L[ℂ] F => LinearMap.det B.toLinearMap) A
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
  have hentry (i j : Fin (Module.finrank ℂ F)) :
      AnalyticAt ℂ (fun B : F →L[ℂ] F => LinearMap.toMatrix b b B.toLinearMap i j) A := by
    let L := (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ F (b j))
    convert L.analyticAt A using 1
    funext B
    simp [L, LinearMap.toMatrix_apply]
  have hproduct (σ : Equiv.Perm (Fin (Module.finrank ℂ F))) (s : Finset (Fin (Module.finrank ℂ F))) :
      AnalyticAt ℂ (fun B : F →L[ℂ] F => ∏ i ∈ s, LinearMap.toMatrix b b B.toLinearMap (σ i) i) A := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hentry (σ a) a).mul ih
  generalize (Finset.univ : Finset (Equiv.Perm (Fin (Module.finrank ℂ F)))) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert σ s hs ih =>
    simp only [Finset.sum_insert hs]
    refine AnalyticAt.add ?_ ih
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul (hproduct σ Finset.univ)

omit [CompleteSpace F] in
/-- The finite-dimensional determinant of an invertible-correction pencil is analytic
at each parameter where the corrected pencil is invertible. -/
theorem analyticAt_fredholmDet {A : ℂ → (E →L[ℂ] E)} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hz : IsUnit (A z)) (U : F →L[ℂ] E) (V : E →L[ℂ] F) :
    AnalyticAt ℂ
      (fun w => (1 - V.comp ((Ring.inverse (A w)).comp U) : F →L[ℂ] F).det) z := by
  have hi : AnalyticAt ℂ (Ring.inverse : (E →L[ℂ] E) → (E →L[ℂ] E)) (A z) := by
    rw [← hz.unit_spec]
    exact analyticAt_inverse (𝕜 := ℂ) hz.unit
  have hinv : AnalyticAt ℂ (fun w => Ring.inverse (A w)) z := hi.comp hA
  let L : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.compL ℂ F E F V).comp ((ContinuousLinearMap.compL ℂ F E E).flip U)
  have hL : AnalyticAt ℂ (fun w => V.comp ((Ring.inverse (A w)).comp U)) z :=
    (L.analyticAt _).comp hinv
  exact (analyticAt_finiteDimensional_det _).comp (analyticAt_const.sub hL)

section Pencil

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The local analytic Fredholm alternative for a pencil that admits an invertible finite-rank
correction at the base point. -/
theorem eventually_not_isUnit_or_eventually_isUnit {A : ℂ → (E →L[ℂ] E)} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (K : E →L[ℂ] E) (hK : FiniteDimensional ℂ K.range)
    (hAK : IsUnit (A z + K)) :
    (∀ᶠ w in 𝓝 z, ¬ IsUnit (A w)) ∨ ∀ᶠ w in 𝓝[≠] z, IsUnit (A w) := by
  let B := fun w => A w + K
  let : FiniteDimensional ℂ K.range := hK
  let U : K.range →L[ℂ] E := K.range.subtypeL
  let V : E →L[ℂ] K.range := K.codRestrict K.range fun x => ⟨x, rfl⟩
  have hUV : U.comp V = K := rfl
  let f := fun w => (1 - V.comp ((Ring.inverse (B w)).comp U) :
    K.range →L[ℂ] K.range).det
  have hB : AnalyticAt ℂ B z := hA.add analyticAt_const
  have hf : AnalyticAt ℂ f z := analyticAt_fredholmDet hB hAK U V
  have hbe : ∀ᶠ w in 𝓝 z, IsUnit (B w) :=
    hB.continuousAt.eventually (Units.isOpen.mem_nhds hAK)
  have he : ∀ᶠ w in 𝓝 z, IsUnit (A w) ↔ f w ≠ 0 := by
    filter_upwards [hbe] with w hw
    simpa only [B, hUV, add_sub_cancel_right, f] using
      isUnit_sub_comp_iff_fredholmDet_ne_zero hw U V
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · left
    filter_upwards [he, hz] with w hw hw' h
    exact hw.mp h hw'
  · right
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, hn] with w hw hw'
    exact hw.mpr hw'

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- On a connected parameter domain where finite-rank corrections exist, a single invertible
parameter makes the noninvertible parameters isolated. -/
theorem eventually_isUnit_of_pencil_of_exists_isUnit {A : ℂ → (E →L[ℂ] E)}
    {S : Set ℂ} (hS : IsPreconnected S) (hA : AnalyticOnNhd ℂ A S)
    (hcorrect : ∀ z ∈ S, ∃ K : E →L[ℂ] E, FiniteDimensional ℂ K.range ∧ IsUnit (A z + K))
    (hpt : ∃ z ∈ S, IsUnit (A z)) {x : ℂ} (hx : x ∈ S) :
    ∀ᶠ w in 𝓝[≠] x, IsUnit (A w) := by
  let R : Set ℂ := {z | IsUnit (A z)}
  have hdich (z : ℂ) (hz : z ∈ S) :
      (∀ᶠ w in 𝓝 z, ¬ IsUnit (A w)) ∨ ∀ᶠ w in 𝓝[≠] z, IsUnit (A w) := by
    obtain ⟨K, hK, hu⟩ := hcorrect z hz
    exact eventually_not_isUnit_or_eventually_isUnit (hA z hz) K hK hu
  have hcontain : S ⊆ interior (closure R) ∪ (closure R)ᶜ := by
    intro z hz
    rcases hdich z hz with hno | hy
    · right
      exact fun hc => mem_closure_iff_frequently.mp hc hno
    · left
      have hzR : z ∈ closure R :=
        mem_closure_of_tendsto (f := id) (by exact nhdsWithin_le_nhds) hy
      rw [mem_interior_iff_mem_nhds]
      have hh := eventually_nhdsWithin_iff.mp hy
      filter_upwards [hh] with w hw
      by_cases h : w = z
      · simpa [h] using hzR
      · exact subset_closure (hw h)
  have hsub : S ⊆ interior (closure R) := by
    rcases hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun _ hz hzc => hzc (interior_subset hz)) hcontain with h | h
    · exact h
    · obtain ⟨p, hp, hr⟩ := hpt
      exact (h hp (subset_closure hr)).elim
  have hxR : x ∈ closure R := interior_subset (hsub hx)
  exact (hdich x hx).resolve_left fun h => mem_closure_iff_frequently.mp hxR h

end Pencil

end TransitiveOperators
