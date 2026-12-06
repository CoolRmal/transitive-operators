module

public import TransitiveOperators.Riesz.Integral
public import TransitiveOperators.Approx.TriangularSpectrum
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open ContinuousLinearMap MeasureTheory Filter
open scoped ENNReal InnerProductSpace InnerProduct

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

section Multiplier

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise action on `L²` by an essentially bounded field of operators. -/
def operatorMultiplier (f : Lp (X →L[ℂ] X) ∞ μ) : Lp X 2 μ →L[ℂ] Lp X 2 μ :=
  ((ContinuousLinearMap.id ℂ (X →L[ℂ] X)).holderL μ ∞ 2 2) f

theorem coeFn_operatorMultiplier (f : Lp (X →L[ℂ] X) ∞ μ) (v : Lp X 2 μ) :
    operatorMultiplier f v =ᵐ[μ] fun a => f a (v a) := by
  exact ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.id ℂ (X →L[ℂ] X)) f v

theorem coeFn_operatorMultiplier_toLp {f : α → X →L[ℂ] X} (hf : MemLp f ∞ μ)
    (v : Lp X 2 μ) : operatorMultiplier (hf.toLp f) v =ᵐ[μ] fun a => f a (v a) := by
  filter_upwards [coeFn_operatorMultiplier (hf.toLp f) v, hf.coeFn_toLp] with a h₁ h₂
  exact h₁.trans (congrFun (congrArg DFunLike.coe h₂) (v a))

/-- Products of multiplication operators act by the pointwise products of their fields. -/
theorem coeFn_operatorMultiplier_mul {f g : α → X →L[ℂ] X}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (v : Lp X 2 μ) :
    (operatorMultiplier (hf.toLp f) * operatorMultiplier (hg.toLp g)) v =ᵐ[μ]
      fun a => (f a * g a) (v a) := by
  rw [mul_apply_eq_comp]
  filter_upwards [coeFn_operatorMultiplier_toLp hf (operatorMultiplier (hg.toLp g) v),
    coeFn_operatorMultiplier_toLp hg v] with a h₁ h₂
  simpa only [mul_apply_eq_comp, h₂] using h₁

theorem commute_operatorMultiplier {f g : α → X →L[ℂ] X}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (h : ∀ᵐ a ∂μ, Commute (f a) (g a)) :
    Commute (operatorMultiplier (hf.toLp f)) (operatorMultiplier (hg.toLp g)) := by
  show _ * _ = _ * _
  ext v
  filter_upwards [coeFn_operatorMultiplier_mul hf hg v, coeFn_operatorMultiplier_mul hg hf v, h]
    with a h₁ h₂ hcomm
  exact h₁.trans (h₂ ▸ congrArg (fun A : X →L[ℂ] X => A (v a)) hcomm.eq)

/-- Pointwise inverse operator fields give inverse multiplication operators on `L²`. -/
theorem operatorMultiplier_mul_eq_one_of_pointwise {f g : α → X →L[ℂ] X}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) (hinv : ∀ᵐ a ∂μ, f a * g a = 1) :
    operatorMultiplier (hf.toLp f) * operatorMultiplier (hg.toLp g) = 1 := by
  ext v
  filter_upwards [coeFn_operatorMultiplier_mul hf hg v, hinv] with a hv hfg
  rw [one_apply_eq_self, hv, hfg, one_apply_eq_self]

end Multiplier

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Taking the adjoint of a multiplication operator takes the adjoint of its field. -/
theorem operatorMultiplier_adjoint {f : α → H →L[ℂ] H} (hf : MemLp f ∞ μ)
    (hfa : MemLp (fun a => (f a)†) ∞ μ) :
    (operatorMultiplier (hf.toLp f))† = operatorMultiplier (hfa.toLp _) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_operatorMultiplier_toLp hf w, coeFn_operatorMultiplier_toLp hfa v]
    with a hw hv
  rw [hw, hv, ContinuousLinearMap.adjoint_inner_left]

end Adjoint

section Boundary

variable {Γ : Set ℂ} (hΓ : IsCompact Γ) (μ : Measure Γ)

include hΓ in
private theorem memLp_top_boundary_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : ContinuousOn f Γ) : MemLp (fun z : Γ => f z) ∞ μ := by
  obtain ⟨C, hC⟩ := hΓ.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound hf.domRestrict.aestronglyMeasurable C (.of_forall fun z => hC z z.property)

include hΓ in
theorem memLp_coordinateField :
    MemLp (fun z : Γ => algebraMap ℂ (X →L[ℂ] X) (z : ℂ)) ∞ μ :=
  memLp_top_boundary_of_continuousOn hΓ μ (continuous_algebraMap ℂ _).continuousOn

/-- Multiplication by the complex coordinate on an `L²` space over a compact boundary. -/
def boundaryCoordinate (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hΓ : IsCompact Γ) (μ : Measure Γ) : Lp X 2 μ →L[ℂ] Lp X 2 μ :=
  operatorMultiplier ((memLp_coordinateField (X := X) hΓ μ).toLp _)

theorem isStarNormal_boundaryCoordinate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : IsStarNormal (boundaryCoordinate H hΓ μ) := by
  let f := fun z : Γ => algebraMap ℂ (H →L[ℂ] H) (z : ℂ)
  have hf : MemLp f ∞ μ := memLp_coordinateField hΓ μ
  have hfa : MemLp (fun z => (f z)†) ∞ μ :=
    memLp_top_boundary_of_continuousOn hΓ μ
      (f := fun z => (algebraMap ℂ (H →L[ℂ] H) z)†)
      (ContinuousLinearMap.adjoint.continuous.comp (continuous_algebraMap ℂ _)).continuousOn
  constructor
  rw [ContinuousLinearMap.star_eq_adjoint]
  change Commute ((operatorMultiplier (hf.toLp f))†) (operatorMultiplier (hf.toLp f))
  rw [operatorMultiplier_adjoint hf hfa]
  exact commute_operatorMultiplier hfa hf (.of_forall fun z => Algebra.commute_algebraMap_right _ _)

variable [CompleteSpace X]

include hΓ in
/-- Multiplication by `z - T` on the boundary of a Rota region is invertible with inverse
given by the boundary resolvent. -/
theorem exists_isUnit_boundaryMultiplier (T : X →L[ℂ] X)
    (hσ : ∀ z ∈ Γ, z ∉ spectrum ℂ T) :
    ∃ hg : MemLp (fun z : Γ => algebraMap ℂ (X →L[ℂ] X) (z : ℂ) - T) ∞ μ,
      IsUnit (operatorMultiplier (hg.toLp _)) ∧
        Commute (operatorMultiplier (hg.toLp _)) (boundaryCoordinate X hΓ μ) := by
  have hg : MemLp (fun z : Γ => algebraMap ℂ (X →L[ℂ] X) (z : ℂ) - T) ∞ μ :=
    memLp_top_boundary_of_continuousOn hΓ μ ((continuous_algebraMap ℂ _).sub continuous_const).continuousOn
  have hR : MemLp (fun z : Γ => resolvent T (z : ℂ)) ∞ μ :=
    memLp_top_boundary_of_continuousOn hΓ μ (Riesz.continuousOn_resolvent hσ)
  refine ⟨hg, isUnit_iff_exists.mpr ⟨operatorMultiplier (hR.toLp _), ?_, ?_⟩, ?_⟩
  · exact operatorMultiplier_mul_eq_one_of_pointwise hg hR (.of_forall fun z =>
      Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp (hσ z z.property)))
  · exact operatorMultiplier_mul_eq_one_of_pointwise hR hg (.of_forall fun z =>
      Ring.inverse_mul_cancel _ (spectrum.notMem_iff.mp (hσ z z.property)))
  · exact commute_operatorMultiplier hg (memLp_coordinateField hΓ μ) (.of_forall fun z =>
      Algebra.commute_algebraMap_right _ _)

/-- The coordinate operator has no spectrum away from the compact boundary. -/
theorem spectrum_boundaryCoordinate_subset : spectrum ℂ (boundaryCoordinate X hΓ μ) ⊆ Γ := by
  intro z hz
  by_contra h
  let T := algebraMap ℂ (X →L[ℂ] X) z
  have hσ : ∀ w ∈ Γ, w ∉ spectrum ℂ T := by
    intro w hw
    rw [spectrum.notMem_iff, show T = algebraMap ℂ (X →L[ℂ] X) z from rfl, ← map_sub]
    exact (IsUnit.mk0 (w - z) (sub_ne_zero.mpr fun e => h (e ▸ hw))).map _
  obtain ⟨hf, hF, -⟩ := exists_isUnit_boundaryMultiplier hΓ μ T hσ
  let N := boundaryCoordinate X hΓ μ
  have hEq : operatorMultiplier (hf.toLp _) = N - algebraMap ℂ (Lp X 2 μ →L[ℂ] Lp X 2 μ) z := by
    ext v
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply]
    filter_upwards [coeFn_operatorMultiplier_toLp hf v,
      coeFn_operatorMultiplier_toLp (memLp_coordinateField (X := X) hΓ μ) v,
      Lp.coeFn_sub (N v) (z • v), Lp.coeFn_smul z v] with a hf' hc' hs' hz'
    change (N v) a = ((algebraMap ℂ (X →L[ℂ] X) (a : ℂ)) (v a)) at hc'
    rw [hf', hs', Pi.sub_apply, hc', hz', Pi.smul_apply, sub_apply]
    simp [T]
  apply hz
  change IsUnit (algebraMap ℂ (Lp X 2 μ →L[ℂ] Lp X 2 μ) z - N)
  rw [hEq] at hF
  simpa only [neg_sub] using hF.neg

end Boundary

/-- A surjective bounded intertwiner realizes the target as the orthogonal compression
to the complement of its kernel. This is the quotient step of the boundary model. -/
theorem exists_compressTo_orthogonal_ker_equiv_of_intertwine [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A : Y →L[ℂ] Y} {T : X →L[ℂ] X} (E : Y →L[ℂ] X)
    (hE : Function.Surjective E) (hinter : ∀ y, E (A y) = T (E y)) :
    ∃ e : E.kerᗮ ≃L[ℂ] X, ∀ y, e (compressTo E.kerᗮ A y) = T (e y) := by
  let M := E.ker
  have hclosed : IsClosed (M : Set Y) := isClosed_eq E.continuous continuous_const
  let _ : CompleteSpace M := hclosed.completeSpace_coe
  let P := E.comp Mᗮ.subtypeL
  have hproj (y : Y) : E (Mᗮ.orthogonalProjectionOnto y) = E y := by
    conv_rhs => rw [← M.starProjection_add_starProjection_orthogonal y]
    have hzero : E (M.starProjection y) = 0 := M.starProjection_apply_mem y
    rw [map_add, hzero, zero_add]
    rfl
  have hP_inj : P.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    exact Subtype.ext (Submodule.disjoint_def.mp M.orthogonal_disjoint _ hy y.property)
  have hP_surj : P.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨y, hy⟩ := hE x
    exact ⟨Mᗮ.orthogonalProjectionOnto y, (hproj y).trans hy⟩
  let e := ContinuousLinearEquiv.ofBijective P hP_inj hP_surj
  refine ⟨e, fun y => ?_⟩
  change E (Mᗮ.orthogonalProjectionOnto (A (y : Y))) = T (E y)
  rw [hproj, hinter]

/-- If a contour evaluation vanishes on the image of an invertible multiplier, a division
formula on a dense submodule identifies the full kernel of the evaluation. -/
theorem ker_eq_map_of_dense_division {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A D : Submodule ℂ Y) (hA : IsClosed (A : Set Y)) (hD : D.topologicalClosure = A)
    (W : Y ≃L[ℂ] Y) (E : Y →L[ℂ] X) (J : X →L[ℂ] Y)
    (hzero : ∀ a ∈ A, E (W a) = 0)
    (hstable : A.map W.toLinearEquiv.toLinearMap ≤ A)
    (hdivision : ∀ y ∈ D, y - J (E y) ∈ A.map W.toLinearEquiv.toLinearMap) :
    A ⊓ E.ker = A.map W.toLinearEquiv.toLinearMap := by
  let M := A.map W.toLinearEquiv.toLinearMap
  have hM : IsClosed (M : Set Y) := W.toHomeomorph.isClosedMap A hA
  refine le_antisymm ?_ (le_inf hstable ?_)
  · intro y hy
    have hmaps : Set.MapsTo (fun y => y - J (E y)) D M := hdivision
    have hz := hmaps.closure (continuous_id.sub (J.continuous.comp E.continuous))
      (show y ∈ D.topologicalClosure from hD ▸ hy.1)
    change y ∈ (M : Set Y)
    simpa only [show E y = 0 from hy.2, map_zero, sub_zero, hM.closure_eq] using hz
  · rintro y ⟨a, ha, rfl⟩
    exact hzero a ha

/-- The operators that agree with a target operator on the image of `J` modulo `M` form
a subalgebra. This allows the boundary division identity to be checked on generators. -/
def intertwiningModSubalgebra {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (M : Submodule ℂ Y) (J : X →L[ℂ] Y) :
    Subalgebra ℂ ((Y →L[ℂ] Y) × (X →L[ℂ] X)) where
  carrier := {UV | Set.MapsTo UV.1 M M ∧ ∀ x, UV.1 (J x) - J (UV.2 x) ∈ M}
  mul_mem' {U V} hU hV := by
    change Set.MapsTo (U.1 * V.1) M M ∧ ∀ x, (U.1 * V.1) (J x) - J ((U.2 * V.2) x) ∈ M
    refine ⟨hU.1.comp hV.1, fun x => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      show U.1 (V.1 (J x)) - J (U.2 (V.2 x)) =
        U.1 (V.1 (J x) - J (V.2 x)) + (U.1 (J (V.2 x)) - J (U.2 (V.2 x))) by
          rw [map_sub]; abel]
    exact M.add_mem (hU.1 (hV.2 x)) (hU.2 (V.2 x))
  add_mem' {U V} hU hV := by
    change Set.MapsTo (U.1 + V.1) M M ∧ ∀ x, (U.1 + V.1) (J x) - J ((U.2 + V.2) x) ∈ M
    refine ⟨fun y hy => M.add_mem (hU.1 hy) (hV.1 hy), fun x => ?_⟩
    simp only [add_apply, map_add]
    rw [show U.1 (J x) + V.1 (J x) - (J (U.2 x) + J (V.2 x)) =
      (U.1 (J x) - J (U.2 x)) + (V.1 (J x) - J (V.2 x)) by abel]
    exact M.add_mem (hU.2 x) (hV.2 x)
  algebraMap_mem' c := by
    change Set.MapsTo (algebraMap ℂ (Y →L[ℂ] Y) c) M M ∧
      ∀ x, (algebraMap ℂ (Y →L[ℂ] Y) c) (J x) - J ((algebraMap ℂ (X →L[ℂ] X) c) x) ∈ M
    simp only [ContinuousLinearMap.algebraMap_apply, map_smul, sub_self]
    exact ⟨fun y hy => M.smul_mem c hy, fun _ => M.zero_mem⟩

/-- A reciprocal generator satisfies the same division identity if its first inverse
preserves the subspace. -/
theorem inv_mem_intertwiningModSubalgebra {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (M : Submodule ℂ Y) (J : X →L[ℂ] Y) (U : (Y →L[ℂ] Y)ˣ) (V : (X →L[ℂ] X)ˣ)
    (h : ((U : Y →L[ℂ] Y), (V : X →L[ℂ] X)) ∈ intertwiningModSubalgebra M J)
    (hU : Set.MapsTo (↑U⁻¹ : Y →L[ℂ] Y) M M) :
    ((↑U⁻¹ : Y →L[ℂ] Y), (↑V⁻¹ : X →L[ℂ] X)) ∈ intertwiningModSubalgebra M J := by
  refine ⟨hU, fun x => ?_⟩
  let y := (↑V⁻¹ : X →L[ℂ] X) x
  have hv : (V : X →L[ℂ] X) y = x := by
    change ((V : X →L[ℂ] X) * (↑V⁻¹ : X →L[ℂ] X)) x = x
    rw [Units.mul_inv, one_apply_eq_self]
  have hu : (↑U⁻¹ : Y →L[ℂ] Y) ((U : Y →L[ℂ] Y) (J y)) = J y := by
    change ((↑U⁻¹ : Y →L[ℂ] Y) * (U : Y →L[ℂ] Y)) (J y) = J y
    rw [Units.inv_mul, one_apply_eq_self]
  have hmem : (U : Y →L[ℂ] Y) (J y) - J ((V : X →L[ℂ] X) y) ∈ M := h.2 y
  have hz := hU hmem
  rw [map_sub, hu, hv] at hz
  simpa only [neg_sub, y] using M.neg_mem hz

end TransitiveOperators
