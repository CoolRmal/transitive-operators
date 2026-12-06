module

public import TransitiveOperators.Approx.BlockInvertibleInterpolation

/-!
# Representation of the bounded block algebra

Uniformly bounded operators on the blocks give a concrete algebra of operators on
their Hilbert sum. Invertibility is reflected in this concrete representation.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal

namespace TransitiveOperators

variable {ι : Type*} {F : ι → Type*}
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
variable [∀ i, CompleteSpace (F i)] [∀ i, Nontrivial (F i)]

local notation "Block" => (fun i ↦ F i →L[ℂ] F i)
local notation "L2" => (lp F 2)
local notation "L∞" => (lp Block ∞)

/-- The action of a bounded family of operators on the square-summable direct sum. -/
def blockAlgebraRepresentation : L∞ →ₐ[ℂ] (L2 →L[ℂ] L2) where
  toFun a := lpMapCLM 2 (fun i ↦ a i) a.property
  map_zero' := by ext x i; rfl
  map_add' _ _ := by ext x i; rfl
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl
  commutes' _ := by ext x i; rfl

@[simp]
theorem blockAlgebraRepresentation_apply (a : L∞) (x : L2) (i : ι) :
    blockAlgebraRepresentation a x i = a i (x i) := rfl

theorem norm_blockAlgebraRepresentation_le (a : L∞) :
    ‖blockAlgebraRepresentation a‖ ≤ ‖a‖ :=
  norm_lpMapCLM_le a.property (norm_nonneg _) (fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i)

theorem lipschitz_blockAlgebraRepresentation :
    LipschitzWith 1 (blockAlgebraRepresentation (F := F)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_blockAlgebraRepresentation_le (a - b)

/-- Invertibility of the square-summable direct sum implies that of the bounded family
of blocks, with inverses bounded by the norm of the inverse of the direct sum. -/
theorem isUnit_blockAlgebraRepresentation_iff (a : L∞) :
    IsUnit (blockAlgebraRepresentation a) ↔ IsUnit a := by
  classical
  refine ⟨fun ha ↦ ?_, fun ha ↦ ha.map (blockAlgebraRepresentation (F := F))⟩
  let S := (↑ha.unit⁻¹ : L2 →L[ℂ] L2)
  have hS₁ : S * blockAlgebraRepresentation a = 1 := by
    rw [← ha.unit_spec]
    exact Units.inv_mul ha.unit
  have hS₂ : blockAlgebraRepresentation a * S = 1 := by
    rw [← ha.unit_spec]
    exact Units.mul_inv ha.unit
  let b (i : ι) : F i →L[ℂ] F i :=
    ((lp.evalCLM ℂ F 2 i).comp S).comp (lp.singleContinuousLinearMap ℂ F 2 i)
  have hbapply (i : ι) (x : F i) : b i x = (S (lp.single 2 i x)) i := rfl
  have hb (i : ι) : ‖b i‖ ≤ ‖S‖ := by
    apply opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hbapply]
    exact (lp.norm_apply_le_norm (by norm_num) _ i).trans
      (by simpa only [lp.norm_single (by norm_num : (0 : ENNReal) < 2)] using
        S.le_opNorm (lp.single 2 i x))
  let c : L∞ := ⟨b, memℓp_infty_iff.mpr ⟨‖S‖, by rintro _ ⟨i, rfl⟩; exact hb i⟩⟩
  have hone (i : ι) (x : F i) :
      (1 : L2 →L[ℂ] L2) (lp.single 2 i x) i = x := lp.single_apply_self _ _ _
  have hac : a * c = 1 := by
    apply lp.ext
    funext i
    ext x
    change a i ((S (lp.single 2 i x)) i) = x
    have h := congrArg (fun T : L2 →L[ℂ] L2 ↦ T (lp.single 2 i x) i) hS₂
    simpa only [mul_apply_eq_comp, blockAlgebraRepresentation_apply, hone] using h
  have hca : c * a = 1 := by
    apply lp.ext
    funext i
    ext x
    change (S (lp.single 2 i (a i x))) i = x
    have hsingle : blockAlgebraRepresentation a (lp.single 2 i x) = lp.single 2 i (a i x) :=
      lpMapCLM_single (p := 2) (fun i ↦ a i) a.property i x
    have h := congrArg (fun T : L2 →L[ℂ] L2 ↦ T (lp.single 2 i x) i) hS₁
    simpa only [mul_apply_eq_comp, hsingle, hone] using h
  exact ⟨⟨a, c, hac, hca⟩, rfl⟩

end TransitiveOperators
