module

public import TransitiveOperators.Approx.IndexQuasitriangularLocalMultiplier
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Finite coordinate sums of scalar functions

The coordinate and injection maps for vector-valued `L²` carry scalar closed subspaces into
finite sums of copies of the same subspace. The corresponding orthogonal projections and
compression defects are computed coordinatewise.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]

abbrev VectorL2 (ι : Type*) [Fintype ι] (μ : Measure α) :=
  Lp (EuclideanSpace ℂ ι) 2 μ

/-- Evaluation at a fixed coordinate of a vector-valued square-integrable function. -/
def l2Coordinate (i : ι) : VectorL2 ι μ →L[ℂ] Lp ℂ 2 μ :=
  (PiLp.proj 2 (fun _ : ι ↦ ℂ) i).compLpL 2 μ

set_option maxHeartbeats 1000000 in
theorem coeFn_l2Coordinate (i : ι) (f : VectorL2 ι μ) :
    ⇑(l2Coordinate i f) =ᵐ[μ] fun a ↦ f a i := by
  unfold l2Coordinate
  let pr : EuclideanSpace ℂ ι →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι ↦ ℂ) i
  change ⇑(pr.compLpL 2 μ f) =ᵐ[μ] fun a ↦ pr (f a)
  exact pr.coeFn_compLpL (p := 2) f

/-- Injection of scalar functions as one coordinate of a vector-valued function. -/
def l2Single [DecidableEq ι] (i : ι) : Lp ℂ 2 μ →L[ℂ] VectorL2 ι μ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).compLpL 2 μ

theorem coeFn_l2Single [DecidableEq ι] (i : ι) (f : Lp ℂ 2 μ) :
    ⇑(l2Single i f) =ᵐ[μ] fun a ↦ EuclideanSpace.single i (f a) := by
  refine (((1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).coeFn_compLpL f).trans
    (Eventually.of_forall fun a ↦ ?_)
  change f a • EuclideanSpace.single i (1 : ℂ) = EuclideanSpace.single i (f a)
  ext j
  rw [PiLp.smul_apply]
  by_cases h : j = i <;> simp [EuclideanSpace.single, h]

theorem l2Coordinate_l2Single_same [DecidableEq ι] (i : ι) (f : Lp ℂ 2 μ) :
    l2Coordinate i (l2Single i f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_l2Coordinate i (l2Single i f), coeFn_l2Single i f] with a h₁ h₂
  rw [h₁, h₂, EuclideanSpace.single, PiLp.single_eq_same]

theorem l2Coordinate_l2Single_of_ne [DecidableEq ι] {i j : ι} (h : i ≠ j) (f : Lp ℂ 2 μ) :
    l2Coordinate i (l2Single j f) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_l2Coordinate i (l2Single j f), coeFn_l2Single j f,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with a h₁ h₂ h₃
  rw [h₁, h₂, EuclideanSpace.single, PiLp.single_eq_of_ne 2 h, h₃]
  rfl

theorem eq_of_l2Coordinate_eq {f g : VectorL2 ι μ}
    (h : ∀ i, l2Coordinate i f = l2Coordinate i g) : f = g := by
  apply Lp.ext
  filter_upwards [ae_all_iff.2 (fun i ↦ coeFn_l2Coordinate i f),
    ae_all_iff.2 (fun i ↦ coeFn_l2Coordinate i g)] with a hf hg
  apply PiLp.ext
  intro i
  rw [← hf i, ← hg i, h]

theorem sum_l2Single_l2Coordinate [DecidableEq ι] (f : VectorL2 ι μ) :
    ∑ i, l2Single i (l2Coordinate i f) = f := by
  apply eq_of_l2Coordinate_eq fun j ↦ ?_
  rw [map_sum, Finset.sum_eq_single j]
  · exact l2Coordinate_l2Single_same j _
  · exact fun _ _ h ↦ l2Coordinate_l2Single_of_ne (Ne.symm h) _
  · simp

theorem inner_l2Single_left [DecidableEq ι] (i : ι) (f : Lp ℂ 2 μ) (g : VectorL2 ι μ) :
    ⟪l2Single i f, g⟫_ℂ = ⟪f, l2Coordinate i g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_l2Single i f, coeFn_l2Coordinate i g] with a h₁ h₂
  rw [h₁, h₂, EuclideanSpace.inner_single_left, RCLike.inner_apply']

/-- The closed subspace cut out by the same scalar condition on every coordinate. -/
def l2CoordinateSubmodule (B : Submodule ℂ (Lp ℂ 2 μ)) :
    Submodule ℂ (VectorL2 ι μ) :=
  ⨅ i, B.comap (l2Coordinate i).toLinearMap

@[simp]
theorem mem_l2CoordinateSubmodule {B : Submodule ℂ (Lp ℂ 2 μ)} {f : VectorL2 ι μ} :
    f ∈ l2CoordinateSubmodule B ↔ ∀ i, l2Coordinate i f ∈ B :=
  Submodule.mem_iInf _

theorem isClosed_l2CoordinateSubmodule {B : Submodule ℂ (Lp ℂ 2 μ)}
    (hB : IsClosed (B : Set (Lp ℂ 2 μ))) :
    IsClosed (l2CoordinateSubmodule (ι := ι) B : Set (VectorL2 ι μ)) := by
  rw [show (l2CoordinateSubmodule (ι := ι) B : Set (VectorL2 ι μ)) =
    ⋂ i : ι, (l2Coordinate i) ⁻¹' (B : Set (Lp ℂ 2 μ)) by ext f; simp]
  exact isClosed_iInter fun i ↦ hB.preimage (l2Coordinate i).continuous

theorem l2Single_mem_l2CoordinateSubmodule [DecidableEq ι]
    {B : Submodule ℂ (Lp ℂ 2 μ)} {f : Lp ℂ 2 μ} (hf : f ∈ B) (i : ι) :
    l2Single i f ∈ l2CoordinateSubmodule B := by
  rw [mem_l2CoordinateSubmodule]
  intro j
  by_cases h : j = i
  · subst j
    simpa only [l2Coordinate_l2Single_same] using hf
  · rw [l2Coordinate_l2Single_of_ne h]
    exact B.zero_mem

theorem l2CoordinateSubmodule_orthogonal (B : Submodule ℂ (Lp ℂ 2 μ)) :
    (l2CoordinateSubmodule (ι := ι) B)ᗮ = l2CoordinateSubmodule Bᗮ := by
  classical
  ext f
  rw [Submodule.mem_orthogonal, mem_l2CoordinateSubmodule]
  constructor
  · intro hf i
    apply (B.mem_orthogonal _).mpr
    intro g hg
    rw [← inner_l2Single_left i]
    exact hf _ (l2Single_mem_l2CoordinateSubmodule hg i)
  · intro hf g hg
    rw [← sum_l2Single_l2Coordinate g, sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_l2Single_left]
    exact (B.mem_orthogonal _).mp (hf i) _ (mem_l2CoordinateSubmodule.mp hg i)

theorem l2Coordinate_starProjection
    (B : Submodule ℂ (Lp ℂ 2 μ)) [B.HasOrthogonalProjection]
    [(l2CoordinateSubmodule (ι := ι) B).HasOrthogonalProjection] (i : ι) (f : VectorL2 ι μ) :
    l2Coordinate i ((l2CoordinateSubmodule B).starProjection f) = B.starProjection (l2Coordinate i f) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact mem_l2CoordinateSubmodule.mp ((l2CoordinateSubmodule B).starProjection_apply_mem f) i
  · rw [← map_sub]
    have h := (l2CoordinateSubmodule B).sub_starProjection_mem_orthogonal f
    rw [l2CoordinateSubmodule_orthogonal] at h
    exact mem_l2CoordinateSubmodule.mp h i

theorem l2Coordinate_scalarMultiplier {g : α → ℂ} (hg : MemLp g ∞ μ)
    (i : ι) (f : VectorL2 ι μ) :
    l2Coordinate i (scalarMultiplier (hg.toLp g) f) =
      scalarMultiplier (hg.toLp g) (l2Coordinate i f) := by
  apply Lp.ext
  filter_upwards [coeFn_l2Coordinate i (scalarMultiplier (hg.toLp g) f),
    coeFn_l2Coordinate i f, coeFn_scalarMultiplier_toLp hg (l2Coordinate i f),
    coeFn_scalarMultiplier_toLp hg f] with a h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂, PiLp.smul_apply]

theorem scalarMultiplier_l2Single [DecidableEq ι] {g : α → ℂ}
    (hg : MemLp g ∞ μ) (i : ι) (f : Lp ℂ 2 μ) :
    scalarMultiplier (hg.toLp g) (l2Single i f) =
      l2Single i (scalarMultiplier (hg.toLp g) f) := by
  apply eq_of_l2Coordinate_eq
  intro j
  rw [l2Coordinate_scalarMultiplier hg]
  by_cases h : j = i
  · subst j
    rw [l2Coordinate_l2Single_same, l2Coordinate_l2Single_same]
  · rw [l2Coordinate_l2Single_of_ne h, l2Coordinate_l2Single_of_ne h, map_zero]

/-- Taking a finite coordinate sum preserves compactness of the defect of the compression. -/
theorem isCompactOperator_l2CoordinateSubmodule_dilationDefect {g : α → ℂ}
    (hg : MemLp g ∞ μ) (B : Submodule ℂ (Lp ℂ 2 μ)) [B.HasOrthogonalProjection]
    [(l2CoordinateSubmodule (ι := ι) B).HasOrthogonalProjection]
    (hC : IsCompactOperator ((scalarMultiplier (hg.toLp g)).comp B.subtypeL -
      B.subtypeL.comp (compressTo B (scalarMultiplier (hg.toLp g))))) :
    IsCompactOperator ((scalarMultiplier (X := EuclideanSpace ℂ ι) (hg.toLp g)).comp
      (l2CoordinateSubmodule (ι := ι) B).subtypeL -
      (l2CoordinateSubmodule (ι := ι) B).subtypeL.comp
        (compressTo (l2CoordinateSubmodule (ι := ι) B) (scalarMultiplier (hg.toLp g)))) := by
  classical
  let E := l2CoordinateSubmodule (ι := ι) B
  let M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := scalarMultiplier (hg.toLp g)
  let N : VectorL2 ι μ →L[ℂ] VectorL2 ι μ := scalarMultiplier (hg.toLp g)
  let C := M.comp B.subtypeL - B.subtypeL.comp (compressTo B M)
  let K := N.comp E.subtypeL - E.subtypeL.comp (compressTo E N)
  let c (i : ι) : E →L[ℂ] B := ((l2Coordinate i).comp E.subtypeL).codRestrict B
    (fun f ↦ mem_l2CoordinateSubmodule.mp f.prop i)
  let J (i : ι) := (l2Single i).comp (C.comp (c i))
  have hJ (i : ι) : IsCompactOperator (J i) := (hC.comp_clm (c i)).clm_comp (l2Single i)
  have hcoord (x : E) (i : ι) : l2Coordinate i (K x) = C (c i x) := by
    change l2Coordinate i (N x - E.starProjection (N x)) =
      M (l2Coordinate i x) - B.starProjection (M (l2Coordinate i x))
    rw [map_sub, l2Coordinate_starProjection, l2Coordinate_scalarMultiplier hg]
  have heq : K = ∑ i, J i := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      K x = ∑ i, l2Single i (l2Coordinate i (K x)) := (sum_l2Single_l2Coordinate _).symm
      _ = (∑ i, J i) x := by simp only [hcoord, J, sum_apply, comp_apply]
  change IsCompactOperator K
  rw [heq]
  exact Submodule.sum_mem (compactOperator (RingHom.id ℂ) E (VectorL2 ι μ)) fun i _ ↦ hJ i

end TransitiveOperators
