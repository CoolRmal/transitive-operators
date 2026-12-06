module

public import TransitiveOperators.Approx.IndexQuasitriangularSplitting
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Set Topology

namespace TransitiveOperators

variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

omit [CompleteSpace H] [CompleteSpace L] in
/-- Upper triangular block operator on the Hilbert direct sum. -/
def hilbertUpperTriangularOp (A : H →L[ℂ] H) (C : L →L[ℂ] H) (B : L →L[ℂ] L) :
    WithLp 2 (H × L) →L[ℂ] WithLp 2 (H × L) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H L
  e.symm.toContinuousLinearMap.comp ((upperTriangularOp A C B).comp e.toContinuousLinearMap)

/-- The block intertwining argument of AFV IV, Lemma 4.7. A compact upper block can be discarded
after transferring the spectral splitting property through a dense intertwiner on the first
component. -/
theorem isLocallyQuasitriangular_hilbertUpperTriangularOp_zero_of_compact_comp
    {A : K →L[ℂ] K} {B : L →L[ℂ] L} {C : L →L[ℂ] K} {T : H →L[ℂ] H}
    (S : K →L[ℂ] H) (hC : IsCompactOperator (S.comp C)) (hS : DenseRange S)
    (hST : ∀ x, T (S x) = S (A x))
    (hA : ∀ r : ℝ, 0 < r →
      Dense (Submodule.span ℂ {x | ∃ μ : ℂ, Tendsto (fun n : ℕ =>
        ‖((hilbertUpperTriangularOp A C B - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} :
        Set (WithLp 2 (K × L)))) :
    IsLocallyQuasitriangular (hilbertUpperTriangularOp T 0 B) := by
  let eK := WithLp.prodContinuousLinearEquiv 2 ℂ K L
  let eH := WithLp.prodContinuousLinearEquiv 2 ℂ H L
  let S₀ := S.prodMap (ContinuousLinearMap.id ℂ L)
  let F := eH.symm.toContinuousLinearMap.comp (S₀.comp eK.toContinuousLinearMap)
  have hS₀ : DenseRange S₀ := hS.prodMap (Function.surjective_id.denseRange : DenseRange (id : L → L))
  have hF : DenseRange F := eH.symm.surjective.denseRange.comp
    (hS₀.comp eK.surjective.denseRange S₀.continuous) eH.symm.continuous
  let D := (snd ℂ H L).comp eH.toContinuousLinearMap
  let E := eH.symm.toContinuousLinearMap.comp (inl ℂ H L)
  let J := E.comp ((S.comp C).comp D)
  have hJ : IsCompactOperator J := (hC.comp_clm D).clm_comp E
  refine isLocallyQuasitriangular_of_intertwines_add_isCompactOperator hJ F hF ?_ hA
  intro x
  apply eH.injective
  change (T (S x.fst) + 0 + S (C x.snd), B x.snd + 0) =
    (S (A x.fst + C x.snd), B x.snd)
  rw [add_zero, add_zero, map_add, hST]

/-- The block intertwining argument of AFV IV, Lemma 4.7. A compact upper block can be discarded
after transferring the spectral splitting property through a dense intertwiner on the first
component. -/
theorem isLocallyQuasitriangular_hilbertUpperTriangularOp_zero_of_intertwines
    {A : K →L[ℂ] K} {B : L →L[ℂ] L} {C : L →L[ℂ] K} {T : H →L[ℂ] H}
    (hC : IsCompactOperator C) (S : K →L[ℂ] H) (hS : DenseRange S)
    (hST : ∀ x, T (S x) = S (A x))
    (hA : ∀ r : ℝ, 0 < r →
      Dense (Submodule.span ℂ {x | ∃ μ : ℂ, Tendsto (fun n : ℕ =>
        ‖((hilbertUpperTriangularOp A C B - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} :
        Set (WithLp 2 (K × L)))) :
    IsLocallyQuasitriangular (hilbertUpperTriangularOp T 0 B) :=
  isLocallyQuasitriangular_hilbertUpperTriangularOp_zero_of_compact_comp S
    (hC.clm_comp S) hS hST hA

end TransitiveOperators
