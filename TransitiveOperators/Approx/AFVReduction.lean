module

public import TransitiveOperators.Approx.AbsorptionResidual
public import TransitiveOperators.Approx.FredholmSpectralHoles
public import TransitiveOperators.Approx.IndexQuasitriangular

/-! # Reduction of the general nilpotent approximation theorem -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexConjugate

namespace TransitiveOperators

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-rank operators and their adjoints are compact. -/
theorem isCompactOperator_and_adjoint_of_hasFiniteRange {L : H →L[ℂ] H}
    (hL : L.toLinearMap.HasFiniteRange) : IsCompactOperator L ∧ IsCompactOperator L.adjoint := by
  let : FiniteDimensional ℂ L.range := Module.Finite.of_fg hL
  let P := L.range.starProjection
  have he : P * L = L := by
    ext x
    change L.range.starProjection (L x) = L x
    exact L.range.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hg : P.adjoint = P := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact L.range.inner_starProjection_left_eq_right _ _
  have hp : IsCompactOperator P := isCompactOperator_starProjection L.range
  constructor
  · rw [← he]
    exact hp.comp_clm L
  · have ha : L.adjoint * P = L.adjoint := by
      have h := congrArg (star : (H →L[ℂ] H) → H →L[ℂ] H) he
      simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint, hg] using h
    rw [← ha]
    exact hp.clm_comp L.adjoint

/-- An orthonormal approximate eigenvector sequence still works after a compact perturbation. -/
theorem leftEssentialSpectrum_subset_add_isCompactOperator (T : H →L[ℂ] H) {L : H →L[ℂ] H}
    (hL : IsCompactOperator L) : leftEssentialSpectrum T ⊆ leftEssentialSpectrum (T + L) := by
  rintro z ⟨e, he, hT⟩
  refine ⟨e, he, ?_⟩
  have hsum := hT.add (tendsto_norm_apply_of_isCompactOperator hL he)
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [show T + L - algebraMap ℂ (H →L[ℂ] H) z =
    T - algebraMap ℂ (H →L[ℂ] H) z + L by abel, add_apply]
  exact norm_add_le _ _

/-- Given the index criterion for local biquasitriangularity and algebraic approximation
for finite-block sums, the AFV spectral conditions imply nilpotent approximation. -/
theorem mem_closure_isNilpotent_of_spectralConditions_of_local_bQT_and_finiteBlocks
    [TopologicalSpace.SeparableSpace H]
    (hAlg : FiniteBlockAlgebraicApproximation.{u})
    {T : H →L[ℂ] H} (hσ : IsConnected (spectrum ℂ T)) (hₑ : IsConnected (essentialSpectrum T))
    (hind : IndexZeroAtSemiFredholmPoints T) (h0 : 0 ∈ essentialSpectrum T)
    (hQT : IsLocallyQuasitriangular T) (hQTa : IsLocallyQuasitriangular T.adjoint) :
    T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let ρ := ε / 2
  let r := ε / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r, ρ]; linarith
  let E := essentialSpectrum T
  obtain ⟨L, hL, hLε, hLσ⟩ := exists_small_finiteRank_spectrum_subset hσ.isPreconnected hₑ hind
    (Metric.isOpen_thickening (δ := r) (E := E)) (Metric.self_subset_thickening hr E) hρ
  obtain ⟨hLc, hLca⟩ := isCompactOperator_and_adjoint_of_hasFiniteRange hL
  have hQT' := hQT.add_isCompactOperator hLc
  have hQTa' : IsLocallyQuasitriangular (T + L).adjoint := by
    rw [map_add]
    exact hQTa.add_isCompactOperator hLca
  have hEleft : E ⊆ leftEssentialSpectrum (T + L) :=
    (essentialSpectrum_subset_leftEssentialSpectrum hind).trans
      (leftEssentialSpectrum_subset_add_isCompactOperator T hLc)
  have hEright (z : ℂ) (hz : z ∈ E) : star z ∈ leftEssentialSpectrum (T + L).adjoint := by
    rw [map_add]
    exact leftEssentialSpectrum_subset_add_isCompactOperator T.adjoint hLca
      (mem_rightEssentialSpectrum_iff.mp (essentialSpectrum_subset_rightEssentialSpectrum hind hz))
  have hσ' (w : ℂ) (hw : w ∈ spectrum ℂ (T + L)) : ∃ z ∈ E, ‖w - z‖ < r := by
    simpa only [dist_eq_norm] using Metric.mem_thickening_iff.mp (hLσ hw)
  obtain ⟨N, hN, hNε⟩ := exists_nilpotent_close_of_finiteBlockAlgebraicApproximation
    hAlg hQT' hQTa' (isCompact_essentialSpectrum T) hₑ.isPreconnected h0 hEleft hEright
    hr hrρ hσ'
  refine ⟨N, hN, ?_⟩
  calc
    dist T N ≤ dist T (T + L) + dist (T + L) N := dist_triangle _ _ _
    _ = ‖L‖ + ‖T + L - N‖ := by rw [dist_comm T, dist_eq_norm, add_sub_cancel_left, dist_eq_norm]
    _ < ε := by dsimp [ρ] at hLε hNε; linarith

end TransitiveOperators
