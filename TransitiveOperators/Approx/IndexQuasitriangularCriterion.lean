module

public import TransitiveOperators.Approx.IndexQuasitriangularAnalyticModel
public import TransitiveOperators.Approx.AFVReduction

/-!
# Local biquasitriangularity under the AFV spectral hypotheses

A finite-rank perturbation puts the spectrum inside a thin open neighborhood of the essential
spectrum. The analytic model gives arbitrarily small local defects there, for the operator
and its adjoint.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Set Topology
open scoped ComplexConjugate

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mem_spectrum_adjoint_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ spectrum ℂ T.adjoint ↔ conj z ∈ spectrum ℂ T := by
  have hE : (T - algebraMap ℂ (H →L[ℂ] H) (conj z)).adjoint =
      T.adjoint - algebraMap ℂ (H →L[ℂ] H) z := by
    rw [adjoint_sub_algebraMap, Complex.conj_conj]
  have hu : IsUnit (T.adjoint - algebraMap ℂ (H →L[ℂ] H) z) ↔
      IsUnit (T - algebraMap ℂ (H →L[ℂ] H) (conj z)) := by
    rw [← hE, ← ContinuousLinearMap.star_eq_adjoint, isUnit_star]
  have hnot (A : H →L[ℂ] H) (w : ℂ) :
      w ∉ spectrum ℂ A ↔ IsUnit (A - algebraMap ℂ (H →L[ℂ] H) w) :=
    spectrum.notMem_iff.trans IsUnit.sub_iff.symm
  have h := not_congr hu
  rw [← hnot T.adjoint z, ← hnot T (conj z)] at h
  simpa only [not_not] using h

private theorem hasLocalInvariantDefectLe_of_spectrum_subset_thickening
    {T : H →L[ℂ] H} {S : Set ℂ} (hS : IsCompact S) (hS₀ : S.Nonempty)
    (hST : S ⊆ leftEssentialSpectrum T) {a : ℝ} (ha : 0 ≤ a)
    (hσ : spectrum ℂ T ⊆ Metric.thickening a S) :
    HasLocalInvariantDefectLe T a :=
  hasLocalInvariantDefectLe_of_spectrum_subset_open hS hS₀ hST Metric.isOpen_thickening
    hS.isBounded.thickening hσ ha fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
      exact ⟨w, hw, by simpa only [dist_eq_norm] using hzw.le⟩

private theorem norm_local_defect_le_opNorm (F : Submodule ℂ H) [FiniteDimensional ℂ F]
    (T : H →L[ℂ] H) : ‖(1 - F.starProjection) * T * F.starProjection‖ ≤ ‖T‖ :=
  calc
    _ ≤ ‖(1 - F.starProjection : H →L[ℂ] H)‖ * ‖T‖ * ‖F.starProjection‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by
      gcongr
      · exact (isStarProjection_starProjection (U := F)).one_sub.norm_le
      · exact F.starProjection_norm_le
    _ = _ := by simp

private theorem exists_small_defects_of_add
    {T K : H →L[ℂ] H} {δ : ℝ} (hδ : 0 < δ) (hK : ‖K‖ ≤ δ)
    (hTK : HasLocalInvariantDefectLe (T + K) δ)
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] :
    ∃ (F : Submodule ℂ H) (_ : FiniteDimensional ℂ F), X ≤ F ∧
      ‖(1 - F.starProjection) * T * F.starProjection‖ ≤ 3 * δ := by
  obtain ⟨F, hF, hXF, hFF⟩ := hTK X inferInstance δ hδ
  refine ⟨F, hF, hXF, ?_⟩
  nth_rw 1 [← add_sub_cancel_right T K]
  rw [mul_sub, sub_mul]
  exact (norm_sub_le _ _).trans (by linarith [norm_local_defect_le_opNorm F K])

/-- The connected-spectrum, connected-essential-spectrum and zero-index hypotheses imply
local quasitriangularity both for the operator and for the adjoint. -/
theorem isLocallyBiquasitriangular_of_AFV_conditions
    {T : H →L[ℂ] H} (hσ : IsPreconnected (spectrum ℂ T)) (hₑ : IsConnected (essentialSpectrum T))
    (hind : IndexZeroAtSemiFredholmPoints T) :
    IsLocallyQuasitriangular T ∧ IsLocallyQuasitriangular T.adjoint := by
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      ∃ K : H →L[ℂ] H, ‖K‖ ≤ δ ∧ HasLocalInvariantDefectLe (T + K) δ ∧
        HasLocalInvariantDefectLe (T.adjoint + K.adjoint) δ := by
    let S := essentialSpectrum T
    have hS : IsCompact S := isCompact_essentialSpectrum T
    obtain ⟨K, hKf, hKδ, hspec⟩ :=
      exists_small_finiteRank_spectrum_subset hσ hₑ hind Metric.isOpen_thickening
        (Metric.self_subset_thickening hδ S) hδ
    obtain ⟨hK, hK'⟩ := isCompactOperator_and_adjoint_of_hasFiniteRange hKf
    have hleft : S ⊆ leftEssentialSpectrum (T + K) :=
      (essentialSpectrum_subset_leftEssentialSpectrum hind).trans
        (leftEssentialSpectrum_subset_add_isCompactOperator T hK)
    have hleft' : conj '' S ⊆ leftEssentialSpectrum (T.adjoint + K.adjoint) := by
      rintro _ ⟨z, hz, rfl⟩
      exact leftEssentialSpectrum_subset_add_isCompactOperator T.adjoint hK'
        (mem_rightEssentialSpectrum_iff.mp (essentialSpectrum_subset_rightEssentialSpectrum hind hz))
    have hspec' : spectrum ℂ (T.adjoint + K.adjoint) ⊆ Metric.thickening δ (conj '' S) := by
      intro z hz
      have hz' : z ∈ spectrum ℂ (T + K).adjoint := by simpa only [map_add] using hz
      obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp (hspec (mem_spectrum_adjoint_iff.mp hz'))
      apply Metric.mem_thickening_iff.mpr
      refine ⟨conj w, ⟨w, hw, rfl⟩, ?_⟩
      rw [← Complex.dist_conj_conj (conj z) w, Complex.conj_conj] at hzw
      exact hzw
    exact ⟨K, hKδ.le,
      hasLocalInvariantDefectLe_of_spectrum_subset_thickening hS hₑ.nonempty hleft hδ.le hspec,
      hasLocalInvariantDefectLe_of_spectrum_subset_thickening (hS.image continuous_conj)
        (hₑ.nonempty.image _) hleft' hδ.le hspec'⟩
  constructor
  · intro X hX ε hε
    have hδ : 0 < ε / 3 := by positivity
    obtain ⟨K, hK, hL, _⟩ := happrox _ hδ
    simpa only [show 3 * (ε / 3) = ε by ring] using
      exists_small_defects_of_add hδ hK hL X
  · intro X hX ε hε
    have hδ : 0 < ε / 3 := by positivity
    obtain ⟨K, hK, _, hR⟩ := happrox _ hδ
    have hK' : ‖K.adjoint‖ ≤ ε / 3 := by
      rwa [← ContinuousLinearMap.star_eq_adjoint, norm_star]
    simpa only [show 3 * (ε / 3) = ε by ring] using
      exists_small_defects_of_add hδ hK' hR X

end TransitiveOperators
