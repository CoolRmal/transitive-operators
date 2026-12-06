module

public import TransitiveOperators.Approx.IndexQuasitriangularCriterion

/-!
# AFV reduction to a stabilized finite-block operator

The two-block model gives two residual corners with finite reducing blocks, each accompanied by
a diagonal operator with the prescribed essential spectrum. It suffices to approximate each of
these enlarged corners by nilpotents.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set Topology
open scoped ENNReal

namespace TransitiveOperators

universe u

/-- A finite-block operator, together with a diagonal reserve, admits a nilpotent approximation
with any error strictly larger than twice the distance bound on its spectrum. -/
def StabilizedFiniteBlockNilpotentApproximation : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] (E : Submodule ℂ W) [CompleteSpace E]
    (A : Eᗮ →L[ℂ] Eᗮ) (F : ℕ → Submodule ℂ Eᗮ) [∀ k, FiniteDimensional ℂ (F k)],
      Pairwise (fun i j ↦ F i ⟂ F j) → (⨆ k, F k).topologicalClosure = ⊤ →
        (∀ k x, x ∈ F k → A x ∈ F k) → (∀ k x, x ∈ F k → A.adjoint x ∈ F k) →
        ∀ (b : HilbertBasis ℕ ℂ E) {d : ℕ → ℂ} {K : Set ℂ},
          Memℓp d ∞ → (∀ i, {j | d j = d i}.Infinite) →
            IsCompact K → IsConnected K → 0 ∈ K → closure (Set.range d) = K →
            ∀ {r ρ : ℝ}, 0 < r → 2 * r < ρ → spectrum ℂ A ⊆ Metric.thickening r K →
              ∃ N : W →L[ℂ] W, IsNilpotent N ∧
                ‖liftFrom Eᗮ A + liftFrom E (diagonalOp b d) - N‖ < ρ

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

namespace TwoBlockModel

variable {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
  (M : TwoBlockModel T d (star d) ε)

local instance : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

/-- The stabilized residual approximations recombine into a nilpotent approximation to the
operator modeled by the two corners. -/
theorem exists_nilpotent_close_of_stabilized_residuals
    (hStable : StabilizedFiniteBlockNilpotentApproximation.{u})
    (hd : Memℓp d ∞) (hmul : ∀ i, {j | d j = d i}.Infinite) (hε : Summable ε)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsConnected K) (hK0 : 0 ∈ K)
    (hKd : closure (Set.range d) = K)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : 2 * r < ρ)
    (hσ : spectrum ℂ M.firstResidual ∪ spectrum ℂ M.secondResidual ⊆ Metric.thickening r K) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ 5 * (∑' n, ε n) + ρ := by
  obtain ⟨b₁, hb₁⟩ := M.exists_diagonal_corner_e hd hε
  obtain ⟨b₂, hb₂⟩ := M.exists_diagonal_corner_f hd hε
  obtain ⟨F, hF, hFortho, hFtop, hFA, hFAa⟩ := M.exists_reducing_finite_blocks_firstResidual
  obtain ⟨G, hG, hGortho, hGtop, hGA, hGAa⟩ := M.exists_reducing_finite_blocks_secondResidual
  obtain ⟨N₁, hN₁, hn₁⟩ :=
    hStable M.H₁ (closedSpan M.eCorner) M.firstResidual F hFortho hFtop hFA hFAa b₁
      hd hmul hKc hK hK0 hKd hr hrρ (Set.subset_union_left.trans hσ)
  obtain ⟨N₂, hN₂, hn₂⟩ :=
    hStable M.H₁ᗮ (closedSpan M.fCorner) M.secondResidual G hGortho hGtop hGA hGAa b₂
      hd hmul hKc hK hK0 hKd hr hrρ (Set.subset_union_right.trans hσ)
  obtain ⟨N, hN, hnorm⟩ := M.exists_nilpotent_close_of_corner_approximants hN₁ hN₂
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb₁ hn₁.le))
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb₂ hn₂.le))
  exact ⟨N, hN, hnorm.trans_eq (by ring)⟩

end TwoBlockModel

/-- If the spectrum is near the reserve spectrum, sufficiently small model defects put both
finite-block residual spectra in the same neighborhood. -/
theorem exists_nilpotent_close_of_stabilized_finite_blocks
    (hStable : StabilizedFiniteBlockNilpotentApproximation.{u})
    {T : H →L[ℂ] H} (hQT : IsLocallyQuasitriangular T)
    (hQTa : IsLocallyQuasitriangular T.adjoint)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsConnected K) (hK0 : 0 ∈ K)
    (hKleft : K ⊆ leftEssentialSpectrum T)
    (hKright : ∀ z ∈ K, star z ∈ leftEssentialSpectrum T.adjoint)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : 2 * r < ρ)
    (hσ : spectrum ℂ T ⊆ Metric.thickening r K) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ < ρ := by
  obtain ⟨d, hdK, hKd, hmul⟩ := exists_seq_closure_range_eq hKc.isClosed hK.nonempty
  have hd : Memℓp d ∞ := by
    obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    exact memℓp_infty_of_norm_le (fun i ↦ hL (d i) (hdK i))
  have hnb := (upperHemicontinuous_spectrum ℂ (H →L[ℂ] H)).forall_isOpen T
    (Metric.thickening r K) Metric.isOpen_thickening hσ
  obtain ⟨θ, hθ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  let s := min θ (ρ - 2 * r) / 20
  have hs : 0 < s := div_pos (lt_min hθ (sub_pos.mpr hrρ)) (by norm_num)
  have hsθ : 20 * s ≤ θ := by
    dsimp [s]
    linarith [min_le_left θ (ρ - 2 * r)]
  have hsρ : 20 * s ≤ ρ - 2 * r := by
    dsimp [s]
    linarith [min_le_right θ (ρ - 2 * r)]
  let η (n : ℕ) := (s / 2) * (1 / 2 : ℝ) ^ n
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hηsum : Summable η := summable_geometric_two.mul_left _
  have hsum : (∑' n, η n) = s := by
    dsimp only [η]
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  obtain ⟨M⟩ := nonempty_twoBlockModel hQT hQTa (fun i ↦ hKleft (hdK i))
    (fun i ↦ hKright _ (hdK i)) hη hηsum
  obtain ⟨C, hTC, hσC⟩ := M.exists_operator_with_spectra_of_finite_block_residuals hd hηsum
  have hC : spectrum ℂ C ⊆ Metric.thickening r K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    rw [hsum] at hTC
    linarith
  have hrs : 2 * r < 2 * r + s := by linarith
  obtain ⟨N, hN, hNnorm⟩ :=
    M.exists_nilpotent_close_of_stabilized_residuals hStable hd hmul hηsum hKc hK hK0 hKd
      hr hrs (hσC.trans hC)
  rw [hsum] at hNnorm
  exact ⟨N, hN, by linarith⟩

/-- The AFV sufficiency statement follows from the stabilized finite-block approximation
theorem. -/
theorem mem_closure_isNilpotent_of_spectralConditions_of_stabilized_finite_blocks
    (hStable : StabilizedFiniteBlockNilpotentApproximation.{u})
    {T : H →L[ℂ] H} (hσ : IsConnected (spectrum ℂ T)) (hₑ : IsConnected (essentialSpectrum T))
    (hind : IndexZeroAtSemiFredholmPoints T) (h0 : 0 ∈ essentialSpectrum T) :
    T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  obtain ⟨hQT, hQTa⟩ := isLocallyBiquasitriangular_of_AFV_conditions hσ.isPreconnected hₑ hind
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let ρ := ε / 2
  let r := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : 2 * r < ρ := by dsimp [r, ρ]; linarith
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
  obtain ⟨N, hN, hNε⟩ := exists_nilpotent_close_of_stabilized_finite_blocks
    hStable hQT' hQTa' (isCompact_essentialSpectrum T) hₑ h0 hEleft hEright hr hrρ hLσ
  refine ⟨N, hN, ?_⟩
  calc
    dist T N ≤ dist T (T + L) + dist (T + L) N := dist_triangle _ _ _
    _ = ‖L‖ + ‖T + L - N‖ := by rw [dist_comm T, dist_eq_norm, add_sub_cancel_left, dist_eq_norm]
    _ < ε := by dsimp [ρ] at hLε hNε; linarith

end TransitiveOperators
