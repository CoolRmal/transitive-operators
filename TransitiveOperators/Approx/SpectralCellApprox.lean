module

public import TransitiveOperators.Approx.AbsorptionSpectrum
public import TransitiveOperators.Approx.SpectralCellKernels
public import TransitiveOperators.Closure.Limits

/-!
# Algebraic approximation from separated spectral cells

Each cell has an infinite-dimensional reducing scalar subspace at its center. The
Apostol–Salinas estimate then replaces each shifted compression by a nilpotent.
Orthogonality bounds the total norm error by the largest error on a cell.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set Topology
open scoped ENNReal

namespace TransitiveOperators

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_isIntegral_close_of_spectrum_subset_ball
    [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} {a : ℂ} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : r < ε) (hA : spectrum ℂ A ⊆ Metric.closedBall a r)
    {K : Submodule ℂ H} (hK : HasReducingKernel (A - algebraMap ℂ (H →L[ℂ] H) a) K) :
    ∃ B : H →L[ℂ] H, IsIntegral ℂ B ∧ ‖A - B‖ < ε ∧ spectrum ℂ B ⊆ {a} := by
  let S := A - algebraMap ℂ (H →L[ℂ] H) a
  have hs : gelfandRadius S ≤ r := by
    refine (ENNReal.ofReal_le_ofReal_iff hr).mp ?_
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    change z ∈ spectrum ℂ (A - algebraMap ℂ (H →L[ℂ] H) a) at hz
    rw [← spectrum.sub_singleton_eq] at hz
    obtain ⟨w, hw, b, hb, rfl⟩ := hz
    have he : b = a := hb
    subst b
    change ‖w - a‖ₑ ≤ ENNReal.ofReal r
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hA hw)
  obtain ⟨N, hN, hNε⟩ := hK.exists_nilpotent_norm_sub_lt_of_gelfandRadius_lt (hs.trans_lt hε)
  obtain ⟨n, hn⟩ := id hN
  let B := N + algebraMap ℂ (H →L[ℂ] H) a
  refine ⟨B, ⟨(Polynomial.X - Polynomial.C a) ^ n, (Polynomial.monic_X_sub_C a).pow _, ?_⟩,
    ?_, ?_⟩
  · change Polynomial.aeval B ((Polynomial.X - Polynomial.C a) ^ n) = 0
    dsimp only [B]
    rwa [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, add_sub_cancel_right]
  · rwa [show A - B = S - N by dsimp [B, S]; abel]
  · have hNσ : spectrum ℂ N ⊆ {0} := by
      rcases subsingleton_or_nontrivial H with hH | hH
      · rw [spectrum.of_subsingleton]
        exact Set.empty_subset _
      · rw [spectrum_eq_zero_of_isNilpotent hN]
    dsimp only [B]
    rw [← spectrum.add_singleton_eq]
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := hz
    have he : p = 0 := hNσ hp
    have he' : q = a := hq
    simp [he, he']

omit [CompleteSpace H] in
private theorem isIntegral_of_invariant_compressTo {A : H →L[ℂ] H}
    {E : Submodule ℂ H} [CompleteSpace E] (hE : MapsTo A E E)
    (h₁ : IsIntegral ℂ (compressTo E A)) (h₂ : IsIntegral ℂ (compressTo Eᗮ A)) :
    IsIntegral ℂ A := by
  let e := E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal
  apply (isIntegral_algHom_iff e.symm.conjContinuousAlgEquiv.toAlgHom
    e.symm.conjContinuousAlgEquiv.injective).mp
  change IsIntegral ℂ (e.symm.conjContinuousAlgEquiv A)
  rw [conj_compressTo_eq_upperTriangularOp hE]
  exact isIntegral_upperTriangularOp _ _ _ h₁ h₂

/-- A spectral cover by small disjoint cells gives an algebraic approximant when each center
has an infinite-dimensional reducing scalar subspace. -/
theorem exists_isIntegral_close_of_disjoint_spectral_cells {ι : Type*}
    (C : ι → Set ℂ) (a : ι → ℂ) (s : Finset ι) {r ε : ℝ} (hr : 0 ≤ r) (hε : r < ε)
    (hC : ∀ i, IsCompact (C i)) (hdis : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (ha : ∀ i, a i ∈ C i) (hwidth : ∀ i, C i ⊆ Metric.closedBall (a i) r) :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H),
      spectrum ℂ T ⊆ ⋃ i ∈ s, C i →
      (∀ i ∈ s, ∃ K : Submodule ℂ H, HasReducingKernel
        (T - algebraMap ℂ (H →L[ℂ] H) (a i)) K) →
      ∃ A : H →L[ℂ] H, IsIntegral ℂ A ∧ ‖T - A‖ < ε ∧ spectrum ℂ A ⊆ a '' (s : Set ι) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro H _ _ _ _ T hT _
    rcases subsingleton_or_nontrivial H with hH | hH
    · refine ⟨0, isIntegral_zero, by simpa [Subsingleton.elim T 0] using hr.trans_lt hε, ?_⟩
      rw [spectrum.of_subsingleton]
      exact Set.empty_subset _
    · have hne := spectrum.nonempty T
      exact False.elim (hne.ne_empty (Set.eq_empty_of_subset_empty (by simpa using hT)))
  | insert i s hi ih =>
    intro H _ _ _ _ T hT hK
    let U := ⋃ j ∈ s, C j
    have hU : IsCompact U := s.isCompact_biUnion fun j _ ↦ hC j
    have hdU : Disjoint (C i) U := Set.disjoint_left.mpr fun z hz hzU ↦ by
      obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzU
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      exact Set.disjoint_left.mp (hdis hij) hz hzj
    have hσ : spectrum ℂ T ⊆ C i ∪ U := by simpa only [Finset.set_biUnion_insert] using hT
    obtain ⟨P, hP, hR, hker, hσ₁, hσ₂⟩ :=
      exists_spectral_split_of_disjoint_compacts T (hC i) hU hdU hσ
    let E := P.range
    let : CompleteSpace E := hP.isClosed_range.completeSpace_coe
    have hc : compressTo E T = T.restrict hR := by
      apply ContinuousLinearMap.ext
      intro x
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, hR x.property⟩
    obtain ⟨K, hKi⟩ := hK i (Finset.mem_insert_self _ _)
    have hKE : K ≤ E := hKi.le_range_of_notMem_spectrum_restrict_ker hP
      (hP.commute_iff.mpr ⟨hR, hker⟩) hker
      (fun hz ↦ Set.disjoint_left.mp hdU (ha i) (hσ₂ hz))
    have hK₁ := hKi.compressTo_of_le hKE
    rw [compressTo_sub_scalar] at hK₁
    have hball : spectrum ℂ (compressTo E T) ⊆ Metric.closedBall (a i) r := by
      rw [hc]
      exact hσ₁.trans (hwidth i)
    obtain ⟨A, hA, hAε, hAσ⟩ := exists_isIntegral_close_of_spectrum_subset_ball hr hε hball hK₁
    have hU₂ : spectrum ℂ (compressTo Eᗮ T) ⊆ U := by
      rw [spectrum_compressTo_orthogonal_range_idempotent hP hR hker]
      exact hσ₂
    obtain ⟨D, hD, hDε, hDσ⟩ := ih Eᗮ (compressTo Eᗮ T) hU₂ (fun j hj ↦ by
      obtain ⟨L, hL⟩ := hK j (Finset.mem_insert_of_mem hj)
      have hLE : L ≤ Eᗮ := hL.le_orthogonal_of_notMem_spectrum_restrict hR
        (fun hz ↦ Set.disjoint_left.mp hdU (hσ₁ hz) (Set.mem_iUnion₂.mpr ⟨j, hj, ha j⟩))
      have h := hL.compressTo_of_le hLE
      rw [compressTo_sub_scalar] at h
      exact ⟨_, h⟩)
    obtain ⟨B, hB, hbA, hbD, hn⟩ := exists_replace_diagonal_corners_norm_sub_le_max E
      (fun _ hx ↦ hR hx) A D
    refine ⟨B, isIntegral_of_invariant_compressTo (fun _ hx ↦ hB _ hx)
      (hbA ▸ hA) (hbD ▸ hD), hn.trans_lt (max_lt hAε hDε), ?_⟩
    let e := E.prodEquivOfIsTopCompl Eᗮ E.isTopCompl_orthogonal
    rw [← AlgEquiv.spectrum_eq e.symm.conjContinuousAlgEquiv B,
      conj_compressTo_eq_upperTriangularOp (fun _ hx ↦ hB _ hx), hbA, hbD]
    refine (spectrum_upperTriangularOp_subset _ _ _).trans ?_
    rintro z (hz | hz)
    · exact ⟨i, Finset.mem_insert_self _ _, (hAσ hz).symm⟩
    · obtain ⟨j, hj, rfl⟩ := hDσ hz
      exact ⟨j, Finset.mem_insert_of_mem hj, rfl⟩

end TransitiveOperators
