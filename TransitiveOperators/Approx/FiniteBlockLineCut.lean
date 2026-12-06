module

public import TransitiveOperators.Approx.BlockPencilCorrection
public import TransitiveOperators.Approx.LineSpectralCut
public import TransitiveOperators.Approx.SpectralFeedbackBlocks
public import TransitiveOperators.Approx.SpectralFeedbackStability
public import TransitiveOperators.Approx.SpectralCutNeighborhood

/-!
# Spectral line cuts for orthogonal sums of finite blocks

A line cut can be made by a small feedback perturbation after a scalar-block extension.
The scalar labels can be constrained to an open neighborhood of the original spectrum
on the line, and the extended operator still reduces an orthogonal sum of finite blocks.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Add scalar blocks with labels in an open set and clear a line from the spectrum by a
small perturbation, while retaining an orthogonal decomposition into finite blocks. -/
theorem exists_cut_line_of_finite_blocks
    (A : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (F i)]
    (hortho : Pairwise (fun i j ↦ F i ⟂ F j)) (htotal : (⨆ i, F i).topologicalClosure = ⊤)
    (hA : ∀ i x, x ∈ F i → A x ∈ F i)
    (o v : ℂ) (hv : ‖v‖ = 1) {U : Set ℂ} (hU : IsOpen U)
    (hσ : ∀ t : ℝ, o + v * (t : ℂ) ∈ spectrum ℂ A → o + v * (t : ℂ) ∈ U)
    (d₀ : ℂ) (hd₀ : d₀ ∈ U) (hd₀' : ∀ t : ℝ, d₀ ≠ o + v * (t : ℂ))
    {M ε : ℝ} (hε : 0 < ε) (hM : ‖A‖ ≤ M) (hMU : ∀ z ∈ U, ‖z‖ ≤ M) :
    ∃ (n : ℕ) (d : Fin n ⊕ Fin n → ℂ),
      let W := WithLp 2 (H × PiLp 2 (fun _ : Fin n ⊕ Fin n ↦ H))
      ∃ (B : W →L[ℂ] W) (G : ℕ → Submodule ℂ W),
        (∀ i, d i ∈ U) ∧ ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε ∧
        (∀ t : ℝ, o + v * (t : ℂ) ∉ spectrum ℂ B) ∧
        (∀ k, FiniteDimensional ℂ (G k)) ∧ Pairwise (fun i j ↦ G i ⟂ G j) ∧
        (⨆ k, G k).topologicalClosure = ⊤ ∧
        (∀ k x, x ∈ G k → B x ∈ G k) ∧
        ∀ k x, x ∈ G k → B.adjoint x ∈ G k := by
  let T := M + ε + ‖o‖ + 1
  have hM₀ := (norm_nonneg A).trans hM
  have hT : 0 < T := by dsimp [T]; positivity
  let l := -T
  let r := T
  let a := l - 1
  let b := r + 1
  have hlr : l < r := by dsimp [l, r]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  let z (t : ℝ) := o + v * (t : ℂ)
  have hzc : Continuous z := by unfold z; fun_prop
  let S := Icc l r ∩ z ⁻¹' spectrum ℂ A
  have hS : IsCompact S := isCompact_Icc.inter_right ((spectrum.isClosed ℂ A).preimage hzc)
  let K := z '' S
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hσ t ht.2
  obtain ⟨δ, hδ, hδU⟩ := (hS.image hzc).exists_thickening_subset_open hU hKU
  let V := Ioo a b ∩ z ⁻¹' Metric.thickening (δ / 2) K
  have hV : IsOpen V := isOpen_Ioo.inter (Metric.isOpen_thickening.preimage hzc)
  have hVb : V ⊆ Icc a b := fun _ ht ↦ Ioo_subset_Icc_self ht.1
  have hVs : V ⊆ Ioc a b := fun _ ht ↦ Ioo_subset_Ioc_self ht.1
  have hhinv (t : ℝ) (ht : t ∈ Icc l r) (ht' : t ∉ V) : z t ∉ spectrum ℂ A := by
    intro htσ
    apply ht'
    refine ⟨⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩, ?_⟩
    exact Metric.mem_thickening_iff.mpr ⟨z t, ⟨t, ⟨ht, htσ⟩, rfl⟩, by simpa using half_pos hδ⟩
  let γ := ε ^ 2 * Real.pi / (2 * (b - a))
  have hγ : 0 < γ := div_pos (by positivity) (mul_pos (by norm_num) (sub_pos.mpr hab))
  have hsmall : (b - a) * γ / Real.pi < ε ^ 2 := by
    have h : (b - a) * γ / Real.pi = ε ^ 2 / 2 := by
      dsimp [γ]
      field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hab.ne']
    rw [h]
    exact half_lt_self (by positivity)
  obtain ⟨f, hf, hf₀, hfn, hfi, hfF⟩ :=
    exists_supported_pencil_correction_of_finite_blocks A F hortho htotal hA o v
      hlr hγ hV hVb hhinv
  have hfU (t : ℝ) (ht : f t ≠ 0) (e : ℂ) (he : ‖e‖ < δ / 2) :
      o + v * ((t : ℂ) + e) ∈ U := by
    have htv : t ∈ V := by by_contra h; exact ht (hf₀ t h)
    obtain ⟨k, hk, htk⟩ := Metric.mem_thickening_iff.mp htv.2
    apply hδU
    refine Metric.mem_thickening_iff.mpr ⟨k, hk, ?_⟩
    have hdist : dist (o + v * ((t : ℂ) + e)) (z t) = ‖e‖ := by
      rw [dist_eq_norm, show o + v * ((t : ℂ) + e) - z t = v * e by unfold z; ring,
        norm_mul, hv, one_mul]
    linarith [dist_triangle (o + v * ((t : ℂ) + e)) (z t) k]
  have hlarge (t : ℝ) (ht : t ∉ Icc l r) : M + ε ≤ ‖z t‖ := by
    have ht' : T ≤ |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rw [le_abs]
      exact ht.elim (fun h ↦ Or.inr (by dsimp [l] at h; linarith)) (fun h ↦ Or.inl h.le)
    have he : ‖z t - o‖ = |t| := by
      simp [z, hv, Complex.norm_real]
    have hbnd := norm_sub_le (z t) o
    dsimp [T] at ht'
    linarith
  obtain ⟨n, d, B, hd, hB, hBσ, hBF⟩ := exists_scalarBlock_extension_avoiding_line A o v hv U d₀
    hd₀ hd₀' (l := l) (r := r) hab hε (half_pos hδ) hM hMU hlarge f hf
    (fun t ht ↦ hf₀ t (fun h ↦ ht (hVs h))) hfU hfn hsmall hfi
  obtain ⟨G, hG, hGo, hGt, hGB, hGB'⟩ :=
    exists_reducing_finite_blocks_of_feedback_blocks hortho htotal
      (fun k ↦ hBF (F k) (hA k) (fun t x hx ↦ hfF k t x hx))
  exact ⟨n, d, B, G, hd, hB, hBσ, hG, hGo, hGt, hGB, hGB'⟩

/-- Clear an additional line while keeping a prescribed closed set in the resolvent and
keeping the spectrum and all new scalar labels inside a fixed bounded open set. -/
theorem exists_cut_line_preserving_closed_guard [Nontrivial H]
    (A : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (F i)]
    (hortho : Pairwise (fun i j ↦ F i ⟂ F j)) (htotal : (⨆ i, F i).topologicalClosure = ⊤)
    (hA : ∀ i x, x ∈ F i → A x ∈ F i)
    (o v : ℂ) (hv : ‖v‖ = 1) {U P : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hP : IsClosed P)
    (hσU : spectrum ℂ A ⊆ U) (hσP : Disjoint (spectrum ℂ A) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : Fin n ⊕ Fin n → ℂ),
      let W := WithLp 2 (H × PiLp 2 (fun _ : Fin n ⊕ Fin n ↦ H))
      ∃ (B : W →L[ℂ] W) (G : ℕ → Submodule ℂ W),
        (∀ i, d i ∈ U) ∧ ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε ∧
        spectrum ℂ B ⊆ U ∧ Disjoint (spectrum ℂ B) (P ∪ range fun t : ℝ ↦ o + v * (t : ℂ)) ∧
        (∀ k, FiniteDimensional ℂ (G k)) ∧ Pairwise (fun i j ↦ G i ⟂ G j) ∧
        (⨆ k, G k).topologicalClosure = ⊤ ∧
        (∀ k x, x ∈ G k → B x ∈ G k) ∧
        ∀ k x, x ∈ G k → B.adjoint x ∈ G k := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hUb
  let M := max M₀ ‖A‖
  let S := (P ∪ Uᶜ) ∩ Metric.closedBall (0 : ℂ) (M + ε)
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (hP.union hU.isClosed_compl)
  have hAS : Disjoint (spectrum ℂ A) S := by
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact hz'.1.elim (fun h ↦ disjoint_left.mp hσP hz h) (fun h ↦ h (hσU hz))
  obtain ⟨V, hV, hσV, hVU, _, m, hm, hmargin⟩ :=
    exists_bounded_open_separated_neighborhood (spectrum.isCompact ℂ A) hS hU hσU hAS
  obtain ⟨d₀, hd₀, hd₀'⟩ := exists_mem_open_off_affine_line hV
    ((spectrum.nonempty A).mono hσV) o v hv
  obtain ⟨δ, hδ, hstab⟩ := exists_norm_sub_scalarBlock_stability A hS
    (fun z hz hz' ↦ disjoint_left.mp hAS hz' hz) hm
  obtain ⟨n, d, B, G, hd, hB, hline, hG, hGo, hGt, hGB, hGB'⟩ :=
    exists_cut_line_of_finite_blocks A F hortho htotal hA o v hv hV
      (fun _ ht ↦ hσV ht) d₀ hd₀ hd₀' (lt_min hε hδ) (le_max_right _ _)
      (fun z hz ↦ (hM₀ z (hVU hz)).trans (le_max_left _ _))
  have hBe : ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε :=
    hB.trans_le (min_le_left _ _)
  have hBσ (z : ℂ) (hz : z ∈ S) : z ∉ spectrum ℂ B :=
    hstab (Fin n ⊕ Fin n) d (fun i w hw ↦ hmargin _ (hd i) w hw) B
      (hB.trans_le (min_le_right _ _)) z hz
  have hBnorm : ‖B‖ < M + ε := by
    have hbase := norm_coupledOp_scalarBlockDiagonal_le A d (le_max_right M₀ ‖A‖)
      (fun i ↦ (hM₀ _ (hVU (hd i))).trans (le_max_left _ _))
    linarith [norm_le_norm_sub_add B (coupledOp A (scalarBlockDiagonal d) 0 0)]
  have hres (z : ℂ) (hz : z ∈ spectrum ℂ B) : z ∉ P ∪ Uᶜ := by
    intro h
    refine hBσ z ⟨h, ?_⟩ hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hz).trans hBnorm.le
  refine ⟨n, d, B, G, fun i ↦ hVU (hd i), hBe, ?_, ?_, hG, hGo, hGt, hGB, hGB'⟩
  · exact fun z hz ↦ not_not.mp fun hn ↦ hres z hz (Or.inr hn)
  · apply disjoint_left.mpr
    rintro z hz (hzP | ⟨t, rfl⟩)
    · exact hres z hz (Or.inl hzP)
    · exact hline t hz

end TransitiveOperators
