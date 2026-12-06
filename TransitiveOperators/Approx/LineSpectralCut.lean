module

public import TransitiveOperators.Approx.PoissonApproximation
public import TransitiveOperators.Approx.SpectralFeedback
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Removing a line from the spectrum by scalar-block extension

A small compactly supported correction to the spectral pencil on an affine real line
can be implemented by coupling to scalar diagonal blocks near the support.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- An invertible pencil corrected by a continuous small function on a line gives an
actual operator whose spectrum avoids the line after extension by scalar blocks.
The labels remain near points where the correction is supported. -/
theorem exists_scalarBlock_extension_avoiding_line
    (A : H →L[ℂ] H) (o v : ℂ) (hv : ‖v‖ = 1) (U : Set ℂ) (d₀ : ℂ)
    (hd₀ : d₀ ∈ U) (hd₀' : ∀ t : ℝ, d₀ ≠ o + v * (t : ℂ))
    {a b l r M ε η : ℝ} (hab : a < b) (hε : 0 < ε) (hη : 0 < η)
    (hA : ‖A‖ ≤ M) (hU : ∀ z ∈ U, ‖z‖ ≤ M)
    (hlarge : ∀ t ∉ Icc l r, M + ε ≤ ‖o + v * (t : ℂ)‖)
    (f : ℝ → H →L[ℂ] H) (hf : UniformContinuous f)
    (hf0 : ∀ t ∉ Ioc a b, f t = 0)
    (hfU : ∀ t, f t ≠ 0 → ∀ e : ℂ, ‖e‖ < η → o + v * ((t : ℂ) + e) ∈ U)
    {γ : ℝ} (hγ : ∀ t, ‖f t‖ ≤ γ) (hsmall : (b - a) * γ / Real.pi < ε ^ 2)
    (hinv : ∀ t ∈ Icc l r, IsUnit (A - algebraMap ℂ (H →L[ℂ] H) (o + v * (t : ℂ)) - f t)) :
    ∃ (n : ℕ) (d : Fin n ⊕ Fin n → ℂ)
      (B : WithLp 2 (H × PiLp 2 (fun _ : Fin n ⊕ Fin n ↦ H)) →L[ℂ]
        WithLp 2 (H × PiLp 2 (fun _ : Fin n ⊕ Fin n ↦ H))),
      (∀ i, d i ∈ U) ∧
      ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε ∧
      (∀ t : ℝ, o + v * (t : ℂ) ∉ spectrum ℂ B) ∧
      ∀ F : Submodule ℂ H, (∀ x ∈ F, A x ∈ F) →
        (∀ t x, x ∈ F → f t x ∈ F) →
        ∀ x, x.fst ∈ F → (∀ i, x.snd i ∈ F) →
          (B x).fst ∈ F ∧ ∀ i, (B x).snd i ∈ F := by
  classical
  let P (t : ℝ) := A - algebraMap ℂ (H →L[ℂ] H) (o + v * (t : ℂ)) - f t
  have hPc : Continuous P := by
    unfold P
    have h₁ : Continuous (algebraMap ℂ (H →L[ℂ] H)) := continuous_algebraMap _ _
    exact (continuous_const.sub (h₁.comp (by fun_prop))).sub hf.continuous
  have hP : P '' Icc l r ⊆ {Y | IsUnit Y} := image_subset_iff.mpr hinv
  obtain ⟨δ, hδ, hδP⟩ := (isCompact_Icc.image hPc).exists_thickening_subset_open Units.isOpen hP
  obtain ⟨n, s, c, w, _, hc, hch, _, _, hmass, happrox⟩ :=
    exists_uniform_linePoisson_rational_approximation (l := l) (r := r) f hf hab hf0 hγ hη hδ
  let j : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  let d' := linePoissonPole s c
  let C' := linePoissonResidue s w f
  let C (i : Fin n ⊕ Fin n) := v • C' i
  let d (i : Fin n ⊕ Fin n) := if f (s (j i)) = 0 then d₀ else o + v * d' i
  have hv₀ : v ≠ 0 := fun hz ↦ by simp [hz] at hv
  have hn₀ (i : Fin n ⊕ Fin n) (h : f (s (j i)) = 0) : C' i = 0 := by
    cases i <;> simp_all [C', j, linePoissonResidue]
  have hd' (i : Fin n ⊕ Fin n) :
      ∃ e : ℂ, d' i = (s (j i) : ℂ) + e ∧ ‖e‖ = c⁻¹ := by
    rcases i with i | i
    · refine ⟨-((c⁻¹ : ℝ) * Complex.I), ?_, ?_⟩
      · simp [d', j, linePoissonPole, sub_eq_add_neg]
      · simp [Complex.norm_real, hc.le]
    · exact ⟨(c⁻¹ : ℝ) * Complex.I, rfl, by simp [Complex.norm_real, hc.le]⟩
  have hd (i : Fin n ⊕ Fin n) : d i ∈ U := by
    by_cases hi : f (s (j i)) = 0
    · simpa [d, hi] using hd₀
    · obtain ⟨e, he, he'⟩ := hd' i
      rw [show d i = o + v * d' i from ite_eq_right hi, he]
      exact hfU _ hi _ (he' ▸ hch)
  have hdne (t : ℝ) (i : Fin n ⊕ Fin n) : d i ≠ o + v * (t : ℂ) := by
    by_cases hi : f (s (j i)) = 0
    · simpa [d, hi] using hd₀' t
    · rw [show d i = o + v * d' i from ite_eq_right hi, ne_eq, add_right_inj, mul_right_inj' hv₀]
      intro he
      have him := congrArg Complex.im he
      cases i <;> simp [d', linePoissonPole, hc.ne'] at him
  have hsum (t : ℝ) :
      ∑ i, (d i - (o + v * (t : ℂ)))⁻¹ • C i =
        ∑ i, (d' i - (t : ℂ))⁻¹ • C' i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : f (s (j i)) = 0
    · simp [C, hn₀ i hi]
    · have he : d i - (o + v * (t : ℂ)) = v * (d' i - (t : ℂ)) := by
        rw [show d i = o + v * d' i from ite_eq_right hi]
        ring
      rw [he, mul_inv_rev, show C i = v • C' i from rfl, smul_smul,
        mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  have hsumNorm : ∑ i, ‖C i‖ = ∑ i, ‖C' i‖ := by simp [C, norm_smul, hv]
  obtain ⟨B, hB, hBσ, hBblk⟩ := exists_operator_rational_feedback A d C
  have hBB : ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε := by
    apply hB.trans_lt
    rw [hsumNorm]
    exact (Real.sqrt_lt' hε).mpr (hmass.trans_lt hsmall)
  refine ⟨n, d, B, hd, hBB, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Icc l r
    · apply (hBσ _ (hdne t)).mpr
      apply hδP
      refine Metric.mem_thickening_iff.mpr ⟨P t, ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm, hsum]
      change ‖(A - algebraMap ℂ (H →L[ℂ] H) (o + v * (t : ℂ)) - _) - P t‖ < δ
      rw [show P t = A - algebraMap ℂ (H →L[ℂ] H) (o + v * (t : ℂ)) - f t from rfl]
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact happrox t ht
    · intro hz
      have hBnorm : ‖B‖ < M + ε := by
        have hbase := norm_coupledOp_scalarBlockDiagonal_le A d hA (fun i ↦ hU _ (hd i))
        linarith [norm_le_norm_sub_add B (coupledOp A (scalarBlockDiagonal d) 0 0)]
      exact (hlarge t ht).not_gt ((spectrum.norm_le_norm_of_mem hz).trans_lt hBnorm)
  · intro F hAF hfF x hx hxs
    apply hBblk F hAF ?_ x hx hxs
    intro i y hy
    apply F.smul_mem
    rcases i with i | i
    all_goals
      change (_ : ℂ) • f (s i) y ∈ F
      exact F.smul_mem _ (hfF _ _ hy)

end TransitiveOperators
