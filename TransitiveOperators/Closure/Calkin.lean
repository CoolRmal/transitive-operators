module

public import TransitiveOperators.Statement
public import TransitiveOperators.Riesz.Basic
public import TransitiveOperators.Closure.CalkinAlgebra

/-!
# The Calkin algebra and the essential spectrum

`essentialSpectrum A` (defined in `Statement`) is the set of `z` for which `A - z` is not
invertible modulo the compact operators. Here the Calkin algebra `L(X)/K(X)` is built as a
complex Banach algebra, `essentialSpectrum A` is identified with the spectrum of the image of
`A`, and the facts used in Section 11 of the manuscript follow from general Banach algebra theory:
the essential spectrum is compact, it is nonempty when `X` is infinite-dimensional, and a
disconnection of it survives small perturbations of `A`.

The last result, `isClosed_range_of_not_mem_essentialSpectrum`, is analytic. If `B (A - z) = 1 + K`
with `K` compact, then `ker (1 + K)` is finite-dimensional (the identity is compact on it), and
`1 + K` is bounded below on a closed complement `M` of `ker (1 + K)` by a compactness argument.
Hence `A - z` is bounded below on `M`, its image of `M` is closed, and since `M` has finite
codimension the whole range is closed.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The essential spectrum is the spectrum of the image in the Calkin algebra. -/
theorem essentialSpectrum_eq_spectrum_calkinMk (A : X →L[ℂ] X) :
    essentialSpectrum A = spectrum ℂ (calkinMk A) := by
  ext z
  rw [spectrum.mem_iff, IsUnit.sub_iff, ← AlgHom.commutes calkinMk z, ← map_sub,
    isUnit_calkinMk_iff]
  rfl

omit [CompleteSpace X] in
theorem essentialSpectrum_subset_spectrum (A : X →L[ℂ] X) :
    essentialSpectrum A ⊆ spectrum ℂ A := by
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact AlgHom.spectrum_apply_subset calkinMk A

theorem isCompact_essentialSpectrum (A : X →L[ℂ] X) : IsCompact (essentialSpectrum A) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact spectrum.isCompact ℂ _

theorem essentialSpectrum_nonempty (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X) :
    (essentialSpectrum A).Nonempty := by
  have := nontrivial_calkinAlgebra hX
  rw [essentialSpectrum_eq_spectrum_calkinMk]
  exact spectrum.nonempty _

/-- Compact perturbations do not change the essential spectrum. -/
theorem essentialSpectrum_add_of_isCompactOperator (A : X →L[ℂ] X) {K : X →L[ℂ] X}
    (hK : IsCompactOperator K) : essentialSpectrum (A + K) = essentialSpectrum A := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, essentialSpectrum_eq_spectrum_calkinMk, map_add,
    calkinMk_eq_zero_iff.mpr hK, add_zero]

/-- A disconnection of the essential spectrum survives small perturbations. -/
theorem eventually_not_isPreconnected_essentialSpectrum {A : X →L[ℂ] X}
    (hA : ¬ IsPreconnected (essentialSpectrum A)) :
    ∀ᶠ B in 𝓝 A, ¬ IsPreconnected (essentialSpectrum B) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hA
  filter_upwards [continuous_calkinMk.continuousAt.eventually
    (eventually_not_isPreconnected_spectrum hA)] with B hB
  rwa [essentialSpectrum_eq_spectrum_calkinMk]

omit [CompleteSpace X] in
/-- If `K` is compact, then `1 + K` is bounded below on every closed subspace on which it is
injective. -/
theorem exists_norm_le_mul_norm_add_of_isCompactOperator {K : X →L[ℂ] X}
    (hK : IsCompactOperator K) {M : Submodule ℂ X} (hM : IsClosed (M : Set X))
    (hinj : ∀ x ∈ M, x + K x = 0 → x = 0) :
    ∃ C : NNReal, ∀ x ∈ M, ‖x‖ ≤ C * ‖x + K x‖ := by
  by_contra! h
  have hu : ∀ n : ℕ, ∃ u ∈ M, ‖u‖ = 1 ∧ ‖u + K u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hxM, hx⟩ := h (n + 1)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hxM, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hxpos.ne']
    · rw [map_smul, ← smul_add, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_lt_iff₀ hxpos]
      push_cast at hx
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      linarith
  choose u huM hu1 hu using hu
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact (f := (K : X →ₗ[ℂ] X)) 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hC.tendsto_subseq (x := fun n => K (u n))
    fun n => hKC ⟨u n, by simp [hu1], rfl⟩
  have h0 : Tendsto (fun n => u n + K (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hu n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => u (φ n)) atTop (𝓝 (-y)) := by
    have := (h0.comp hφ.tendsto_atTop).sub hy
    simpa [Function.comp_def] using this
  have hyM : -y ∈ M := hM.mem_of_tendsto hlim (Eventually.of_forall fun n => huM _)
  have hy1 : ‖-y‖ = 1 := by
    have := hlim.norm
    simp only [hu1] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hy0 : -y + K (-y) = 0 := by
    have := hlim.add ((K.continuous.tendsto _).comp hlim)
    exact tendsto_nhds_unique this (h0.comp hφ.tendsto_atTop)
  rw [hinj _ hyM hy0, norm_zero] at hy1
  exact zero_ne_one hy1

/-- An operator with a left inverse modulo the compact operators has closed range. -/
theorem isClosed_range_of_isCompactOperator_mul_sub_one {T B : X →L[ℂ] X}
    (h : IsCompactOperator (B * T - 1 : X →L[ℂ] X)) : IsClosed (T.range : Set X) := by
  set K : X →L[ℂ] X := B * T - 1
  have hBT : ∀ x, B (T x) = x + K x := fun x => by simp [K]
  set N : Submodule ℂ X := LinearMap.ker ((K + 1 : X →L[ℂ] X) : X →ₗ[ℂ] X) with hNdef
  have hmemN : ∀ x, x ∈ N ↔ x + K x = 0 := fun x => by
    rw [hNdef, LinearMap.mem_ker]
    simp [add_comm]
  have hNK : ∀ x ∈ N, (K : X →ₗ[ℂ] X) x ∈ N := fun x hx => by
    rw [hmemN] at hx ⊢
    have : K x = -x := eq_neg_of_add_eq_zero_right hx
    simp [this]
  have hNclosed : IsClosed (N : Set X) := (K + 1).isClosed_ker
  have hNfin : FiniteDimensional ℂ N := by
    have hres := h.restrict hNK hNclosed
    apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
    have : (id : N → N) = -⇑((K : X →ₗ[ℂ] X).restrict hNK) := by
      funext x
      apply Subtype.ext
      have := (hmemN x).mp x.2
      simp only [id, Pi.neg_apply, Submodule.coe_neg, LinearMap.coe_restrict_apply,
        ContinuousLinearMap.coe_coe]
      exact eq_neg_of_add_eq_zero_left this
    rw [this]
    exact hres.neg
  obtain ⟨M, hMclosed, hNM⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional N).exists_isClosed_isCompl
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_add_of_isCompactOperator h hMclosed
    fun x hxM hx => by
      have hxN : x ∈ N := (hmemN x).mpr hx
      exact (Submodule.disjoint_def.mp hNM.disjoint) x hxN hxM
  have hMcofg : M.CoFG := (Module.Finite.iff_fg.mp hNfin).cofg_of_isCompl hNM
  have hTM : AntilipschitzWith (C * ‖B‖₊) (T.comp M.subtypeL) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_
    calc ‖x‖ = ‖(x : X)‖ := rfl
      _ ≤ C * ‖(x : X) + K x‖ := hC x x.2
      _ = C * ‖B (T x)‖ := by rw [hBT]
      _ ≤ C * (‖B‖ * ‖T x‖) := by gcongr; exact B.le_opNorm _
      _ = (C * ‖B‖₊ : NNReal) * ‖T.comp M.subtypeL x‖ := by simp [mul_assoc]
  have : CompleteSpace M := hMclosed.completeSpace_coe
  have hclosed : IsClosed (M.map (T : X →ₗ[ℂ] X) : Set X) := by
    have := hTM.isClosed_range (T.comp M.subtypeL).uniformContinuous
    convert this using 1
    ext y
    simp
  exact LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient hclosed

/-- If `B` is invertible modulo the compact operators, then `B` has closed range. -/
theorem isClosed_range_of_not_mem_essentialSpectrum {A : X →L[ℂ] X} {z : ℂ}
    (hz : z ∉ essentialSpectrum A) :
    IsClosed ((A - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) := by
  simp only [essentialSpectrum, Set.mem_ofPred_eq, not_not] at hz
  obtain ⟨B, -, hB⟩ := hz
  exact isClosed_range_of_isCompactOperator_mul_sub_one hB

end TransitiveOperators
