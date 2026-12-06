module

public import TransitiveOperators.Closure.Calkin

/-!
# Left and right essential spectra

For a bounded operator `T` on a complex Hilbert space `H` we define

* the *left essential spectrum* `σₗₑ(T)`: the points `z` such that `‖(T - z) eₙ‖ → 0` along some
  orthonormal sequence `(eₙ)`;
* the *right essential spectrum* `σᵣₑ(T)`: the points `z` such that `‖(T† - conj z) eₙ‖ → 0`
  along some orthonormal sequence, so that `σᵣₑ(T) = conj σₗₑ(T†)`.

Off `σₗₑ(T)` the operator `T - z` has closed range and a finite-dimensional kernel, off `σᵣₑ(T)`
it has closed range and a finite-dimensional cokernel. This file contains leaf E8' of the plan
for the theorems of Apostol–Foiaş–Voiculescu and Apostol–Herrero, and the facts about these
spectra that the three-block splitting (`Approx/Splitting.lean`) needs.

## Main results

* `mem_leftEssentialSpectrum_iff`: `z ∈ σₗₑ(T)` iff for every `ε > 0` and every
  finite-dimensional subspace `F` some unit vector `x ⊥ F` has `‖(T - z) x‖ < ε`.
* `isClosed_leftEssentialSpectrum`, `isClosed_rightEssentialSpectrum`.
* `leftEssentialSpectrum_subset_essentialSpectrum`,
  `rightEssentialSpectrum_subset_essentialSpectrum`, and `essentialSpectrum_eq_union`:
  `σₑ(T) = σₗₑ(T) ∪ σᵣₑ(T)`.
* `essentialSpectrum_subset_leftEssentialSpectrum`,
  `essentialSpectrum_subset_rightEssentialSpectrum` (leaf E8'): if `T` has index zero at its
  semi-Fredholm points, then `σₑ(T) ⊆ σₗₑ(T)` and `σₑ(T) ⊆ σᵣₑ(T)`, so that
  `σₗₑ(T) = σᵣₑ(T) = σₑ(T)` (`leftEssentialSpectrum_eq_essentialSpectrum`,
  `rightEssentialSpectrum_eq_essentialSpectrum`).
* `frontier_essentialSpectrum_subset_leftEssentialSpectrum`,
  `frontier_essentialSpectrum_subset_rightEssentialSpectrum`: `∂σₑ(T) ⊆ σₗₑ(T) ∩ σᵣₑ(T)` for
  every `T`. Hence on an infinite-dimensional space `σₗₑ(T)` and `σᵣₑ(T)` are nonempty
  (`leftEssentialSpectrum_nonempty`, `rightEssentialSpectrum_nonempty`); for a quasinilpotent
  `T` both contain `0`.

General facts proved on the way: `exists_seq_of_forall_exists` (dependent choice along `ℕ`),
`tendsto_norm_apply_of_isCompactOperator` and `tendsto_norm_adjoint_apply_of_isCompactOperator`
(compact operators and their adjoints map orthonormal sequences to null sequences),
`isClosed_range_of_isClosed_range_adjoint` (closed range theorem), `exists_pseudoInverse`,
`exists_leftInverse_modCompact`, `exists_rightInverse_modCompact` and
`exists_isCompactOperator_of_fredholm` (easy half of Atkinson's theorem), and
`mul_ne_one_of_mem_frontier_spectrum` (no one-sided inverses at boundary points of the spectrum
in a complex Banach algebra).

## Proof outline

* Characterization. If `‖A eₙ‖ → 0` and `F` is finite-dimensional, then `P_F eₙ → 0` because the
  orthogonal projection `P_F` is compact, and `eₙ - P_F eₙ`, normalized, is the required unit
  vector for large `n`. Conversely, choose `e₀, e₁, …` recursively, `eₙ` a unit vector orthogonal
  to `e₀, …, eₙ₋₁` with `‖A eₙ‖ < 1/(n+1)`.
* If `z ∉ σₗₑ(T)`, the characterization gives a finite-dimensional `F` and a constant `C` with
  `‖x‖ ≤ C ‖(T - z) x‖` on `Fᗮ`. Then `T - z` maps `Fᗮ` onto a closed subspace of finite
  codimension in its range, so the range is closed; and `P_F` is injective on the kernel. If
  `z ∉ σᵣₑ(T)`, the same holds for `(T - z)†`; the closed range theorem gives closed range for
  `T - z`, with cokernel `≅ (ran (T - z))ᗮ = ker (T - z)†`.
* At a semi-Fredholm point `z`, index zero turns a finite-dimensional kernel into a
  finite-dimensional cokernel and conversely (`Module.rank` arithmetic); then `T - z` is
  invertible modulo the compact operators by the easy half of Atkinson's theorem.
* Boundary. Off `σₗₑ(T)` the image of `T - z` in the Calkin algebra (a Banach algebra,
  `Closure/CalkinAlgebra.lean`) is left invertible, off `σᵣₑ(T)` it is right invertible. At a
  boundary point of the spectrum neither can happen: if `b (a - z) = 1` and `w` is a nearby
  resolvent point, then `b (a - w) = 1 - (w - z) b` is invertible by a Neumann series, hence so
  is `b`, and `a - z = b⁻¹` would be invertible.
-/

@[expose] public section

noncomputable section

open Filter Topology ComplexConjugate
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Defs

/-- The *left essential spectrum* of `T`: the points `z` for which some orthonormal sequence
`e` satisfies `‖(T - z) eₙ‖ → 0`. -/
def leftEssentialSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ e : ℕ → H, Orthonormal ℂ e ∧
    Tendsto (fun n => ‖(T - algebraMap ℂ (H →L[ℂ] H) z) (e n)‖) atTop (𝓝 0)}

variable [CompleteSpace H]

/-- The *right essential spectrum* of `T`: the points `z` for which some orthonormal sequence
`e` satisfies `‖(T† - conj z) eₙ‖ → 0`. -/
def rightEssentialSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ e : ℕ → H, Orthonormal ℂ e ∧
    Tendsto (fun n => ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (conj z)) (e n)‖)
      atTop (𝓝 0)}

/-- `z ∈ σᵣₑ(T)` iff `conj z ∈ σₗₑ(T†)` (this is the definition). -/
theorem mem_rightEssentialSpectrum_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ rightEssentialSpectrum T ↔
      conj z ∈ leftEssentialSpectrum (ContinuousLinearMap.adjoint T) :=
  Iff.rfl

/-- The right essential spectrum is the complex conjugate of the left essential spectrum of the
adjoint. -/
theorem rightEssentialSpectrum_eq_image (T : H →L[ℂ] H) :
    rightEssentialSpectrum T = conj '' leftEssentialSpectrum (ContinuousLinearMap.adjoint T) := by
  ext z
  rw [mem_rightEssentialSpectrum_iff]
  constructor
  · intro h
    exact ⟨conj z, h, Complex.conj_conj z⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [Complex.conj_conj]

end Defs

section Sequences

/-- Dependent choice along `ℕ`: if every finite sequence `prev : Fin n → α` has an admissible
successor, there is a sequence each of whose terms is an admissible successor of the preceding
terms. -/
theorem exists_seq_of_forall_exists {α : Type*} {R : ∀ n : ℕ, (Fin n → α) → α → Prop}
    (h : ∀ n prev, ∃ x, R n prev x) : ∃ g : ℕ → α, ∀ n, R n (fun i => g i) (g n) := by
  choose c hc using h
  refine ⟨fun n => Nat.strongRec (motive := fun _ => α) (fun n prev => c n fun i => prev i i.2) n,
    fun n => ?_⟩
  dsimp only
  rw [Nat.strongRec_eq]
  exact hc _ _

/-- An orthonormal sequence tends weakly to zero: `⟪y, eₙ⟫ → 0` for every `y`, by Bessel's
inequality. -/
theorem tendsto_inner_of_orthonormal {e : ℕ → H} (he : Orthonormal ℂ e) (y : H) :
    Tendsto (fun n => ⟪y, e n⟫_ℂ) atTop (𝓝 0) := by
  have h := (he.inner_products_summable y).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Function.comp_def, Real.sqrt_zero] at h2
  exact h2.congr fun n => by rw [Real.sqrt_sq (norm_nonneg _), norm_inner_symm]

/-- The orthogonal projection onto a finite-dimensional subspace is a compact operator. -/
theorem isCompactOperator_starProjection (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    IsCompactOperator F.starProjection :=
  (isCompactOperator_of_locallyCompactSpace_dom F.orthogonalProjectionOnto).clm_comp F.subtypeL

variable [CompleteSpace H]

/-- A compact operator maps orthonormal sequences to null sequences. -/
theorem tendsto_norm_apply_of_isCompactOperator {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    {e : ℕ → H} (he : Orthonormal ℂ e) : Tendsto (fun n => ‖K (e n)‖) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact (f := (K : H →ₗ[ℂ] H)) 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hC.tendsto_subseq (x := fun n => K (e (ns n)))
    fun n => hKC ⟨e (ns n), by simp [he.norm_eq_one], rfl⟩
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun n => ⟪y, K (e (ns (φ n)))⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
    tendsto_const_nhds.inner hy
  have h2 : Tendsto (fun n => ⟪y, K (e (ns (φ n)))⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (tendsto_inner_of_orthonormal he _).comp (hns.comp hφ.tendsto_atTop)
  have hy0 : y = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique h1 h2)
  subst hy0
  simpa using hy.norm

end Sequences

section Characterization

variable [CompleteSpace H]

/-- Some orthonormal sequence `e` has `‖A eₙ‖ → 0` exactly when, for every `ε > 0` and every
finite-dimensional subspace `F`, some unit vector `x ⊥ F` has `‖A x‖ < ε`. -/
theorem exists_orthonormal_tendsto_iff (A : H →L[ℂ] H) :
    (∃ e : ℕ → H, Orthonormal ℂ e ∧ Tendsto (fun n => ‖A (e n)‖) atTop (𝓝 0)) ↔
      ∀ ε > 0, ∀ F : Submodule ℂ H, FiniteDimensional ℂ F →
        ∃ x ∈ Fᗮ, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
  constructor
  · rintro ⟨e, he, hAe⟩ ε hε F hF
    set P := F.starProjection
    have hP : Tendsto (fun n => ‖P (e n)‖) atTop (𝓝 0) :=
      tendsto_norm_apply_of_isCompactOperator (isCompactOperator_starProjection F) he
    have h1 : ∀ᶠ n in atTop, ‖P (e n)‖ < 1 / 2 := hP.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n in atTop, ‖A (e n)‖ + ‖A‖ * ‖P (e n)‖ < ε / 2 := by
      have : Tendsto (fun n => ‖A (e n)‖ + ‖A‖ * ‖P (e n)‖) atTop (𝓝 0) := by
        simpa using hAe.add (hP.const_mul ‖A‖)
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    set y := e n - P (e n)
    have hyF : y ∈ Fᗮ := F.sub_starProjection_mem_orthogonal (e n)
    have hy : 1 / 2 < ‖y‖ := by
      have := norm_sub_norm_le (e n) (P (e n))
      rw [he.norm_eq_one] at this
      linarith
    have hAy : ‖A y‖ < ε / 2 := by
      calc ‖A y‖ = ‖A (e n) - A (P (e n))‖ := by rw [map_sub]
        _ ≤ ‖A (e n)‖ + ‖A (P (e n))‖ := norm_sub_le _ _
        _ ≤ ‖A (e n)‖ + ‖A‖ * ‖P (e n)‖ := by gcongr; exact A.le_opNorm _
        _ < ε / 2 := hn2
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      norm_num at hy
    refine ⟨(‖y‖⁻¹ : ℂ) • y, Fᗮ.smul_mem _ hyF, norm_smul_inv_norm hy0, ?_⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_lt_iff₀ hypos]
    nlinarith
  · intro h
    obtain ⟨e, he⟩ := exists_seq_of_forall_exists (R := fun n (prev : Fin n → H) x =>
      ‖x‖ = 1 ∧ ‖A x‖ < 1 / ((n : ℝ) + 1) ∧ ∀ i, ⟪prev i, x⟫_ℂ = 0) fun n prev => by
        obtain ⟨x, hxF, hx1, hAx⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
          (Submodule.span ℂ (Set.range prev))
          (FiniteDimensional.span_of_finite ℂ (Set.finite_range prev))
        exact ⟨x, hx1, hAx, fun i =>
          Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
            hxF⟩
    refine ⟨e, ⟨fun n => (he n).1, fun m n hmn => ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne hmn with h | h
      · exact (he n).2.2 ⟨m, h⟩
      · rw [inner_eq_zero_symm]
        exact (he m).2.2 ⟨n, h⟩
    · exact squeeze_zero (fun n => norm_nonneg _) (fun n => (he n).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat

/-- `z ∈ σₗₑ(T)` iff for every `ε > 0` and every finite-dimensional subspace `F` some unit vector
`x ⊥ F` has `‖(T - z) x‖ < ε`. -/
theorem mem_leftEssentialSpectrum_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ leftEssentialSpectrum T ↔ ∀ ε > 0, ∀ F : Submodule ℂ H, FiniteDimensional ℂ F →
      ∃ x ∈ Fᗮ, ‖x‖ = 1 ∧ ‖(T - algebraMap ℂ (H →L[ℂ] H) z) x‖ < ε :=
  exists_orthonormal_tendsto_iff _

end Characterization

section Basic

variable [CompleteSpace H]

/-- `(T - z)† = T† - conj z`. -/
theorem adjoint_sub_algebraMap (T : H →L[ℂ] H) (z : ℂ) :
    ContinuousLinearMap.adjoint (T - algebraMap ℂ (H →L[ℂ] H) z) =
      ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (conj z) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_sub,
    ← algebraMap_star_comm]
  rfl

/-- The left essential spectrum is closed. -/
theorem isClosed_leftEssentialSpectrum (T : H →L[ℂ] H) : IsClosed (leftEssentialSpectrum T) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  rw [mem_leftEssentialSpectrum_iff]
  intro ε hε F hF
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  obtain ⟨x, hxF, hx1, hx⟩ := mem_leftEssentialSpectrum_iff.mp hw (ε / 2) (by positivity) F hF
  refine ⟨x, hxF, hx1, ?_⟩
  have h : (T - algebraMap ℂ (H →L[ℂ] H) z) x =
      (T - algebraMap ℂ (H →L[ℂ] H) w) x + (w - z) • x := by
    simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_smul]
    abel
  have hwz : ‖(w - z) • x‖ < ε / 2 := by
    rw [norm_smul, hx1, mul_one, ← dist_eq_norm, dist_comm]
    exact hzw
  calc ‖(T - algebraMap ℂ (H →L[ℂ] H) z) x‖
      ≤ ‖(T - algebraMap ℂ (H →L[ℂ] H) w) x‖ + ‖(w - z) • x‖ := by rw [h]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx hwz
    _ = ε := add_halves ε

/-- The right essential spectrum is closed. -/
theorem isClosed_rightEssentialSpectrum (T : H →L[ℂ] H) :
    IsClosed (rightEssentialSpectrum T) :=
  (isClosed_leftEssentialSpectrum (ContinuousLinearMap.adjoint T)).preimage
    Complex.continuous_conj

/-- The left essential spectrum is contained in the essential spectrum: if `B (T - z) - 1` is
compact, it maps an orthonormal sequence to a null sequence, so `‖(T - z) eₙ‖` stays away
from `0`. -/
theorem leftEssentialSpectrum_subset_essentialSpectrum (T : H →L[ℂ] H) :
    leftEssentialSpectrum T ⊆ essentialSpectrum T := by
  rintro z ⟨e, he, hTe⟩ ⟨B, -, hB⟩
  set A := T - algebraMap ℂ (H →L[ℂ] H) z
  have hK := tendsto_norm_apply_of_isCompactOperator hB he
  have hbound : ∀ n, (1 : ℝ) ≤ ‖B‖ * ‖A (e n)‖ + ‖(B * A - 1) (e n)‖ := by
    intro n
    have h : e n = B (A (e n)) - (B * A - 1) (e n) := by simp
    calc (1 : ℝ) = ‖e n‖ := (he.norm_eq_one n).symm
      _ = ‖B (A (e n)) - (B * A - 1) (e n)‖ := congrArg norm h
      _ ≤ ‖B (A (e n))‖ + ‖(B * A - 1) (e n)‖ := norm_sub_le _ _
      _ ≤ ‖B‖ * ‖A (e n)‖ + ‖(B * A - 1) (e n)‖ := by gcongr; exact B.le_opNorm _
  have hlim : Tendsto (fun n => ‖B‖ * ‖A (e n)‖ + ‖(B * A - 1) (e n)‖) atTop (𝓝 0) := by
    simpa using (hTe.const_mul ‖B‖).add hK
  have := ge_of_tendsto hlim (Eventually.of_forall hbound)
  norm_num at this

/-- The adjoint of a compact operator also maps orthonormal sequences to null sequences:
`‖K† eₙ‖² ≤ ‖K K† eₙ‖` and `K K†` is compact. -/
theorem tendsto_norm_adjoint_apply_of_isCompactOperator {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) {e : ℕ → H} (he : Orthonormal ℂ e) :
    Tendsto (fun n => ‖ContinuousLinearMap.adjoint K (e n)‖) atTop (𝓝 0) := by
  have hKK : IsCompactOperator (K ∘L ContinuousLinearMap.adjoint K) :=
    hK.comp_clm (ContinuousLinearMap.adjoint K)
  have h1 := tendsto_norm_apply_of_isCompactOperator hKK he
  have h2 : ∀ n, ‖ContinuousLinearMap.adjoint K (e n)‖ ≤
      Real.sqrt ‖(K ∘L ContinuousLinearMap.adjoint K) (e n)‖ := by
    intro n
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    calc ‖ContinuousLinearMap.adjoint K (e n)‖ ^ 2
        = RCLike.re ⟪ContinuousLinearMap.adjoint K (e n),
            ContinuousLinearMap.adjoint K (e n)⟫_ℂ := (inner_self_eq_norm_sq _).symm
      _ = RCLike.re ⟪(K ∘L ContinuousLinearMap.adjoint K) (e n), e n⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
          rfl
      _ ≤ ‖(K ∘L ContinuousLinearMap.adjoint K) (e n)‖ * ‖e n‖ := re_inner_le_norm _ _
      _ = ‖(K ∘L ContinuousLinearMap.adjoint K) (e n)‖ := by rw [he.norm_eq_one, mul_one]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Function.comp_def, Real.sqrt_zero] at h3
  exact squeeze_zero (fun n => norm_nonneg _) h2 h3

/-- The right essential spectrum is contained in the essential spectrum. -/
theorem rightEssentialSpectrum_subset_essentialSpectrum (T : H →L[ℂ] H) :
    rightEssentialSpectrum T ⊆ essentialSpectrum T := by
  rintro z ⟨e, he, hTe⟩ ⟨B, hB, -⟩
  set A := T - algebraMap ℂ (H →L[ℂ] H) z
  rw [← adjoint_sub_algebraMap] at hTe
  set K := A * B - 1
  have hK := tendsto_norm_adjoint_apply_of_isCompactOperator hB he
  have hK' : ContinuousLinearMap.adjoint K =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A - 1 := by
    simp only [K, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul, star_one]
  have hbound : ∀ n, (1 : ℝ) ≤ ‖ContinuousLinearMap.adjoint B‖ *
      ‖ContinuousLinearMap.adjoint A (e n)‖ + ‖ContinuousLinearMap.adjoint K (e n)‖ := by
    intro n
    have h : e n = ContinuousLinearMap.adjoint B (ContinuousLinearMap.adjoint A (e n)) -
        ContinuousLinearMap.adjoint K (e n) := by
      rw [hK']
      simp
    calc (1 : ℝ) = ‖e n‖ := (he.norm_eq_one n).symm
      _ = _ := congrArg norm h
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact (ContinuousLinearMap.adjoint B).le_opNorm _
  have hlim : Tendsto (fun n => ‖ContinuousLinearMap.adjoint B‖ *
      ‖ContinuousLinearMap.adjoint A (e n)‖ + ‖ContinuousLinearMap.adjoint K (e n)‖) atTop
      (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hTe.const_mul ‖ContinuousLinearMap.adjoint B‖).add hK
  have := ge_of_tendsto hlim (Eventually.of_forall hbound)
  norm_num at this

end Basic

section Fredholm

variable [CompleteSpace H]

/-- An operator bounded below on a closed subspace maps it onto a closed subspace. -/
theorem isClosed_map_of_bound {A : H →L[ℂ] H} {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    {C : ℝ} (hC : ∀ x ∈ M, ‖x‖ ≤ C * ‖A x‖) : IsClosed (M.map (A : H →ₗ[ℂ] H) : Set H) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have hAM : AntilipschitzWith C.toNNReal (A.comp M.subtypeL) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_
    calc ‖x‖ = ‖(x : H)‖ := rfl
      _ ≤ C * ‖A x‖ := hC x x.2
      _ ≤ C.toNNReal * ‖A x‖ := by gcongr; exact Real.le_coe_toNNReal C
      _ = C.toNNReal * ‖A.comp M.subtypeL x‖ := rfl
  have := hAM.isClosed_range (A.comp M.subtypeL).uniformContinuous
  convert this using 1
  ext y
  simp

/-- An operator bounded below on the orthogonal complement of a finite-dimensional subspace has
closed range. -/
theorem isClosed_range_of_bound_orthogonal {A : H →L[ℂ] H} {F : Submodule ℂ H}
    [FiniteDimensional ℂ F] {C : ℝ} (hC : ∀ x ∈ Fᗮ, ‖x‖ ≤ C * ‖A x‖) :
    IsClosed (A.range : Set H) := by
  have hcl := isClosed_map_of_bound (Submodule.isClosed_orthogonal F) hC
  have : Fᗮ.CoFG :=
    (Module.Finite.iff_fg.mp (inferInstance : FiniteDimensional ℂ F)).cofg_of_isCompl
      F.isCompl_orthogonal
  exact LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient hcl

omit [CompleteSpace H] in
/-- An operator bounded below on the orthogonal complement of a finite-dimensional subspace `F`
has a finite-dimensional kernel: the projection onto `F` is injective on it. -/
theorem finiteDimensional_ker_of_bound_orthogonal {A : H →L[ℂ] H} {F : Submodule ℂ H}
    [FiniteDimensional ℂ F] {C : ℝ} (hC : ∀ x ∈ Fᗮ, ‖x‖ ≤ C * ‖A x‖) :
    FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) := by
  refine FiniteDimensional.of_injective
    ((F.orthogonalProjectionOnto : H →ₗ[ℂ] F).domRestrict (LinearMap.ker (A : H →ₗ[ℂ] H))) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hxF : (x : H) ∈ Fᗮ := by
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact hx
  have hAx : A x = 0 := x.2
  have := hC x hxF
  rw [hAx, norm_zero, mul_zero] at this
  exact Subtype.ext (norm_le_zero_iff.mp this)

/-- If no orthonormal sequence is mapped by `A` to a null sequence, then `A` is bounded below on
the orthogonal complement of some finite-dimensional subspace. -/
theorem exists_bound_of_not_exists_orthonormal {A : H →L[ℂ] H}
    (h : ¬ ∃ e : ℕ → H, Orthonormal ℂ e ∧ Tendsto (fun n => ‖A (e n)‖) atTop (𝓝 0)) :
    ∃ F : Submodule ℂ H, FiniteDimensional ℂ F ∧ ∃ C : ℝ, ∀ x ∈ Fᗮ, ‖x‖ ≤ C * ‖A x‖ := by
  rw [exists_orthonormal_tendsto_iff] at h
  push Not at h
  obtain ⟨ε, hε, F, hF, hb⟩ := h
  refine ⟨F, hF, ε⁻¹, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have := hb ((‖x‖⁻¹ : ℂ) • x) (Fᗮ.smul_mem _ hx) (norm_smul_inv_norm hx0)
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      le_inv_mul_iff₀ hxpos] at this
    rw [le_inv_mul_iff₀ hε]
    linarith

/-- **Closed range theorem** (Hilbert space form): if `A†` has closed range, so has `A`. By the
open mapping theorem, `A†` maps some ball onto a neighbourhood of `0` in its range `M`, which
makes `A` bounded below on `M`; and `A` vanishes on `Mᗮ = ker A`. -/
theorem isClosed_range_of_isClosed_range_adjoint {A : H →L[ℂ] H}
    (h : IsClosed ((ContinuousLinearMap.adjoint A).range : Set H)) :
    IsClosed (A.range : Set H) := by
  set M := (ContinuousLinearMap.adjoint A).range with hM
  have : CompleteSpace M := h.completeSpace_coe
  let S : H →L[ℂ] M := (ContinuousLinearMap.adjoint A).codRestrict M
    (fun y => LinearMap.mem_range_self _ y)
  have hS : Function.Surjective S := by
    rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩
  obtain ⟨C, hC, hpre⟩ := S.exists_preimage_norm_le hS
  have hbound : ∀ m ∈ M, ‖m‖ ≤ C * ‖A m‖ := by
    intro m hm
    obtain ⟨y, hy, hyC⟩ := hpre ⟨m, hm⟩
    have hy' : ContinuousLinearMap.adjoint A y = m := congrArg Subtype.val hy
    have hyC' : ‖y‖ ≤ C * ‖m‖ := hyC
    have key : ‖m‖ ^ 2 ≤ C * ‖m‖ * ‖A m‖ := by
      calc ‖m‖ ^ 2 = RCLike.re ⟪m, m⟫_ℂ := (inner_self_eq_norm_sq m).symm
        _ = RCLike.re ⟪ContinuousLinearMap.adjoint A y, m⟫_ℂ := by rw [hy']
        _ = RCLike.re ⟪y, A m⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
        _ ≤ ‖y‖ * ‖A m‖ := re_inner_le_norm y (A m)
        _ ≤ C * ‖m‖ * ‖A m‖ := by gcongr
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
      nlinarith [norm_nonneg (A m)]
  have hrange : A.range = M.map (A : H →ₗ[ℂ] H) := by
    refine le_antisymm ?_ (LinearMap.map_le_range)
    rintro _ ⟨x, rfl⟩
    refine ⟨M.starProjection x, M.starProjection_apply_mem x, ?_⟩
    have hMperp : Mᗮ = LinearMap.ker (A : H →ₗ[ℂ] H) := by
      rw [hM, ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    have hker : x - M.starProjection x ∈ LinearMap.ker (A : H →ₗ[ℂ] H) :=
      hMperp ▸ M.sub_starProjection_mem_orthogonal x
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    exact hker.symm
  rw [hrange]
  exact isClosed_map_of_bound h hbound

omit [CompleteSpace H] in
/-- A bounded operator whose range lies in a finite-dimensional subspace is compact. -/
theorem isCompactOperator_of_forall_mem {K : H →L[ℂ] H} {F : Submodule ℂ H}
    [FiniteDimensional ℂ F] (h : ∀ x, K x ∈ F) : IsCompactOperator K :=
  (isCompactOperator_of_locallyCompactSpace_dom (K.codRestrict F h)).clm_comp F.subtypeL

/-- **Pseudo-inverse of an operator with closed range.** Let `N = ker A` and let `R = ran A` be
closed. The restriction `Nᗮ → R` of `A` is a bounded bijection between Hilbert spaces, hence an
isomorphism; its inverse composed with the orthogonal projection onto `R` is an operator `B` with
`B A = 1 - P_N` and `A B = P_R`, that is, `x - B (A x) ∈ ker A` and `y - A (B y) ∈ (ran A)ᗮ`. -/
theorem exists_pseudoInverse {A : H →L[ℂ] H} (hcl : IsClosed (A.range : Set H)) :
    ∃ B : H →L[ℂ] H, (∀ x, x - B (A x) ∈ LinearMap.ker (A : H →ₗ[ℂ] H)) ∧
      ∀ y, y - A (B y) ∈ A.rangeᗮ := by
  set N := LinearMap.ker (A : H →ₗ[ℂ] H) with hN
  set R := A.range with hR
  have : CompleteSpace R := hcl.completeSpace_coe
  have : CompleteSpace N := (A.isClosed_ker).completeSpace_coe
  have hmemR : ∀ x : Nᗮ, (A.comp Nᗮ.subtypeL) x ∈ R := fun x => LinearMap.mem_range_self _ _
  let A₀ : Nᗮ →L[ℂ] R := (A.comp Nᗮ.subtypeL).codRestrict R hmemR
  have hA₀ : ∀ x : Nᗮ, (A₀ x : H) = A x := fun x => rfl
  have hAP : ∀ x : H, A (Nᗮ.starProjection x) = A x := by
    intro x
    have h1 : Nᗮ.starProjection x = x - N.starProjection x :=
      Submodule.starProjection_orthogonal_val x
    have h2 : A (N.starProjection x) = 0 := N.starProjection_apply_mem x
    rw [h1, map_sub, h2, sub_zero]
  have hinj : A₀.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxN : (x : H) ∈ N := by
      have := congrArg Subtype.val hx
      rw [ContinuousLinearMap.coe_coe, hA₀] at this
      exact this
    exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxN x.2))
  have hsurj : A₀.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    refine ⟨Nᗮ.orthogonalProjectionOnto x, Subtype.ext ?_⟩
    rw [ContinuousLinearMap.coe_coe, hA₀]
    exact hAP x
  let e := ContinuousLinearEquiv.ofBijective A₀ hinj hsurj
  let B : H →L[ℂ] H := Nᗮ.subtypeL.comp ((e.symm : R →L[ℂ] Nᗮ).comp R.orthogonalProjectionOnto)
  have hBA : ∀ x, B (A x) = Nᗮ.starProjection x := by
    intro x
    have h1 : R.orthogonalProjectionOnto (A x) = e (Nᗮ.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr (show A x ∈ R from LinearMap.mem_range_self _ x)]
      exact (hAP x).symm
    change ((e.symm (R.orthogonalProjectionOnto (A x)) : Nᗮ) : H) = _
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hAB : ∀ y, A (B y) = R.starProjection y := by
    intro y
    change (A₀ (e.symm (R.orthogonalProjectionOnto y)) : H) = _
    rw [show A₀ (e.symm (R.orthogonalProjectionOnto y)) =
      e (e.symm (R.orthogonalProjectionOnto y)) from rfl, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨B, fun x => ?_, fun y => ?_⟩
  · rw [hBA, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact N.starProjection_apply_mem x
  · rw [hAB]
    exact R.sub_starProjection_mem_orthogonal y

/-- An operator with closed range and finite-dimensional kernel has a left inverse modulo the
compact operators: for the pseudo-inverse `B`, `B A - 1` maps into `ker A`. -/
theorem exists_leftInverse_modCompact {A : H →L[ℂ] H} (hcl : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H))) :
    ∃ B : H →L[ℂ] H, IsCompactOperator (B * A - 1 : H →L[ℂ] H) := by
  obtain ⟨B, hB, -⟩ := exists_pseudoInverse hcl
  refine ⟨B, isCompactOperator_of_forall_mem (F := LinearMap.ker (A : H →ₗ[ℂ] H)) fun x => ?_⟩
  change B (A x) - x ∈ _
  rw [← neg_sub]
  exact neg_mem (hB x)

/-- An operator with closed range and finite-dimensional cokernel has a right inverse modulo the
compact operators: for the pseudo-inverse `B`, `A B - 1` maps into `(ran A)ᗮ ≅ H ⧸ ran A`. -/
theorem exists_rightInverse_modCompact {A : H →L[ℂ] H} (hcl : IsClosed (A.range : Set H))
    (hcoker : FiniteDimensional ℂ (H ⧸ A.range)) :
    ∃ B : H →L[ℂ] H, IsCompactOperator (A * B - 1 : H →L[ℂ] H) := by
  obtain ⟨B, -, hB⟩ := exists_pseudoInverse hcl
  have : CompleteSpace A.range := hcl.completeSpace_coe
  have : FiniteDimensional ℂ A.rangeᗮ :=
    (Submodule.quotientEquivOfIsCompl _ _ A.range.isCompl_orthogonal).finiteDimensional
  refine ⟨B, isCompactOperator_of_forall_mem (F := A.rangeᗮ) fun y => ?_⟩
  change A (B y) - y ∈ _
  rw [← neg_sub]
  exact neg_mem (hB y)

/-- **Atkinson's theorem, easy half**: an operator with closed range and finite-dimensional
kernel and cokernel is invertible modulo the compact operators. The pseudo-inverse
(`exists_pseudoInverse`) is an inverse of `A` up to the projections onto `ker A` and `(ran A)ᗮ`,
which have finite rank. -/
theorem exists_isCompactOperator_of_fredholm {A : H →L[ℂ] H} (hcl : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)))
    (hcoker : FiniteDimensional ℂ (H ⧸ A.range)) :
    ∃ B : H →L[ℂ] H, IsCompactOperator (A * B - 1 : H →L[ℂ] H) ∧
      IsCompactOperator (B * A - 1 : H →L[ℂ] H) := by
  obtain ⟨B, hB₁, hB₂⟩ := exists_pseudoInverse hcl
  have : CompleteSpace A.range := hcl.completeSpace_coe
  have : FiniteDimensional ℂ A.rangeᗮ :=
    (Submodule.quotientEquivOfIsCompl _ _ A.range.isCompl_orthogonal).finiteDimensional
  refine ⟨B, isCompactOperator_of_forall_mem (F := A.rangeᗮ) fun y => ?_,
    isCompactOperator_of_forall_mem (F := LinearMap.ker (A : H →ₗ[ℂ] H)) fun x => ?_⟩
  · change A (B y) - y ∈ _
    rw [← neg_sub]
    exact neg_mem (hB₂ y)
  · change B (A x) - x ∈ _
    rw [← neg_sub]
    exact neg_mem (hB₁ x)

end Fredholm

section IndexZero

variable [CompleteSpace H]

/-- Off the left essential spectrum, `T - z` has closed range. -/
theorem isClosed_range_sub_of_notMem_leftEssentialSpectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∉ leftEssentialSpectrum T) :
    IsClosed ((T - algebraMap ℂ (H →L[ℂ] H) z).range : Set H) := by
  obtain ⟨F, hF, C, hC⟩ := exists_bound_of_not_exists_orthonormal hz
  exact isClosed_range_of_bound_orthogonal hC

/-- Off the left essential spectrum, `T - z` has a finite-dimensional kernel. -/
theorem finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∉ leftEssentialSpectrum T) :
    FiniteDimensional ℂ
      (LinearMap.ker ((T - algebraMap ℂ (H →L[ℂ] H) z : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  obtain ⟨F, hF, C, hC⟩ := exists_bound_of_not_exists_orthonormal hz
  exact finiteDimensional_ker_of_bound_orthogonal hC

/-- Off the right essential spectrum, `T - z` has closed range: `(T - z)†` is bounded below on
the orthogonal complement of a finite-dimensional subspace, so it has closed range, and then so
has `T - z` by the closed range theorem. -/
theorem isClosed_range_sub_of_notMem_rightEssentialSpectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∉ rightEssentialSpectrum T) :
    IsClosed ((T - algebraMap ℂ (H →L[ℂ] H) z).range : Set H) := by
  have hz' : ¬ ∃ e : ℕ → H, Orthonormal ℂ e ∧ Tendsto
      (fun n => ‖ContinuousLinearMap.adjoint (T - algebraMap ℂ (H →L[ℂ] H) z) (e n)‖) atTop
      (𝓝 0) := by
    rwa [adjoint_sub_algebraMap]
  obtain ⟨F, hF, C, hC⟩ := exists_bound_of_not_exists_orthonormal hz'
  exact isClosed_range_of_isClosed_range_adjoint (isClosed_range_of_bound_orthogonal hC)

/-- Off the right essential spectrum, `T - z` has a finite-dimensional cokernel, isomorphic to
`(ran (T - z))ᗮ = ker (T - z)†`. -/
theorem finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∉ rightEssentialSpectrum T) :
    FiniteDimensional ℂ (H ⧸ (T - algebraMap ℂ (H →L[ℂ] H) z).range) := by
  set A := T - algebraMap ℂ (H →L[ℂ] H) z with hA
  have hz' : ¬ ∃ e : ℕ → H, Orthonormal ℂ e ∧
      Tendsto (fun n => ‖ContinuousLinearMap.adjoint A (e n)‖) atTop (𝓝 0) := by
    rwa [hA, adjoint_sub_algebraMap]
  obtain ⟨F, hF, C, hC⟩ := exists_bound_of_not_exists_orthonormal hz'
  have hker' := finiteDimensional_ker_of_bound_orthogonal hC
  have : CompleteSpace A.range :=
    (isClosed_range_sub_of_notMem_rightEssentialSpectrum hz).completeSpace_coe
  have hperp : FiniteDimensional ℂ A.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    exact hker'
  exact (Submodule.quotientEquivOfIsCompl _ _ A.range.isCompl_orthogonal).symm.finiteDimensional

/-- The essential spectrum is the union of the left and the right essential spectra: off both,
`T - z` has closed range and finite-dimensional kernel and cokernel, so it is invertible modulo
the compact operators. -/
theorem essentialSpectrum_eq_union (T : H →L[ℂ] H) :
    essentialSpectrum T = leftEssentialSpectrum T ∪ rightEssentialSpectrum T := by
  refine subset_antisymm (fun z hz => ?_)
    (Set.union_subset (leftEssentialSpectrum_subset_essentialSpectrum T)
      (rightEssentialSpectrum_subset_essentialSpectrum T))
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨B, h1, h2⟩ := exists_isCompactOperator_of_fredholm
    (isClosed_range_sub_of_notMem_leftEssentialSpectrum h.1)
    (finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum h.1)
    (finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum h.2)
  exact hz ⟨B, h1, h2⟩

/-- **Index zero forces `σₑ ⊆ σₗₑ`** (leaf E8'). If `z ∉ σₗₑ(T)`, then `T - z` is bounded below
on the orthogonal complement of a finite-dimensional subspace, hence has closed range and a
finite-dimensional kernel; index zero makes the cokernel finite-dimensional too, and then `T - z`
is invertible modulo the compact operators. -/
theorem essentialSpectrum_subset_leftEssentialSpectrum {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) : essentialSpectrum T ⊆ leftEssentialSpectrum T := by
  intro z hz
  by_contra hzl
  have hcl := isClosed_range_sub_of_notMem_leftEssentialSpectrum hzl
  have hker := finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum hzl
  have hcoker : FiniteDimensional ℂ (H ⧸ (T - algebraMap ℂ (H →L[ℂ] H) z).range) :=
    Module.rank_lt_aleph0_iff.mp (hT z hcl (Or.inl hker) ▸ Module.rank_lt_aleph0_iff.mpr hker)
  obtain ⟨B, h1, h2⟩ := exists_isCompactOperator_of_fredholm hcl hker hcoker
  exact hz ⟨B, h1, h2⟩

/-- **Index zero forces `σₑ ⊆ σᵣₑ`** (leaf E8'). If `z ∉ σᵣₑ(T)`, then `T - z` has closed range
and a finite-dimensional cokernel; index zero makes the kernel finite-dimensional too. -/
theorem essentialSpectrum_subset_rightEssentialSpectrum {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) : essentialSpectrum T ⊆ rightEssentialSpectrum T := by
  intro z hz
  by_contra hzr
  have hcl := isClosed_range_sub_of_notMem_rightEssentialSpectrum hzr
  have hcoker := finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum hzr
  have hker : FiniteDimensional ℂ
      (LinearMap.ker ((T - algebraMap ℂ (H →L[ℂ] H) z : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
    Module.rank_lt_aleph0_iff.mp
      ((hT z hcl (Or.inr hcoker)).symm ▸ Module.rank_lt_aleph0_iff.mpr hcoker)
  obtain ⟨B, h1, h2⟩ := exists_isCompactOperator_of_fredholm hcl hker hcoker
  exact hz ⟨B, h1, h2⟩

/-- Under index zero at semi-Fredholm points, the left essential spectrum is the essential
spectrum. -/
theorem leftEssentialSpectrum_eq_essentialSpectrum {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) : leftEssentialSpectrum T = essentialSpectrum T :=
  (leftEssentialSpectrum_subset_essentialSpectrum T).antisymm
    (essentialSpectrum_subset_leftEssentialSpectrum hT)

/-- Under index zero at semi-Fredholm points, the right essential spectrum is the essential
spectrum. -/
theorem rightEssentialSpectrum_eq_essentialSpectrum {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) : rightEssentialSpectrum T = essentialSpectrum T :=
  (rightEssentialSpectrum_subset_essentialSpectrum T).antisymm
    (essentialSpectrum_subset_rightEssentialSpectrum hT)

end IndexZero

section Boundary

/-- At a boundary point `z` of the spectrum of an element `a` of a complex Banach algebra, `a - z`
has neither a left nor a right inverse. If `b (a - z) = 1`, then for `w` in the resolvent set
close to `z` the element `b (a - w) = 1 - (w - z) b` is invertible (Neumann series), hence so is
`b`, and then `a - z = b⁻¹` would be invertible; similarly on the right. -/
theorem mul_ne_one_of_mem_frontier_spectrum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} {z : ℂ} (hz : z ∈ frontier (spectrum ℂ a)) (b : A) :
    b * (a - algebraMap ℂ A z) ≠ 1 ∧ (a - algebraMap ℂ A z) * b ≠ 1 := by
  rw [frontier_eq_closure_inter_closure, (spectrum.isClosed (𝕜 := ℂ) a).closure_eq] at hz
  obtain ⟨hzσ, hzc⟩ := hz
  have hnu : ¬ IsUnit (a - algebraMap ℂ A z) := by
    rw [IsUnit.sub_iff]
    exact spectrum.mem_iff.mp hzσ
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hzc (1 / (‖b‖ + 1)) (by positivity)
  have hw' : IsUnit (a - algebraMap ℂ A w) := by
    rw [IsUnit.sub_iff]
    exact spectrum.notMem_iff.mp hw
  have hsmall : ‖(w - z) • b‖ < 1 := by
    have h1 : ‖w - z‖ < 1 / (‖b‖ + 1) := by rwa [dist_comm, dist_eq_norm] at hwz
    rw [norm_smul]
    calc ‖w - z‖ * ‖b‖ ≤ 1 / (‖b‖ + 1) * ‖b‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg b)
      _ = ‖b‖ / (‖b‖ + 1) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hu : IsUnit (1 - (w - z) • b) := ⟨Units.oneSub _ hsmall, rfl⟩
  have hdiff : a - algebraMap ℂ A w = (a - algebraMap ℂ A z) - (w - z) • (1 : A) := by
    rw [sub_smul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    abel
  constructor
  · intro h
    have h1 : b * (a - algebraMap ℂ A w) = 1 - (w - z) • b := by
      rw [hdiff, mul_sub, h, mul_smul_comm, mul_one]
    have hb : IsUnit b :=
      (Units.isUnit_mul_units b hw'.unit).mp (by rw [IsUnit.unit_spec, h1]; exact hu)
    exact hnu ⟨hb.unit⁻¹, Units.inv_eq_of_mul_eq_one_right (by rwa [IsUnit.unit_spec])⟩
  · intro h
    have h1 : (a - algebraMap ℂ A w) * b = 1 - (w - z) • b := by
      rw [hdiff, sub_mul, h, smul_mul_assoc, one_mul]
    have hb : IsUnit b :=
      (Units.isUnit_units_mul hw'.unit b).mp (by rw [IsUnit.unit_spec, h1]; exact hu)
    exact hnu ⟨hb.unit⁻¹, (Units.mul_eq_one_iff_eq_inv.mp (by rwa [IsUnit.unit_spec])).symm⟩

variable [CompleteSpace H]

/-- **The boundary of the essential spectrum lies in the left essential spectrum.** If
`z ∈ ∂σₑ(T)` but `z ∉ σₗₑ(T)`, then `T - z` has closed range and a finite-dimensional kernel,
hence a left inverse modulo the compact operators; but at a boundary point of the spectrum of an
element of the Calkin algebra there is no one-sided inverse
(`mul_ne_one_of_mem_frontier_spectrum`). -/
theorem frontier_essentialSpectrum_subset_leftEssentialSpectrum (T : H →L[ℂ] H) :
    frontier (essentialSpectrum T) ⊆ leftEssentialSpectrum T := by
  intro z hz
  by_contra hzl
  obtain ⟨B, hB⟩ := exists_leftInverse_modCompact
    (isClosed_range_sub_of_notMem_leftEssentialSpectrum hzl)
    (finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum hzl)
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hz
  refine (mul_ne_one_of_mem_frontier_spectrum hz (calkinMk B)).1 ?_
  rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, sub_eq_zero, map_sub,
    AlgHom.commutes] at hB
  exact hB

/-- **The boundary of the essential spectrum lies in the right essential spectrum.** Off
`σᵣₑ(T)`, `T - z` has closed range and a finite-dimensional cokernel, hence a right inverse
modulo the compact operators. -/
theorem frontier_essentialSpectrum_subset_rightEssentialSpectrum (T : H →L[ℂ] H) :
    frontier (essentialSpectrum T) ⊆ rightEssentialSpectrum T := by
  intro z hz
  by_contra hzr
  obtain ⟨B, hB⟩ := exists_rightInverse_modCompact
    (isClosed_range_sub_of_notMem_rightEssentialSpectrum hzr)
    (finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum hzr)
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hz
  refine (mul_ne_one_of_mem_frontier_spectrum hz (calkinMk B)).2 ?_
  rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, sub_eq_zero, map_sub,
    AlgHom.commutes] at hB
  exact hB

/-- On an infinite-dimensional space the boundary of the essential spectrum is nonempty: `σₑ(T)`
is a nonempty compact subset of the connected noncompact space `ℂ`. -/
theorem frontier_essentialSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (frontier (essentialSpectrum T)).Nonempty :=
  nonempty_frontier_iff.mpr
    ⟨essentialSpectrum_nonempty hH T, (isCompact_essentialSpectrum T).ne_univ⟩

/-- On an infinite-dimensional space the left essential spectrum of every operator is
nonempty. -/
theorem leftEssentialSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (leftEssentialSpectrum T).Nonempty :=
  (frontier_essentialSpectrum_nonempty hH T).mono
    (frontier_essentialSpectrum_subset_leftEssentialSpectrum T)

/-- On an infinite-dimensional space the right essential spectrum of every operator is
nonempty. -/
theorem rightEssentialSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (rightEssentialSpectrum T).Nonempty :=
  (frontier_essentialSpectrum_nonempty hH T).mono
    (frontier_essentialSpectrum_subset_rightEssentialSpectrum T)

end Boundary

end TransitiveOperators
