module

public import TransitiveOperators.Approx.LeftEssential

/-!
# The three-block splitting

This file proves leaf E8 of the plan for the theorems of Apostol–Foiaş–Voiculescu and
Apostol–Herrero: the three-block splitting of Apostol–Foiaş–Voiculescu (*Some results on
non-quasitriangular operators IV*, Theorem 2.2; used in Apostol–Salinas, Theorem 3.5).

Let `T` be an operator on a complex Hilbert space `H` with nonempty left and right essential
spectra (`Approx/LeftEssential.lean`; this holds whenever `H` is infinite-dimensional), and let
`ε > 0`. There are an operator `T'` with `T - T'` compact of norm at most `ε`, and closed
subspaces `E₁ ≤ E₂` invariant under `T'`, such that

* `T'` is diagonal on `E₁` in an orthonormal basis `(eₖ)` of `E₁`, the closure of its eigenvalues
  is `σₗₑ(T)`, and every eigenvalue has infinite multiplicity;
* `T'†` is diagonal on `E₂ᗮ` in an orthonormal basis `(fₖ)` of `E₂ᗮ`, the closure of its
  eigenvalues is `conj σᵣₑ(T)`, and every eigenvalue has infinite multiplicity;
* `E₁` and `E₂ᗮ` are infinite-dimensional.

So in the decomposition `H = E₁ ⊕ (E₂ ⊖ E₁) ⊕ E₂ᗮ` the operator `T'` is upper triangular,
`T' = [[M, A, B], [0, C, D], [0, 0, N]]`, with `M` and `N` diagonal normal operators of uniform
infinite multiplicity, `σ(M) = σₗₑ(T)` and `σ(N) = σᵣₑ(T)`. Diagonality is stated with
orthonormal sequences in `H` (`IsUniformDiagonalOn`), without subtypes.

## Construction

Choose sequences `(sₖ)` with closure `σₗₑ(T)` and `(tₖ)` with closure `σᵣₑ(T)`, each value taken
infinitely often (`exists_seq_closure_range_eq`). Choose unit vectors in the order
`e₀, f₀, e₁, f₁, …`, each orthogonal to all earlier vectors and to their images under `T` and
`T†`, with `‖(T - sₖ) eₖ‖ < δₖ` and `‖(T† - conj tₖ) fₖ‖ < δₖ`, where `δₖ = ε / 2 ^ (k + 2)`; this
is possible by the characterization of `σₗₑ` by unit vectors orthogonal to a finite-dimensional
subspace (`exists_orthonormal_approxEigen`). These choices give exactly `⟪eᵢ, fⱼ⟫ = 0` and
`⟪fⱼ, T eᵢ⟫ = 0` for all `i`, `j`. Put `aₖ = (T - sₖ) eₖ`, `bₖ = (T† - conj tₖ) fₖ` and
`K = ∑ₖ aₖ ⊗ eₖ* + ∑ₖ fₖ ⊗ bₖ*`, a norm-convergent series of rank-one operators, so `K` is
compact with `‖K‖ ≤ ε`. The orthogonality relations give `K eₖ = aₖ` and `K† fₖ = bₖ`, so
`T' = T - K` has `T' eₖ = sₖ eₖ` and `T'† fₖ = conj tₖ fₖ` (`exists_perturbation_of_approxEigen`).
Finally `E₁` is the closed span of the `eₖ` and `E₂` the orthogonal complement of the `fₖ`.
`T'` maps `E₁` into itself because it maps each `eₖ` to a multiple of itself, and `E₂` into
itself because `T'†` maps the span of the `fₖ` into itself.

Compared with the sketch in the plan (approximately orthogonal vectors from weakly null
sequences, small Hilbert–Schmidt corrections), the exact orthogonality makes the corrections
unnecessary. Choosing the `eₖ` and `fₖ` interleaved, rather than first all `eₖ` and then the `fₖ`
for a compression as in Apostol–Salinas, is what gives `σ(N) = σᵣₑ(T)` for `T` itself.
Separability of `H` is not used.

## Main results

* `IsUniformDiagonalOn T E K`: `T` is diagonal on `E` in an orthonormal basis, with eigenvalue
  closure `K` and every eigenvalue of infinite multiplicity.
* `exists_threeBlock_splitting`: the splitting, for `σₗₑ(T)` and `σᵣₑ(T)` nonempty.
* `exists_threeBlock_splitting_of_not_finiteDimensional`: the same on any infinite-dimensional
  `H`.
* `exists_threeBlock_splitting_of_indexZero`: if `T` has index zero at its semi-Fredholm points,
  both diagonal parts have eigenvalue closure `σₑ(T)` (for `T'†`: `conj σₑ(T)`).
-/

@[expose] public section

noncomputable section

open Filter Topology ComplexConjugate
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is *diagonal of uniform infinite multiplicity* on the closed subspace `E`, with eigenvalue
closure `K`: there are an orthonormal sequence `e` with closed linear span `E` and eigenvalues
`ν` with `T eᵢ = νᵢ eᵢ`, such that the closure of `{νᵢ}` is `K` and every value `νᵢ` is taken
for infinitely many indices. -/
def IsUniformDiagonalOn (T : H →L[ℂ] H) (E : Submodule ℂ H) (K : Set ℂ) : Prop :=
  ∃ (e : ℕ → H) (ν : ℕ → ℂ), Orthonormal ℂ e ∧
    (Submodule.span ℂ (Set.range e)).topologicalClosure = E ∧
    (∀ i, T (e i) = ν i • e i) ∧ closure (Set.range ν) = K ∧ ∀ i, {j | ν j = ν i}.Infinite

section Helpers

/-- A nonempty closed set of complex numbers is the closure of a sequence of its points which
takes each of its values infinitely often. -/
theorem exists_seq_closure_range_eq {S : Set ℂ} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ ν : ℕ → ℂ, (∀ n, ν n ∈ S) ∧ closure (Set.range ν) = S ∧
      ∀ i, {j | ν j = ν i}.Infinite := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  refine ⟨fun n => (u (Nat.unpair n).1 : ℂ), fun n => (u _).2, ?_, fun i => ?_⟩
  · refine le_antisymm (closure_minimal (Set.range_subset_iff.mpr fun n => (u _).2) hS)
      fun x hx => ?_
    have h1 : x ∈ closure (((↑) : S → ℂ) '' Set.range u) :=
      continuous_subtypeVal.range_subset_closure_image_dense hu ⟨⟨x, hx⟩, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Nat.pair i 0, by simp⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun b => Nat.pair (Nat.unpair i).1 b)
      (fun a b hab => ?_) fun b => by simp
    have := congrArg (fun n => (Nat.unpair n).2) hab
    simpa using this

omit [InnerProductSpace ℂ H] in
/-- A subspace containing an orthonormal sequence is infinite-dimensional. -/
theorem not_finiteDimensional_of_orthonormal [InnerProductSpace ℂ H] {E : Submodule ℂ H}
    {e : ℕ → H} (he : Orthonormal ℂ e) (hE : ∀ k, e k ∈ E) : ¬ FiniteDimensional ℂ E := by
  intro hfin
  have hli : LinearIndependent ℂ (fun k => (⟨e k, hE k⟩ : E)) :=
    LinearIndependent.of_comp E.subtype he.linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- If `T` maps a set `s` into its linear span, then `T` maps the closed linear span of `s` into
itself. -/
theorem mapsTo_topologicalClosure_span {T : H →L[ℂ] H} {s : Set H}
    (h : ∀ x ∈ s, T x ∈ Submodule.span ℂ s) :
    ∀ x ∈ (Submodule.span ℂ s).topologicalClosure,
      T x ∈ (Submodule.span ℂ s).topologicalClosure := by
  have hle : Submodule.span ℂ s ≤
      (Submodule.span ℂ s).topologicalClosure.comap (T : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    intro x hx
    exact (Submodule.span ℂ s).le_topologicalClosure (h x hx)
  have hcl : IsClosed
      (((Submodule.span ℂ s).topologicalClosure.comap (T : H →ₗ[ℂ] H)) : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact fun x hx => Submodule.topologicalClosure_minimal _ hle hcl hx

/-- If `T` maps a set `s` into its linear span, then `T` maps the linear span of `s` into
itself. -/
theorem mapsTo_span_of_forall_mem {T : H →L[ℂ] H} {s : Set H}
    (h : ∀ x ∈ s, T x ∈ Submodule.span ℂ s) :
    ∀ x ∈ Submodule.span ℂ s, T x ∈ Submodule.span ℂ s := by
  have hle : Submodule.span ℂ s ≤ (Submodule.span ℂ s).comap (T : H →ₗ[ℂ] H) :=
    Submodule.span_le.mpr h
  exact fun x hx => hle hx

/-- A rank-one operator is compact. -/
private theorem isCompactOperator_rankOne (u v : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ u v) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ u)

variable [CompleteSpace H]

/-- If `A†` maps a subspace `K` into itself, then `A` maps `Kᗮ` into itself. -/
theorem mapsTo_orthogonal_of_mapsTo_adjoint {A : H →L[ℂ] H} {K : Submodule ℂ H}
    (h : ∀ x ∈ K, ContinuousLinearMap.adjoint A x ∈ K) : ∀ x ∈ Kᗮ, A x ∈ Kᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hx _ (h u hu)

/-- A series `∑ uₖ ⊗ vₖ*` of rank-one operators with `∑ ‖uₖ‖ ‖vₖ‖ < ∞` converges in norm. -/
private theorem summable_rankOne {u v : ℕ → H} (h : Summable fun k => ‖u k‖ * ‖v k‖) :
    Summable fun k => InnerProductSpace.rankOne ℂ (u k) (v k) :=
  Summable.of_norm (by simpa using h)

/-- Evaluation of a norm-convergent series of rank-one operators. -/
theorem tsum_rankOne_apply {u v : ℕ → H} (h : Summable fun k => ‖u k‖ * ‖v k‖) (x : H) :
    (∑' k, InnerProductSpace.rankOne ℂ (u k) (v k)) x = ∑' k, ⟪v k, x⟫_ℂ • u k := by
  have := (ContinuousLinearMap.apply ℂ H x).map_tsum (summable_rankOne h)
  simpa using this

/-- The adjoint of `∑ uₖ ⊗ vₖ*` is `∑ vₖ ⊗ uₖ*` (no summability assumption is needed). -/
theorem adjoint_tsum_rankOne {u v : ℕ → H} :
    ContinuousLinearMap.adjoint (∑' k, InnerProductSpace.rankOne ℂ (u k) (v k)) =
      ∑' k, InnerProductSpace.rankOne ℂ (v k) (u k) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, tsum_star]
  simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- A norm-convergent series of rank-one operators is compact. -/
private theorem isCompactOperator_tsum_rankOne {u v : ℕ → H}
    (h : Summable fun k => ‖u k‖ * ‖v k‖) :
    IsCompactOperator ⇑(∑' k, InnerProductSpace.rankOne ℂ (u k) (v k)) := by
  refine isCompactOperator_of_tendsto (summable_rankOne h).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => ?_)
  have : (∑ k ∈ Finset.range n, InnerProductSpace.rankOne ℂ (u k) (v k)) ∈ compactIdeal H :=
    Submodule.sum_mem _ fun k _ => isCompactOperator_rankOne _ _
  exact this

end Helpers

section Construction

variable [CompleteSpace H]

/-- **Simultaneous approximate eigenvectors.** Given points `ν₁ k` of `σₗₑ(T)` and `ν₂ k` of
`σₗₑ(T†)` and tolerances `δ k > 0`, there are orthonormal sequences `e` and `f`, orthogonal to
each other, with `‖(T - ν₁ k) eₖ‖ < δ k`, `‖(T† - ν₂ k) fₖ‖ < δ k` and `⟪fⱼ, T eᵢ⟫ = 0` for all
`i, j`. The vectors are chosen one at a time, in the order `e₀, f₀, e₁, f₁, …`, each orthogonal
to all earlier vectors and to their images under `T` and `T†`. -/
theorem exists_orthonormal_approxEigen {T : H →L[ℂ] H} {ν₁ ν₂ : ℕ → ℂ}
    (h₁ : ∀ k, ν₁ k ∈ leftEssentialSpectrum T)
    (h₂ : ∀ k, ν₂ k ∈ leftEssentialSpectrum (ContinuousLinearMap.adjoint T))
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) :
    ∃ e f : ℕ → H, Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ (∀ i j, ⟪e i, f j⟫_ℂ = 0) ∧
      (∀ i j, ⟪f j, T (e i)⟫_ℂ = 0) ∧
      (∀ k, ‖(T - algebraMap ℂ (H →L[ℂ] H) (ν₁ k)) (e k)‖ < δ k) ∧
      (∀ k, ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (ν₂ k)) (f k)‖ <
        δ k) := by
  obtain ⟨g, hg⟩ := exists_seq_of_forall_exists (R := fun n (prev : Fin n → H) x =>
      ‖x‖ = 1 ∧
      (∀ i, ⟪prev i, x⟫_ℂ = 0 ∧ ⟪T (prev i), x⟫_ℂ = 0 ∧
        ⟪ContinuousLinearMap.adjoint T (prev i), x⟫_ℂ = 0) ∧
      (n % 2 = 0 → ‖(T - algebraMap ℂ (H →L[ℂ] H) (ν₁ (n / 2))) x‖ < δ (n / 2)) ∧
      (n % 2 = 1 →
        ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (ν₂ (n / 2))) x‖ <
          δ (n / 2)))
    fun n prev => by
      let s : Set H := Set.range prev ∪ Set.range (fun i => T (prev i)) ∪
        Set.range (fun i => ContinuousLinearMap.adjoint T (prev i))
      have hF : FiniteDimensional ℂ (Submodule.span ℂ s) := FiniteDimensional.span_of_finite ℂ
        (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
      have horth : ∀ x ∈ (Submodule.span ℂ s)ᗮ, ∀ i, ⟪prev i, x⟫_ℂ = 0 ∧
          ⟪T (prev i), x⟫_ℂ = 0 ∧ ⟪ContinuousLinearMap.adjoint T (prev i), x⟫_ℂ = 0 :=
        fun x hx i =>
          ⟨Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
              (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self i)))) hx,
            Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
              (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self i)))) hx,
            Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
              (Set.mem_union_right _ (Set.mem_range_self i))) hx⟩
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · obtain ⟨x, hxF, hx1, hx⟩ :=
          mem_leftEssentialSpectrum_iff.mp (h₁ (n / 2)) (δ (n / 2)) (hδ _) _ hF
        exact ⟨x, hx1, horth x hxF, fun _ => hx, fun h => absurd h (by omega)⟩
      · obtain ⟨x, hxF, hx1, hx⟩ :=
          mem_leftEssentialSpectrum_iff.mp (h₂ (n / 2)) (δ (n / 2)) (hδ _) _ hF
        exact ⟨x, hx1, horth x hxF, fun h => absurd h (by omega), fun _ => hx⟩
  have hg_on : Orthonormal ℂ g := by
    refine ⟨fun n => (hg n).1, fun m n hmn => ?_⟩
    rcases lt_or_gt_of_ne hmn with h | h
    · exact ((hg n).2.1 ⟨m, h⟩).1
    · rw [inner_eq_zero_symm]
      exact ((hg m).2.1 ⟨n, h⟩).1
  refine ⟨fun k => g (2 * k), fun k => g (2 * k + 1), hg_on.comp _ fun a b hab => by omega,
    hg_on.comp _ fun a b hab => by omega, fun i j => hg_on.2 (by omega), fun i j => ?_,
    fun k => ?_, fun k => ?_⟩
  · rcases le_or_gt i j with hij | hij
    · rw [inner_eq_zero_symm]
      exact ((hg (2 * j + 1)).2.1 ⟨2 * i, by omega⟩).2.1
    · have := ((hg (2 * i)).2.1 ⟨2 * j + 1, by omega⟩).2.2
      rwa [ContinuousLinearMap.adjoint_inner_left] at this
  · have := (hg (2 * k)).2.2.1 (by omega)
    rwa [show 2 * k / 2 = k by omega] at this
  · have := (hg (2 * k + 1)).2.2.2 (by omega)
    rwa [show (2 * k + 1) / 2 = k by omega] at this

/-- **The perturbation.** With `e`, `f` as in `exists_orthonormal_approxEigen`, put
`aₖ = (T - ν₁ k) eₖ`, `bₖ = (T† - ν₂ k) fₖ` and `X = ∑ₖ aₖ ⊗ eₖ* + ∑ₖ fₖ ⊗ bₖ*`. The relations
`⟪fⱼ, aₖ⟫ = ⟪bⱼ, eₖ⟫ = ⟪fⱼ, T eₖ⟫ = 0` give `X eₖ = aₖ` and `X† fₖ = bₖ`, so `T' = T - X`
satisfies `T' eₖ = ν₁ k eₖ` and `T'† fₖ = ν₂ k fₖ`; and `X` is a norm limit of finite-rank
operators of norm at most `∑ₖ (‖aₖ‖ + ‖bₖ‖)`. -/
theorem exists_perturbation_of_approxEigen {T : H →L[ℂ] H} {e f : ℕ → H} {ν₁ ν₂ : ℕ → ℂ}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (hef : ∀ i j, ⟪e i, f j⟫_ℂ = 0)
    (hfTe : ∀ i j, ⟪f j, T (e i)⟫_ℂ = 0) {ε : ℝ}
    (ha : ∀ k, ‖(T - algebraMap ℂ (H →L[ℂ] H) (ν₁ k)) (e k)‖ ≤ ε / 2 / 2 / 2 ^ k)
    (hb : ∀ k, ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (ν₂ k)) (f k)‖ ≤
      ε / 2 / 2 / 2 ^ k) :
    ∃ T' : H →L[ℂ] H, ‖T - T'‖ ≤ ε ∧ IsCompactOperator (T - T') ∧
      (∀ k, T' (e k) = ν₁ k • e k) ∧
      (∀ k, ContinuousLinearMap.adjoint T' (f k) = ν₂ k • f k) := by
  set a : ℕ → H := fun k => (T - algebraMap ℂ (H →L[ℂ] H) (ν₁ k)) (e k) with ha_def
  set b : ℕ → H := fun k =>
    (ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (ν₂ k)) (f k) with hb_def
  have hsa : Summable fun k => ‖a k‖ * ‖e k‖ := by
    simp only [he.norm_eq_one, mul_one]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) ha (hasSum_geometric_two' _).summable
  have hsb : Summable fun k => ‖f k‖ * ‖b k‖ := by
    simp only [hf.norm_eq_one, one_mul]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hasSum_geometric_two' _).summable
  set X₁ := ∑' k, InnerProductSpace.rankOne ℂ (a k) (e k) with hX₁
  set X₃ := ∑' k, InnerProductSpace.rankOne ℂ (f k) (b k) with hX₃
  have hfa : ∀ k m, ⟪a k, f m⟫_ℂ = 0 := by
    intro k m
    simp only [a, sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_left,
      inner_smul_left]
    rw [inner_eq_zero_symm.mp (hfTe k m), hef k m]
    simp
  have hbe : ∀ k m, ⟪b k, e m⟫_ℂ = 0 := by
    intro k m
    simp only [b, sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_left,
      inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [hfTe m k, inner_eq_zero_symm.mp (hef m k)]
    simp
  refine ⟨T - (X₁ + X₃), ?_, ?_, fun m => ?_, fun m => ?_⟩
  · rw [sub_sub_cancel]
    have h1 : ‖X₁‖ ≤ ε / 2 := tsum_of_norm_bounded (hasSum_geometric_two' (ε / 2)) fun k => by
      rw [InnerProductSpace.norm_rankOne, he.norm_eq_one, mul_one]
      exact ha k
    have h3 : ‖X₃‖ ≤ ε / 2 := tsum_of_norm_bounded (hasSum_geometric_two' (ε / 2)) fun k => by
      rw [InnerProductSpace.norm_rankOne, hf.norm_eq_one, one_mul]
      exact hb k
    calc ‖X₁ + X₃‖ ≤ ‖X₁‖ + ‖X₃‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h3
      _ = ε := add_halves ε
  · rw [sub_sub_cancel]
    exact (isCompactOperator_tsum_rankOne hsa).add (isCompactOperator_tsum_rankOne hsb)
  · have h1 : X₁ (e m) = a m := by
      rw [hX₁, tsum_rankOne_apply hsa, tsum_eq_single m]
      · rw [inner_self_eq_norm_sq_to_K, he.norm_eq_one]
        simp
      · intro k hk
        rw [he.inner_eq_zero hk, zero_smul]
    have h3 : X₃ (e m) = 0 := by
      rw [hX₃, tsum_rankOne_apply hsb]
      simp [hbe]
    simp only [sub_apply, add_apply, h1, h3, add_zero, a, ContinuousLinearMap.algebraMap_apply]
    abel
  · have hsa' : Summable fun k => ‖e k‖ * ‖a k‖ := by simpa only [mul_comm] using hsa
    have hsb' : Summable fun k => ‖b k‖ * ‖f k‖ := by simpa only [mul_comm] using hsb
    have h1 : ContinuousLinearMap.adjoint X₁ (f m) = 0 := by
      rw [hX₁, adjoint_tsum_rankOne, tsum_rankOne_apply hsa']
      simp [hfa]
    have h3 : ContinuousLinearMap.adjoint X₃ (f m) = b m := by
      rw [hX₃, adjoint_tsum_rankOne, tsum_rankOne_apply hsb', tsum_eq_single m]
      · rw [inner_self_eq_norm_sq_to_K, hf.norm_eq_one]
        simp
      · intro k hk
        rw [hf.inner_eq_zero hk, zero_smul]
    rw [map_sub, map_add]
    simp only [sub_apply, add_apply, h1, h3, zero_add, b, ContinuousLinearMap.algebraMap_apply]
    abel

end Construction

section Splitting

variable [CompleteSpace H]

/-- **Three-block splitting** (leaf E8; Apostol–Foiaş–Voiculescu). Let `T` be an operator whose
left and right essential spectra are nonempty, and let `ε > 0`. There are an operator `T'` with
`T - T'` compact of norm at most `ε` and closed subspaces `E₁ ≤ E₂`, both invariant under `T'`,
such that `T'` is diagonal on `E₁` and `T'†` is diagonal on `E₂ᗮ`, in orthonormal bases, with
every eigenvalue of infinite multiplicity, the eigenvalues of `T'` on `E₁` having closure
`σₗₑ(T)` and those of `T'†` on `E₂ᗮ` having closure `conj σᵣₑ(T)`; and `E₁`, `E₂ᗮ` are
infinite-dimensional. In the decomposition `H = E₁ ⊕ (E₂ ⊖ E₁) ⊕ E₂ᗮ`, `T'` is upper triangular
with diagonal normal corners `M = T'|E₁` (`σ(M) = σₗₑ(T)`) and `N = P_{E₂ᗮ} T'|E₂ᗮ`
(`σ(N) = σᵣₑ(T)`). Separability of `H` is not needed. -/
theorem exists_threeBlock_splitting (T : H →L[ℂ] H) (hl : (leftEssentialSpectrum T).Nonempty)
    (hr : (rightEssentialSpectrum T).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : H →L[ℂ] H) (E₁ E₂ : Submodule ℂ H),
      IsClosed (E₁ : Set H) ∧ IsClosed (E₂ : Set H) ∧ E₁ ≤ E₂ ∧
      (∀ x ∈ E₁, T' x ∈ E₁) ∧ (∀ x ∈ E₂, T' x ∈ E₂) ∧
      ‖T - T'‖ ≤ ε ∧ IsCompactOperator (T - T') ∧
      IsUniformDiagonalOn T' E₁ (leftEssentialSpectrum T) ∧
      IsUniformDiagonalOn (ContinuousLinearMap.adjoint T') E₂ᗮ
        (conj '' rightEssentialSpectrum T) ∧
      ¬ FiniteDimensional ℂ E₁ ∧ ¬ FiniteDimensional ℂ E₂ᗮ ∧ E₁ ⟂ E₂ᗮ := by
  obtain ⟨s, hsσ, hscl, hsinf⟩ :=
    exists_seq_closure_range_eq (isClosed_leftEssentialSpectrum T) hl
  obtain ⟨t, htσ, htcl, htinf⟩ :=
    exists_seq_closure_range_eq (isClosed_rightEssentialSpectrum T) hr
  have hδ : ∀ k : ℕ, 0 < ε / 2 / 2 / 2 ^ k := fun k => by positivity
  obtain ⟨e, f, he, hf, hef, hfTe, hae, hbf⟩ := exists_orthonormal_approxEigen (ν₁ := s)
    (ν₂ := fun k => conj (t k)) hsσ (fun k => mem_rightEssentialSpectrum_iff.mp (htσ k)) hδ
  obtain ⟨T', hnorm, hcpt, hTe, hTf⟩ := exists_perturbation_of_approxEigen he hf hef hfTe
    (fun k => (hae k).le) (fun k => (hbf k).le)
  set E₁ := (Submodule.span ℂ (Set.range e)).topologicalClosure with hE₁
  set E₂ := (Submodule.span ℂ (Set.range f))ᗮ with hE₂
  have hE₂' : E₂ᗮ = (Submodule.span ℂ (Set.range f)).topologicalClosure :=
    Submodule.orthogonal_orthogonal_eq_closure _
  have hspan : Submodule.span ℂ (Set.range e) ≤ E₂ := by
    rw [hE₂, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_span]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hef i j
  have hE₁₂ : E₁ ≤ E₂ :=
    Submodule.topologicalClosure_minimal _ hspan (Submodule.isClosed_orthogonal _)
  have hinv₁ : ∀ x ∈ E₁, T' x ∈ E₁ := mapsTo_topologicalClosure_span (by
    rintro _ ⟨i, rfl⟩
    rw [hTe i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hinv₂ : ∀ x ∈ E₂, T' x ∈ E₂ :=
    mapsTo_orthogonal_of_mapsTo_adjoint (mapsTo_span_of_forall_mem (by
      rintro _ ⟨j, rfl⟩
      rw [hTf j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))))
  have hconj : closure (Set.range fun k => conj (t k)) = conj '' rightEssentialSpectrum T := by
    rw [← htcl]
    have h := Complex.conjCLE.toHomeomorph.image_closure (Set.range t)
    rw [← Set.range_comp] at h
    exact h.symm
  refine ⟨T', E₁, E₂, Submodule.isClosed_topologicalClosure _, Submodule.isClosed_orthogonal _,
    hE₁₂, hinv₁, hinv₂, hnorm, hcpt, ⟨e, s, he, rfl, hTe, hscl, hsinf⟩,
    ⟨f, fun k => conj (t k), hf, hE₂'.symm, hTf, hconj, fun i => ?_⟩, ?_, ?_,
    (Submodule.isOrtho_orthogonal_right E₂).mono_left hE₁₂⟩
  · simpa only [(RingHom.injective (starRingEnd ℂ)).eq_iff] using htinf i
  · exact not_finiteDimensional_of_orthonormal he fun k =>
      (Submodule.span ℂ (Set.range e)).le_topologicalClosure
        (Submodule.subset_span (Set.mem_range_self k))
  · rw [hE₂']
    exact not_finiteDimensional_of_orthonormal hf fun k =>
      (Submodule.span ℂ (Set.range f)).le_topologicalClosure
        (Submodule.subset_span (Set.mem_range_self k))

/-- **Three-block splitting in infinite dimensions.** On an infinite-dimensional Hilbert space the
left and right essential spectra of every operator are nonempty (they contain the boundary of the
essential spectrum), so `exists_threeBlock_splitting` applies to every operator. -/
theorem exists_threeBlock_splitting_of_not_finiteDimensional (hH : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : H →L[ℂ] H) (E₁ E₂ : Submodule ℂ H),
      IsClosed (E₁ : Set H) ∧ IsClosed (E₂ : Set H) ∧ E₁ ≤ E₂ ∧
      (∀ x ∈ E₁, T' x ∈ E₁) ∧ (∀ x ∈ E₂, T' x ∈ E₂) ∧
      ‖T - T'‖ ≤ ε ∧ IsCompactOperator (T - T') ∧
      IsUniformDiagonalOn T' E₁ (leftEssentialSpectrum T) ∧
      IsUniformDiagonalOn (ContinuousLinearMap.adjoint T') E₂ᗮ
        (conj '' rightEssentialSpectrum T) ∧
      ¬ FiniteDimensional ℂ E₁ ∧ ¬ FiniteDimensional ℂ E₂ᗮ ∧ E₁ ⟂ E₂ᗮ :=
  exists_threeBlock_splitting T (leftEssentialSpectrum_nonempty hH T)
    (rightEssentialSpectrum_nonempty hH T) hε

/-- **Three-block splitting under index zero** (the specialisation used for AFV sufficiency).
If `T` has index zero at its semi-Fredholm points, then `σₗₑ(T) = σᵣₑ(T) = σₑ(T)`
(`leftEssentialSpectrum_eq_essentialSpectrum`), so both diagonal corners have eigenvalue
closure `σₑ(T)` (for `T'†` on `E₂ᗮ`: its conjugate). -/
theorem exists_threeBlock_splitting_of_indexZero (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : H →L[ℂ] H) (E₁ E₂ : Submodule ℂ H),
      IsClosed (E₁ : Set H) ∧ IsClosed (E₂ : Set H) ∧ E₁ ≤ E₂ ∧
      (∀ x ∈ E₁, T' x ∈ E₁) ∧ (∀ x ∈ E₂, T' x ∈ E₂) ∧
      ‖T - T'‖ ≤ ε ∧ IsCompactOperator (T - T') ∧
      IsUniformDiagonalOn T' E₁ (essentialSpectrum T) ∧
      IsUniformDiagonalOn (ContinuousLinearMap.adjoint T') E₂ᗮ (conj '' essentialSpectrum T) ∧
      ¬ FiniteDimensional ℂ E₁ ∧ ¬ FiniteDimensional ℂ E₂ᗮ ∧ E₁ ⟂ E₂ᗮ := by
  have h := exists_threeBlock_splitting_of_not_finiteDimensional hH T hε
  rwa [leftEssentialSpectrum_eq_essentialSpectrum hT,
    rightEssentialSpectrum_eq_essentialSpectrum hT] at h

end Splitting

end TransitiveOperators
