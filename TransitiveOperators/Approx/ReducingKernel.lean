module

public import Mathlib

/-!
# Reducing kernels, and how to produce them by a small compact perturbation

Let `T` be an operator on a complex Hilbert space `H`. A *reducing kernel* of `T` is a closed
infinite-dimensional subspace `K` on which both `T` and `T†` vanish. Then `K` and `Kᗮ` reduce
`T`, and `T` is the direct sum of the zero operator on `K` and of its compression to `Kᗮ`. The
operator has an *approximate reducing kernel* when `0` is a reducing approximate eigenvalue
along an orthonormal sequence: `‖T eₙ‖ + ‖T† eₙ‖ → 0`.

The main result, `exists_hasReducingKernel_compression` (leaf E4 of the AFV plan), turns an
approximate reducing kernel into an exact one by a small compact perturbation. Pass to a
subsequence `fₖ = e (φ k)` with `‖T fₖ‖ + ‖T† fₖ‖ < ε / 2 / 2 ^ k`, let `K` be the closed span of
the `fₖ`, `P` the orthogonal projection onto `K`, and `T' = (1 - P) T (1 - P)`. Then `T'` and
`T'†` vanish on `K`, and `T - T' = T P + P T (1 - P)`. The operators

* `T P = ∑ₖ ⟪fₖ, ·⟫ T fₖ` and `T† P = ∑ₖ ⟪fₖ, ·⟫ T† fₖ`

are norm-convergent series of rank-one operators (`mul_starProjection_eq_tsum`: both sides vanish
on `Kᗮ` and agree on the `fₖ`, hence on their closed span). Hence `‖T P‖ ≤ ∑ ‖T fₖ‖`,
`‖P T‖ = ‖(T† P)†‖ ≤ ∑ ‖T† fₖ‖`, and `T P`, `P T` are compact, being norm limits of finite rank
operators (`isCompactOperator_tsum_rankOne`). So `‖T - T'‖ ≤ ∑ₖ ε / 2 / 2 ^ k = ε` and `T - T'`
is compact. The rank-one operators are Mathlib's `InnerProductSpace.rankOne ℂ x y = ⟪y, ·⟫ x`.

## Main definitions and results

* `HasReducingKernel T K`, `HasApproxReducingKernel T`.
* `isCompactOperator_tsum_rankOne`, `norm_tsum_rankOne_le`: a norm-summable series of rank-one
  operators converges to a compact operator, of norm at most the sum of the norms.
* `mul_starProjection_eq_tsum`: if `P` projects onto the closed span of an orthonormal sequence
  `f` and `∑ ‖A fₖ‖ < ∞`, then `A P = ∑ₖ ⟪fₖ, ·⟫ A fₖ`.
* `hasReducingKernel_compression_of_summable`: the internal estimate of E4. For an orthonormal
  sequence `f` with summable defects and `P` the projection onto its closed span,
  `‖T - (1 - P) T (1 - P)‖ ≤ ∑ₖ (‖T fₖ‖ + ‖T† fₖ‖)`, the compression has reducing kernel `ran P`,
  and the difference is compact.
* `exists_hasReducingKernel_compression` (E4), and its short form
  `HasApproxReducingKernel.exists_hasReducingKernel`.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A *reducing kernel* of `T`: a closed infinite-dimensional subspace `K` on which `T` and its
adjoint vanish. Then `K` reduces `T`, and `T` is zero on `K`. -/
def HasReducingKernel (T : H →L[ℂ] H) (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
    ∀ x ∈ K, T x = 0 ∧ ContinuousLinearMap.adjoint T x = 0

/-- `T` has an *approximate reducing kernel*: `0` is a reducing approximate eigenvalue of `T`
along an orthonormal sequence, `‖T eₙ‖ + ‖T† eₙ‖ → 0`. -/
def HasApproxReducingKernel (T : H →L[ℂ] H) : Prop :=
  ∃ e : ℕ → H, Orthonormal ℂ e ∧
    Tendsto (fun n => ‖T (e n)‖ + ‖ContinuousLinearMap.adjoint T (e n)‖) atTop (𝓝 0)

section RankOne

omit [CompleteSpace H] in
/-- A rank-one operator is compact. -/
theorem isCompactOperator_rankOne (x y : H) : IsCompactOperator (rankOne ℂ x y) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)

omit [CompleteSpace H] in
/-- A finite sum of rank-one operators is compact. -/
theorem isCompactOperator_sum_rankOne (s : Finset ℕ) (x y : ℕ → H) :
    IsCompactOperator (∑ k ∈ s, rankOne ℂ (x k) (y k) : H →L[ℂ] H) :=
  Submodule.sum_mem (compactOperator (RingHom.id ℂ) H H) fun k _ =>
    isCompactOperator_rankOne (x k) (y k)

theorem summable_rankOne {x y : ℕ → H} (h : Summable fun k => ‖x k‖ * ‖y k‖) :
    Summable fun k => rankOne ℂ (x k) (y k) :=
  Summable.of_norm_bounded h fun k => (norm_rankOne (x k) (y k)).le

/-- A norm-summable series of rank-one operators converges to a compact operator: it is the norm
limit of its partial sums, which have finite rank. -/
theorem isCompactOperator_tsum_rankOne {x y : ℕ → H} (h : Summable fun k => ‖x k‖ * ‖y k‖) :
    IsCompactOperator (∑' k, rankOne ℂ (x k) (y k) : H →L[ℂ] H) :=
  isCompactOperator_of_tendsto (summable_rankOne h).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ => isCompactOperator_sum_rankOne _ x y)

omit [CompleteSpace H] in
/-- The norm of a norm-summable series of rank-one operators. -/
theorem norm_tsum_rankOne_le {x y : ℕ → H} (h : Summable fun k => ‖x k‖ * ‖y k‖) :
    ‖∑' k, rankOne ℂ (x k) (y k)‖ ≤ ∑' k, ‖x k‖ * ‖y k‖ := by
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [norm_rankOne] using h
  · simp only [norm_rankOne]

end RankOne

section Projection

/-- Let `f` be an orthonormal sequence and `P` the orthogonal projection onto a subspace `K`
that contains the `fₖ` and lies in their closed span. If `∑ ‖A fₖ‖ < ∞`, then
`A P = ∑ₖ ⟪fₖ, ·⟫ A fₖ`: both sides vanish on `Kᗮ`, and they agree on each `fₖ`, hence on the
closed span of the `fₖ`. -/
theorem mul_starProjection_eq_tsum {f : ℕ → H} (hf : Orthonormal ℂ f) {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (hfK : ∀ k, f k ∈ K)
    (hK : K ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure) (A : H →L[ℂ] H)
    (hA : Summable fun k => ‖A (f k)‖) :
    A * K.starProjection = ∑' k, rankOne ℂ (A (f k)) (f k) := by
  have hs : Summable fun k => rankOne ℂ (A (f k)) (f k) :=
    summable_rankOne (by simpa [hf.1 _] using hA)
  set B := ∑' k, rankOne ℂ (A (f k)) (f k) with hBdef
  have hB : ∀ x, B x = ∑' k, ⟪f k, x⟫_ℂ • A (f k) := fun x => by
    rw [hBdef, tsum_apply hs]
    simp only [rankOne_apply]
  -- `B` vanishes on `Kᗮ`
  have hBo : ∀ x ∈ Kᗮ, B x = 0 := by
    intro x hx
    rw [hB]
    simp [Submodule.inner_right_of_mem_orthogonal (hfK _) hx]
  -- `B = A` on the closed span of the `fₖ`
  have hBf : ∀ m, B (f m) = A (f m) := by
    intro m
    rw [hB]
    have h1 : ∀ k, ⟪f k, f m⟫_ℂ • A (f k) = if k = m then A (f k) else 0 := by
      intro k
      rw [orthonormal_iff_ite.mp hf k m]
      split_ifs <;> simp
    simp only [h1]
    exact tsum_ite_eq m (fun k => A (f k))
  have hBK : (Submodule.span ℂ (Set.range f)).topologicalClosure ≤
      ((B - A : H →L[ℂ] H) : H →ₗ[ℂ] H).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker (B - A))
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    simp [hBf m]
  ext x
  have h1 : B (K.starProjection x) = A (K.starProjection x) := by
    have := hBK (hK (K.starProjection_apply_mem x))
    simpa [sub_eq_zero] using this
  have h2 : B (x - K.starProjection x) = 0 := hBo _ (K.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero] at h2
  rw [mul_apply_eq_comp, h2, h1]

end Projection

section E4

/-- **The internal estimate of leaf E4.** Let `f` be an orthonormal sequence with summable
defects `∑ₖ (‖T fₖ‖ + ‖T† fₖ‖) < ∞`, let `K` be a subspace that contains the `fₖ` and lies in their
closed span (so `K` is the closed span of the `fₖ`), and let `P` be the orthogonal projection onto
`K`. Then `T' = (1 - P) T (1 - P)` has reducing kernel `K`, `‖T - T'‖ ≤ ∑ₖ (‖T fₖ‖ + ‖T† fₖ‖)`,
and `T - T'` is compact.

Indeed `T - T' = T P + P T (1 - P)`, where `T P = ∑ₖ ⟪fₖ, ·⟫ T fₖ` and `T† P = ∑ₖ ⟪fₖ, ·⟫ T† fₖ`
are norm-summable series of rank-one operators (`mul_starProjection_eq_tsum`), so
`‖T P‖ ≤ ∑ ‖T fₖ‖` and `‖P T‖ = ‖(T† P)†‖ ≤ ∑ ‖T† fₖ‖`. No subsequence is needed. -/
theorem hasReducingKernel_compression_of_summable {T : H →L[ℂ] H} {f : ℕ → H}
    (hf : Orthonormal ℂ f) {K : Submodule ℂ H} [K.HasOrthogonalProjection] (hfK : ∀ k, f k ∈ K)
    (hK : K ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure)
    (hs : Summable fun k => ‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖) :
    HasReducingKernel ((1 - K.starProjection) * T * (1 - K.starProjection)) K ∧
      ‖T - (1 - K.starProjection) * T * (1 - K.starProjection)‖ ≤
        ∑' k, (‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖) ∧
      IsCompactOperator (T - (1 - K.starProjection) * T * (1 - K.starProjection) : H →L[ℂ] H) := by
  set P := K.starProjection with hPdef
  have hPproj : IsStarProjection P := isStarProjection_starProjection
  have hKc : IsClosed (K : Set H) := by
    have := ContinuousLinearMap.IsIdempotentElem.isClosed_range hPproj.isIdempotentElem
    rwa [hPdef, Submodule.range_starProjection] at this
  -- summability of the two kinds of defects
  have hTf : Summable fun k => ‖T (f k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => le_add_of_nonneg_right (norm_nonneg _)) hs
  have hTsf : Summable fun k => ‖ContinuousLinearMap.adjoint T (f k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => le_add_of_nonneg_left (norm_nonneg _)) hs
  have hsum1 : Summable fun k => ‖T (f k)‖ * ‖f k‖ := by simpa [hf.1 _] using hTf
  have hsum2 : Summable fun k => ‖ContinuousLinearMap.adjoint T (f k)‖ * ‖f k‖ := by
    simpa [hf.1 _] using hTsf
  -- `T P` and `T† P` as series of rank-one operators
  have hA := mul_starProjection_eq_tsum hf hfK hK T hTf
  have hA' := mul_starProjection_eq_tsum hf hfK hK (ContinuousLinearMap.adjoint T) hTsf
  have hTP_norm : ‖T * P‖ ≤ ∑' k, ‖T (f k)‖ := by
    rw [hA]
    simpa [hf.1 _] using norm_tsum_rankOne_le hsum1
  have hTP_cpt : IsCompactOperator (T * P) := by
    rw [hA]
    exact isCompactOperator_tsum_rankOne hsum1
  have hPT : P * T = ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T * P) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      star_star, hPproj.isSelfAdjoint.star_eq]
  have hPT_norm : ‖P * T‖ ≤ ∑' k, ‖ContinuousLinearMap.adjoint T (f k)‖ := by
    rw [hPT, LinearIsometryEquiv.norm_map, hA']
    simpa [hf.1 _] using norm_tsum_rankOne_le hsum2
  have hPT_cpt : IsCompactOperator (P * T) := by
    rw [hPT, hA', ← ContinuousLinearMap.star_eq_adjoint, tsum_star]
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
    exact isCompactOperator_tsum_rankOne (x := f)
      (y := fun k => ContinuousLinearMap.adjoint T (f k)) (by simpa [hf.1 _] using hTsf)
  have hdiff : T - (1 - P) * T * (1 - P) = T * P + P * T * (1 - P) := by noncomm_ring
  -- `T'` and `T'†` vanish on `K`
  have hPx : ∀ x ∈ K, (1 - P) x = 0 := fun x hx => by
    simp [hPdef, Submodule.starProjection_eq_self_iff.mpr hx]
  have hadj : ContinuousLinearMap.adjoint ((1 - P) * T * (1 - P)) =
      (1 - P) * ContinuousLinearMap.adjoint T * (1 - P) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      star_mul, hPproj.one_sub.isSelfAdjoint.star_eq, mul_assoc]
  refine ⟨⟨hKc, ?_, ?_⟩, ?_, ?_⟩
  · intro hfin
    have hli : LinearIndependent ℂ (fun k => (⟨f k, hfK k⟩ : K)) :=
      LinearIndependent.of_comp K.subtype hf.linearIndependent
    have := hli.finite
    exact not_finite ℕ
  · intro x hx
    refine ⟨?_, ?_⟩
    · simp [mul_apply_eq_comp, hPx x hx]
    · rw [hadj]
      simp [mul_apply_eq_comp, hPx x hx]
  · rw [hdiff]
    calc ‖T * P + P * T * (1 - P)‖ ≤ ‖T * P‖ + ‖P * T * (1 - P)‖ := norm_add_le _ _
      _ ≤ ‖T * P‖ + ‖P * T‖ * ‖1 - P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖T * P‖ + ‖P * T‖ * 1 := by gcongr; exact hPproj.one_sub.norm_le
      _ ≤ (∑' k, ‖T (f k)‖) + ∑' k, ‖ContinuousLinearMap.adjoint T (f k)‖ := by linarith
      _ = ∑' k, (‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖) := (hTf.tsum_add hTsf).symm
  · rw [hdiff]
    exact hTP_cpt.add (hPT_cpt.comp_clm (1 - P))

/-- **Leaf E4.** An approximate reducing kernel becomes an exact reducing kernel after a small
compact perturbation: if `‖T eₙ‖ + ‖T† eₙ‖ → 0` along an orthonormal sequence, then for every
`ε > 0` there is a closed subspace `K` such that `T' = (1 - P) T (1 - P)`, with `P` the
orthogonal projection onto `K`, has reducing kernel `K`, `‖T - T'‖ ≤ ε`, and `T - T'` is
compact. -/
theorem exists_hasReducingKernel_compression {T : H →L[ℂ] H} (hT : HasApproxReducingKernel T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Submodule ℂ H) (_ : K.HasOrthogonalProjection),
      HasReducingKernel ((1 - K.starProjection) * T * (1 - K.starProjection)) K ∧
      ‖T - (1 - K.starProjection) * T * (1 - K.starProjection)‖ ≤ ε ∧
      IsCompactOperator (T - (1 - K.starProjection) * T * (1 - K.starProjection) : H →L[ℂ] H) := by
  obtain ⟨e, he, hlim⟩ := hT
  -- a subsequence with summable defects
  obtain ⟨f, hf, hfk⟩ : ∃ f : ℕ → H, Orthonormal ℂ f ∧
      ∀ k, ‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖ < ε / 2 / 2 ^ k := by
    have hev : ∀ k : ℕ, ∀ᶠ m in atTop,
        ‖T (e m)‖ + ‖ContinuousLinearMap.adjoint T (e m)‖ < ε / 2 / 2 ^ k :=
      fun k => (tendsto_order.1 hlim).2 _ (by positivity)
    obtain ⟨φ, hφ, hφk⟩ := Filter.extraction_forall_of_eventually hev
    exact ⟨e ∘ φ, he.comp φ hφ.injective, hφk⟩
  set K := (Submodule.span ℂ (Set.range f)).topologicalClosure with hKdef
  have hfK : ∀ k, f k ∈ K := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hgeom := summable_geometric_two' ε
  have hs : Summable fun k => ‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => (hfk k).le) hgeom
  obtain ⟨h1, h2, h3⟩ := hasReducingKernel_compression_of_summable hf hfK le_rfl hs
  refine ⟨K, inferInstance, h1, h2.trans ?_, h3⟩
  calc ∑' k, (‖T (f k)‖ + ‖ContinuousLinearMap.adjoint T (f k)‖) ≤ ∑' k : ℕ, ε / 2 / 2 ^ k :=
        Summable.tsum_le_tsum (fun k => (hfk k).le) hs hgeom
    _ = ε := tsum_geometric_two' ε

/-- Short form of leaf E4: an operator with an approximate reducing kernel is within `ε` of an
operator with a reducing kernel, the difference being compact. -/
theorem HasApproxReducingKernel.exists_hasReducingKernel {T : H →L[ℂ] H}
    (hT : HasApproxReducingKernel T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : H →L[ℂ] H) (K : Submodule ℂ H), HasReducingKernel T' K ∧ ‖T - T'‖ ≤ ε ∧
      IsCompactOperator (T - T' : H →L[ℂ] H) := by
  obtain ⟨K, _, h1, h2, h3⟩ := exists_hasReducingKernel_compression hT hε
  exact ⟨_, K, h1, h2, h3⟩

end E4

end TransitiveOperators
