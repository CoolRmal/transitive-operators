module

public import TransitiveOperators.Statement
public import TransitiveOperators.Basic.Transitive

/-!
# Separable infinite-dimensional Hilbert spaces are isometric to `L²[0,1]`

A separable Hilbert space has a countable Hilbert basis (`exists_hilbertBasis`), which is
infinite when the space is infinite-dimensional; so the space is isometric to `ℓ²(ℕ)`. The space
`L²[0,1]` is separable and infinite-dimensional (disjoint indicators are linearly independent).
Since transitivity and spectra are invariant under conjugation by isometries (`IsTransitive.conj`,
`spectrum_conj`), constructions on `L²[0,1]` transfer to every separable infinite-dimensional
Hilbert space.

## Main statements

* `countable_of_hilbertBasis`: in a separable space the balls of radius `1/2` around the vectors
  of an orthonormal family are disjoint, so a Hilbert basis has countable index type.
* `infinite_of_hilbertBasis`: a Hilbert basis of an infinite-dimensional space is infinite.
* `nonempty_linearIsometryEquiv_of_separable`: two separable infinite-dimensional Hilbert spaces
  are linearly isometric (both Hilbert bases are indexed by countably infinite types).
* `not_finiteDimensional_funLp_two`: the indicators of the intervals `[1/(n+2), 1/(n+1))` are
  nonzero and pairwise orthogonal in `L²[0,1]`.
* `exists_linearIsometryEquiv_funLp_two`: every separable infinite-dimensional complex Hilbert
  space is linearly isometric to `L²[0,1]`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

section HilbertBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Distinct vectors of an orthonormal family are at distance `√2 ≥ 1`. -/
theorem one_le_dist_of_orthonormal {v : ι → E} (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    1 ≤ dist (v i) (v j) := by
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq 𝕜, hv.1 i, hv.1 j, hv.2 hij, map_zero]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- In a separable space an orthonormal family is countable: the balls of radius `1/2` around its
vectors are pairwise disjoint. -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    (fun i j hij => Metric.ball_disjoint_ball ?_) (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  have := one_le_dist_of_orthonormal hv hij
  linarith

/-- A Hilbert basis of a separable space has countable index type. -/
theorem countable_of_hilbertBasis [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι 𝕜 E) :
    Countable ι :=
  countable_of_orthonormal b.orthonormal

/-- A Hilbert basis of an infinite-dimensional space has infinite index type. -/
theorem infinite_of_hilbertBasis (hE : ¬ FiniteDimensional 𝕜 E) (b : HilbertBasis ι 𝕜 E) :
    Infinite ι := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite ι
  exact hE (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

/-- Two separable infinite-dimensional Hilbert spaces are linearly isometric: their Hilbert bases
are indexed by countably infinite types, hence by `ℕ`. -/
theorem nonempty_linearIsometryEquiv_of_separable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F) : Nonempty (E ≃ₗᵢ[𝕜] F) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨w', b', -⟩ := exists_hilbertBasis 𝕜 F
  have := countable_of_hilbertBasis b
  have := infinite_of_hilbertBasis hE b
  have := countable_of_hilbertBasis b'
  have := infinite_of_hilbertBasis hF b'
  obtain ⟨_⟩ := nonempty_denumerable w
  obtain ⟨_⟩ := nonempty_denumerable w'
  exact ⟨(b.reindex ((Denumerable.eqv w).trans (Denumerable.eqv w').symm)).repr.trans
    b'.repr.symm⟩

end HilbertBasis

section FunLpTwo

/-- `L²[0,1]` is separable. -/
theorem separableSpace_funLp_two : TopologicalSpace.SeparableSpace (FunLp 2) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- The interval `[1/(n+2), 1/(n+1))` between consecutive reciprocals. These intervals are
pairwise disjoint subintervals of `[0,1]` of positive length. -/
def harmonicIco (n : ℕ) : Set ℝ := Set.Ico (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

theorem measurableSet_harmonicIco (n : ℕ) : MeasurableSet (harmonicIco n) :=
  measurableSet_Ico

theorem harmonicIco_subset_Icc (n : ℕ) : harmonicIco n ⊆ Set.Icc 0 1 := by
  intro t ht
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem pairwise_disjoint_harmonicIco : Pairwise (Disjoint on harmonicIco) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (harmonicIco i) (harmonicIco j) := by
    intro i j hij
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2]
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem volume_restrict_harmonicIco (n : ℕ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (harmonicIco n) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
  rw [Measure.restrict_apply (measurableSet_harmonicIco n),
    Set.inter_eq_left.mpr (harmonicIco_subset_Icc n), harmonicIco, Real.volume_Ico]

theorem volume_restrict_harmonicIco_ne_top (n : ℕ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (harmonicIco n) ≠ ∞ := by
  rw [volume_restrict_harmonicIco]
  exact ENNReal.ofReal_ne_top

theorem volume_restrict_harmonicIco_ne_zero (n : ℕ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (harmonicIco n) ≠ 0 := by
  rw [volume_restrict_harmonicIco, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The indicator of `[1/(n+2), 1/(n+1))` in `L²[0,1]`. -/
def harmonicIndicator (n : ℕ) : FunLp 2 :=
  indicatorConstLp 2 (measurableSet_harmonicIco n) (volume_restrict_harmonicIco_ne_top n) (1 : ℂ)

theorem inner_harmonicIndicator (i j : ℕ) :
    ⟪harmonicIndicator i, harmonicIndicator j⟫_ℂ =
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).real (harmonicIco i ∩ harmonicIco j) : ℂ) := by
  rw [harmonicIndicator, harmonicIndicator, L2.inner_indicatorConstLp_indicatorConstLp]
  simp

/-- The indicators of the intervals `[1/(n+2), 1/(n+1))` are nonzero and pairwise orthogonal,
hence linearly independent. -/
theorem linearIndependent_harmonicIndicator : LinearIndependent ℂ harmonicIndicator := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n h0 => ?_) (fun i j hij => ?_)
  · have h := inner_harmonicIndicator n n
    rw [h0, inner_zero_left, Set.inter_self, eq_comm, Complex.ofReal_eq_zero,
      measureReal_eq_zero_iff (volume_restrict_harmonicIco_ne_top n)] at h
    exact volume_restrict_harmonicIco_ne_zero n h
  · show ⟪harmonicIndicator i, harmonicIndicator j⟫_ℂ = 0
    rw [inner_harmonicIndicator,
      Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_harmonicIco hij)]
    simp

/-- `L²[0,1]` is infinite-dimensional. -/
theorem not_finiteDimensional_funLp_two : ¬ FiniteDimensional ℂ (FunLp 2) := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite _ linearIndependent_harmonicIndicator

end FunLpTwo

/-- Every separable infinite-dimensional complex Hilbert space is linearly isometric to
`L²[0,1]`. -/
theorem exists_linearIsometryEquiv_funLp_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : Nonempty (H ≃ₗᵢ[ℂ] FunLp 2) := by
  have := separableSpace_funLp_two
  exact nonempty_linearIsometryEquiv_of_separable hH not_finiteDimensional_funLp_two

end TransitiveOperators
