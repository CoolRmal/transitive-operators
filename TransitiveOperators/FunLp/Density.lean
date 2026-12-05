module

public import TransitiveOperators.FunLp.Levels

/-!
# Density of the levels of a splitting tree in `L^p[0,1]`

The union of the ranges of the level embeddings `levelEmb` is dense in `L^p[0,1]` for
`1 ≤ p < ∞`, provided level `0` is nonempty, every step creates a new root and infinitely many
steps split every coordinate (`dense_levelEmb`).

Bounded continuous functions are dense in `L^p[0,1]`
(`MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le`). A bounded continuous `g` is
approximated by the step function equal to `g (left c)` on every interval `I_c` of a level `m`
whose intervals are all shorter than the modulus of uniform continuity of `g` on `[0,1]`
(`exists_len_lt`): the error is at most `ε / 2` on the union `U` of these intervals and at most
`‖g‖` on `[0,1] \ U`, whose measure `2^{-(m+1)}` (`restrict_compl_iUnion_intv`) is small for
large `m`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace TransitiveOperators

namespace TreeInterval

variable {ι : ℕ → Type} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)] {k : ℕ → ℕ}
  (ch : ∀ m, ι m × Fin (k m) ↪ ι (m + 1)) (p : ℝ≥0∞)

/-- The part of `[0,1]` not covered by the intervals of level `m` has measure `2^{-(m+1)}`. -/
theorem restrict_compl_iUnion_intv (h0 : Nonempty (ι 0)) (hk : ∀ m, 0 < k m)
    (hroots : ∀ m, ∃ i, i ∉ Set.range (ch m)) (m : ℕ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (⋃ c, intv ch m c)ᶜ =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1)) := by
  have hU : MeasurableSet (⋃ c, intv ch m c) := MeasurableSet.iUnion (measurableSet_intv ch m)
  have hsub : (⋃ c, intv ch m c) ⊆ Set.Icc 0 1 := Set.iUnion_subset (intv_subset_Icc ch m)
  have hvol : volume (⋃ c, intv ch m c) = ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (m + 1)) := by
    rw [measure_iUnion (pairwise_disjoint_intv ch m) (measurableSet_intv ch m), tsum_fintype]
    simp_rw [volume_intv]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ len_nonneg ch m c, sum_len ch h0 hk hroots m]
  have h2 : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [Measure.restrict_apply hU.compl, Set.inter_comm, ← Set.sdiff_eq,
    measure_sdiff hsub hU.nullMeasurableSet (by rw [hvol]; exact ENNReal.ofReal_ne_top), hvol,
    Real.volume_Icc, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

variable [Fact (1 ≤ p)]

/-- A bounded continuous function is approximated in `L^p[0,1]` by level functions. -/
theorem exists_levelFun_near (h0 : Nonempty (ι 0)) (hk : ∀ m, 0 < k m)
    (hroots : ∀ m, ∃ i, i ∉ Set.range (ch m)) (hsplits : ∀ N, ∃ m, N ≤ m ∧ 2 ≤ k m)
    (hp : p ≠ ⊤) (g : ℝ →ᵇ ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m x, eLpNorm (⇑g - levelFun ch p m x) p (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set B := ‖g‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  -- uniform continuity of `g` on `[0,1]`
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn) (ε / 2)
    (by positivity)
  -- a level whose intervals are short and cover most of `[0,1]`
  set θ := (ε / 2 / (B + 1)) ^ p.toReal with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hθ0 (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨m, hm, hlen⟩ := exists_len_lt ch hk hsplits hδ M₀
  set U := ⋃ c, intv ch m c with hU
  let x : FinLp p (ι m) :=
    WithLp.toLp p fun c ↦ g (left ch m c) * ((len ch m c ^ (1 / p.toReal) : ℝ) : ℂ)
  refine ⟨m, x, ?_⟩
  -- the pointwise error
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(⇑g - levelFun ch p m x) t‖ ≤
        ((fun _ ↦ ε / 2) + Uᶜ.indicator (fun _ ↦ B) : ℝ → ℝ) t := by
    intro t ht
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases htU : ∃ c, t ∈ intv ch m c
    · obtain ⟨c, hc⟩ := htU
      have hval : levelFun ch p m x t = g (left ch m c) := by
        rw [levelFun, sum_indicator_apply_of_mem (pairwise_disjoint_intv ch m) _ hc]
        simp only [x]
        rw [mul_assoc, ← Complex.ofReal_mul, coef, ← Real.rpow_add (len_pos ch m c),
          add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, mul_one]
      have hcU : t ∉ Uᶜ := fun h ↦ h (Set.mem_iUnion.2 ⟨c, hc⟩)
      rw [hval, Set.indicator_of_notMem hcU, add_zero, ← dist_eq_norm]
      refine (hgδ t ht _ (intv_subset_Icc ch m c (left_mem_intv ch m c)) ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hc.1])]
      linarith [hc.2, hlen c]
    · push Not at htU
      have hval : levelFun ch p m x t = 0 := sum_indicator_apply_of_forall_notMem _ htU
      have htU' : t ∈ Uᶜ := by simpa [U] using htU
      rw [hval, sub_zero, Set.indicator_of_mem htU']
      linarith [g.norm_coe_le_norm t]
  -- integrate
  have hmeas : AEStronglyMeasurable (⇑g - levelFun ch p m x)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    g.continuous.aestronglyMeasurable.sub (memLp_levelFun ch p m x).aestronglyMeasurable
  have hUc : volume.restrict (Set.Icc (0 : ℝ) 1) Uᶜ ≤ ENNReal.ofReal θ := by
    rw [hU, restrict_compl_iUnion_intv ch h0 hk hroots m]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : M₀ ≤ m + 1)).trans hM₀.le)
  have hsum : B * (ε / 2 / (B + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc eLpNorm (⇑g - levelFun ch p m x) p (volume.restrict (Set.Icc (0 : ℝ) 1))
      ≤ eLpNorm ((fun _ ↦ ε / 2) + Uᶜ.indicator (fun _ ↦ B) : ℝ → ℝ) p
          (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        eLpNorm_mono_ae_real hmeas ((ae_restrict_mem measurableSet_Icc).mono hpt)
    _ ≤ eLpNorm (fun _ : ℝ ↦ ε / 2) p (volume.restrict (Set.Icc (0 : ℝ) 1)) +
          eLpNorm (Uᶜ.indicator fun _ ↦ B) p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        eLpNorm_add_le Fact.out
    _ = ENNReal.ofReal (ε / 2) +
          ENNReal.ofReal B * volume.restrict (Set.Icc (0 : ℝ) 1) Uᶜ ^ (1 / p.toReal) := by
        rw [eLpNorm_const' _ hp0 hp, eLpNorm_indicator_const
          (MeasurableSet.iUnion (measurableSet_intv ch m)).compl.nullMeasurableSet hp0 hp,
          Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (by positivity),
          Real.eNorm_eq_ofReal hB0]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal B * ENNReal.ofReal θ ^ (1 / p.toReal) := by
        gcongr
    _ = ENNReal.ofReal (ε / 2 + B * (ε / 2 / (B + 1))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hθ0.le (by positivity), hθ, ← Real.rpow_mul
          (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

/-- The levels of a splitting tree have dense union in `L^p[0,1]`. -/
theorem dense_levelEmb (h0 : Nonempty (ι 0)) (hk : ∀ m, 0 < k m)
    (hroots : ∀ m, ∃ i, i ∉ Set.range (ch m)) (hsplits : ∀ N, ∃ m, N ≤ m ∧ 2 ≤ k m)
    (hp : p ≠ ⊤) : Dense (⋃ m, Set.range (levelEmb ch p hp m)) := by
  rw [Metric.dense_iff]
  intro f r hr
  obtain ⟨g, hfg, hgmem⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le hp
    (ε := ENNReal.ofReal (r / 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨m, x, hx⟩ :=
    exists_levelFun_near ch p h0 hk hroots hsplits hp g (ε := r / 4) (by positivity)
  refine ⟨levelEmb ch p hp m x, ?_, Set.mem_iUnion.2 ⟨m, x, rfl⟩⟩
  rw [Metric.mem_ball]
  have h1 : dist (levelEmb ch p hp m x) (hgmem.toLp g) ≤ r / 4 := by
    rw [Lp.dist_def, levelEmb_apply]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_congr_ae ((coeFn_levelLin ch p m x).sub hgmem.coeFn_toLp), eLpNorm_sub_comm]
    exact hx
  have h2 : dist (hgmem.toLp g) f ≤ r / 2 := by
    rw [Lp.dist_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_congr_ae (hgmem.coeFn_toLp.sub Filter.EventuallyEq.rfl), eLpNorm_sub_comm]
    exact hfg
  linarith [dist_triangle (levelEmb ch p hp m x) (hgmem.toLp g) f]

end TreeInterval

end TransitiveOperators
