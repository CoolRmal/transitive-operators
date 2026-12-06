module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Poisson approximation on a line

The Poisson kernels approximate bounded uniformly continuous Banach-valued functions
uniformly. Their representation as differences of simple poles permits rational
approximation with a bound on the total norm of the residues.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TransitiveOperators

private def cauchyKernel (x : ℝ) : ℝ := Real.pi⁻¹ * (1 + x ^ 2)⁻¹

private theorem cauchyKernel_nonneg (x : ℝ) : 0 ≤ cauchyKernel x := by
  unfold cauchyKernel
  positivity

private theorem integrable_cauchyKernel : Integrable cauchyKernel :=
  integrable_inv_one_add_sq.const_mul _

private theorem integral_cauchyKernel : ∫ x, cauchyKernel x = 1 := by
  unfold cauchyKernel
  rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne']

/-- The Poisson kernel at positive height `c⁻¹`. -/
def linePoissonKernel (c t : ℝ) : ℝ :=
  c * (Real.pi⁻¹ * (1 + (c * t) ^ 2)⁻¹)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integral_linePoissonKernel_smul (f : ℝ → E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ x, linePoissonKernel c (t - x) • f x) =
      ∫ u, cauchyKernel u • f (t - c⁻¹ * u) := by
  calc
    (∫ x, linePoissonKernel c (t - x) • f x) =
        ∫ u, linePoissonKernel c u • f (t - u) := by
          rw [← integral_sub_left_eq_self
            (fun u ↦ linePoissonKernel c u • f (t - u)) volume t]
          simp only [sub_sub_cancel]
    _ = c • ∫ u, cauchyKernel (c * u) • f (t - u) := by
      change (∫ u, (c * cauchyKernel (c * u)) • f (t - u)) = _
      simp only [mul_smul, integral_smul]
    _ = c • ∫ u, (fun v ↦ cauchyKernel v • f (t - c⁻¹ * v)) (c * u) := by
      simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun v ↦ cauchyKernel v • f (t - c⁻¹ * v)),
        abs_of_nonneg (inv_nonneg.mpr hc.le),
        smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The real-line Poisson integrals converge uniformly on the whole line for bounded uniformly
continuous inputs. In the parametrization used here the heights tend to zero as `c → ∞`. -/
theorem eventually_norm_linePoisson_sub_lt (f : ℝ → E) (hf : UniformContinuous f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ∀ t : ℝ,
      ‖(∫ x, linePoissonKernel c (t - x) • f x) - f t‖ < ε := by
  let τ := ε / 2
  have hτ : 0 < τ := half_pos hε
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hf τ hτ
  let b (c u : ℝ) := cauchyKernel u * if ‖c⁻¹ * u‖ < δ then τ else 2 * M
  let g (u : ℝ) := cauchyKernel u * (τ + 2 * M)
  have hmeas (c : ℝ) : AEStronglyMeasurable (b c) volume := by
    apply Measurable.aestronglyMeasurable
    have hκ : Measurable cauchyKernel := by unfold cauchyKernel; fun_prop
    exact hκ.mul (Measurable.ite
      (measurableSet_lt (by fun_prop : Measurable fun u : ℝ ↦ ‖c⁻¹ * u‖) measurable_const)
      measurable_const measurable_const)
  have hbdom (c u : ℝ) : ‖b c u‖ ≤ g u := by
    unfold b g
    split
    · rw [Real.norm_of_nonneg (mul_nonneg (cauchyKernel_nonneg _) hτ.le)]
      exact mul_le_mul_of_nonneg_left (by linarith) (cauchyKernel_nonneg _)
    · rw [Real.norm_of_nonneg (mul_nonneg (cauchyKernel_nonneg _) (by positivity))]
      exact mul_le_mul_of_nonneg_left (by linarith) (cauchyKernel_nonneg _)
  have hg : Integrable g := integrable_cauchyKernel.mul_const _
  have hb (c : ℝ) : Integrable (b c) := hg.mono' (hmeas c) (ae_of_all _ (hbdom c))
  have hlim : Tendsto (fun c ↦ ∫ u, b c u) atTop (𝓝 τ) := by
    have D := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := b) g
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun c ↦ ae_of_all _ (hbdom c)) hg
      (f := fun u ↦ cauchyKernel u * τ) ?_
    · rwa [integral_mul_const, integral_cauchyKernel, one_mul] at D
    · refine ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_
      have hu : Tendsto (fun c : ℝ ↦ ‖c⁻¹ * u‖) atTop (𝓝 0) := by
        simpa only [zero_mul, norm_zero] using (tendsto_inv_atTop_zero.mul_const u).norm
      filter_upwards [hu.eventually_lt_const hδ] with c hc
      simp only [b, ite_eq_left hc]
  filter_upwards [hlim.eventually_lt_const (half_lt_self hε), eventually_gt_atTop (0 : ℝ)]
    with c hc hc₀ t
  rw [integral_linePoissonKernel_smul f hc₀]
  have hi : Integrable (fun u ↦ cauchyKernel u • f (t - c⁻¹ * u)) := by
    apply (integrable_cauchyKernel.mul_const M).mono'
    · exact integrable_cauchyKernel.aestronglyMeasurable.smul
        (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (cauchyKernel_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM _) (cauchyKernel_nonneg _)
  have hic : Integrable (fun u ↦ cauchyKernel u • f t) :=
    integrable_cauchyKernel.smul_const _
  have hic' : ∫ u, cauchyKernel u • f t = f t := by
    rw [integral_smul_const, integral_cauchyKernel, one_smul]
  rw [← hic', ← integral_sub hi hic]
  refine (norm_integral_le_of_norm_le (hb c) (ae_of_all _ fun u ↦ ?_)).trans_lt hc
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (cauchyKernel_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (cauchyKernel_nonneg _)
  split
  · rename_i hu
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hcont
    simpa [Real.dist_eq, sub_sub_cancel, abs_neg] using hu
  · exact (norm_sub_le _ _).trans (by linarith [hM (t - c⁻¹ * u), hM t])

private theorem exists_uniform_quadrature {a b l r : ℝ} (hab : a < b)
    (g : ℝ × ℝ → E) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (w : ℝ),
      (∀ i, s i ∈ Icc a b) ∧ 0 < w ∧ (n : ℝ) * w = b - a ∧
      ∀ t ∈ Icc l r, ‖(∫ y in a..b, g (t, y)) - ∑ i, w • g (t, s i)‖ < ε := by
  let τ := ε / (2 * (b - a))
  have hτ : 0 < τ := div_pos hε (by linarith)
  have hg' := ((isCompact_Icc (a := l) (b := r)).prod
    (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp hg' τ hτ
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  let n := m + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  let w := (b - a) / (n : ℝ)
  have hw : 0 < w := div_pos (sub_pos.mpr hab) hn
  have hnw : (n : ℝ) * w = b - a := by
    rw [mul_comm, div_mul_cancel₀ _ hn.ne']
  have hwδ : w < δ := by
    apply (div_lt_iff₀ hn).mpr
    have h := (div_lt_iff₀ hδ).mp hm
    dsimp [n]
    push_cast
    nlinarith
  let s (i : ℕ) := a + (i : ℝ) * w
  have hs0 : s 0 = a := by simp [s]
  have hsn : s n = b := by dsimp [s]; rw [hnw]; ring
  have hstep (i : ℕ) : s (i + 1) - s i = w := by
    dsimp [s]
    push_cast
    ring
  have hm' : Monotone s := fun i j hij ↦ by
    dsimp [s]
    gcongr
  have hsi (i : ℕ) (hi : i ≤ n) : s i ∈ Icc a b :=
    ⟨hs0 ▸ hm' (Nat.zero_le i), hsn ▸ hm' hi⟩
  refine ⟨n, fun i ↦ s i.val, w, fun i ↦ hsi _ i.isLt.le, hw, hnw, ?_⟩
  intro t ht
  let f (y : ℝ) := g (t, y)
  have hf : Continuous f := hg.comp (continuous_const.prodMk continuous_id)
  have hsub (i : ℕ) (hi : i < n) :
      ‖(∫ y in s i..s (i + 1), f y) - w • f (s i)‖ ≤ w * τ := by
    have hmon := hm' (Nat.le_succ i)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s i) (b := s (i + 1)) (C := τ) (f := fun y ↦ f y - f (s i)) ?_
    · rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, hstep,
        abs_of_pos hw] at h
      simpa only [mul_comm τ w] using h
    · intro y hy
      rw [uIoc_of_le hmon] at hy
      have hy' : y ∈ Icc a b :=
        ⟨(hsi i hi.le).1.trans hy.1.le, hy.2.trans (hsi (i + 1) hi).2⟩
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hδg (t, y) ⟨ht, hy'⟩ (t, s i) ⟨ht, hsi i hi.le⟩
      rw [dist_prod_same_left, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      calc y - s i ≤ s (i + 1) - s i := sub_le_sub_right hy.2 _
        _ = w := hstep _
        _ < δ := hwδ
  have hsum : (∫ y in a..b, f y) = ∑ i ∈ Finset.range n, ∫ y in s i..s (i + 1), f y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hf.intervalIntegrable (s k) (s (k + 1))), hs0, hsn]
  change ‖(∫ y in a..b, f y) - ∑ i : Fin n, w • f (s i.val)‖ < ε
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ w • f (s i)), hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖(∫ y in s i..s (i + 1), f y) - w • f (s i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, w * τ := by
      exact Finset.sum_le_sum fun i hi ↦ hsub i (Finset.mem_range.mp hi)
    _ = (b - a) * τ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnw]
    _ < ε := by
      have heq : (b - a) * τ = ε / 2 := by
        dsimp [τ]
        field_simp [sub_ne_zero.mpr hab.ne']
      rw [heq]
      exact half_lt_self hε

private theorem ofReal_linePoissonKernel {c : ℝ} (hc : 0 < c) (t s : ℝ) :
    (linePoissonKernel c (t - s) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (((s : ℂ) - (c⁻¹ : ℝ) * Complex.I - (t : ℂ))⁻¹ -
          ((s : ℂ) + (c⁻¹ : ℝ) * Complex.I - (t : ℂ))⁻¹) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h₁ : (s : ℂ) - (c⁻¹ : ℝ) * Complex.I - (t : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [hc.ne'] at him
  have h₂ : (s : ℂ) + (c⁻¹ : ℝ) * Complex.I - (t : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [hc.ne'] at him
  have h₃ : 1 + ((c : ℂ) * ((t : ℂ) - (s : ℂ))) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (c * (t - s)) ^ 2).ne'
  simp only [linePoissonKernel, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] at *
  have hp :
      ((s : ℂ) - (c : ℂ)⁻¹ * Complex.I - (t : ℂ)) *
        ((s : ℂ) + (c : ℂ)⁻¹ * Complex.I - (t : ℂ)) =
      (c : ℂ)⁻¹ ^ 2 * (1 + ((c : ℂ) * ((t : ℂ) - (s : ℂ))) ^ 2) := by
    calc
      _ = ((s : ℂ) - (t : ℂ)) ^ 2 - (c : ℂ)⁻¹ ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [hI]; field_simp; ring
  have hdiff :
      ((s : ℂ) + (c : ℂ)⁻¹ * Complex.I - (t : ℂ)) -
        ((s : ℂ) - (c : ℂ)⁻¹ * Complex.I - (t : ℂ)) =
      2 * (c : ℂ)⁻¹ * Complex.I := by ring
  rw [inv_sub_inv h₁ h₂, hp, hdiff]
  field_simp [Complex.I_ne_zero]

section Rational

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The poles in the two rows used by the Poisson quadrature formula. -/
def linePoissonPole {n : ℕ} (s : Fin n → ℝ) (c : ℝ) :
    Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ (s i : ℂ) - (c⁻¹ : ℝ) * Complex.I)
    (fun i ↦ (s i : ℂ) + (c⁻¹ : ℝ) * Complex.I)

/-- The residues in the two rows used by the Poisson quadrature formula. -/
def linePoissonResidue {n : ℕ} (s : Fin n → ℝ) (w : ℝ) (f : ℝ → V) :
    Fin n ⊕ Fin n → V :=
  let k := (w : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  Sum.elim (fun i ↦ k • f (s i)) (fun i ↦ (-k) • f (s i))

/-- Approximate a uniformly continuous function supported on a bounded interval by simple poles in
two parallel rows at arbitrarily small positive distance from the real line. The sum of the residue
norms is bounded by the length of the support interval times the uniform norm, divided by π. -/
theorem exists_uniform_linePoisson_rational_approximation (f : ℝ → V)
    (hf : UniformContinuous f) {a b l r M h ε : ℝ} (hab : a < b)
    (hf0 : ∀ t ∉ Ioc a b, f t = 0) (hM : ∀ t, ‖f t‖ ≤ M) (hh : 0 < h) (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (c w : ℝ),
      (∀ i, s i ∈ Icc a b) ∧ 0 < c ∧ c⁻¹ < h ∧ 0 < w ∧ (n : ℝ) * w = b - a ∧
      (∑ i, ‖linePoissonResidue s w f i‖) ≤ (b - a) * M / Real.pi ∧
      ∀ t ∈ Icc l r,
        ‖(∑ i, (linePoissonPole s c i - (t : ℂ))⁻¹ • linePoissonResidue s w f i) -
          f t‖ < ε := by
  have hh' : ∀ᶠ c : ℝ in atTop, c⁻¹ < h := tendsto_inv_atTop_zero.eventually_lt_const hh
  obtain ⟨c, hc, hch, hcε⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hh'.and (eventually_norm_linePoisson_sub_lt f hf hM (half_pos hε)))).exists
  let g : ℝ × ℝ → V := fun z ↦ linePoissonKernel c (z.1 - z.2) • f z.2
  have hκ : Continuous (linePoissonKernel c) := by
    unfold linePoissonKernel
    have h : ∀ t : ℝ, 1 + (c * t) ^ 2 ≠ 0 := fun t ↦ (by positivity : 0 < 1 + (c * t) ^ 2).ne'
    fun_prop
  have hg : Continuous g :=
    (hκ.comp (continuous_fst.sub continuous_snd)).smul (hf.continuous.comp continuous_snd)
  obtain ⟨n, s, w, hs, hw, hnw, hquad⟩ :=
    exists_uniform_quadrature (l := l) (r := r) hab g hg (half_pos hε)
  refine ⟨n, s, c, w, hs, hc, hch, hw, hnw, ?_, ?_⟩
  · let k := (w : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    have hk : ‖k‖ = w / (2 * Real.pi) := by
      simp [k, norm_inv, Complex.norm_real, abs_of_pos hw,
        abs_of_pos Real.pi_pos, div_eq_mul_inv]
    have hpoint (i : Fin n) : ‖k • f (s i)‖ ≤ (w / (2 * Real.pi)) * M := by
      rw [norm_smul, hk]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    rw [Fintype.sum_sum_type]
    simp only [linePoissonResidue, Sum.elim_inl, Sum.elim_inr, neg_smul, norm_neg]
    calc
      _ ≤ (∑ _i : Fin n, (w / (2 * Real.pi)) * M) +
          ∑ _i : Fin n, (w / (2 * Real.pi)) * M :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hpoint i)
          (Finset.sum_le_sum fun i _ ↦ hpoint i)
      _ = (b - a) * M / Real.pi := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hnw]
        ring
  · intro t ht
    have hsum :
        (∑ i, (linePoissonPole s c i - (t : ℂ))⁻¹ • linePoissonResidue s w f i) =
          ∑ i, w • g (t, s i) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [linePoissonPole, linePoissonResidue, Sum.elim_inl, Sum.elim_inr, smul_smul]
      rw [← add_smul]
      change _ = w • linePoissonKernel c (t - s i) • f (s i)
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      change _ = ((w : ℂ) * (linePoissonKernel c (t - s i) : ℂ)) • f (s i)
      rw [ofReal_linePoissonKernel hc t (s i)]
      congr 1
      ring
    have hunder : (∫ y in a..b, g (t, y)) = ∫ y, linePoissonKernel c (t - y) • f y := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by simp [g, hf0 y hy])
    rw [hsum]
    calc
      _ ≤ ‖(∑ i, w • g (t, s i)) - (∫ y in a..b, g (t, y))‖ +
          ‖(∫ y in a..b, g (t, y)) - f t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by
        have hq := hquad t ht
        rw [hunder] at hq
        rw [norm_sub_rev (∑ i, w • g (t, s i)), hunder]
        linarith [hq, hcε t]

end Rational

end TransitiveOperators
