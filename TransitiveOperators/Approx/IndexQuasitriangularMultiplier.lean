module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open ContinuousLinearMap MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TransitiveOperators

variable {α X : Type*} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The action of a bounded scalar function on `L²`. -/
def scalarMultiplier (f : Lp ℂ ∞ ν) : Lp X 2 ν →L[ℂ] Lp X 2 ν :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).holderL ν ∞ 2 2) f

theorem coeFn_scalarMultiplier_toLp {f : α → ℂ} (hf : MemLp f ∞ ν) (v : Lp X 2 ν) :
    ⇑(scalarMultiplier (hf.toLp f) v) =ᵐ[ν] fun a => f a • v a := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hf.toLp f) v,
    hf.coeFn_toLp] with a h₁ h₂
  exact h₁.trans (congrArg (fun c : ℂ => c • v a) h₂)

/-- A vector supported where the multiplier lies within `r / 2` of `c` has power growth
strictly below `r` after subtracting the scalar `c`. -/
theorem tendsto_norm_pow_div_of_ae_support
    {g : α → ℂ} {T : Lp X 2 ν →L[ℂ] Lp X 2 ν}
    (hT : ∀ v : Lp X 2 ν, ⇑(T v) =ᵐ[ν] fun a => g a • v a)
    (v : Lp X 2 ν) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hv : ∀ᵐ a ∂ν, a ∉ g ⁻¹' Metric.ball c (r / 2) → v a = 0) :
    Tendsto (fun n : ℕ => ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0) := by
  have hpow (n : ℕ) : ⇑(((T - c • 1) ^ n) v) =ᵐ[ν] fun a => (g a - c) ^ n • v a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      let w := ((T - c • 1) ^ n) v
      change ⇑(T w - c • w) =ᵐ[ν] _
      filter_upwards [Lp.coeFn_sub (T w) (c • w), hT w, Lp.coeFn_smul c w, ih] with a ha hb hc hd
      change (T w - c • w) a = (T w) a - (c • w) a at ha
      change (c • w) a = c • w a at hc
      change w a = _ at hd
      rw [ha, hb, hc, ← sub_smul, hd, smul_smul, pow_succ']
  have hbound (n : ℕ) : ‖((T - c • 1) ^ n) v‖ ≤ (r / 2) ^ n * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hpow n, hv] with a ha hb
    rw [ha, norm_smul, norm_pow]
    by_cases hc : a ∈ g ⁻¹' Metric.ball c (r / 2)
    · have hlt : ‖g a - c‖ ≤ r / 2 := by
        simpa only [dist_eq_norm] using (Metric.mem_ball.mp hc).le
      gcongr
    · simp [hb hc]
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const ‖v‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => by positivity) fun n => ?_
  calc
    ‖((T - c • 1) ^ n) v‖ / r ^ n ≤ ((r / 2) ^ n * ‖v‖) / r ^ n :=
      div_le_div_of_nonneg_right (hbound n) (by positivity)
    _ = (1 / 2 : ℝ) ^ n * ‖v‖ := by
      rw [mul_div_right_comm, ← div_pow]
      congr 2
      field_simp

/-- Pointwise multiplication by an essentially bounded measurable scalar symbol has the spectral
splitting property on Hilbert-space-valued `L²`. -/
theorem dense_span_small_power_of_scalar_multiplier
    {g : α → ℂ} (hg : Measurable g) {R : ℝ} (hR : ∀ᵐ a ∂ν, ‖g a‖ ≤ R)
    {T : Lp X 2 ν →L[ℂ] Lp X 2 ν}
    (hT : ∀ v : Lp X 2 ν, ⇑(T v) =ᵐ[ν] fun a => g a • v a)
    {r : ℝ} (hr : 0 < r) :
    Dense (Submodule.span ℂ {v | ∃ c : ℂ,
      Tendsto (fun n : ℕ => ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0)} : Set (Lp X 2 ν)) := by
  classical
  let Good := {v : Lp X 2 ν | ∃ c : ℂ,
    Tendsto (fun n : ℕ => ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0)}
  let B := fun c : ℂ => g ⁻¹' Metric.ball c (r / 2)
  let U := fun t : Finset ℂ => ⋃ c ∈ t, B c
  have hB (c : ℂ) : MeasurableSet (B c) := Metric.isOpen_ball.measurableSet.preimage hg
  have hspan (t : Finset ℂ) (v : Lp X 2 ν) (hv : ∀ᵐ a ∂ν, a ∉ U t → v a = 0) :
      v ∈ Submodule.span ℂ Good := by
    induction t using Finset.induction_on generalizing v with
    | empty =>
      have heq : v = 0 := Lp.ext (by
        filter_upwards [hv, Lp.coeFn_zero (E := X) (p := 2) (μ := ν)] with a ha hb
        exact (ha (by simp [U])).trans hb.symm)
      simp [heq]
    | insert c t _ ih =>
      let hcut := (Lp.memLp v).indicator (hB c).nullMeasurableSet
      let w := hcut.toLp ((B c).indicator v)
      have hw : ⇑w =ᵐ[ν] (B c).indicator v := hcut.coeFn_toLp
      have hwspan : w ∈ Submodule.span ℂ Good :=
        Submodule.subset_span ⟨c, tendsto_norm_pow_div_of_ae_support hT w c hr (by
          filter_upwards [hw] with a ha hb
          exact ha.trans (indicator_of_notMem hb v))⟩
      have hvw : ∀ᵐ a ∂ν, a ∉ U t → (v - w) a = 0 := by
        filter_upwards [hv, hw, Lp.coeFn_sub v w] with a ha hb hc hd
        change (v - w) a = v a - w a at hc
        rw [hc, hb]
        by_cases he : a ∈ B c
        · simp [indicator_of_mem he]
        · have hnot : a ∉ U (insert c t) := by simpa [U, he] using hd
          simp [ha hnot, indicator_of_notMem he]
      have hsum := (Submodule.span ℂ Good).add_mem (ih (v - w) hvw) hwspan
      rwa [sub_add_cancel] at hsum
  have hcompact := isCompact_closedBall (0 : ℂ) R
  obtain ⟨s, -, hs, hcover⟩ := hcompact.finite_cover_balls (half_pos hr)
  have hall : ∀ᵐ a ∂ν, a ∈ U hs.toFinset := by
    filter_upwards [hR] with a ha
    have hmem : g a ∈ Metric.closedBall (0 : ℂ) R := by simpa using ha
    obtain ⟨c, hc, hgc⟩ := Set.mem_iUnion₂.mp (hcover hmem)
    exact Set.mem_iUnion₂.mpr ⟨c, hs.mem_toFinset.mpr hc, hgc⟩
  refine dense_univ.mono fun v _ => hspan hs.toFinset v ?_
  filter_upwards [hall] with a ha hna
  exact (hna ha).elim

theorem dense_span_small_power_scalarMultiplier {g : α → ℂ} (hg : Measurable g)
    {R : ℝ} (hR : ∀ᵐ a ∂ν, ‖g a‖ ≤ R) {r : ℝ} (hr : 0 < r) :
    let T : Lp X 2 ν →L[ℂ] Lp X 2 ν :=
      scalarMultiplier ((memLp_top_of_bound hg.aestronglyMeasurable R hR).toLp g)
    Dense (Submodule.span ℂ {v | ∃ c : ℂ,
      Tendsto (fun n : ℕ => ‖((T - c • 1) ^ n) v‖ / r ^ n) atTop (𝓝 0)} : Set (Lp X 2 ν)) :=
  dense_span_small_power_of_scalar_multiplier hg hR
    (coeFn_scalarMultiplier_toLp (memLp_top_of_bound hg.aestronglyMeasurable R hR)) hr

end TransitiveOperators
