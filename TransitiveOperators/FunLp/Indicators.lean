module

public import Mathlib

/-!
# Finite sums of indicator functions of pairwise disjoint sets

A finite sum `∑ i, (s i).indicator (fun _ ↦ a i)` over pairwise disjoint sets `s i` takes the
value `a i` on `s i` and vanishes off their union (`sum_indicator_apply_of_mem`,
`sum_indicator_apply_of_forall_notMem`). Hence its `L^p` seminorm is
`(∑ i, ‖a i‖ₑ ^ p * μ (s i)) ^ (1 / p)` (`eLpNorm_sum_indicator`).

For intervals: the indicator of `[a, a + n h)` is the sum of the indicators of its `n` equal
consecutive parts `[a + j h, a + j h + h)` (`sum_indicator_Ico_parts`), and distinct parts are
disjoint (`disjoint_Ico_parts`).
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace TransitiveOperators

section Pointwise

variable {α κ M : Type*} [Fintype κ] [AddCommMonoid M] {s : κ → Set α}

/-- On `s i`, a sum of indicators of pairwise disjoint sets reduces to its `i`-th term. -/
theorem sum_indicator_apply_of_mem (hd : Pairwise (Disjoint on s)) (f : κ → α → M) {i : κ}
    {t : α} (ht : t ∈ s i) : ∑ j, (s j).indicator (f j) t = f i t := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
    (fun htj ↦ Set.disjoint_left.1 (hd hji) htj ht) _) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Set.indicator_of_mem ht]

/-- Off the union of the `s i`, a sum of indicators vanishes. -/
theorem sum_indicator_apply_of_forall_notMem (f : κ → α → M) {t : α} (ht : ∀ i, t ∉ s i) :
    ∑ j, (s j).indicator (f j) t = 0 :=
  Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (ht j) _

end Pointwise

section Measure

variable {α κ E : Type*} [MeasurableSpace α] [Fintype κ] [NormedAddCommGroup E]
  {μ : Measure α} {s : κ → Set α}

omit [MeasurableSpace α] in
theorem eNorm_sum_indicator_rpow (hd : Pairwise (Disjoint on s)) (a : κ → E) {q : ℝ}
    (hq : 0 < q) (t : α) :
    ‖∑ i, (s i).indicator (fun _ ↦ a i) t‖ₑ ^ q =
      ∑ i, (s i).indicator (fun _ ↦ ‖a i‖ₑ ^ q) t := by
  by_cases ht : ∃ i, t ∈ s i
  · obtain ⟨i, hi⟩ := ht
    rw [sum_indicator_apply_of_mem hd _ hi, sum_indicator_apply_of_mem hd _ hi]
  · push Not at ht
    rw [sum_indicator_apply_of_forall_notMem _ ht, sum_indicator_apply_of_forall_notMem _ ht,
      eNorm_zero, ENNReal.zero_rpow_of_pos hq]

theorem lintegral_eNorm_sum_indicator_rpow (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (a : κ → E) {q : ℝ} (hq : 0 < q) :
    ∫⁻ t, ‖∑ i, (s i).indicator (fun _ ↦ a i) t‖ₑ ^ q ∂μ = ∑ i, ‖a i‖ₑ ^ q * μ (s i) := by
  simp_rw [eNorm_sum_indicator_rpow hd a hq]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hs i)]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_const (hs i) _

theorem stronglyMeasurable_sum_indicator (hs : ∀ i, MeasurableSet (s i)) (a : κ → E) :
    StronglyMeasurable (fun t ↦ ∑ i, (s i).indicator (fun _ ↦ a i) t) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.indicator (hs i)

theorem memLp_sum_indicator (p : ℝ≥0∞) (hs : ∀ i, MeasurableSet (s i))
    (hμ : ∀ i, μ (s i) ≠ ∞) (a : κ → E) :
    MemLp (fun t ↦ ∑ i, (s i).indicator (fun _ ↦ a i) t) p μ :=
  memLp_finsetSum _ fun i _ ↦
    memLp_indicator_const p (hs i).nullMeasurableSet (a i) (Or.inr (hμ i))

/-- The `L^p` seminorm of a finite sum of indicators of pairwise disjoint measurable sets. -/
theorem eLpNorm_sum_indicator {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (a : κ → E) :
    eLpNorm (fun t ↦ ∑ i, (s i).indicator (fun _ ↦ a i) t) p μ =
      (∑ i, ‖a i‖ₑ ^ p.toReal * μ (s i)) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (stronglyMeasurable_sum_indicator hs a).aestronglyMeasurable,
    lintegral_eNorm_sum_indicator_rpow hs hd a (ENNReal.toReal_pos hp0 hp)]

end Measure

section Parts

/-- The indicator of `[a, a + n h)` is the sum of the indicators of its `n` equal consecutive
parts `[a + j h, a + j h + h)`. -/
theorem sum_indicator_Ico_parts {M : Type*} [AddCommMonoid M] (f : ℝ → M) (a : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (n : ℕ) (t : ℝ) :
    ∑ j : Fin n, (Set.Ico (a + (j : ℕ) * h) (a + (j : ℕ) * h + h)).indicator f t =
      (Set.Ico a (a + n * h)).indicator f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : a ≤ a + n * h := le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hh)
    have h2 : a + n * h ≤ a + n * h + h := le_add_of_nonneg_right hh
    have := congrFun (Set.indicator_union_of_disjoint
      (Set.Ico_disjoint_Ico_same (a := a) (b := a + n * h) (c := a + n * h + h)) f) t
    rw [Set.Ico_union_Ico_eq_Ico h1 h2] at this
    rw [← this]
    push_cast
    ring_nf

/-- Distinct equal parts `[a + i h, a + i h + h)` and `[a + j h, a + j h + h)` are disjoint. -/
theorem disjoint_Ico_parts (a : ℝ) {h : ℝ} (hh : 0 ≤ h) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ico (a + i * h) (a + i * h + h)) (Set.Ico (a + j * h) (a + j * h + h)) := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have h1 : ((i : ℝ) + 1) * h ≤ j * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh
    exact Set.disjoint_left.2 fun t ht ht' ↦ by linarith [ht.2, ht'.1]
  · have h1 : ((j : ℝ) + 1) * h ≤ i * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh
    exact Set.disjoint_left.2 fun t ht ht' ↦ by linarith [ht.1, ht'.2]

end Parts

end TransitiveOperators
