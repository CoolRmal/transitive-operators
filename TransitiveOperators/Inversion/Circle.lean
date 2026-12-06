module

public import TransitiveOperators.Spectrum.RecordDef
public import TransitiveOperators.SeqSpace.StepAux

/-!
# The circle `|w + 1| = 1` and the resolvents of the §8 middles

In the nilpotent variable `w = z - 1` the unit circle of §8 is `circK = {w : |w + 1| = 1}`, a
compact connected set with `0 ∈ circK ⊆ closedBall (-1) 1`, so the §7 machinery applies to it.
On the zone `resolventZone circK j` we have `||w + 1| - 1| ≥ 1/(j+1)`. A middle `U` with
`‖1 + U‖ ≤ 1 + 1/(4(m+1))` and `‖(1 + U) y‖ ≥ (1 - 1/(2(m+1))) ‖y‖` (the bounds (inv-block) of
the draft, Step 4) has `‖(w - U)⁻¹‖ ≤ 2(j+1)` on the zone `j ≤ m`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- The unit circle of §8 in the nilpotent variable: `|w + 1| = 1`. -/
abbrev circK : Set ℂ := Metric.sphere (-1 : ℂ) 1

theorem isCompact_circK : IsCompact circK := isCompact_sphere _ _

theorem isConnected_circK : IsConnected circK :=
  isConnected_sphere (by simp [Complex.rank_real_complex]) _ zero_le_one

theorem zero_mem_circK : (0 : ℂ) ∈ circK := by simp

theorem circK_subset : circK ⊆ Metric.closedBall (-1 : ℂ) 1 := Metric.sphere_subset_closedBall

theorem mem_circK_iff (w : ℂ) : w ∈ circK ↔ ‖1 + w‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add, add_comm]

/-- The distance to `circK` is at most `||w + 1| - 1|` (radial projection). -/
theorem infDist_circK_le (w : ℂ) : Metric.infDist w circK ≤ |‖w + 1‖ - 1| := by
  by_cases hw : w + 1 = 0
  · have : w = -1 := eq_neg_of_add_eq_zero_left hw
    have h := Metric.infDist_le_dist_of_mem (x := w) zero_mem_circK
    rw [hw, norm_zero, zero_sub, abs_neg, abs_one]
    simpa [this] using h
  · have hn : 0 < ‖w + 1‖ := norm_pos_iff.2 hw
    set y : ℂ := -1 + ((‖w + 1‖ : ℂ))⁻¹ * (w + 1)
    have hy : y ∈ circK := by
      rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
      simp only [y, neg_add_cancel_comm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm]
      field_simp
    refine (Metric.infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
    rw [dist_eq_norm]
    have : w - y = (1 - ((‖w + 1‖ : ℂ))⁻¹) * (w + 1) := by
      simp only [y]
      ring
    rw [this, norm_mul]
    have h1 : (1 : ℂ) - ((‖w + 1‖ : ℂ))⁻¹ = (((1 - ‖w + 1‖⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs, ← abs_norm (w + 1), ← abs_mul, abs_norm]
    congr 1
    field_simp

theorem le_abs_of_mem_resolventZone {j : ℕ} {w : ℂ} (hw : w ∈ resolventZone circK j) :
    1 / ((j : ℝ) + 1) ≤ |‖w + 1‖ - 1| :=
  hw.2.trans (infDist_circK_le w)

/-- **Resolvents of the §8 middles.** -/
theorem isUnit_sub_of_circ_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (U : E →L[ℂ] E) {j m : ℕ} (hjm : j ≤ m)
    (hup : ‖1 + U‖ ≤ 1 + 1 / (4 * ((m : ℝ) + 1)))
    (hlow : ∀ y, (1 - 1 / (2 * ((m : ℝ) + 1))) * ‖y‖ ≤ ‖(1 + U) y‖) {w : ℂ}
    (hw : w ∈ resolventZone circK j) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) w - U) ∧
      ‖Ring.inverse (algebraMap ℂ (E →L[ℂ] E) w - U)‖ ≤ 2 * ((j : ℝ) + 1) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjm' : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjm 1
  have h2 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / (2 * ((j : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / (4 * ((j : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hzone := le_abs_of_mem_resolventZone hw
  set c : ℝ := 1 / (2 * ((j : ℝ) + 1))
  have hc : 0 < c := by positivity
  have hsplit : ∀ y, (algebraMap ℂ (E →L[ℂ] E) w - U) y = (w + 1) • y - (1 + U) y := by
    intro y
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.algebraMap_apply, one_apply_eq_self, add_smul, one_smul]
    abel
  have hlb : ∀ y, c * ‖y‖ ≤ ‖(algebraMap ℂ (E →L[ℂ] E) w - U) y‖ := by
    intro y
    rw [hsplit]
    have hny := norm_nonneg y
    have hUy : ‖(1 + U) y‖ ≤ (1 + 1 / (4 * ((m : ℝ) + 1))) * ‖y‖ :=
      ((1 + U).le_opNorm y).trans (mul_le_mul_of_nonneg_right hup hny)
    have hsm : ‖(w + 1) • y‖ = ‖w + 1‖ * ‖y‖ := norm_smul _ _
    have hcj : c = 1 / ((j : ℝ) + 1) - 1 / (2 * ((j : ℝ) + 1)) := by
      simp only [c]; field_simp; ring
    rcases le_abs'.1 hzone with h | h
    · -- `|w + 1| ≤ 1 - 1/(j+1)`
      have h' : ‖w + 1‖ ≤ 1 - 1 / ((j : ℝ) + 1) := by linarith
      have := norm_sub_norm_le ((1 + U) y) ((w + 1) • y)
      rw [norm_sub_rev] at this
      have hl := hlow y
      nlinarith
    · -- `|w + 1| ≥ 1 + 1/(j+1)`
      have h' : 1 + 1 / ((j : ℝ) + 1) ≤ ‖w + 1‖ := by linarith
      have := norm_sub_norm_le ((w + 1) • y) ((1 + U) y)
      have hcj' : c ≤ 1 / ((j : ℝ) + 1) - 1 / (4 * ((j : ℝ) + 1)) := by
        have e : (1 : ℝ) / ((j : ℝ) + 1) - 1 / (4 * ((j : ℝ) + 1)) =
            1 / (2 * ((j : ℝ) + 1)) + 1 / (4 * ((j : ℝ) + 1)) := by
          field_simp; ring
        rw [e]
        have : 0 < 1 / (4 * ((j : ℝ) + 1)) := by positivity
        linarith
      nlinarith
  obtain ⟨hu, hinv⟩ := isUnit_and_norm_inverse_le_of_lowerBound hc hlb
  refine ⟨hu, hinv.trans (le_of_eq ?_)⟩
  simp only [c]
  field_simp

end TransitiveOperators
