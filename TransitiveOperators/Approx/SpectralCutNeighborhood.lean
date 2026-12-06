module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Neighborhoods for a spectral cut
-/

@[expose] public section

open Set

namespace TransitiveOperators

/-- A compact set inside an open set has a bounded open neighborhood uniformly separated
from any disjoint compact set. -/
theorem exists_bounded_open_separated_neighborhood {S T O : Set ℂ}
    (hS : IsCompact S) (hT : IsCompact T) (hO : IsOpen O) (hSO : S ⊆ O)
    (hST : Disjoint S T) :
    ∃ U : Set ℂ, IsOpen U ∧ S ⊆ U ∧ U ⊆ O ∧ Bornology.IsBounded U ∧
      ∃ m : ℝ, 0 < m ∧ ∀ d ∈ U, ∀ z ∈ T, m ≤ ‖d - z‖ := by
  have hs : S ⊆ O \ T := fun x hx ↦ ⟨hSO hx, disjoint_left.mp hST hx⟩
  obtain ⟨r, hr, hsub⟩ := hS.exists_thickening_subset_open (hO.sdiff hT.isClosed) hs
  let m := r / 2
  have hm : 0 < m := half_pos hr
  have hmono : Metric.thickening m S ⊆ Metric.thickening r S := by
    intro x hx
    obtain ⟨s, hS', hxs⟩ := Metric.mem_thickening_iff.mp hx
    exact Metric.mem_thickening_iff.mpr ⟨s, hS', hxs.trans (half_lt_self hr)⟩
  refine ⟨Metric.thickening m S, Metric.isOpen_thickening, Metric.self_subset_thickening hm S,
    fun _ hx ↦ (hsub (hmono hx)).1, hS.isBounded.thickening, m, hm, ?_⟩
  intro d hd z hz
  by_contra! hdz
  obtain ⟨s, hs', hds⟩ := Metric.mem_thickening_iff.mp hd
  have hzs : dist z s < r := by
    calc
      dist z s ≤ dist z d + dist d s := dist_triangle _ _ _
      _ < m + m := add_lt_add (by simpa only [dist_comm z d, dist_eq_norm] using hdz) hds
      _ = r := add_halves r
  exact (hsub (Metric.mem_thickening_iff.mpr ⟨s, hs', hzs⟩)).2 hz

/-- A nonempty open subset of the complex plane contains a point off any affine line
of unit direction. -/
theorem exists_mem_open_off_affine_line {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (o v : ℂ) (hv : ‖v‖ = 1) :
    ∃ d₀ ∈ U, ∀ t : ℝ, d₀ ≠ o + v * (t : ℂ) := by
  classical
  obtain ⟨x, hx⟩ := hne
  by_cases hline : ∃ t : ℝ, x = o + v * (t : ℂ)
  · obtain ⟨t, ht⟩ := hline
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    let w : ℂ := v * (↑(r / 2) * Complex.I)
    have hw : ‖w‖ = r / 2 := by
      simp [w, hv, Real.norm_eq_abs, abs_of_nonneg hr.le]
    refine ⟨x + w, hball (Metric.mem_ball.mpr ?_), ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, hw]
      exact half_lt_self hr
    · intro s he
      have hv₀ : v ≠ 0 := fun h ↦ by simp [h] at hv
      have h' : (t : ℂ) + ↑(r / 2) * Complex.I = (s : ℂ) := by
        apply (mul_right_inj' hv₀).mp
        apply add_left_cancel (a := o)
        rw [mul_add, ← add_assoc, ← ht]
        exact he
      have him : r / 2 = 0 := by simpa using congrArg Complex.im h'
      exact (half_pos hr).ne' him
  · exact ⟨x, hx, fun t ht ↦ hline ⟨t, ht⟩⟩

end TransitiveOperators
