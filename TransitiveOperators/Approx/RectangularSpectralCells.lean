module

public import TransitiveOperators.Riesz.Grid

/-!
# Compact spectral cells from avoided grid lines

A compact plane set missing the finitely many grid lines through a bounding box splits into
disjoint compact cells. Each occupied cell has a representative in the original set and
diameter at most twice the grid spacing.
-/

@[expose] public section

noncomputable section

open Complex Set Metric
open scoped ComplexOrder

namespace TransitiveOperators.Riesz.Grid

/-- Two points in the same square are at distance at most twice the grid spacing. -/
theorem dist_le_of_mem_same_square (g : Grid) (hδ : 0 < g.δ) {q : ℤ × ℤ}
    {z w : ℂ} (hz : z ∈ g.square q) (hw : w ∈ g.square q) :
    dist z w ≤ 2 * g.δ := by
  rw [g.mem_square_iff hδ] at hz hw
  simp only [x, y] at hz hw
  push_cast at hz hw
  have hre : |z.re - w.re| ≤ g.δ := by rw [abs_le]; constructor <;> linarith
  have him : |z.im - w.im| ≤ g.δ := by rw [abs_le]; constructor <;> linarith
  calc
    dist z w = ‖z - w‖ := dist_eq_norm z w
    _ ≤ |(z - w).re| + |(z - w).im| := norm_le_abs_re_add_abs_im _
    _ ≤ g.δ + g.δ := by simpa only [sub_re, sub_im] using add_le_add hre him
    _ = 2 * g.δ := by ring

private theorem isInner_of_mem_square_of_avoids_lines (g : Grid) (hδ : 0 < g.δ)
    {l u b t : ℤ} {S : Set ℂ} {z : ℂ} {q : ℤ × ℤ} (hz : z ∈ S) (hq : z ∈ g.square q)
    (hbox : g.x l < z.re ∧ z.re < g.x u ∧ g.y b < z.im ∧ z.im < g.y t)
    (hx : ∀ i ∈ Finset.Icc l u, ∀ w ∈ S, w.re ≠ g.x i)
    (hy : ∀ i ∈ Finset.Icc b t, ∀ w ∈ S, w.im ≠ g.y i) :
    g.IsInner q z := by
  obtain ⟨⟨hrl, hru⟩, ⟨hib, hit⟩⟩ := (g.mem_square_iff hδ).mp hq
  have hl := (g.x_lt_x_iff hδ).mp (hbox.1.trans_le hru)
  have hu := (g.x_lt_x_iff hδ).mp (hrl.trans_lt hbox.2.1)
  have hb := (g.y_lt_y_iff hδ).mp (hbox.2.2.1.trans_le hit)
  have ht := (g.y_lt_y_iff hδ).mp (hib.trans_lt hbox.2.2.2)
  have hxl : q.1 ∈ Finset.Icc l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxu : q.1 + 1 ∈ Finset.Icc l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyb : q.2 ∈ Finset.Icc b t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyt : q.2 + 1 ∈ Finset.Icc b t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact ⟨lt_of_le_of_ne hrl (hx _ hxl z hz).symm, lt_of_le_of_ne hru (hx _ hxu z hz),
    lt_of_le_of_ne hib (hy _ hyb z hz).symm, lt_of_le_of_ne hit (hy _ hyt z hz)⟩

/-- If a compact plane set in a grid box misses the grid lines through the box, its occupied
squares give a disjoint compact cover with a representative in each cell. -/
theorem exists_disjoint_compact_spectral_cells (g : Grid) (hδ : 0 < g.δ)
    {S : Set ℂ} (hS : IsCompact S) {l u b t : ℤ}
    (hbox : ∀ z ∈ S, g.x l < z.re ∧ z.re < g.x u ∧ g.y b < z.im ∧ z.im < g.y t)
    (hx : ∀ i ∈ Finset.Icc l u, ∀ z ∈ S, z.re ≠ g.x i)
    (hy : ∀ i ∈ Finset.Icc b t, ∀ z ∈ S, z.im ≠ g.y i) :
    ∃ (Q : Finset (ℤ × ℤ)) (a : Q → ℂ),
      (∀ q : Q, IsCompact (S ∩ g.square q) ∧ a q ∈ S ∩ g.square q ∧
        S ∩ g.square q ⊆ closedBall (a q) (2 * g.δ)) ∧
      Pairwise (fun p q : Q ↦ Disjoint (S ∩ g.square p) (S ∩ g.square q)) ∧
      S = ⋃ q : Q, S ∩ g.square q := by
  obtain ⟨Q, hQ⟩ := g.exists_region hδ hS.isBounded
  have hne (q : Q) : ∃ z, z ∈ S ∩ g.square q := by
    obtain ⟨z, hzq, hzS⟩ := (hQ q).mp q.2
    exact ⟨z, hzS, hzq⟩
  choose a ha using hne
  refine ⟨Q, a, ?_, ?_, ?_⟩
  · intro q
    have hc : IsCompact (g.square q) := isCompact_uIcc.reProdIm isCompact_uIcc
    refine ⟨hS.inter_right hc.isClosed, ha q, fun z hz ↦ ?_⟩
    exact mem_closedBall.mpr (g.dist_le_of_mem_same_square hδ hz.2 (ha q).2)
  · intro p q hpq
    refine Set.disjoint_left.mpr fun z hzp hzq ↦ hpq ?_
    have hi := isInner_of_mem_square_of_avoids_lines g hδ hzp.1 hzp.2 (hbox z hzp.1) hx hy
    exact Subtype.ext (hi.eq_of_mem_square hδ hzq.2).symm
  · ext z
    constructor
    · intro hz
      obtain ⟨q, hzq, -⟩ := g.exists_isInner_add hδ z
      exact mem_iUnion.mpr ⟨⟨q, (hQ q).mpr ⟨z, hzq, hz⟩⟩, hz, hzq⟩
    · intro hz
      obtain ⟨q, hzq⟩ := mem_iUnion.mp hz
      exact hzq.1

/-- A bounded plane set fits inside a finite square box of a prescribed positive mesh. -/
theorem exists_bounding_grid_box (g : Grid) (hδ : 0 < g.δ)
    {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∃ n : ℤ, 0 < n ∧ ∀ z ∈ S,
      g.x (-n) < z.re ∧ z.re < g.x n ∧ g.y (-n) < z.im ∧ z.im < g.y n := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall g.o
  obtain ⟨n, hn⟩ := exists_int_gt (max 0 R / g.δ)
  have hn0 : 0 < n := by
    exact_mod_cast (lt_of_le_of_lt (div_nonneg (le_max_left _ _) hδ.le) hn)
  have hRn : R < (n : ℝ) * g.δ := le_max_right _ _ |>.trans_lt ((div_lt_iff₀ hδ).mp hn)
  refine ⟨n, hn0, fun z hz ↦ ?_⟩
  have hzR : ‖z - g.o‖ ≤ R := by
    simpa only [mem_closedBall, dist_eq_norm] using hR hz
  have hre := abs_le.mp ((abs_re_le_norm (z - g.o)).trans hzR)
  have him := abs_le.mp ((abs_im_le_norm (z - g.o)).trans hzR)
  simp only [x, y, Int.cast_neg, sub_re, sub_im] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end TransitiveOperators.Riesz.Grid
