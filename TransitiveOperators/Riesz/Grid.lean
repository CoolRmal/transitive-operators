module

public import Mathlib

/-!
# Grids of squares in the complex plane

A grid of mesh `δ` with a vertex at `o` cuts the plane into the closed squares
`[o.re + jδ, o.re + (j+1)δ] ×ℂ [o.im + kδ, o.im + (k+1)δ]`, indexed by `(j, k) : ℤ × ℤ`.
For a finite set `Q` of squares, `sqSum Q f` is the sum of the boundary integrals of `f` over the
squares of `Q`, written exactly as in Mathlib's Cauchy–Goursat theorem for rectangles. Edges shared
by two squares of `Q` appear twice with opposite orientations, so `sqSum Q f` only depends on the
values of `f` on the boundary edges of `Q` (`sqSum_eq_bdry`): no integrability is needed for
this cancellation, which is purely algebraic.
-/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory intervalIntegral Metric Filter Topology
open scoped Interval

namespace TransitiveOperators.Riesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `f` over the boundary of the rectangle with lower left corner `z` and upper
right corner `w`, in the form used by Mathlib's Cauchy–Goursat theorem. -/
def rectIntegral (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (re z + y * I)

/-- A grid of squares of side `δ` with a vertex at `o`. -/
structure Grid where
  /-- The side length of the squares. -/
  δ : ℝ
  /-- A vertex of the grid. -/
  o : ℂ

namespace Grid

variable (g : Grid)

/-- The `j`-th vertical grid line is `re = g.x j`. -/
def x (j : ℤ) : ℝ := g.o.re + j * g.δ

/-- The `k`-th horizontal grid line is `im = g.y k`. -/
def y (k : ℤ) : ℝ := g.o.im + k * g.δ

/-- The lower left corner of the square `q`. -/
def corner (q : ℤ × ℤ) : ℂ := ⟨g.x q.1, g.y q.2⟩

/-- The closed square with index `q`. -/
def square (q : ℤ × ℤ) : Set ℂ := [[g.x q.1, g.x (q.1 + 1)]] ×ℂ [[g.y q.2, g.y (q.2 + 1)]]

/-- The horizontal edge from `corner q` to `corner (q + (1, 0))`. -/
def hEdge (q : ℤ × ℤ) : Set ℂ := [[g.x q.1, g.x (q.1 + 1)]] ×ℂ {g.y q.2}

/-- The vertical edge from `corner q` to `corner (q + (0, 1))`. -/
def vEdge (q : ℤ × ℤ) : Set ℂ := {g.x q.1} ×ℂ [[g.y q.2, g.y (q.2 + 1)]]

/-- The integral of `f` along the horizontal edge `hEdge q`, from left to right. -/
def hInt (f : ℂ → E) (q : ℤ × ℤ) : E := ∫ t : ℝ in g.x q.1..g.x (q.1 + 1), f (t + g.y q.2 * I)

/-- The integral of `f` along the vertical edge `vEdge q` with respect to the real parameter `t`
of `g.x q.1 + t * I`, from bottom to top. -/
def vInt (f : ℂ → E) (q : ℤ × ℤ) : E := ∫ t : ℝ in g.y q.2..g.y (q.2 + 1), f (g.x q.1 + t * I)

/-- The sum of the boundary integrals of `f` over the squares of `Q`. -/
def sqSum (Q : Finset (ℤ × ℤ)) (f : ℂ → E) : E :=
  ∑ q ∈ Q, rectIntegral f (g.corner q) (g.corner (q + (1, 1)))

/-- The signed sum over the boundary edges of `Q` of the values `H` on horizontal edges and of
`I • V` on vertical edges. -/
def edgeSum (Q : Finset (ℤ × ℤ)) (H V : ℤ × ℤ → E) : E :=
  (∑ q ∈ Q with q - (0, 1) ∉ Q, H q) - (∑ q ∈ Q with q + (0, 1) ∉ Q, H (q + (0, 1))) +
    I • (∑ q ∈ Q with q + (1, 0) ∉ Q, V (q + (1, 0))) - I • (∑ q ∈ Q with q - (1, 0) ∉ Q, V q)

/-- The integral of `f` over the boundary edges of `Q`. -/
def bdry (Q : Finset (ℤ × ℤ)) (f : ℂ → E) : E := edgeSum Q (g.hInt f) (g.vInt f)

/-- The union of the boundary edges of `Q`. -/
def bdrySet (Q : Finset (ℤ × ℤ)) : Set ℂ :=
  ((⋃ q ∈ Q.filter (· - (0, 1) ∉ Q), g.hEdge q) ∪
      (⋃ q ∈ Q.filter (· + (0, 1) ∉ Q), g.hEdge (q + (0, 1)))) ∪
    ((⋃ q ∈ Q.filter (· + (1, 0) ∉ Q), g.vEdge (q + (1, 0))) ∪
      (⋃ q ∈ Q.filter (· - (1, 0) ∉ Q), g.vEdge q))

/-- `q` indexes a horizontal boundary edge of `Q`: exactly one of the squares `q` (above the
edge `hEdge q`) and `q - (0, 1)` (below it) lies in `Q`. -/
def IsHBdry (Q : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  (q ∈ Q ∧ q - (0, 1) ∉ Q) ∨ (q - (0, 1) ∈ Q ∧ q ∉ Q)

/-- `q` indexes a vertical boundary edge of `Q`: exactly one of the squares `q` (right of the
edge `vEdge q`) and `q - (1, 0)` (left of it) lies in `Q`. -/
def IsVBdry (Q : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop :=
  (q ∈ Q ∧ q - (1, 0) ∉ Q) ∨ (q - (1, 0) ∈ Q ∧ q ∉ Q)

/-- The point `c` lies in the open square with index `q`. -/
def IsInner (q : ℤ × ℤ) (c : ℂ) : Prop :=
  g.x q.1 < c.re ∧ c.re < g.x (q.1 + 1) ∧ g.y q.2 < c.im ∧ c.im < g.y (q.2 + 1)

/-! ### Cancellation of interior edges -/

theorem rectIntegral_corner (f : ℂ → E) (q : ℤ × ℤ) :
    rectIntegral f (g.corner q) (g.corner (q + (1, 1))) =
      g.hInt f q - g.hInt f (q + (0, 1)) + I • g.vInt f (q + (1, 0)) - I • g.vInt f q := by
  simp [rectIntegral, corner, hInt, vInt]

omit [NormedSpace ℂ E] in
theorem sum_sub_sum_shift (Q : Finset (ℤ × ℤ)) (d : ℤ × ℤ) (F : ℤ × ℤ → E) :
    ∑ q ∈ Q, (F q - F (q + d)) =
      (∑ q ∈ Q with q - d ∉ Q, F q) - ∑ q ∈ Q with q + d ∉ Q, F (q + d) := by
  have key : ∑ q ∈ Q with ¬(q - d ∉ Q), F q = ∑ q ∈ Q with ¬(q + d ∉ Q), F (q + d) := by
    refine Finset.sum_nbij' (· - d) (· + d) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [Finset.mem_filter]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Q (fun q => q - d ∉ Q) F,
    ← Finset.sum_filter_add_sum_filter_not Q (fun q => q + d ∉ Q) (fun q => F (q + d)), key]
  abel

/-- Interior edges cancel: the sum of the boundary integrals over the squares of `Q` only involves
the boundary edges of `Q`. -/
theorem sqSum_eq_bdry (Q : Finset (ℤ × ℤ)) (f : ℂ → E) : g.sqSum Q f = g.bdry Q f := by
  have h1 := sum_sub_sum_shift Q (0, 1) (g.hInt f)
  have h2 := sum_sub_sum_shift Q (1, 0) (g.vInt f)
  have : g.sqSum Q f = ∑ q ∈ Q, (g.hInt f q - g.hInt f (q + (0, 1))) -
      I • ∑ q ∈ Q, (g.vInt f q - g.vInt f (q + (1, 0))) := by
    rw [sqSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [rectIntegral_corner, smul_sub]
    abel
  rw [this, h1, h2, bdry, edgeSum, smul_sub]
  abel

/-! ### Algebra of edge sums -/

omit [NormedSpace ℂ E] in
theorem edgeSum_congr_aux {Q : Finset (ℤ × ℤ)} {H H' : ℤ × ℤ → E} (d : ℤ × ℤ)
    (h : ∀ q, ((q ∈ Q ∧ q - d ∉ Q) ∨ (q - d ∈ Q ∧ q ∉ Q)) → H q = H' q) :
    (∑ q ∈ Q with q - d ∉ Q, H q) = (∑ q ∈ Q with q - d ∉ Q, H' q) ∧
      (∑ q ∈ Q with q + d ∉ Q, H (q + d)) = (∑ q ∈ Q with q + d ∉ Q, H' (q + d)) :=
  ⟨Finset.sum_congr rfl fun q hq => h q (Or.inl (Finset.mem_filter.1 hq)),
    Finset.sum_congr rfl fun q hq => h _ (Or.inr (by
      rw [add_sub_cancel_right]; exact Finset.mem_filter.1 hq))⟩

theorem edgeSum_congr {Q : Finset (ℤ × ℤ)} {H H' V V' : ℤ × ℤ → E}
    (hH : ∀ q, IsHBdry Q q → H q = H' q) (hV : ∀ q, IsVBdry Q q → V q = V' q) :
    edgeSum Q H V = edgeSum Q H' V' := by
  obtain ⟨e1, e2⟩ := edgeSum_congr_aux (0, 1) hH
  obtain ⟨e4, e3⟩ := edgeSum_congr_aux (1, 0) hV
  rw [edgeSum, edgeSum, e1, e2, e3, e4]

theorem edgeSum_add (Q : Finset (ℤ × ℤ)) (H V H' V' : ℤ × ℤ → E) :
    edgeSum Q (fun q => H q + H' q) (fun q => V q + V' q) = edgeSum Q H V + edgeSum Q H' V' := by
  simp only [edgeSum, Finset.sum_add_distrib, smul_add]
  abel

theorem edgeSum_sub (Q : Finset (ℤ × ℤ)) (H V H' V' : ℤ × ℤ → E) :
    edgeSum Q (fun q => H q - H' q) (fun q => V q - V' q) = edgeSum Q H V - edgeSum Q H' V' := by
  simp only [edgeSum, Finset.sum_sub_distrib, smul_sub]
  abel

theorem edgeSum_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (Φ : E →ₗ[ℂ] F)
    (Q : Finset (ℤ × ℤ)) (H V : ℤ × ℤ → E) :
    edgeSum Q (fun q => Φ (H q)) (fun q => Φ (V q)) = Φ (edgeSum Q H V) := by
  simp only [edgeSum, map_sub, map_add, map_smul, map_sum]

theorem edgeSum_smul_const (Q : Finset (ℤ × ℤ)) (H V : ℤ × ℤ → ℂ) (v : E) :
    edgeSum Q (fun q => H q • v) (fun q => V q • v) = edgeSum Q H V • v := by
  simp only [edgeSum, Finset.sum_smul, sub_smul, add_smul, smul_assoc]

/-- `edgeSum` is continuous in parameters on which the values on the boundary edges depend
continuously. -/
theorem continuousAt_edgeSum {X : Type*} [TopologicalSpace X] {Q : Finset (ℤ × ℤ)}
    {H V : X → ℤ × ℤ → E} {x₀ : X} (hH : ∀ q, IsHBdry Q q → ContinuousAt (fun x => H x q) x₀)
    (hV : ∀ q, IsVBdry Q q → ContinuousAt (fun x => V x q) x₀) :
    ContinuousAt (fun x => edgeSum Q (H x) (V x)) x₀ := by
  unfold edgeSum
  refine ((ContinuousAt.sub ?_ ?_).add (ContinuousAt.const_smul ?_ _)).sub
    (ContinuousAt.const_smul ?_ _) <;>
    refine tendsto_finsetSum _ fun q hq => ?_ <;> rw [Finset.mem_filter] at hq
  · exact hH q (Or.inl hq)
  · exact hH _ (Or.inr (by rw [add_sub_cancel_right]; exact hq))
  · exact hV _ (Or.inr (by rw [add_sub_cancel_right]; exact hq))
  · exact hV q (Or.inl hq)

/-- `edgeSum` is differentiable in parameters on which the values on the boundary edges depend
differentiably. -/
theorem differentiableAt_edgeSum {Q : Finset (ℤ × ℤ)} {H V : ℂ → ℤ × ℤ → E} {z₀ : ℂ}
    (hH : ∀ q, IsHBdry Q q → DifferentiableAt ℂ (fun z => H z q) z₀)
    (hV : ∀ q, IsVBdry Q q → DifferentiableAt ℂ (fun z => V z q) z₀) :
    DifferentiableAt ℂ (fun z => edgeSum Q (H z) (V z)) z₀ := by
  unfold edgeSum
  refine ((DifferentiableAt.sub ?_ ?_).add (DifferentiableAt.const_smul ?_ _)).sub
    (DifferentiableAt.const_smul ?_ _) <;>
    refine DifferentiableAt.fun_sum fun q hq => ?_ <;> rw [Finset.mem_filter] at hq
  · exact hH q (Or.inl hq)
  · exact hH _ (Or.inr (by rw [add_sub_cancel_right]; exact hq))
  · exact hV _ (Or.inr (by rw [add_sub_cancel_right]; exact hq))
  · exact hV q (Or.inl hq)

/-! ### Edges and squares -/

theorem mem_square {q : ℤ × ℤ} {z : ℂ} :
    z ∈ g.square q ↔ z.re ∈ [[g.x q.1, g.x (q.1 + 1)]] ∧ z.im ∈ [[g.y q.2, g.y (q.2 + 1)]] :=
  mem_reProdIm

theorem hEdge_subset_square (q : ℤ × ℤ) : g.hEdge q ⊆ g.square q := by
  intro z hz
  simp only [hEdge, mem_reProdIm, mem_singleton_iff] at hz
  exact mem_reProdIm.2 ⟨hz.1, hz.2 ▸ left_mem_uIcc⟩

theorem hEdge_add_subset_square (q : ℤ × ℤ) : g.hEdge (q + (0, 1)) ⊆ g.square q := by
  intro z hz
  simp only [hEdge, mem_reProdIm, mem_singleton_iff, Prod.fst_add, Prod.snd_add, add_zero] at hz
  exact mem_reProdIm.2 ⟨hz.1, hz.2 ▸ right_mem_uIcc⟩

theorem vEdge_subset_square (q : ℤ × ℤ) : g.vEdge q ⊆ g.square q := by
  intro z hz
  simp only [vEdge, mem_reProdIm, mem_singleton_iff] at hz
  exact mem_reProdIm.2 ⟨hz.1 ▸ left_mem_uIcc, hz.2⟩

theorem vEdge_add_subset_square (q : ℤ × ℤ) : g.vEdge (q + (1, 0)) ⊆ g.square q := by
  intro z hz
  simp only [vEdge, mem_reProdIm, mem_singleton_iff, Prod.fst_add, Prod.snd_add, add_zero] at hz
  exact mem_reProdIm.2 ⟨hz.1 ▸ right_mem_uIcc, hz.2⟩

theorem hEdge_subset_bdrySet {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ Q) (h : q - (0, 1) ∉ Q) :
    g.hEdge q ⊆ g.bdrySet Q := fun _ hz =>
  Or.inl <| Or.inl <| mem_biUnion (Finset.mem_filter.2 ⟨hq, h⟩) hz

theorem hEdge_add_subset_bdrySet {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ Q)
    (h : q + (0, 1) ∉ Q) : g.hEdge (q + (0, 1)) ⊆ g.bdrySet Q := fun _ hz =>
  Or.inl <| Or.inr <| mem_biUnion (Finset.mem_filter.2 ⟨hq, h⟩) hz

theorem vEdge_add_subset_bdrySet {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ Q)
    (h : q + (1, 0) ∉ Q) : g.vEdge (q + (1, 0)) ⊆ g.bdrySet Q := fun _ hz =>
  Or.inr <| Or.inl <| mem_biUnion (Finset.mem_filter.2 ⟨hq, h⟩) hz

theorem vEdge_subset_bdrySet {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ Q) (h : q - (1, 0) ∉ Q) :
    g.vEdge q ⊆ g.bdrySet Q := fun _ hz =>
  Or.inr <| Or.inr <| mem_biUnion (Finset.mem_filter.2 ⟨hq, h⟩) hz

theorem hEdge_subset_bdrySet_of_isHBdry {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (h : IsHBdry Q q) :
    g.hEdge q ⊆ g.bdrySet Q := by
  rcases h with ⟨hq, h⟩ | ⟨hq, h⟩
  · exact g.hEdge_subset_bdrySet hq h
  · have := g.hEdge_add_subset_bdrySet hq (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at this

theorem vEdge_subset_bdrySet_of_isVBdry {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (h : IsVBdry Q q) :
    g.vEdge q ⊆ g.bdrySet Q := by
  rcases h with ⟨hq, h⟩ | ⟨hq, h⟩
  · exact g.vEdge_subset_bdrySet hq h
  · have := g.vEdge_add_subset_bdrySet hq (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at this

/-- A point of a boundary edge of `Q` lies in a square of `Q` and in a square not in `Q`. -/
theorem exists_of_mem_bdrySet {Q : Finset (ℤ × ℤ)} {z : ℂ} (hz : z ∈ g.bdrySet Q) :
    ∃ q ∈ Q, z ∈ g.square q ∧ ∃ q' ∉ Q, z ∈ g.square q' := by
  simp only [bdrySet, mem_union, mem_iUnion, Finset.mem_filter, exists_prop] at hz
  rcases hz with ((⟨q, ⟨hq, h⟩, hz⟩ | ⟨q, ⟨hq, h⟩, hz⟩) | (⟨q, ⟨hq, h⟩, hz⟩ | ⟨q, ⟨hq, h⟩, hz⟩))
  · refine ⟨q, hq, g.hEdge_subset_square q hz, q - (0, 1), h, ?_⟩
    have := g.hEdge_add_subset_square (q - (0, 1))
    rw [sub_add_cancel] at this
    exact this hz
  · exact ⟨q, hq, g.hEdge_add_subset_square q hz, q + (0, 1), h, g.hEdge_subset_square _ hz⟩
  · exact ⟨q, hq, g.vEdge_add_subset_square q hz, q + (1, 0), h, g.vEdge_subset_square _ hz⟩
  · refine ⟨q, hq, g.vEdge_subset_square q hz, q - (1, 0), h, ?_⟩
    have := g.vEdge_add_subset_square (q - (1, 0))
    rw [sub_add_cancel] at this
    exact this hz

/-! ### Cauchy–Goursat for unions of squares -/

theorem sqSum_eq_zero {Q : Finset (ℤ × ℤ)} {f : ℂ → E}
    (hf : ∀ q ∈ Q, DifferentiableOn ℂ f (g.square q)) : g.sqSum Q f = 0 :=
  Finset.sum_eq_zero fun q hq =>
    integral_boundary_rect_eq_zero_of_differentiableOn f _ _ (hf q hq)

/-! ### Geometry of the grid -/

variable {g}

theorem x_le_x_iff (hδ : 0 < g.δ) {j k : ℤ} : g.x j ≤ g.x k ↔ j ≤ k := by
  simp only [x, add_le_add_iff_left, mul_le_mul_iff_of_pos_right hδ, Int.cast_le]

theorem x_lt_x_iff (hδ : 0 < g.δ) {j k : ℤ} : g.x j < g.x k ↔ j < k := by
  simp only [x, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right hδ, Int.cast_lt]

theorem y_le_y_iff (hδ : 0 < g.δ) {j k : ℤ} : g.y j ≤ g.y k ↔ j ≤ k := by
  simp only [y, add_le_add_iff_left, mul_le_mul_iff_of_pos_right hδ, Int.cast_le]

theorem y_lt_y_iff (hδ : 0 < g.δ) {j k : ℤ} : g.y j < g.y k ↔ j < k := by
  simp only [y, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right hδ, Int.cast_lt]

theorem mem_square_iff (hδ : 0 < g.δ) {q : ℤ × ℤ} {z : ℂ} :
    z ∈ g.square q ↔ (g.x q.1 ≤ z.re ∧ z.re ≤ g.x (q.1 + 1)) ∧
      (g.y q.2 ≤ z.im ∧ z.im ≤ g.y (q.2 + 1)) := by
  rw [mem_square, uIcc_of_le ((x_le_x_iff hδ).2 (by omega)),
    uIcc_of_le ((y_le_y_iff hδ).2 (by omega)), mem_Icc, mem_Icc]

/-- Two squares with a common point are adjacent. -/
theorem abs_sub_le_one_of_mem_square (hδ : 0 < g.δ) {q q' : ℤ × ℤ} {z : ℂ}
    (h : z ∈ g.square q) (h' : z ∈ g.square q') : |q'.1 - q.1| ≤ 1 ∧ |q'.2 - q.2| ≤ 1 := by
  rw [mem_square_iff hδ] at h h'
  have a1 : q'.1 ≤ q.1 + 1 := (x_le_x_iff hδ).1 (h'.1.1.trans h.1.2)
  have a2 : q.1 ≤ q'.1 + 1 := (x_le_x_iff hδ).1 (h.1.1.trans h'.1.2)
  have b1 : q'.2 ≤ q.2 + 1 := (y_le_y_iff hδ).1 (h'.2.1.trans h.2.2)
  have b2 : q.2 ≤ q'.2 + 1 := (y_le_y_iff hδ).1 (h.2.1.trans h'.2.2)
  constructor <;> rw [abs_le] <;> constructor <;> omega

theorem IsInner.mem_square {q : ℤ × ℤ} {c : ℂ} (h : g.IsInner q c) : c ∈ g.square q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact mem_reProdIm.2 ⟨mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩), mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩

/-- A point of an open square lies in no other closed square. -/
theorem IsInner.eq_of_mem_square (hδ : 0 < g.δ) {q q' : ℤ × ℤ} {c : ℂ} (h : g.IsInner q c)
    (h' : c ∈ g.square q') : q' = q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [mem_square_iff hδ] at h'
  have a1 : q'.1 < q.1 + 1 := (x_lt_x_iff hδ).1 (h'.1.1.trans_lt h2)
  have a2 : q.1 < q'.1 + 1 := (x_lt_x_iff hδ).1 (h1.trans_le h'.1.2)
  have b1 : q'.2 < q.2 + 1 := (y_lt_y_iff hδ).1 (h'.2.1.trans_lt h4)
  have b2 : q.2 < q'.2 + 1 := (y_lt_y_iff hδ).1 (h3.trans_le h'.2.2)
  ext <;> omega

/-- Every point `c` lies in a square `q` whose open interior contains `c + t (1 + i)` for all
small `t > 0`. -/
theorem exists_isInner_add (hδ : 0 < g.δ) (c : ℂ) :
    ∃ q, c ∈ g.square q ∧ ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, g.IsInner q (c + t * (1 + I)) := by
  set j := ⌊(c.re - g.o.re) / g.δ⌋
  set k := ⌊(c.im - g.o.im) / g.δ⌋
  have hj1 : g.x j ≤ c.re := by
    have := Int.floor_le ((c.re - g.o.re) / g.δ)
    rw [le_div_iff₀ hδ] at this
    simp only [x]; linarith
  have hj2 : c.re < g.x (j + 1) := by
    have := Int.lt_floor_add_one ((c.re - g.o.re) / g.δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [x]; push_cast; linarith
  have hk1 : g.y k ≤ c.im := by
    have := Int.floor_le ((c.im - g.o.im) / g.δ)
    rw [le_div_iff₀ hδ] at this
    simp only [y]; linarith
  have hk2 : c.im < g.y (k + 1) := by
    have := Int.lt_floor_add_one ((c.im - g.o.im) / g.δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [y]; push_cast; linarith
  refine ⟨(j, k), (mem_square_iff hδ).2 ⟨⟨hj1, hj2.le⟩, ⟨hk1, hk2.le⟩⟩,
    min (g.x (j + 1) - c.re) (g.y (k + 1) - c.im), lt_min (by linarith) (by linarith), ?_⟩
  rintro t ⟨ht0, ht⟩
  have h1 := ht.trans_le (min_le_left _ _)
  have h2 := ht.trans_le (min_le_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- Points of adjacent squares are at distance at most `4δ`. -/
theorem dist_le_of_mem_square (hδ : 0 < g.δ) {q q' : ℤ × ℤ} {z w : ℂ} (hz : z ∈ g.square q)
    (hw : w ∈ g.square q') (h1 : |q'.1 - q.1| ≤ 1) (h2 : |q'.2 - q.2| ≤ 1) :
    dist z w ≤ 4 * g.δ := by
  rw [mem_square_iff hδ] at hz hw
  rw [abs_le] at h1 h2
  have c1 : ((q.1 : ℝ) - 1) ≤ q'.1 := by exact_mod_cast (by omega : q.1 - 1 ≤ q'.1)
  have c2 : (q'.1 : ℝ) ≤ q.1 + 1 := by exact_mod_cast (by omega : q'.1 ≤ q.1 + 1)
  have c3 : ((q.2 : ℝ) - 1) ≤ q'.2 := by exact_mod_cast (by omega : q.2 - 1 ≤ q'.2)
  have c4 : (q'.2 : ℝ) ≤ q.2 + 1 := by exact_mod_cast (by omega : q'.2 ≤ q.2 + 1)
  simp only [x, y] at hz hw
  push_cast at hz hw
  have e1 : |z.re - w.re| ≤ 2 * g.δ := by
    rw [abs_le]; constructor <;> nlinarith
  have e2 : |z.im - w.im| ≤ 2 * g.δ := by
    rw [abs_le]; constructor <;> nlinarith
  calc dist z w = ‖z - w‖ := dist_eq_norm z w
    _ ≤ |(z - w).re| + |(z - w).im| := norm_le_abs_re_add_abs_im _
    _ ≤ 2 * g.δ + 2 * g.δ := by simpa using add_le_add e1 e2
    _ = 4 * g.δ := by ring

/-! ### The squares meeting a bounded set, and their neighbours -/

theorem abs_le_of_mem_square (hδ : 0 < g.δ) {q : ℤ × ℤ} {z : ℂ} {R : ℝ} (hz : z ∈ g.square q)
    (hR : dist z g.o ≤ R) :
    q.1 ∈ Icc (-(⌈R / g.δ⌉ + 1)) (⌈R / g.δ⌉ + 1) ∧ q.2 ∈ Icc (-(⌈R / g.δ⌉ + 1)) (⌈R / g.δ⌉ + 1) := by
  rw [mem_square_iff hδ] at hz
  simp only [x, y] at hz
  push_cast at hz
  have hre : |z.re - g.o.re| ≤ R := by
    have := abs_re_le_norm (z - g.o)
    rw [← dist_eq_norm] at this
    simpa using this.trans hR
  have him : |z.im - g.o.im| ≤ R := by
    have := abs_im_le_norm (z - g.o)
    rw [← dist_eq_norm] at this
    simpa using this.trans hR
  rw [abs_le] at hre him
  have hc := Int.le_ceil (R / g.δ)
  have key : ∀ j : ℤ, ∀ s : ℝ, -R ≤ s → s ≤ R → j * g.δ ≤ s → s ≤ (j + 1) * g.δ →
      j ∈ Icc (-(⌈R / g.δ⌉ + 1)) (⌈R / g.δ⌉ + 1) := by
    intro j s hs1 hs2 hj1 hj2
    have u1 : (j : ℝ) ≤ R / g.δ := by rw [le_div_iff₀ hδ]; linarith
    have u2 : -(R / g.δ) ≤ j + 1 := by
      rw [← neg_div, div_le_iff₀ hδ]; linarith
    constructor
    · have : (-(⌈R / g.δ⌉ + 1) : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have : (j : ℝ) ≤ (⌈R / g.δ⌉ + 1 : ℤ) := by push_cast; linarith
      exact_mod_cast this
  exact ⟨key q.1 (z.re - g.o.re) (by linarith) (by linarith) (by linarith) (by linarith),
    key q.2 (z.im - g.o.im) (by linarith) (by linarith) (by linarith) (by linarith)⟩

/-- The squares meeting a bounded set form a finite set. -/
theorem exists_region (hδ : 0 < g.δ) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ Q : Finset (ℤ × ℤ), ∀ q, q ∈ Q ↔ (g.square q ∩ K).Nonempty := by
  classical
  obtain ⟨R, hR⟩ := hK.subset_closedBall g.o
  set N : ℤ := ⌈R / g.δ⌉ + 1
  refine ⟨(Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter fun q => (g.square q ∩ K).Nonempty,
    fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨z, hzq, hzK⟩
  have := abs_le_of_mem_square hδ hzq (mem_closedBall.1 (hR hzK))
  exact ⟨this.1, this.2⟩

/-- The squares sharing at least a corner with a square of `Q`. -/
def nbhd (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Q ×ˢ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1)).image fun p => p.1 + p.2

theorem mem_nbhd {Q : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ nbhd Q ↔ ∃ q₀ ∈ Q, |q.1 - q₀.1| ≤ 1 ∧ |q.2 - q₀.2| ≤ 1 := by
  simp only [nbhd, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨q₀, d⟩, ⟨hq₀, ⟨hd1, hd2⟩, hd3, hd4⟩, rfl⟩
    dsimp only at hd1 hd2 hd3 hd4 ⊢
    refine ⟨q₀, hq₀, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] <;>
      rw [abs_le] <;> constructor <;> omega
  · rintro ⟨q₀, hq₀, h1, h2⟩
    rw [abs_le] at h1 h2
    refine ⟨⟨q₀, (q.1 - q₀.1, q.2 - q₀.2)⟩, ⟨hq₀, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> dsimp only <;>
      try omega
    ext <;> simp

theorem subset_nbhd (Q : Finset (ℤ × ℤ)) : Q ⊆ nbhd Q := fun q hq =>
  mem_nbhd.2 ⟨q, hq, by simp, by simp⟩

section region

variable {K : Set ℂ} {Q : Finset (ℤ × ℤ)}

theorem notMem_of_mem_square (hQ : ∀ q, q ∈ Q ↔ (g.square q ∩ K).Nonempty) {q : ℤ × ℤ}
    (hq : q ∉ Q) {z : ℂ} (hz : z ∈ g.square q) : z ∉ K := fun hzK =>
  hq ((hQ q).2 ⟨z, hz, hzK⟩)

theorem exists_dist_le_of_mem_nbhd (hδ : 0 < g.δ) (hQ : ∀ q, q ∈ Q ↔ (g.square q ∩ K).Nonempty)
    {q : ℤ × ℤ} (hq : q ∈ nbhd Q) {z : ℂ} (hz : z ∈ g.square q) :
    ∃ p ∈ K, dist z p ≤ 4 * g.δ := by
  obtain ⟨q₀, hq₀, h1, h2⟩ := mem_nbhd.1 hq
  obtain ⟨p, hp, hpK⟩ := (hQ q₀).1 hq₀
  refine ⟨p, hpK, dist_le_of_mem_square hδ hz hp ?_ ?_⟩
  · rw [abs_sub_comm]; exact h1
  · rw [abs_sub_comm]; exact h2

/-- Boundary points of `Q` are not in `K` but close to `K`. -/
theorem mem_bdrySet_region (hδ : 0 < g.δ) (hQ : ∀ q, q ∈ Q ↔ (g.square q ∩ K).Nonempty)
    {z : ℂ} (hz : z ∈ g.bdrySet Q) : z ∉ K ∧ ∃ p ∈ K, dist z p ≤ 4 * g.δ := by
  obtain ⟨q, hq, hzq, q', hq', hzq'⟩ := g.exists_of_mem_bdrySet hz
  exact ⟨g.notMem_of_mem_square hQ hq' hzq',
    g.exists_dist_le_of_mem_nbhd hδ hQ (subset_nbhd Q hq) hzq⟩

/-- Boundary points of `nbhd Q` are not in `K` but close to `K`. -/
theorem mem_bdrySet_nbhd (hδ : 0 < g.δ) (hQ : ∀ q, q ∈ Q ↔ (g.square q ∩ K).Nonempty)
    {z : ℂ} (hz : z ∈ g.bdrySet (nbhd Q)) : z ∉ K ∧ ∃ p ∈ K, dist z p ≤ 4 * g.δ := by
  obtain ⟨q, hq, hzq, q', hq', hzq'⟩ := g.exists_of_mem_bdrySet hz
  exact ⟨g.notMem_of_mem_square hQ (fun h => hq' (subset_nbhd Q h)) hzq',
    g.exists_dist_le_of_mem_nbhd hδ hQ hq hzq⟩

/-- The squares of `Q` stay away from the boundary of `nbhd Q`. -/
theorem notMem_bdrySet_nbhd (hδ : 0 < g.δ) {q : ℤ × ℤ} (hq : q ∈ Q) {z : ℂ}
    (hz : z ∈ g.square q) : z ∉ g.bdrySet (nbhd Q) := by
  intro h
  obtain ⟨-, -, -, q', hq', hzq'⟩ := g.exists_of_mem_bdrySet h
  exact hq' (mem_nbhd.2 ⟨q, hq, abs_sub_le_one_of_mem_square hδ hz hzq'⟩)

end region

end Grid

end TransitiveOperators.Riesz
