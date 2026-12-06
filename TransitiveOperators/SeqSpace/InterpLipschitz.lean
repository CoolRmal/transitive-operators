module

public import Mathlib

/-!
# Lipschitz calculus for the interpolation lemma

Elementary estimates used in the proof of `exists_interpolation`
(`TransitiveOperators/SeqSpace/Interpolation.lean`). Throughout, `β` is a bounded bilinear map.

* `lipschitzOnWith_bilin`: if `f` and `g` are bounded and Lipschitz on a set, so is
  `x ↦ β (f x) (g x)`, with `Lip ≤ ‖β‖ (Lip f · sup ‖g‖ + sup ‖f‖ · Lip g)`.
* `lipschitzWith_bilin_of_vanish`: the same for a bounded Lipschitz `f` vanishing off a set `s`
  and a Lipschitz `g` that is only bounded on `s` (a cutoff with bounded support times a
  Lipschitz field).
* `lipschitzWith_bilin_of_local`: the same when `g` is only Lipschitz and bounded on the closed
  `δ`-thickening of `s`; the jump across the thickening costs `2 sup ‖g‖ sup ‖f‖ / δ`.
* `exists_inverse_lipschitzOn`: if a Lipschitz map `u` into a complete normed ring takes unit
  values on a compact set `s`, then `Ring.inverse ∘ u` is bounded and Lipschitz on a closed
  thickening of `s` (by the resolvent identity `a⁻¹ - b⁻¹ = a⁻¹ (b - a) b⁻¹`).
* `cutoff`: the radial cutoff `max 0 (min 1 (2 - ‖y‖))`, its rescaling `cut r` (`1` on the
  ball of radius `r`, `0` off the ball of radius `2 r`), and the Lipschitz bound for
  `y ↦ cutoff y • β y y` (`exists_lipschitzWith_cutoff_smul`).
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped NNReal

namespace TransitiveOperators.Interp

section Bilin

variable {X : Type*} [PseudoMetricSpace X] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F G K : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] [SeminormedAddCommGroup K] [NormedSpace 𝕜 K]

theorem norm_bilin_sub_le (β : F →L[𝕜] G →L[𝕜] K) (a a' : F) (b b' : G) :
    ‖β a b - β a' b'‖ ≤ ‖β‖ * ‖a - a'‖ * ‖b‖ + ‖β‖ * ‖a'‖ * ‖b - b'‖ := by
  have h : β a b - β a' b' = β (a - a') b + β a' (b - b') := by
    simp only [map_sub, sub_apply]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (β.le_opNorm₂ _ _) (β.le_opNorm₂ _ _))

theorem norm_bilin_le (β : F →L[𝕜] G →L[𝕜] K) {a : F} {b : G} {Ca Cb : ℝ≥0}
    (ha : ‖a‖ ≤ Ca) (hb : ‖b‖ ≤ Cb) : ‖β a b‖ ≤ ↑(‖β‖₊ * Ca * Cb) := by
  push_cast
  exact (β.le_opNorm₂ a b).trans (by gcongr)

theorem norm_apply_le (A : F →L[𝕜] G) {a : F} {C : ℝ≥0} (ha : ‖a‖ ≤ C) :
    ‖A a‖ ≤ ↑(‖A‖₊ * C) := by
  push_cast
  exact (A.le_opNorm a).trans (by gcongr)

/-- A bounded bilinear map of two maps that are bounded and Lipschitz on `s`. -/
theorem lipschitzOnWith_bilin (β : F →L[𝕜] G →L[𝕜] K) {f : X → F} {g : X → G} {s : Set X}
    {Lf Lg Cf Cg : ℝ≥0} (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ Cf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Cg) :
    LipschitzOnWith (‖β‖₊ * (Lf * Cg + Cf * Lg)) (fun x => β (f x) (g x)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hg.dist_le_mul x hx y hy
  have h3 := hgb x hx
  have h4 := hfb y hy
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖β (f x) (g x) - β (f y) (g y)‖
      ≤ ‖β‖ * ‖f x - f y‖ * ‖g x‖ + ‖β‖ * ‖f y‖ * ‖g x - g y‖ := norm_bilin_sub_le β _ _ _ _
    _ ≤ ‖β‖ * (Lf * dist x y) * Cg + ‖β‖ * Cf * (Lg * dist x y) := by gcongr
    _ = ↑(‖β‖₊ * (Lf * Cg + Cf * Lg)) * dist x y := by push_cast; ring

/-- A bounded bilinear map of two bounded Lipschitz maps. -/
theorem lipschitzWith_bilin (β : F →L[𝕜] G →L[𝕜] K) {f : X → F} {g : X → G}
    {Lf Lg Cf Cg : ℝ≥0} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfb : ∀ x, ‖f x‖ ≤ Cf) (hgb : ∀ x, ‖g x‖ ≤ Cg) :
    LipschitzWith (‖β‖₊ * (Lf * Cg + Cf * Lg)) (fun x => β (f x) (g x)) := by
  rw [← lipschitzOnWith_univ] at hf hg ⊢
  exact lipschitzOnWith_bilin β hf hg (fun x _ => hfb x) (fun x _ => hgb x)

/-- `f` is bounded, Lipschitz and vanishes off `s`; `g` is Lipschitz and bounded on `s`. -/
theorem lipschitzWith_bilin_of_vanish (β : F →L[𝕜] G →L[𝕜] K) {f : X → F} {g : X → G}
    {s : Set X} {Lf Lg Cf Cg : ℝ≥0} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfb : ∀ x, ‖f x‖ ≤ Cf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Cg) (hfs : ∀ x ∉ s, f x = 0) :
    LipschitzWith (‖β‖₊ * (Lf * Cg + Cf * Lg)) (fun x => β (f x) (g x)) := by
  have key : ∀ x ∈ s, ∀ y, dist (β (f x) (g x)) (β (f y) (g y)) ≤
      ↑(‖β‖₊ * (Lf * Cg + Cf * Lg)) * dist x y := by
    intro x hx y
    have h1 := hf.dist_le_mul x y
    have h2 := hg.dist_le_mul x y
    have h3 := hgb x hx
    have h4 := hfb y
    rw [dist_eq_norm] at h1 h2 ⊢
    calc ‖β (f x) (g x) - β (f y) (g y)‖
        ≤ ‖β‖ * ‖f x - f y‖ * ‖g x‖ + ‖β‖ * ‖f y‖ * ‖g x - g y‖ :=
          norm_bilin_sub_le β _ _ _ _
      _ ≤ ‖β‖ * (Lf * dist x y) * Cg + ‖β‖ * Cf * (Lg * dist x y) := by gcongr
      _ = ↑(‖β‖₊ * (Lf * Cg + Cf * Lg)) * dist x y := by push_cast; ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ s
  · exact key x hx y
  by_cases hy : y ∈ s
  · rw [dist_comm, dist_comm x]
    exact key y hy x
  rw [hfs x hx, hfs y hy]
  simp only [map_zero, zero_apply, dist_self]
  positivity

/-- `f` is bounded, Lipschitz and vanishes off `s`; `g` is bounded and Lipschitz on the closed
`δ`-thickening of `s`. -/
theorem lipschitzWith_bilin_of_local (β : F →L[𝕜] G →L[𝕜] K) {g : X → F} {f : X → G}
    {s : Set X} {δ Lg Lf Cg Cf : ℝ≥0} (hδ : 0 < δ)
    (hg : LipschitzOnWith Lg g (cthickening δ s)) (hgb : ∀ x ∈ cthickening δ s, ‖g x‖ ≤ Cg)
    (hf : LipschitzWith Lf f) (hfb : ∀ x, ‖f x‖ ≤ Cf) (hfs : ∀ x ∉ s, f x = 0) :
    LipschitzWith (‖β‖₊ * (Lg * Cf + Cg * Lf + 2 * Cg * Cf / δ)) (fun x => β (g x) (f x)) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have key : ∀ x ∈ s, ∀ y, dist (β (g x) (f x)) (β (g y) (f y)) ≤
      ↑(‖β‖₊ * (Lg * Cf + Cg * Lf + 2 * Cg * Cf / δ)) * dist x y := by
    intro x hx y
    have hxs : x ∈ cthickening (δ : ℝ) s := self_subset_cthickening s hx
    have hβ := norm_nonneg β
    have hd := dist_nonneg (x := x) (y := y)
    rcases le_or_gt (dist x y) δ with hxy | hxy
    · have hys : y ∈ cthickening (δ : ℝ) s :=
        mem_cthickening_of_dist_le y x δ s hx (by rwa [dist_comm])
      have h1 := hg.dist_le_mul x hxs y hys
      have h2 := hf.dist_le_mul x y
      have h3 := hfb x
      have h4 := hgb y hys
      rw [dist_eq_norm] at h1 h2 ⊢
      calc ‖β (g x) (f x) - β (g y) (f y)‖
          ≤ ‖β‖ * ‖g x - g y‖ * ‖f x‖ + ‖β‖ * ‖g y‖ * ‖f x - f y‖ :=
            norm_bilin_sub_le β _ _ _ _
        _ ≤ ‖β‖ * (Lg * dist x y) * Cf + ‖β‖ * Cg * (Lf * dist x y) := by gcongr
        _ ≤ ↑(‖β‖₊ * (Lg * Cf + Cg * Lf + 2 * Cg * Cf / δ)) * dist x y := by
            push_cast
            have : 0 ≤ ‖β‖ * (2 * Cg * Cf / δ) * dist x y := by positivity
            nlinarith
    · have bx : ‖β (g x) (f x)‖ ≤ ‖β‖ * Cg * Cf := by
        have := norm_bilin_le β (hgb x hxs) (hfb x)
        push_cast at this
        exact this
      have bys : ‖β (g y) (f y)‖ ≤ ‖β‖ * Cg * Cf := by
        by_cases hys : y ∈ s
        · have := norm_bilin_le β (hgb y (self_subset_cthickening s hys)) (hfb y)
          push_cast at this
          exact this
        · rw [hfs y hys, map_zero, norm_zero]
          positivity
      have hδne : (δ : ℝ) ≠ 0 := hδ'.ne'
      have e1 : ‖β‖ * (2 * Cg * Cf / δ) * δ = 2 * (‖β‖ * Cg * Cf) := by
        field_simp
      rw [dist_eq_norm]
      calc ‖β (g x) (f x) - β (g y) (f y)‖ ≤ ‖β (g x) (f x)‖ + ‖β (g y) (f y)‖ :=
            norm_sub_le _ _
        _ ≤ ‖β‖ * (2 * Cg * Cf / δ) * δ := by rw [e1]; linarith
        _ ≤ ‖β‖ * (2 * Cg * Cf / δ) * dist x y := by gcongr
        _ ≤ ↑(‖β‖₊ * (Lg * Cf + Cg * Lf + 2 * Cg * Cf / δ)) * dist x y := by
            push_cast
            have : 0 ≤ ‖β‖ * (Lg * Cf + Cg * Lf) * dist x y := by positivity
            nlinarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ s
  · exact key x hx y
  by_cases hy : y ∈ s
  · rw [dist_comm, dist_comm x]
    exact key y hy x
  rw [hfs x hx, hfs y hy]
  simp only [map_zero, dist_self]
  positivity

theorem norm_bilin_le_of_local (β : F →L[𝕜] G →L[𝕜] K) {g : X → F} {f : X → G}
    {s : Set X} {δ Cg Cf : ℝ≥0} (hgb : ∀ x ∈ cthickening δ s, ‖g x‖ ≤ Cg)
    (hfb : ∀ x, ‖f x‖ ≤ Cf) (hfs : ∀ x ∉ s, f x = 0) (x : X) :
    ‖β (g x) (f x)‖ ≤ ↑(‖β‖₊ * Cg * Cf) := by
  by_cases hx : x ∈ s
  · exact norm_bilin_le β (hgb x (self_subset_cthickening s hx)) (hfb x)
  · rw [hfs x hx, map_zero, norm_zero]
    positivity

end Bilin

/-- If a Lipschitz map `u` into a complete normed ring takes unit values on a compact set `s`,
then on some closed thickening of `s` its values are units and `Ring.inverse ∘ u` is bounded and
Lipschitz. -/
theorem exists_inverse_lipschitzOn {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {R : Type*} [NormedRing R] [CompleteSpace R] {u : X → R} {Lu : ℝ≥0}
    (hu : LipschitzWith Lu u) {s : Set X} (hs : IsCompact s) (hunit : ∀ x ∈ s, IsUnit (u x)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ C L : ℝ≥0, (∀ x ∈ cthickening δ s, IsUnit (u x)) ∧
      (∀ x ∈ cthickening δ s, ‖Ring.inverse (u x)‖ ≤ C) ∧
      LipschitzOnWith L (fun x => Ring.inverse (u x)) (cthickening δ s) := by
  have hopen : IsOpen {x | IsUnit (u x)} := Units.isOpen.preimage hu.continuous
  obtain ⟨δ, hδ, hsub⟩ := hs.exists_cthickening_subset_open hopen hunit
  have hcont : ContinuousOn (fun x => Ring.inverse (u x)) (cthickening δ s) := by
    intro x hx
    have hux : IsUnit (u x) := hsub hx
    have h := NormedRing.inverse_continuousAt hux.unit
    rw [hux.unit_spec] at h
    exact (h.comp hu.continuous.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hs.cthickening.exists_bound_of_continuousOn hcont
  have hC' : ∀ x ∈ cthickening δ s, ‖Ring.inverse (u x)‖ ≤ C.toNNReal :=
    fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)
  refine ⟨⟨δ, hδ.le⟩, hδ, C.toNNReal, C.toNNReal * Lu * C.toNNReal, fun x hx => hsub hx, hC',
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hx' : IsUnit (u x) := hsub hx
  have hy' : IsUnit (u y) := hsub hy
  have hid : Ring.inverse (u x) * (u y - u x) * Ring.inverse (u y) =
      Ring.inverse (u x) - Ring.inverse (u y) := by
    rw [mul_sub, sub_mul, Ring.mul_inverse_cancel_right _ _ hy', Ring.inverse_mul_cancel _ hx',
      one_mul]
  have h1 : ‖u y - u x‖ ≤ Lu * dist x y := by
    rw [← dist_eq_norm, dist_comm x y]
    exact hu.dist_le_mul y x
  have h2 := hC' x hx
  have h3 := hC' y hy
  rw [dist_eq_norm, ← hid]
  calc ‖Ring.inverse (u x) * (u y - u x) * Ring.inverse (u y)‖
      ≤ ‖Ring.inverse (u x)‖ * ‖u y - u x‖ * ‖Ring.inverse (u y)‖ := norm_mul₃_le
    _ ≤ C.toNNReal * (Lu * dist x y) * C.toNNReal := by gcongr
    _ = ↑(C.toNNReal * Lu * C.toNNReal) * dist x y := by push_cast; ring

/-- A continuous map vanishing outside a ball of a proper space is bounded. -/
theorem exists_bound_of_continuous_of_vanish {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [SeminormedAddCommGroup F] {f : E → F} (hf : Continuous f) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → f z = 0) : ∃ C : ℝ≥0, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C.toNNReal, fun z => ?_⟩
  by_cases hz : R ≤ ‖z‖
  · rw [hR z hz, norm_zero]
    positivity
  · exact (hC z (mem_closedBall_zero_iff.2 (not_le.1 hz).le)).trans (Real.le_coe_toNNReal C)

theorem tsupport_subset_closedBall {E F : Type*} [SeminormedAddCommGroup E] [Zero F]
    {f : E → F} {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → f z = 0) : tsupport f ⊆ closedBall 0 R := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hz (hR z (not_le.1 h).le)

/-- On a compact set `K`, a continuous function positive on `K ∩ A` (`A` closed) is bounded
below there: some `μ > 0` has `φ z < μ → z ∉ A` on `K`. -/
theorem exists_pos_forall_notMem {X : Type*} [TopologicalSpace X] {K A : Set X}
    (hK : IsCompact K) (hA : IsClosed A) {φ : X → ℝ} (hφ : Continuous φ)
    (hpos : ∀ z ∈ K, z ∈ A → 0 < φ z) : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ K, φ z < μ → z ∉ A := by
  rcases (K ∩ A).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz _ hzA => ?_⟩
    have hz' : z ∈ K ∩ A := ⟨hz, hzA⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z₀, hz₀, hmin⟩ := (hK.inter_right hA).exists_isMinOn h hφ.continuousOn
    refine ⟨φ z₀, hpos z₀ hz₀.1 hz₀.2, fun z hz hlt hzA => ?_⟩
    exact absurd (isMinOn_iff.1 hmin z ⟨hz, hzA⟩) (not_le.2 hlt)

section Cutoff

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The radial cutoff `max 0 (min 1 (2 - ‖y‖))`: `1` on the unit ball, `0` off the ball of
radius `2`. -/
def cutoff (y : E) : ℝ := max 0 (min 1 (2 - ‖y‖))

theorem cutoff_nonneg (y : E) : 0 ≤ cutoff y := le_max_left _ _

theorem cutoff_le_one (y : E) : cutoff y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {y : E} (hy : ‖y‖ ≤ 1) : cutoff y = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_eq_zero {y : E} (hy : 2 ≤ ‖y‖) : cutoff y = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

theorem lipschitzWith_cutoff : LipschitzWith 1 (cutoff : E → ℝ) := by
  have h : LipschitzWith 1 (fun y : E => 2 - ‖y‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    calc |2 - ‖x‖ - (2 - ‖y‖)| = |‖y‖ - ‖x‖| := by congr 1; ring
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
  exact (h.const_min 1).const_max 0

end Cutoff

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The cutoff at radius `r`: `1` on the ball of radius `r`, `0` off the ball of radius `2 r`. -/
def cut (r : ℝ) (y : E) : ℝ := cutoff (((r⁻¹ : ℝ) : ℂ) • y)

theorem norm_ofReal_smul (t : ℝ) (y : E) : ‖((t : ℝ) : ℂ) • y‖ = |t| * ‖y‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem cut_nonneg (r : ℝ) (y : E) : 0 ≤ cut r y := cutoff_nonneg _

theorem cut_le_one (r : ℝ) (y : E) : cut r y ≤ 1 := cutoff_le_one _

theorem cut_eq_one {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) : cut r y = 1 := by
  refine cutoff_eq_one ?_
  rw [norm_ofReal_smul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr]
  linarith

theorem cut_eq_zero {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y‖) : cut r y = 0 := by
  refine cutoff_eq_zero ?_
  rw [norm_ofReal_smul, abs_of_pos (inv_pos.2 hr), le_inv_mul_iff₀ hr]
  linarith

theorem lipschitzWith_cut (r : ℝ) : LipschitzWith ‖((r⁻¹ : ℝ) : ℂ)‖₊ (cut r : E → ℝ) := by
  have := (lipschitzWith_cutoff (E := E)).comp (lipschitzWith_smul (β := E) (((r⁻¹ : ℝ) : ℂ)))
  rwa [one_mul] at this

theorem norm_ofReal_cut_le (r : ℝ) (y : E) : ‖((cut r y : ℝ) : ℂ)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_one, Complex.norm_real, Real.norm_of_nonneg (cut_nonneg _ _)]
  exact cut_le_one _ _

/-- `y ↦ cutoff y • β y y` is bounded and Lipschitz. -/
theorem exists_lipschitzWith_cutoff_smul (β : E →L[ℂ] E →L[ℂ] E) :
    ∃ L C : ℝ≥0, LipschitzWith L (fun y => ((cutoff y : ℝ) : ℂ) • β y y) ∧
      ∀ y, ‖((cutoff y : ℝ) : ℂ) • β y y‖ ≤ C := by
  have hball : cthickening ((1 : ℝ≥0) : ℝ) (closedBall (0 : E) 2) = closedBall 0 3 := by
    rw [NNReal.coe_one, cthickening_closedBall zero_le_one zero_le_two]
    norm_num
  have hid : LipschitzOnWith 1 (fun y : E => y) (closedBall 0 3) :=
    LipschitzWith.id.lipschitzOnWith
  have hidb : ∀ y ∈ closedBall (0 : E) 3, ‖y‖ ≤ ((3 : ℝ≥0) : ℝ) := fun y hy => by
    simpa using mem_closedBall_zero_iff.1 hy
  have hg := lipschitzOnWith_bilin β hid hid hidb hidb
  rw [← hball] at hg
  have hgb : ∀ y ∈ cthickening ((1 : ℝ≥0) : ℝ) (closedBall (0 : E) 2),
      ‖β y y‖ ≤ ↑(‖β‖₊ * 3 * 3) := by
    intro y hy
    rw [hball] at hy
    exact norm_bilin_le β (hidb y hy) (hidb y hy)
  have hfL : LipschitzWith 1 (fun y : E => ((cutoff y : ℝ) : ℂ)) := by
    have := Complex.isometry_ofReal.lipschitzWith.comp (lipschitzWith_cutoff (E := E))
    rwa [one_mul] at this
  have hfb : ∀ y : E, ‖((cutoff y : ℝ) : ℂ)‖ ≤ ((1 : ℝ≥0) : ℝ) := fun y => by
    rw [NNReal.coe_one, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg y)]
    exact cutoff_le_one y
  have hfs : ∀ y ∉ closedBall (0 : E) 2, ((cutoff y : ℝ) : ℂ) = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    rw [cutoff_eq_zero hy.le, Complex.ofReal_zero]
  have hL := lipschitzWith_bilin_of_local
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).flip one_pos hg hgb hfL hfb hfs
  refine ⟨_, 4 * ‖β‖₊, hL, fun y => ?_⟩
  rw [norm_smul]
  rcases le_or_gt 2 ‖y‖ with hy | hy
  · rw [cutoff_eq_zero hy, Complex.ofReal_zero, norm_zero, zero_mul]
    positivity
  · have h1 := hfb y
    rw [NNReal.coe_one] at h1
    have hy2 : ‖y‖ ≤ 2 := hy.le
    have h2 : ‖β y y‖ ≤ ‖β‖ * 2 * 2 := (β.le_opNorm₂ y y).trans (by gcongr)
    calc ‖((cutoff y : ℝ) : ℂ)‖ * ‖β y y‖ ≤ 1 * (‖β‖ * 2 * 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ↑(4 * ‖β‖₊) := by push_cast; ring

end Cut

end TransitiveOperators.Interp
