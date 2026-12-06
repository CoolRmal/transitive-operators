module

public import TransitiveOperators.SeqSpace.Basic
public import TransitiveOperators.Tower.Extend

/-!
# Two-norm towers of the sequence-space constructions

Manuscript §4 (l. 411–464), §5 (l. 934–990) and §7 (l. 1258–1270, 1292–1324). A *sequence
step* `E → E'` (`SeqStep p a w`) presents `E'` by coordinates `(u, c, v) ∈ E × M × E` (first
slot, middle, last slot) and carries two norms on each level: the norm of the level (the
manuscript's `X`-norm) is the instance norm, the auxiliary norm (`Y`) is a function `ny`, and

* `‖(u, c, v)‖ = pcomb p ‖v‖ (w ‖u - v‖_Y) ‖c‖` (difference coordinates `(v, u - v, c)`),
* `‖(u, c, v)‖_Y = pcomb p (a^{1/p} ‖u‖_Y) ((1 - a)^{1/p} ‖v‖_Y) ‖c‖`.

The middle `M` carries one norm, used in both (§7, l. 1262–1267: the middle is an ordinary
finite `ℓ^p` block, the same in `X` and `Y`).

A `SeqTower p α ω` is a sequence of such steps `E (m+1) = E m × M m × E m` with weights
`a = α m`, `w = ω m` and `‖·‖_Y = ‖·‖` on level `0`. On it:

* `J m v = (v, 0, v)` is an isometry for both norms (unscaled, l. 414);
* `diag A W B (u, c, v) = (A u, W c, B v)`; in difference coordinates `diag A W A` acts as `A`
  on the head (in `X`), as `A` on the difference (in `Y`) and as `W` on the middle, whence the
  extension estimate `‖diag A W A‖ ≤ max (‖A‖_X, ‖A‖_Y, ‖W‖)` (l. 457–460) and the Y-bound
  `‖diag A W A‖_Y ≤ max (‖A‖_Y, ‖W‖)`; `iterDiag W N A` is the compatible family
  `A, diag A (W N) A, …` (the reference operators of §7, l. 1294–1324);
* `trunc m` is the truncation through level `m` (`z ↦ J^{k-m} (lst^{k-m} z)` on level `k`) and
  the tail estimate `‖iterDiag W m A (z - trunc m z)‖ ≤ max (‖A‖_Y, sup ‖W‖) ‖z - trunc m z‖`
  (l. 460, 1317–1321) only involves the auxiliary bound of `A`;
* `down N K : E (N + K) → E N` takes the last slot repeatedly (the manuscript's `V_m`,
  l. 505–506), with `ν^{1/p} ‖down z‖_Y ≤ ‖z‖_Y` (l. 507–515);
* `blockSum` places differences in the difference coordinates of successive steps; their norm
  is the `ℓ^p` norm of the weighted auxiliary norms (disjointness, l. 445–447, 649–651).

Operator Y-bounds are stated pointwise (`∀ y, ny (A y) ≤ C * ny y`); no Y-operator norm is
defined.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### Scalar facts used for the towers -/

section pcombAux

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Monotonicity of `pcomb` in nonnegative entries. -/
theorem pcomb_le_pcomb_of_nonneg {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haa : a ≤ a') (hbb : b ≤ b') (hcc : c ≤ c') : pcomb p a b c ≤ pcomb p a' b' c' := by
  refine pcomb_le_pcomb ?_ ?_ ?_
  · rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa)]
  · rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb)]
  · rwa [abs_of_nonneg hc, abs_of_nonneg (hc.trans hcc)]

/-- `pcomb` is at most the sum of the moduli of its entries. -/
theorem pcomb_le_abs_add_abs_add_abs (a b c : ℝ) : pcomb p a b c ≤ |a| + |b| + |c| := by
  have h1 := pcomb_add_le (p := p) a 0 0 0 b c
  have h2 := pcomb_add_le (p := p) 0 b 0 0 0 c
  simp only [add_zero, zero_add] at h1 h2
  rw [pcomb_left] at h1
  rw [pcomb_mid, pcomb_right] at h2
  linarith

/-- One more coordinate of a finite `ℓ^p` vector is one `pcomb` step (`secNorm_succ` from `0`). -/
theorem norm_toLp_fin_succ (g : ℕ → ℝ) (K : ℕ) :
    ‖(WithLp.toLp p (fun i : Fin (K + 1) => g i) : PiLp p (fun _ : Fin (K + 1) => ℝ))‖ =
      pcomb p ‖(WithLp.toLp p (fun i : Fin K => g i) : PiLp p (fun _ : Fin K => ℝ))‖ (g K) 0 := by
  have h := secNorm_succ (p := p) g 0 K
  simp only [secNorm, zero_add] at h
  exact h

theorem pos_toReal_of_ne_top (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp

/-- For `p < ∞`, `pcomb p a b c ^ p = |a| ^ p + |b| ^ p + |c| ^ p`. -/
theorem pcomb_rpow_of_ne_top (hp : p ≠ ⊤) (a b c : ℝ) :
    pcomb p a b c ^ p.toReal = |a| ^ p.toReal + |b| ^ p.toReal + |c| ^ p.toReal := by
  have hq := pos_toReal_of_ne_top hp
  rw [pcomb, PiLp.norm_eq_sum hq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne',
    Real.rpow_one]
  simp [Fin.sum_univ_three, Real.norm_eq_abs]

theorem pw_rpow_of_ne_top (hp : p ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) : pw p a ^ p.toReal = a := by
  rw [pw, ← Real.rpow_mul ha, one_div_mul_cancel (pos_toReal_of_ne_top hp).ne', Real.rpow_one]

end pcombAux

/-- A step of the sequence construction: coordinates `(u, c, v)` of `E'`, the norm of `E'` in
difference coordinates, and the auxiliary norm `ny'` of `E'` in terms of the auxiliary norm
`ny` of `E`. -/
structure SeqStep (p : ℝ≥0∞) (a w : ℝ) (E M E' : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (ny : E → ℝ) (ny' : E' → ℝ) where
  /-- the coordinates `(u, c, v)` of a vector of `E'` -/
  equiv : E' ≃ₗ[ℂ] E × M × E
  norm_eq : ∀ z : E', ‖z‖ =
    pcomb p ‖(equiv z).2.2‖ (w * ny ((equiv z).1 - (equiv z).2.2)) ‖(equiv z).2.1‖
  ny_eq : ∀ z : E', ny' z =
    pcomb p (pw p a * ny (equiv z).1) (pw p (1 - a) * ny (equiv z).2.2) ‖(equiv z).2.1‖

namespace SeqStep

variable {p : ℝ≥0∞} {a w : ℝ} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {ny : E → ℝ}
  {ny' : E' → ℝ} (S : SeqStep p a w E M E' ny ny')

set_option linter.unusedSectionVars false

/-- The vector with coordinates `(u, c, v)`. -/
def tri (u : E) (c : M) (v : E) : E' := S.equiv.symm (u, c, v)

/-- The first slot. -/
def fst (z : E') : E := (S.equiv z).1

/-- The middle. -/
def mid (z : E') : M := (S.equiv z).2.1

/-- The last slot. -/
def lst (z : E') : E := (S.equiv z).2.2

theorem tri_fst_mid_lst (z : E') : S.tri (S.fst z) (S.mid z) (S.lst z) = z := by
  simp [tri, fst, mid, lst]

@[simp] theorem fst_tri (u : E) (c : M) (v : E) : S.fst (S.tri u c v) = u := by
  simp [tri, fst]

@[simp] theorem mid_tri (u : E) (c : M) (v : E) : S.mid (S.tri u c v) = c := by
  simp [tri, mid]

@[simp] theorem lst_tri (u : E) (c : M) (v : E) : S.lst (S.tri u c v) = v := by
  simp [tri, lst]

theorem tri_add (u u' : E) (c c' : M) (v v' : E) :
    S.tri (u + u') (c + c') (v + v') = S.tri u c v + S.tri u' c' v' := by
  simp only [tri, ← map_add, Prod.mk_add_mk]

theorem tri_smul (r : ℂ) (u : E) (c : M) (v : E) :
    S.tri (r • u) (r • c) (r • v) = r • S.tri u c v := by
  simp only [tri, ← map_smul, Prod.smul_mk]

theorem tri_sub (u u' : E) (c c' : M) (v v' : E) :
    S.tri (u - u') (c - c') (v - v') = S.tri u c v - S.tri u' c' v' := by
  simp only [tri, ← map_sub, Prod.mk_sub_mk]

theorem tri_zero : S.tri 0 0 0 = 0 := by
  simp [tri]

theorem fst_sub (z z' : E') : S.fst (z - z') = S.fst z - S.fst z' := by
  simp [fst]

theorem lst_sub (z z' : E') : S.lst (z - z') = S.lst z - S.lst z' := by
  simp [lst]

theorem mid_sub (z z' : E') : S.mid (z - z') = S.mid z - S.mid z' := by
  simp [mid]

/-- The last slot as a continuous linear map. -/
def lstL : E' →L[ℂ] E :=
  LinearMap.toContinuousLinearMap
    (LinearMap.snd ℂ M E ∘ₗ LinearMap.snd ℂ E (M × E) ∘ₗ S.equiv.toLinearMap)

theorem lstL_apply (z : E') : S.lstL z = S.lst z := rfl

/-- The first slot as a continuous linear map. -/
def fstL : E' →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (LinearMap.fst ℂ E (M × E) ∘ₗ S.equiv.toLinearMap)

theorem fstL_apply (z : E') : S.fstL z = S.fst z := rfl

/-- `J v = (v, 0, v)` as a linear map; it is an isometry for both norms (`SeqTower.J`). -/
def Jlin : E →ₗ[ℂ] E' :=
  S.equiv.symm.toLinearMap ∘ₗ
    LinearMap.prod LinearMap.id (LinearMap.prod (0 : E →ₗ[ℂ] M) LinearMap.id)

theorem Jlin_apply (v : E) : S.Jlin v = S.tri v 0 v := rfl

@[simp] theorem fst_Jlin (v : E) : S.fst (S.Jlin v) = v := by
  rw [Jlin_apply, fst_tri]

@[simp] theorem lst_Jlin (v : E) : S.lst (S.Jlin v) = v := by
  rw [Jlin_apply, lst_tri]

@[simp] theorem mid_Jlin (v : E) : S.mid (S.Jlin v) = 0 := by
  rw [Jlin_apply, mid_tri]

theorem norm_eq' (z : E') : ‖z‖ = pcomb p ‖S.lst z‖ (w * ny (S.fst z - S.lst z)) ‖S.mid z‖ :=
  S.norm_eq z

theorem ny_eq' (z : E') :
    ny' z = pcomb p (pw p a * ny (S.fst z)) (pw p (1 - a) * ny (S.lst z)) ‖S.mid z‖ :=
  S.ny_eq z

theorem norm_tri (u : E) (c : M) (v : E) : ‖S.tri u c v‖ = pcomb p ‖v‖ (w * ny (u - v)) ‖c‖ := by
  rw [S.norm_eq', fst_tri, mid_tri, lst_tri]

theorem ny_tri (u : E) (c : M) (v : E) :
    ny' (S.tri u c v) = pcomb p (pw p a * ny u) (pw p (1 - a) * ny v) ‖c‖ := by
  rw [S.ny_eq', fst_tri, mid_tri, lst_tri]

/-- `diag A W B (u, c, v) = (A u, W c, B v)`. -/
def diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) : E' →L[ℂ] E' :=
  LinearMap.toContinuousLinearMap
    (S.equiv.symm.toLinearMap ∘ₗ
      LinearMap.prodMap (A : E →ₗ[ℂ] E) (LinearMap.prodMap (W : M →ₗ[ℂ] M) (B : E →ₗ[ℂ] E)) ∘ₗ
        S.equiv.toLinearMap)

theorem diag_apply (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (z : E') :
    S.diag A W B z = S.tri (A (S.fst z)) (W (S.mid z)) (B (S.lst z)) := by
  simp [diag, tri, fst, mid, lst]

theorem diag_tri (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (u : E) (c : M) (v : E) :
    S.diag A W B (S.tri u c v) = S.tri (A u) (W c) (B v) := by
  rw [diag_apply, fst_tri, mid_tri, lst_tri]

@[simp] theorem diag_one : S.diag 1 1 1 = 1 := by
  ext z
  rw [diag_apply, one_apply_eq_self, one_apply_eq_self,
    one_apply_eq_self, one_apply_eq_self, tri_fst_mid_lst]

theorem diag_mul (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B * S.diag A' W' B' = S.diag (A * A') (W * W') (B * B') := by
  ext z
  rw [mul_apply_eq_comp, S.diag_apply A' W' B' z, diag_tri, diag_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]

theorem diag_add (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B + S.diag A' W' B' = S.diag (A + A') (W + W') (B + B') := by
  ext z
  rw [add_apply, diag_apply, diag_apply, diag_apply,
    add_apply, add_apply, add_apply,
    tri_add]

theorem diag_sub (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B - S.diag A' W' B' = S.diag (A - A') (W - W') (B - B') := by
  ext z
  rw [sub_apply, diag_apply, diag_apply, diag_apply,
    sub_apply, sub_apply, sub_apply,
    tri_sub]

theorem diag_smul (r : ℂ) (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    r • S.diag A W B = S.diag (r • A) (r • W) (r • B) := by
  ext z
  rw [smul_apply, diag_apply, diag_apply, smul_apply,
    smul_apply, smul_apply, tri_smul]

theorem diag_algebraMap (r : ℂ) :
    S.diag (algebraMap ℂ _ r) (algebraMap ℂ _ r) (algebraMap ℂ _ r) =
      algebraMap ℂ (E' →L[ℂ] E') r := by
  simp only [Algebra.algebraMap_eq_smul_one, ← diag_smul, diag_one]

theorem diag_pow (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (n : ℕ) :
    S.diag A W B ^ n = S.diag (A ^ n) (W ^ n) (B ^ n) := by
  induction n with
  | zero => simp only [pow_zero, diag_one]
  | succ n ih => rw [pow_succ, ih, diag_mul, ← pow_succ, ← pow_succ, ← pow_succ]

theorem aeval_diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (f : ℂ[X]) :
    aeval (S.diag A W B) f = S.diag (aeval A f) (aeval W f) (aeval B f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, diag_add]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, diag_pow]
    rw [← S.diag_algebraMap r, diag_mul]

theorem diag_Jlin (A : E →L[ℂ] E) (W : M →L[ℂ] M) (v : E) :
    S.diag A W A (S.Jlin v) = S.Jlin (A v) := by
  rw [Jlin_apply, Jlin_apply, diag_tri, map_zero]

/-- Inverses of `diag`: if `A`, `W`, `B` are invertible, so is `diag A W B`, with inverse
`diag A⁻¹ W⁻¹ B⁻¹`. -/
theorem inverse_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) :
    IsUnit (S.diag A W B) ∧
      Ring.inverse (S.diag A W B) = S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) := by
  have h₁ : S.diag A W B * S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) = 1 := by
    rw [diag_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hW,
      Ring.mul_inverse_cancel _ hB, diag_one]
  have h₂ : S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) * S.diag A W B = 1 := by
    rw [diag_mul, Ring.inverse_mul_cancel _ hA, Ring.inverse_mul_cancel _ hW,
      Ring.inverse_mul_cancel _ hB, diag_one]
  exact ⟨⟨⟨_, _, h₁, h₂⟩, rfl⟩, Ring.inverse_unit ⟨_, _, h₁, h₂⟩⟩

/-- `dmap F (u, c, v) = (F u, 0, F v)` (the manuscript's `DF`, l. 450–451). -/
def dmap (F : E → E) (z : E') : E' := S.tri (F (S.fst z)) 0 (F (S.lst z))

theorem dmap_Jlin (F : E → E) (v : E) : S.dmap F (S.Jlin v) = S.Jlin (F v) := by
  rw [dmap, fst_Jlin, lst_Jlin, Jlin_apply]

/-! #### Coordinates of sums and multiples, and the slots under the two norms -/

private theorem fst_zero : S.fst 0 = 0 := by simp [fst]

private theorem lst_zero : S.lst 0 = 0 := by simp [lst]

private theorem mid_zero : S.mid 0 = 0 := by simp [mid]

private theorem fst_add (z z' : E') : S.fst (z + z') = S.fst z + S.fst z' := by simp [fst]

private theorem lst_add (z z' : E') : S.lst (z + z') = S.lst z + S.lst z' := by simp [lst]

private theorem mid_add (z z' : E') : S.mid (z + z') = S.mid z + S.mid z' := by simp [mid]

private theorem fst_smul (r : ℂ) (z : E') : S.fst (r • z) = r • S.fst z := by simp [fst]

private theorem lst_smul (r : ℂ) (z : E') : S.lst (r • z) = r • S.lst z := by simp [lst]

private theorem mid_smul (r : ℂ) (z : E') : S.mid (r • z) = r • S.mid z := by simp [mid]

/-- Removing the last slot: `z - (t, 0, t) = (u - t, c, v - t)`. -/
private theorem sub_tri_eq (z : E') (t : E) :
    z - S.tri t 0 t = S.tri (S.fst z - t) (S.mid z) (S.lst z - t) := by
  conv_lhs => rw [← S.tri_fst_mid_lst z]
  rw [← S.tri_sub, sub_zero]

section norms

variable [Fact (1 ≤ p)]

private theorem norm_lst_le' (z : E') : ‖S.lst z‖ ≤ ‖z‖ := by
  rw [S.norm_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_left _ _ _)

private theorem norm_mid_le' (z : E') : ‖S.mid z‖ ≤ ‖z‖ := by
  rw [S.norm_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_right _ _ _)

private theorem w_mul_ny_sub_le' (z : E') : w * ny (S.fst z - S.lst z) ≤ ‖z‖ := by
  rw [S.norm_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_mid _ _ _)

private theorem pw_mul_ny_fst_le' (z : E') : pw p a * ny (S.fst z) ≤ ny' z := by
  rw [S.ny_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_left _ _ _)

private theorem pw_mul_ny_lst_le' (z : E') : pw p (1 - a) * ny (S.lst z) ≤ ny' z := by
  rw [S.ny_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_mid _ _ _)

private theorem norm_mid_le_ny' (z : E') : ‖S.mid z‖ ≤ ny' z := by
  rw [S.ny_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_right _ _ _)

end norms

end SeqStep

/-- A tower of sequence steps `E (m + 1) = E m × M m × E m` with weights `α m`, `ω m`, the
auxiliary norm `ny` equal to the norm on level `0`. -/
structure SeqTower (p : ℝ≥0∞) (α ω : ℕ → ℝ) where
  /-- the levels -/
  E : ℕ → Type
  /-- the middles: `M m` is the middle of level `m + 1` -/
  M : ℕ → Type
  [nacgE : ∀ m, NormedAddCommGroup (E m)]
  [nsE : ∀ m, NormedSpace ℂ (E m)]
  [fdE : ∀ m, FiniteDimensional ℂ (E m)]
  [nacgM : ∀ m, NormedAddCommGroup (M m)]
  [nsM : ∀ m, NormedSpace ℂ (M m)]
  [fdM : ∀ m, FiniteDimensional ℂ (M m)]
  /-- the auxiliary norms -/
  ny : ∀ m, E m → ℝ
  ny_zero_eq : ∀ z, ny 0 z = ‖z‖
  α_pos : ∀ m, 0 < α m
  α_lt_one : ∀ m, α m < 1
  ω_pos : ∀ m, 0 < ω m
  /-- the steps -/
  step : ∀ m, SeqStep p (α m) (ω m) (E m) (M m) (E (m + 1)) (ny m) (ny (m + 1))

attribute [instance] SeqTower.nacgE SeqTower.nsE SeqTower.fdE SeqTower.nacgM SeqTower.nsM
  SeqTower.fdM

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω)

set_option linter.unusedSectionVars false

/-! ### The auxiliary norms -/

theorem ny_nonneg (m : ℕ) (z : 𝔗.E m) : 0 ≤ 𝔗.ny m z := by
  cases m with
  | zero => rw [𝔗.ny_zero_eq]; exact norm_nonneg _
  | succ m => rw [(𝔗.step m).ny_eq]; exact pcomb_nonneg _ _ _

theorem ny_zero (m : ℕ) : 𝔗.ny m 0 = 0 := by
  induction m with
  | zero => rw [𝔗.ny_zero_eq, norm_zero]
  | succ m ih =>
    rw [(𝔗.step m).ny_eq', (𝔗.step m).fst_zero, (𝔗.step m).lst_zero, (𝔗.step m).mid_zero, ih,
      norm_zero, mul_zero, mul_zero, pcomb_zero]

theorem ny_add_le (m : ℕ) (z z' : 𝔗.E m) : 𝔗.ny m (z + z') ≤ 𝔗.ny m z + 𝔗.ny m z' := by
  induction m with
  | zero => rw [𝔗.ny_zero_eq, 𝔗.ny_zero_eq, 𝔗.ny_zero_eq]; exact norm_add_le z z'
  | succ m ih =>
    have ha := pw_nonneg p (𝔗.α_pos m).le
    have hb := pw_nonneg p (sub_nonneg.2 (𝔗.α_lt_one m).le)
    rw [(𝔗.step m).ny_eq', (𝔗.step m).ny_eq', (𝔗.step m).ny_eq', (𝔗.step m).fst_add,
      (𝔗.step m).lst_add, (𝔗.step m).mid_add]
    refine (pcomb_le_pcomb_of_nonneg (mul_nonneg ha (𝔗.ny_nonneg _ _))
      (mul_nonneg hb (𝔗.ny_nonneg _ _)) (norm_nonneg _)
      (mul_le_mul_of_nonneg_left (ih _ _) ha) (mul_le_mul_of_nonneg_left (ih _ _) hb)
      (norm_add_le _ _)).trans ?_
    rw [mul_add, mul_add]
    exact pcomb_add_le _ _ _ _ _ _

theorem ny_smul (m : ℕ) (r : ℂ) (z : 𝔗.E m) : 𝔗.ny m (r • z) = ‖r‖ * 𝔗.ny m z := by
  induction m with
  | zero => rw [𝔗.ny_zero_eq, 𝔗.ny_zero_eq]; exact norm_smul r z
  | succ m ih =>
    rw [(𝔗.step m).ny_eq', (𝔗.step m).ny_eq', (𝔗.step m).fst_smul, (𝔗.step m).lst_smul,
      (𝔗.step m).mid_smul, ih, ih, norm_smul, ← pcomb_smul (norm_nonneg r)]
    congr 1 <;> ring

theorem ny_neg (m : ℕ) (z : 𝔗.E m) : 𝔗.ny m (-z) = 𝔗.ny m z := by
  rw [← neg_one_smul ℂ z, ny_smul, norm_neg, norm_one, one_mul]

theorem ny_sub_comm (m : ℕ) (z z' : 𝔗.E m) : 𝔗.ny m (z - z') = 𝔗.ny m (z' - z) := by
  rw [← neg_sub, ny_neg]

theorem ny_sub_le (m : ℕ) (z z' z'' : 𝔗.E m) :
    𝔗.ny m (z - z'') ≤ 𝔗.ny m (z - z') + 𝔗.ny m (z' - z'') := by
  have := 𝔗.ny_add_le m (z - z') (z' - z'')
  rwa [sub_add_sub_cancel] at this

theorem abs_ny_sub_ny_le (m : ℕ) (z z' : 𝔗.E m) : |𝔗.ny m z - 𝔗.ny m z'| ≤ 𝔗.ny m (z - z') := by
  have h1 := 𝔗.ny_add_le m (z - z') z'
  have h2 := 𝔗.ny_add_le m (z' - z) z
  rw [sub_add_cancel] at h1 h2
  rw [𝔗.ny_sub_comm m z' z] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The auxiliary norms are norms: positive definite (as `0 < α m < 1`, `0 < ω m`). -/
theorem ny_eq_zero_iff (m : ℕ) (z : 𝔗.E m) : 𝔗.ny m z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, 𝔗.ny_zero]⟩
  induction m with
  | zero => rwa [𝔗.ny_zero_eq, norm_eq_zero] at h
  | succ m ih =>
    rw [(𝔗.step m).ny_eq'] at h
    have h1 := abs_le_pcomb_left (p := p) (pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z))
      (pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z)) ‖(𝔗.step m).mid z‖
    have h2 := abs_le_pcomb_mid (p := p) (pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z))
      (pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z)) ‖(𝔗.step m).mid z‖
    have h3 := abs_le_pcomb_right (p := p) (pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z))
      (pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z)) ‖(𝔗.step m).mid z‖
    rw [h, abs_nonpos_iff] at h1 h2 h3
    have hu : (𝔗.step m).fst z = 0 :=
      ih _ ((mul_eq_zero.1 h1).resolve_left (pw_pos p (𝔗.α_pos m)).ne')
    have hv : (𝔗.step m).lst z = 0 :=
      ih _ ((mul_eq_zero.1 h2).resolve_left (pw_pos p (sub_pos.2 (𝔗.α_lt_one m))).ne')
    rw [norm_eq_zero] at h3
    rw [← (𝔗.step m).tri_fst_mid_lst z, hu, hv, h3, (𝔗.step m).tri_zero]

/-- The two norms of a level are equivalent (finite dimension). -/
theorem exists_ny_le_norm (m : ℕ) : ∃ C, 0 < C ∧ ∀ z : 𝔗.E m, 𝔗.ny m z ≤ C * ‖z‖ := by
  induction m with
  | zero => exact ⟨1, one_pos, fun z => by rw [𝔗.ny_zero_eq, one_mul]⟩
  | succ m ih =>
    obtain ⟨C, hC, hCz⟩ := ih
    have hω := 𝔗.ω_pos m
    refine ⟨2 * C + (ω m)⁻¹ + 1, by have := inv_pos.2 hω; linarith, fun z => ?_⟩
    have hv := (𝔗.step m).norm_lst_le' z
    have hc := (𝔗.step m).norm_mid_le' z
    have hd : 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤ (ω m)⁻¹ * ‖z‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hω, mul_comm]
      exact (𝔗.step m).w_mul_ny_sub_le' z
    have hu : 𝔗.ny m ((𝔗.step m).fst z) ≤
        𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) + 𝔗.ny m ((𝔗.step m).lst z) := by
      have := 𝔗.ny_add_le m ((𝔗.step m).fst z - (𝔗.step m).lst z) ((𝔗.step m).lst z)
      rwa [sub_add_cancel] at this
    have hnu := 𝔗.ny_nonneg m ((𝔗.step m).fst z)
    have hnv := 𝔗.ny_nonneg m ((𝔗.step m).lst z)
    have e1 : pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z) ≤ 𝔗.ny m ((𝔗.step m).fst z) :=
      mul_le_of_le_one_left hnu (pw_le_one p (𝔗.α_pos m).le (𝔗.α_lt_one m).le)
    have e2 : pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z) ≤ 𝔗.ny m ((𝔗.step m).lst z) :=
      mul_le_of_le_one_left hnv (pw_le_one p (sub_nonneg.2 (𝔗.α_lt_one m).le)
        (by linarith [𝔗.α_pos m]))
    have e3 : 𝔗.ny m ((𝔗.step m).lst z) ≤ C * ‖z‖ :=
      (hCz _).trans (mul_le_mul_of_nonneg_left hv hC.le)
    rw [(𝔗.step m).ny_eq']
    refine (pcomb_le_abs_add_abs_add_abs _ _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (pw_nonneg p (𝔗.α_pos m).le) hnu),
      abs_of_nonneg (mul_nonneg (pw_nonneg p (sub_nonneg.2 (𝔗.α_lt_one m).le)) hnv), abs_norm]
    calc _ ≤ (ω m)⁻¹ * ‖z‖ + C * ‖z‖ + C * ‖z‖ + ‖z‖ := by linarith
      _ = _ := by ring

theorem exists_norm_le_ny (m : ℕ) : ∃ C, 0 < C ∧ ∀ z : 𝔗.E m, ‖z‖ ≤ C * 𝔗.ny m z := by
  induction m with
  | zero => exact ⟨1, one_pos, fun z => by rw [𝔗.ny_zero_eq, one_mul]⟩
  | succ m ih =>
    obtain ⟨C, hC, hCz⟩ := ih
    have hω := 𝔗.ω_pos m
    have ha := pw_pos p (𝔗.α_pos m)
    have hb := pw_pos p (sub_pos.2 (𝔗.α_lt_one m))
    have ha' := inv_pos.2 ha
    have hb' := inv_pos.2 hb
    refine ⟨(C + ω m) * (pw p (1 - α m))⁻¹ + ω m * (pw p (α m))⁻¹ + 1, ?_, fun z => ?_⟩
    · have : 0 ≤ (C + ω m) * (pw p (1 - α m))⁻¹ := mul_nonneg (by linarith) hb'.le
      have : 0 ≤ ω m * (pw p (α m))⁻¹ := mul_nonneg hω.le ha'.le
      linarith
    have hu : 𝔗.ny m ((𝔗.step m).fst z) ≤ (pw p (α m))⁻¹ * 𝔗.ny (m + 1) z := by
      rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
      exact (𝔗.step m).pw_mul_ny_fst_le' z
    have hv : 𝔗.ny m ((𝔗.step m).lst z) ≤ (pw p (1 - α m))⁻¹ * 𝔗.ny (m + 1) z := by
      rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
      exact (𝔗.step m).pw_mul_ny_lst_le' z
    have hc := (𝔗.step m).norm_mid_le_ny' z
    have hd : 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤
        𝔗.ny m ((𝔗.step m).fst z) + 𝔗.ny m ((𝔗.step m).lst z) := by
      have := 𝔗.ny_add_le m ((𝔗.step m).fst z) (-(𝔗.step m).lst z)
      rwa [← sub_eq_add_neg, ny_neg] at this
    have e1 : ω m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤
        ω m * ((pw p (α m))⁻¹ * 𝔗.ny (m + 1) z + (pw p (1 - α m))⁻¹ * 𝔗.ny (m + 1) z) :=
      mul_le_mul_of_nonneg_left (hd.trans (add_le_add hu hv)) hω.le
    have e2 : C * 𝔗.ny m ((𝔗.step m).lst z) ≤ C * ((pw p (1 - α m))⁻¹ * 𝔗.ny (m + 1) z) :=
      mul_le_mul_of_nonneg_left hv hC.le
    have h1 := hCz ((𝔗.step m).lst z)
    rw [(𝔗.step m).norm_eq' z]
    refine (pcomb_le_abs_add_abs_add_abs _ _ _).trans ?_
    rw [abs_norm, abs_norm, abs_of_nonneg (mul_nonneg hω.le (𝔗.ny_nonneg _ _))]
    calc _ ≤ C * ((pw p (1 - α m))⁻¹ * 𝔗.ny (m + 1) z) +
          ω m * ((pw p (α m))⁻¹ * 𝔗.ny (m + 1) z + (pw p (1 - α m))⁻¹ * 𝔗.ny (m + 1) z) +
          𝔗.ny (m + 1) z := by linarith
      _ = _ := by ring

/-! ### The embeddings -/

/-- `J m v = (v, 0, v)`, an isometry (`‖J v‖ = pcomb p ‖v‖ 0 0`). -/
def J (m : ℕ) : 𝔗.E m →ₗᵢ[ℂ] 𝔗.E (m + 1) where
  toLinearMap := (𝔗.step m).Jlin
  norm_map' v := by
    change ‖(𝔗.step m).tri v 0 v‖ = ‖v‖
    rw [SeqStep.norm_tri, sub_self, 𝔗.ny_zero, mul_zero, norm_zero, pcomb_left, abs_norm]

theorem J_apply (m : ℕ) (v : 𝔗.E m) : 𝔗.J m v = (𝔗.step m).tri v 0 v := rfl

@[simp] theorem fst_J (m : ℕ) (v : 𝔗.E m) : (𝔗.step m).fst (𝔗.J m v) = v :=
  (𝔗.step m).fst_Jlin v

@[simp] theorem lst_J (m : ℕ) (v : 𝔗.E m) : (𝔗.step m).lst (𝔗.J m v) = v :=
  (𝔗.step m).lst_Jlin v

/-- `J` is an isometry for the auxiliary norms. -/
theorem ny_J (m : ℕ) (v : 𝔗.E m) : 𝔗.ny (m + 1) (𝔗.J m v) = 𝔗.ny m v := by
  rw [J_apply, (𝔗.step m).ny_tri, norm_zero]
  exact pcomb_pw_self (𝔗.α_pos m).le (𝔗.α_lt_one m).le (𝔗.ny_nonneg m v)

theorem ny_Jpow (N K : ℕ) (v : 𝔗.E N) : 𝔗.ny (N + K) (Jpow 𝔗.J N K v) = 𝔗.ny N v := by
  induction K with
  | zero => rfl
  | succ K ih => exact (𝔗.ny_J (N + K) _).trans ih

/-! ### Slots and the two norms -/

theorem norm_lst_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).lst z‖ ≤ ‖z‖ :=
  (𝔗.step m).norm_lst_le' z

theorem norm_mid_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).mid z‖ ≤ ‖z‖ :=
  (𝔗.step m).norm_mid_le' z

/-- The difference coordinate is part of the norm. -/
theorem ω_mul_ny_sub_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    ω m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤ ‖z‖ :=
  (𝔗.step m).w_mul_ny_sub_le' z

theorem pw_mul_ny_fst_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z) ≤ 𝔗.ny (m + 1) z :=
  (𝔗.step m).pw_mul_ny_fst_le' z

/-- Keeping the last slot (manuscript l. 476–477, 998): `(1 - α)^{1/p} ‖v‖_Y ≤ ‖z‖_Y`. -/
theorem pw_mul_ny_lst_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z) ≤ 𝔗.ny (m + 1) z :=
  (𝔗.step m).pw_mul_ny_lst_le' z

/-- The power mean inequality (l. 482–485, 1001): `‖v‖_Y - α ‖u - v‖_Y ≤ ‖z‖_Y`. -/
theorem ny_lst_sub_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    𝔗.ny m ((𝔗.step m).lst z) - α m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤
      𝔗.ny (m + 1) z := by
  have h1 := add_le_pcomb_pw (p := p) (𝔗.α_pos m).le (𝔗.α_lt_one m).le
    (𝔗.ny_nonneg m ((𝔗.step m).fst z)) (𝔗.ny_nonneg m ((𝔗.step m).lst z)) ‖(𝔗.step m).mid z‖
  rw [← (𝔗.step m).ny_eq' z] at h1
  have h2 : 𝔗.ny m ((𝔗.step m).lst z) ≤
      𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) + 𝔗.ny m ((𝔗.step m).fst z) := by
    have := 𝔗.ny_add_le m ((𝔗.step m).lst z - (𝔗.step m).fst z) ((𝔗.step m).fst z)
    rwa [sub_add_cancel, ny_sub_comm] at this
  have h3 := mul_le_mul_of_nonneg_left h2 (𝔗.α_pos m).le
  nlinarith

theorem ny_mid_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).mid z‖ ≤ 𝔗.ny (m + 1) z :=
  (𝔗.step m).norm_mid_le_ny' z

/-! ### Block operators -/

/-- **The extension estimate at one step** (l. 457–460): if `A` is bounded by `C` in both norms
and `‖W‖ ≤ C`, then `diag A W A` is bounded by `C` in the norm of the level. -/
theorem norm_diag_le (m : ℕ) {A : 𝔗.E m →L[ℂ] 𝔗.E m} {W : 𝔗.M m →L[ℂ] 𝔗.M m} {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y) (hW : ‖W‖ ≤ C) :
    ‖(𝔗.step m).diag A W A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  have hω := (𝔗.ω_pos m).le
  rw [(𝔗.step m).diag_apply, (𝔗.step m).norm_tri, ← map_sub A, (𝔗.step m).norm_eq' z,
    ← pcomb_smul hC]
  refine pcomb_le_pcomb_of_nonneg (norm_nonneg _) (mul_nonneg hω (𝔗.ny_nonneg _ _))
    (norm_nonneg _) ?_ ?_ ?_
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  · calc ω m * 𝔗.ny m (A ((𝔗.step m).fst z - (𝔗.step m).lst z))
        ≤ ω m * (C * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z)) :=
          mul_le_mul_of_nonneg_left (hAy _) hω
      _ = C * (ω m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z)) := by ring
  · exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

/-- The Y-bound of `diag A W B` only involves the Y-bounds of `A`, `B` and `‖W‖`. -/
theorem ny_diag_le (m : ℕ) {A B : 𝔗.E m →L[ℂ] 𝔗.E m} {W : 𝔗.M m →L[ℂ] 𝔗.M m} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y)
    (hB : ∀ y, 𝔗.ny m (B y) ≤ C * 𝔗.ny m y) (hW : ‖W‖ ≤ C) (z : 𝔗.E (m + 1)) :
    𝔗.ny (m + 1) ((𝔗.step m).diag A W B z) ≤ C * 𝔗.ny (m + 1) z := by
  have ha := pw_nonneg p (𝔗.α_pos m).le
  have hb := pw_nonneg p (sub_nonneg.2 (𝔗.α_lt_one m).le)
  rw [(𝔗.step m).diag_apply, (𝔗.step m).ny_tri, (𝔗.step m).ny_eq' z, ← pcomb_smul hC]
  refine pcomb_le_pcomb_of_nonneg (mul_nonneg ha (𝔗.ny_nonneg _ _))
    (mul_nonneg hb (𝔗.ny_nonneg _ _)) (norm_nonneg _) ?_ ?_ ?_
  · calc pw p (α m) * 𝔗.ny m (A ((𝔗.step m).fst z))
        ≤ pw p (α m) * (C * 𝔗.ny m ((𝔗.step m).fst z)) := mul_le_mul_of_nonneg_left (hA _) ha
      _ = C * (pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z)) := by ring
  · calc pw p (1 - α m) * 𝔗.ny m (B ((𝔗.step m).lst z))
        ≤ pw p (1 - α m) * (C * 𝔗.ny m ((𝔗.step m).lst z)) :=
          mul_le_mul_of_nonneg_left (hB _) hb
      _ = C * (pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z)) := by ring
  · exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

/-- The compatible family `A, diag A (W N) A, …` from level `N` on (`0` below `N`). -/
def iterDiag (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) (N : ℕ) (A : 𝔗.E N →L[ℂ] 𝔗.E N) :
    ∀ m, 𝔗.E m →L[ℂ] 𝔗.E m
  | 0 => if h : N = 0 then h ▸ A else 0
  | m + 1 =>
    if h : N = m + 1 then h ▸ A
    else if N ≤ m then
      (𝔗.step m).diag (iterDiag W N A m) (W m) (iterDiag W N A m)
    else 0

theorem iterDiag_self (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) (N : ℕ) (A : 𝔗.E N →L[ℂ] 𝔗.E N) :
    𝔗.iterDiag W N A N = A := by
  cases N with
  | zero => exact dite_eq_left rfl
  | succ n => exact dite_eq_left rfl

theorem iterDiag_succ (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N m : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N)
    (hm : N ≤ m) :
    𝔗.iterDiag W N A (m + 1) =
      (𝔗.step m).diag (𝔗.iterDiag W N A m) (W m) (𝔗.iterDiag W N A m) := by
  rw [iterDiag, dite_eq_right (by omega), ite_eq_left hm]

theorem iterDiag_of_lt (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N m : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N)
    (hm : m < N) : 𝔗.iterDiag W N A m = 0 := by
  cases m with
  | zero => rw [iterDiag, dite_eq_right (by omega)]
  | succ m => rw [iterDiag, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Starting one level later from `diag A (W N) A` gives the same family. -/
theorem iterDiag_succ_base (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N m : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N)
    (hm : N + 1 ≤ m) :
    𝔗.iterDiag W (N + 1) ((𝔗.step N).diag A (W N) A) m = 𝔗.iterDiag W N A m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_succ _ _ _ le_rfl, iterDiag_self]
  | succ m hm ih => rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ (by omega), ih]

theorem isCompat_iterDiag (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) (N : ℕ) (A : 𝔗.E N →L[ℂ] 𝔗.E N) :
    IsCompat 𝔗.J N fun m => 𝔗.iterDiag W N A m := by
  intro m hm x
  change 𝔗.iterDiag W N A (m + 1) ((𝔗.step m).Jlin x) = (𝔗.step m).Jlin (𝔗.iterDiag W N A m x)
  rw [iterDiag_succ _ _ _ hm, SeqStep.diag_Jlin]

/-- The Y-bound of the reference family. -/
theorem ny_iterDiag_le (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ y, 𝔗.ny N (A y) ≤ C * 𝔗.ny N y) (hW : ∀ m, N ≤ m → ‖W m‖ ≤ C)
    (m : ℕ) (hm : N ≤ m) (z : 𝔗.E m) : 𝔗.ny m (𝔗.iterDiag W N A m z) ≤ C * 𝔗.ny m z := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self]; exact hA z
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm]
    exact 𝔗.ny_diag_le m hC ih ih (hW m hm) z

/-- **The extension estimate** (l. 457–460, 1310–1316): the reference family is bounded by
`max (‖A‖_X, ‖A‖_Y, sup ‖W‖)`. -/
theorem norm_iterDiag_le (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N) {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, 𝔗.ny N (A y) ≤ C * 𝔗.ny N y)
    (hW : ∀ m, N ≤ m → ‖W m‖ ≤ C) (m : ℕ) (hm : N ≤ m) : ‖𝔗.iterDiag W N A m‖ ≤ C := by
  induction m, hm using Nat.le_induction with
  | base => rwa [iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm]
    exact 𝔗.norm_diag_le m hC ih (𝔗.ny_iterDiag_le W A hC hAy hW m hm) (hW m hm)

/-- The middles cancel in differences. -/
theorem iterDiag_sub (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A A' : 𝔗.E N →L[ℂ] 𝔗.E N) (m : ℕ) :
    𝔗.iterDiag W N A m - 𝔗.iterDiag W N A' m = 𝔗.iterDiag (fun _ => 0) N (A - A') m := by
  rcases lt_or_ge m N with hm | hm
  · rw [𝔗.iterDiag_of_lt _ _ hm, 𝔗.iterDiag_of_lt _ _ hm, 𝔗.iterDiag_of_lt _ _ hm, sub_zero]
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self, iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm,
      SeqStep.diag_sub, sub_self, ih]

theorem aeval_iterDiag (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N)
    (f : ℂ[X]) (m : ℕ) (hm : N ≤ m) :
    aeval (𝔗.iterDiag W N A m) f = 𝔗.iterDiag (fun k => aeval (W k) f) N (aeval A f) m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm, SeqStep.aeval_diag, ih]

theorem inverse_iterDiag (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N)
    (hA : IsUnit A) (hW : ∀ m, N ≤ m → IsUnit (W m)) (m : ℕ) (hm : N ≤ m) :
    IsUnit (𝔗.iterDiag W N A m) ∧
      Ring.inverse (𝔗.iterDiag W N A m) =
        𝔗.iterDiag (fun k => Ring.inverse (W k)) N (Ring.inverse A) m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self]; exact ⟨hA, rfl⟩
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm]
    obtain ⟨h1, h2⟩ := (𝔗.step m).inverse_diag ih.1 (hW m hm) ih.1
    exact ⟨h1, by rw [h2, ih.2]⟩

/-! ### Truncations and the tail estimate -/

/-- The truncation through level `m`: on level `k ≥ m` it is `J^{k-m} ∘ lst^{k-m}`, i.e.
`trunc m (k + 1) = J k ∘ trunc m k ∘ lst`; it is the identity on the levels `k ≤ m`. In
difference coordinates it keeps the head through level `m` and kills all later differences and
middles. -/
def trunc (m : ℕ) : ∀ k, 𝔗.E k →L[ℂ] 𝔗.E k
  | 0 => 1
  | k + 1 =>
    if m ≤ k then (𝔗.J k).toContinuousLinearMap ∘L trunc m k ∘L (𝔗.step k).lstL else 1

theorem trunc_succ {m k : ℕ} (hk : m ≤ k) (z : 𝔗.E (k + 1)) :
    𝔗.trunc m (k + 1) z = 𝔗.J k (𝔗.trunc m k ((𝔗.step k).lst z)) := by
  rw [trunc, ite_eq_left hk]
  rfl

theorem trunc_of_le {m k : ℕ} (hk : k ≤ m) : 𝔗.trunc m k = 1 := by
  cases k with
  | zero => rfl
  | succ k => rw [trunc, ite_eq_right (by omega)]

theorem isCompat_trunc (m : ℕ) : IsCompat 𝔗.J m fun k => 𝔗.trunc m k := by
  intro k hk x
  change 𝔗.trunc m (k + 1) (𝔗.J k x) = 𝔗.J k (𝔗.trunc m k x)
  rw [trunc_succ _ hk, lst_J]

theorem norm_trunc_le (m k : ℕ) (z : 𝔗.E k) : ‖𝔗.trunc m k z‖ ≤ ‖z‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases hk : m ≤ k
    · rw [trunc_succ _ hk, LinearIsometry.norm_map]
      exact (ih _).trans (𝔗.norm_lst_le k z)
    · rw [𝔗.trunc_of_le (by omega : k + 1 ≤ m), one_apply_eq_self]

/-- **The tail estimate at finite levels** (l. 460, 1317–1321): beyond level `m` the reference
family only sees the auxiliary bound of `A` and the middles. -/
theorem norm_iterDiag_sub_trunc_le (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {m : ℕ}
    (A : 𝔗.E m →L[ℂ] 𝔗.E m) {C : ℝ} (hC : 0 ≤ C) (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y)
    (hW : ∀ k, m ≤ k → ‖W k‖ ≤ C) (k : ℕ) (hk : m ≤ k) (z : 𝔗.E k) :
    ‖𝔗.iterDiag W m A k (z - 𝔗.trunc m k z)‖ ≤ C * ‖z - 𝔗.trunc m k z‖ := by
  induction k, hk using Nat.le_induction with
  | base => simp [𝔗.trunc_of_le le_rfl]
  | succ k hk ih =>
    have hω := (𝔗.ω_pos k).le
    -- in coordinates, `z - trunc z = (u - t, c, v - t)` with `t = trunc (v)`
    rw [trunc_succ _ hk, J_apply, (𝔗.step k).sub_tri_eq, iterDiag_succ _ _ _ hk,
      (𝔗.step k).diag_tri, (𝔗.step k).norm_tri, (𝔗.step k).norm_tri,
      ← map_sub (𝔗.iterDiag W m A k), sub_sub_sub_cancel_right, ← pcomb_smul hC]
    refine pcomb_le_pcomb_of_nonneg (norm_nonneg _) (mul_nonneg hω (𝔗.ny_nonneg _ _))
      (norm_nonneg _) (ih _) ?_ ?_
    · calc ω k * 𝔗.ny k (𝔗.iterDiag W m A k ((𝔗.step k).fst z - (𝔗.step k).lst z))
          ≤ ω k * (C * 𝔗.ny k ((𝔗.step k).fst z - (𝔗.step k).lst z)) :=
            mul_le_mul_of_nonneg_left (𝔗.ny_iterDiag_le W A hC hAy hW k hk _) hω
        _ = C * (ω k * 𝔗.ny k ((𝔗.step k).fst z - (𝔗.step k).lst z)) := by ring
    · exact ((W k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hW k hk) (norm_nonneg _))

/-! ### Repeated last slots -/

/-- `down N K : E (N + K) → E N` takes the last slot `K` times (the manuscript's `V_{N+K}`,
l. 505–506). -/
def down (N : ℕ) : ∀ K, 𝔗.E (N + K) →L[ℂ] 𝔗.E N
  | 0 => 1
  | K + 1 => down N K ∘L (𝔗.step (N + K)).lstL

theorem down_zero (N : ℕ) (z : 𝔗.E N) : 𝔗.down N 0 z = z := rfl

theorem down_succ (N K : ℕ) (z : 𝔗.E (N + K + 1)) :
    𝔗.down N (K + 1) z = 𝔗.down N K ((𝔗.step (N + K)).lst z) := rfl

theorem down_Jpow (N K : ℕ) (z : 𝔗.E N) : 𝔗.down N K (Jpow 𝔗.J N K z) = z := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change 𝔗.down N K ((𝔗.step (N + K)).lst (𝔗.J (N + K) (Jpow 𝔗.J N K z))) = z
    rw [lst_J, ih]

/-- The repeated last slot has weight `ν` in the auxiliary norm (l. 507–515, 1038–1039):
`ν^{1/p} ‖down z‖_Y ≤ ‖z‖_Y`. -/
theorem pw_nuW_mul_ny_down_le (N K : ℕ) (z : 𝔗.E (N + K)) :
    pw p (nuW α N (N + K)) * 𝔗.ny N (𝔗.down N K z) ≤ 𝔗.ny (N + K) z := by
  induction K with
  | zero =>
    change pw p (nuW α N N) * 𝔗.ny N z ≤ 𝔗.ny N z
    rw [nuW_self, pw, Real.one_rpow, one_mul]
  | succ K ih =>
    change pw p (nuW α N (N + K + 1)) * 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).lst z)) ≤
      𝔗.ny (N + K + 1) z
    have h1 := nuW_pos 𝔗.α_lt_one N (N + K)
    have h2 := sub_nonneg.2 (𝔗.α_lt_one (N + K)).le
    rw [nuW_succ α (Nat.le_add_right N K), pw_mul p h1.le h2]
    calc pw p (nuW α N (N + K)) * pw p (1 - α (N + K)) *
          𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).lst z))
        = pw p (1 - α (N + K)) *
          (pw p (nuW α N (N + K)) * 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).lst z))) := by ring
      _ ≤ pw p (1 - α (N + K)) * 𝔗.ny (N + K) ((𝔗.step (N + K)).lst z) :=
          mul_le_mul_of_nonneg_left (ih _) (pw_nonneg p h2)
      _ ≤ 𝔗.ny (N + K + 1) z := 𝔗.pw_mul_ny_lst_le (N + K) z

theorem norm_down_le (N K : ℕ) (z : 𝔗.E (N + K)) : ‖𝔗.down N K z‖ ≤ ‖z‖ := by
  induction K with
  | zero => exact le_rfl
  | succ K ih => exact (ih _).trans (𝔗.norm_lst_le (N + K) z)

/-! ### Disjoint differences -/

/-- `∑_{i<K} J^{K-1-i} (y i, 0, 0)` on level `N + K`: the vectors `y i ∈ E (N + i)` placed in
the difference coordinates of the steps `N + i` (l. 445–447). -/
def blockSum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) : ∀ K, 𝔗.E (N + K)
  | 0 => 0
  | K + 1 => 𝔗.J (N + K) (blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0

/-- The differences at distinct steps are disjoint: the norm of `blockSum` is the `ℓ^p` norm
of the weighted auxiliary norms `ω_{N+i} ‖y i‖_Y` (l. 445–447, 649–651, 1086–1088). -/
theorem norm_blockSum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) (K : ℕ) :
    ‖𝔗.blockSum N y K‖ = ‖(WithLp.toLp p (fun i : Fin K => ω (N + i) * 𝔗.ny (N + i) (y i)) :
      PiLp p (fun _ : Fin K => ℝ))‖ := by
  induction K with
  | zero =>
    have h : (WithLp.toLp p (fun i : Fin 0 => ω (N + i) * 𝔗.ny (N + i) (y i)) :
        PiLp p (fun _ : Fin 0 => ℝ)) = 0 := PiLp.ext fun i => i.elim0
    rw [h, norm_zero]
    exact norm_zero
  | succ K ih =>
    have h1 : 𝔗.blockSum N y (K + 1) =
        (𝔗.step (N + K)).tri (𝔗.blockSum N y K + y K) 0 (𝔗.blockSum N y K) := by
      change 𝔗.J (N + K) (𝔗.blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0 = _
      rw [J_apply, ← SeqStep.tri_add, add_zero, add_zero]
    rw [h1, SeqStep.norm_tri, add_sub_cancel_left, norm_zero, ih]
    exact (norm_toLp_fin_succ (fun i => ω (N + i) * 𝔗.ny (N + i) (y i)) K).symm

end SeqTower

end TransitiveOperators
