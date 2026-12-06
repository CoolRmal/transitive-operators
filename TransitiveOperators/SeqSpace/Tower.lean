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
  sorry

/-- `dmap F (u, c, v) = (F u, 0, F v)` (the manuscript's `DF`, l. 450–451). -/
def dmap (F : E → E) (z : E') : E' := S.tri (F (S.fst z)) 0 (F (S.lst z))

theorem dmap_Jlin (F : E → E) (v : E) : S.dmap F (S.Jlin v) = S.Jlin (F v) := by
  rw [dmap, fst_Jlin, lst_Jlin, Jlin_apply]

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
  sorry

theorem ny_add_le (m : ℕ) (z z' : 𝔗.E m) : 𝔗.ny m (z + z') ≤ 𝔗.ny m z + 𝔗.ny m z' := by
  sorry

theorem ny_smul (m : ℕ) (r : ℂ) (z : 𝔗.E m) : 𝔗.ny m (r • z) = ‖r‖ * 𝔗.ny m z := by
  sorry

theorem ny_neg (m : ℕ) (z : 𝔗.E m) : 𝔗.ny m (-z) = 𝔗.ny m z := by
  sorry

theorem ny_sub_comm (m : ℕ) (z z' : 𝔗.E m) : 𝔗.ny m (z - z') = 𝔗.ny m (z' - z) := by
  rw [← neg_sub, ny_neg]

theorem ny_sub_le (m : ℕ) (z z' z'' : 𝔗.E m) :
    𝔗.ny m (z - z'') ≤ 𝔗.ny m (z - z') + 𝔗.ny m (z' - z'') := by
  have := 𝔗.ny_add_le m (z - z') (z' - z'')
  rwa [sub_add_sub_cancel] at this

theorem abs_ny_sub_ny_le (m : ℕ) (z z' : 𝔗.E m) : |𝔗.ny m z - 𝔗.ny m z'| ≤ 𝔗.ny m (z - z') := by
  sorry

/-- The auxiliary norms are norms: positive definite (as `0 < α m < 1`, `0 < ω m`). -/
theorem ny_eq_zero_iff (m : ℕ) (z : 𝔗.E m) : 𝔗.ny m z = 0 ↔ z = 0 := by
  sorry

/-- The two norms of a level are equivalent (finite dimension). -/
theorem exists_ny_le_norm (m : ℕ) : ∃ C, 0 < C ∧ ∀ z : 𝔗.E m, 𝔗.ny m z ≤ C * ‖z‖ := by
  sorry

theorem exists_norm_le_ny (m : ℕ) : ∃ C, 0 < C ∧ ∀ z : 𝔗.E m, ‖z‖ ≤ C * 𝔗.ny m z := by
  sorry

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
  sorry

theorem ny_Jpow (N K : ℕ) (v : 𝔗.E N) : 𝔗.ny (N + K) (Jpow 𝔗.J N K v) = 𝔗.ny N v := by
  induction K with
  | zero => rfl
  | succ K ih => exact (𝔗.ny_J (N + K) _).trans ih

/-! ### Slots and the two norms -/

theorem norm_lst_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).lst z‖ ≤ ‖z‖ := by
  sorry

theorem norm_mid_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).mid z‖ ≤ ‖z‖ := by
  sorry

/-- The difference coordinate is part of the norm. -/
theorem ω_mul_ny_sub_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    ω m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤ ‖z‖ := by
  sorry

theorem pw_mul_ny_fst_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    pw p (α m) * 𝔗.ny m ((𝔗.step m).fst z) ≤ 𝔗.ny (m + 1) z := by
  sorry

/-- Keeping the last slot (manuscript l. 476–477, 998): `(1 - α)^{1/p} ‖v‖_Y ≤ ‖z‖_Y`. -/
theorem pw_mul_ny_lst_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    pw p (1 - α m) * 𝔗.ny m ((𝔗.step m).lst z) ≤ 𝔗.ny (m + 1) z := by
  sorry

/-- The power mean inequality (l. 482–485, 1001): `‖v‖_Y - α ‖u - v‖_Y ≤ ‖z‖_Y`. -/
theorem ny_lst_sub_le (m : ℕ) (z : 𝔗.E (m + 1)) :
    𝔗.ny m ((𝔗.step m).lst z) - α m * 𝔗.ny m ((𝔗.step m).fst z - (𝔗.step m).lst z) ≤
      𝔗.ny (m + 1) z := by
  sorry

theorem ny_mid_le (m : ℕ) (z : 𝔗.E (m + 1)) : ‖(𝔗.step m).mid z‖ ≤ 𝔗.ny (m + 1) z := by
  sorry

/-! ### Block operators -/

/-- **The extension estimate at one step** (l. 457–460): if `A` is bounded by `C` in both norms
and `‖W‖ ≤ C`, then `diag A W A` is bounded by `C` in the norm of the level. -/
theorem norm_diag_le (m : ℕ) {A : 𝔗.E m →L[ℂ] 𝔗.E m} {W : 𝔗.M m →L[ℂ] 𝔗.M m} {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y) (hW : ‖W‖ ≤ C) :
    ‖(𝔗.step m).diag A W A‖ ≤ C := by
  sorry

/-- The Y-bound of `diag A W B` only involves the Y-bounds of `A`, `B` and `‖W‖`. -/
theorem ny_diag_le (m : ℕ) {A B : 𝔗.E m →L[ℂ] 𝔗.E m} {W : 𝔗.M m →L[ℂ] 𝔗.M m} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y)
    (hB : ∀ y, 𝔗.ny m (B y) ≤ C * 𝔗.ny m y) (hW : ‖W‖ ≤ C) (z : 𝔗.E (m + 1)) :
    𝔗.ny (m + 1) ((𝔗.step m).diag A W B z) ≤ C * 𝔗.ny (m + 1) z := by
  sorry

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
  sorry

/-- **The extension estimate** (l. 457–460, 1310–1316): the reference family is bounded by
`max (‖A‖_X, ‖A‖_Y, sup ‖W‖)`. -/
theorem norm_iterDiag_le (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A : 𝔗.E N →L[ℂ] 𝔗.E N) {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, 𝔗.ny N (A y) ≤ C * 𝔗.ny N y)
    (hW : ∀ m, N ≤ m → ‖W m‖ ≤ C) (m : ℕ) (hm : N ≤ m) : ‖𝔗.iterDiag W N A m‖ ≤ C := by
  sorry

/-- The middles cancel in differences. -/
theorem iterDiag_sub (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {N : ℕ} (A A' : 𝔗.E N →L[ℂ] 𝔗.E N) (m : ℕ) :
    𝔗.iterDiag W N A m - 𝔗.iterDiag W N A' m = 𝔗.iterDiag (fun _ => 0) N (A - A') m := by
  sorry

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
  sorry

theorem isCompat_trunc (m : ℕ) : IsCompat 𝔗.J m fun k => 𝔗.trunc m k := by
  intro k hk x
  change 𝔗.trunc m (k + 1) (𝔗.J k x) = 𝔗.J k (𝔗.trunc m k x)
  rw [trunc_succ _ hk, lst_J]

theorem norm_trunc_le (m k : ℕ) (z : 𝔗.E k) : ‖𝔗.trunc m k z‖ ≤ ‖z‖ := by
  sorry

/-- **The tail estimate at finite levels** (l. 460, 1317–1321): beyond level `m` the reference
family only sees the auxiliary bound of `A` and the middles. -/
theorem norm_iterDiag_sub_trunc_le (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) {m : ℕ}
    (A : 𝔗.E m →L[ℂ] 𝔗.E m) {C : ℝ} (hC : 0 ≤ C) (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y)
    (hW : ∀ k, m ≤ k → ‖W k‖ ≤ C) (k : ℕ) (hk : m ≤ k) (z : 𝔗.E k) :
    ‖𝔗.iterDiag W m A k (z - 𝔗.trunc m k z)‖ ≤ C * ‖z - 𝔗.trunc m k z‖ := by
  sorry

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
  sorry

/-- The repeated last slot has weight `ν` in the auxiliary norm (l. 507–515, 1038–1039):
`ν^{1/p} ‖down z‖_Y ≤ ‖z‖_Y`. -/
theorem pw_nuW_mul_ny_down_le (N K : ℕ) (z : 𝔗.E (N + K)) :
    pw p (nuW α N (N + K)) * 𝔗.ny N (𝔗.down N K z) ≤ 𝔗.ny (N + K) z := by
  sorry

theorem norm_down_le (N K : ℕ) (z : 𝔗.E (N + K)) : ‖𝔗.down N K z‖ ≤ ‖z‖ := by
  sorry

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
  sorry

end SeqTower

end TransitiveOperators
