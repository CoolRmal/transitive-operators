module

public import TransitiveOperators.Tower.Extend
public import TransitiveOperators.Tower.Cesaro

/-!
# Ordinary steps of an `ℓ^p` tower

An *ordinary step* `E → E'` of the manuscript's constructions (§3, §7) presents `E'` as the `p`-sum
`E ⊕_p M ⊕_p E` (`OrdStep`): a vector of `E'` is a triple `(u, c, v)` of a *first slot* `u`, a
*middle* `c` and a *last slot* `v`, with `‖(u, c, v)‖^p = ‖u‖^p + ‖c‖^p + ‖v‖^p`. Put
`a = 2^{-1/p}` (`scale p`). Then

* `J x = (a x, 0, a x)` is an isometric embedding `E → E'`;
* `diag A W B (u, c, v) = (A u, W c, B v)` is multiplicative in `(A, W, B)`, has norm at most
  `max ‖A‖ ‖W‖ ‖B‖`, and `diag A W A ∘ J = J ∘ A` (the manuscript's `D(A) = diag(A, V, A)`);
* for `F : E → E`, `dmap F (u, c, v) = (F u, 0, F v)` (the manuscript's `DF`) keeps Lipschitz
  constants, and `dmap F ∘ J = J ∘ F` when `F` is positively homogeneous;
* `target b (u, c, v) = (0, 0, 2‖u‖ b)` is the manuscript's `F_{n,b}`, and
  `target b (J y) = ‖y‖ (J b + sgn b)` with `sgn b = (-a b, 0, a b)`.

A `StepTower` is a sequence of ordinary steps `E (m + 1) = E m ⊕_p M m ⊕_p E m`. On it:

* `iterDiag W N A` is the compatible family `A, diag A (W N) A, …` starting at level `N` with
  middles `W m` (the manuscript's reference operators `R_N` are its extensions);
* `iterDmap N F` is the compatible family `F, dmap F, dmap (dmap F), …` (the iterated copies
  `G_b` of the target maps);
* `sgnSum N b K = Σ_{j<K} J^{K-1-j} sgn (J^j b)` and
  `‖c J^K b + sgnSum N b K‖^p = ‖b‖^p ψ_K(c)` (`norm_smul_Jpow_add_sgnSum`), the finite-level
  identity behind the replacement of weak convergence by Cesàro means.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- `F` is positively homogeneous: `F (r • x) = r • F x` for real `r ≥ 0`. -/
def PosHom {V : Type*} [AddCommGroup V] [Module ℂ V] (F : V → V) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ x, F ((r : ℂ) • x) = (r : ℂ) • F x

/-- The scalar `a = 2^{-1/p}` of an ordinary step, so that `2 a^p = 1`. -/
def scale (p : ℝ≥0∞) : ℝ := (2 : ℝ) ^ (-(1 / p.toReal))

/-- An ordinary step: `E'` is the `p`-sum `E ⊕_p M ⊕_p E`. -/
structure OrdStep (p : ℝ≥0∞) (E M E' : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E'] where
  /-- the coordinates `(u, c, v)` of a vector of `E'` -/
  equiv : E' ≃ₗ[ℂ] E × M × E
  norm_rpow : ∀ z : E', ‖z‖ ^ p.toReal =
    ‖(equiv z).1‖ ^ p.toReal + ‖(equiv z).2.1‖ ^ p.toReal + ‖(equiv z).2.2‖ ^ p.toReal

namespace OrdStep

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

/- The statements below assume finite-dimensional spaces, as in the applications, also where their
proofs do not use it. -/
set_option linter.unusedSectionVars false

/- `toReal_pos` and `scale_rpow` do not mention `S`, so `S` is not among their hypotheses: as
stated they claim `0 < p.toReal` and `scale p ^ p.toReal = 1 / 2` for every `p`, which fail for
`p = 0` and `p = ∞`. They need `include S in`. The proofs below use `toReal_pos'` and
`scale_rpow'`, which take the step as an argument. -/

/-- The norm identity forces `0 < p < ∞`. -/
theorem toReal_pos : 0 < p.toReal := by
  sorry

theorem scale_rpow : scale p ^ p.toReal = 1 / 2 := by
  sorry

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
include S in
/-- The norm identity forces `0 < p.toReal`: the form of `toReal_pos` that uses the step. -/
theorem toReal_pos' : 0 < p.toReal := by
  have h := S.norm_rpow 0
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, norm_zero] at h
  refine ENNReal.toReal_nonneg.lt_of_ne fun hp => ?_
  rw [← hp, Real.rpow_zero] at h
  norm_num at h

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
include S in
/-- `a ^ p = 1 / 2` for `a = scale p`: the form of `scale_rpow` that uses the step. -/
theorem scale_rpow' : scale p ^ p.toReal = 1 / 2 := by
  rw [scale, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul,
    one_div_mul_cancel S.toReal_pos'.ne', Real.rpow_neg_one, one_div]

theorem scale_pos : 0 < scale p := Real.rpow_pos_of_pos two_pos _

theorem norm_scale_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V) :
    ‖(scale p : ℂ) • x‖ = scale p * ‖x‖ := by
  rw [norm_smul, Complex.norm_of_nonneg scale_pos.le]

/-- The vector with coordinates `(u, c, v)`. -/
def tri (u : E) (c : M) (v : E) : E' := S.equiv.symm (u, c, v)

/-- The first slot of a vector. -/
def fst (z : E') : E := (S.equiv z).1

/-- The middle of a vector. -/
def mid (z : E') : M := (S.equiv z).2.1

/-- The last slot of a vector. -/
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

theorem fst_add (z z' : E') : S.fst (z + z') = S.fst z + S.fst z' := by
  simp [fst]

theorem fst_sub (z z' : E') : S.fst (z - z') = S.fst z - S.fst z' := by
  simp [fst]

theorem fst_smul (r : ℂ) (z : E') : S.fst (r • z) = r • S.fst z := by
  simp [fst]

theorem mid_sub (z z' : E') : S.mid (z - z') = S.mid z - S.mid z' := by
  simp [mid]

theorem lst_sub (z z' : E') : S.lst (z - z') = S.lst z - S.lst z' := by
  simp [lst]

theorem lst_smul (r : ℂ) (z : E') : S.lst (r • z) = r • S.lst z := by
  simp [lst]

theorem norm_rpow_eq (z : E') :
    ‖z‖ ^ p.toReal = ‖S.fst z‖ ^ p.toReal + ‖S.mid z‖ ^ p.toReal + ‖S.lst z‖ ^ p.toReal :=
  S.norm_rpow z

theorem norm_tri_rpow (u : E) (c : M) (v : E) :
    ‖S.tri u c v‖ ^ p.toReal = ‖u‖ ^ p.toReal + ‖c‖ ^ p.toReal + ‖v‖ ^ p.toReal := by
  simpa only [fst_tri, mid_tri, lst_tri] using S.norm_rpow_eq (S.tri u c v)

theorem norm_fst_le (z : E') : ‖S.fst z‖ ≤ ‖z‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) S.toReal_pos', S.norm_rpow_eq z]
  have := Real.rpow_nonneg (norm_nonneg (S.mid z)) p.toReal
  have := Real.rpow_nonneg (norm_nonneg (S.lst z)) p.toReal
  linarith

theorem norm_mid_le (z : E') : ‖S.mid z‖ ≤ ‖z‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) S.toReal_pos', S.norm_rpow_eq z]
  have := Real.rpow_nonneg (norm_nonneg (S.fst z)) p.toReal
  have := Real.rpow_nonneg (norm_nonneg (S.lst z)) p.toReal
  linarith

theorem norm_lst_le (z : E') : ‖S.lst z‖ ≤ ‖z‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) S.toReal_pos', S.norm_rpow_eq z]
  have := Real.rpow_nonneg (norm_nonneg (S.fst z)) p.toReal
  have := Real.rpow_nonneg (norm_nonneg (S.mid z)) p.toReal
  linarith

/-- If the coordinates of `(u, c, v)` are at most `K` times those of `z`, then so is its norm. -/
theorem norm_tri_le {K : ℝ} (hK : 0 ≤ K) (z : E') {u : E} {c : M} {v : E}
    (hu : ‖u‖ ≤ K * ‖S.fst z‖) (hc : ‖c‖ ≤ K * ‖S.mid z‖) (hv : ‖v‖ ≤ K * ‖S.lst z‖) :
    ‖S.tri u c v‖ ≤ K * ‖z‖ := by
  have ht := S.toReal_pos'
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) ht,
    S.norm_tri_rpow, Real.mul_rpow hK (norm_nonneg _), S.norm_rpow_eq z]
  have h1 := Real.rpow_le_rpow (norm_nonneg u) hu ht.le
  have h2 := Real.rpow_le_rpow (norm_nonneg c) hc ht.le
  have h3 := Real.rpow_le_rpow (norm_nonneg v) hv ht.le
  rw [Real.mul_rpow hK (norm_nonneg _)] at h1 h2 h3
  linarith

theorem norm_tri_zero_zero (v : E) : ‖S.tri 0 0 v‖ = ‖v‖ := by
  have ht := S.toReal_pos'
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne', S.norm_tri_rpow, norm_zero,
    norm_zero, Real.zero_rpow ht.ne', zero_add, zero_add]

/-- A vector of the middle, as a vector of `E'`. -/
def midVec (c : M) : E' := S.tri 0 c 0

theorem norm_midVec (c : M) : ‖S.midVec c‖ = ‖c‖ := by
  have ht := S.toReal_pos'
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne', midVec, S.norm_tri_rpow,
    norm_zero, Real.zero_rpow ht.ne', zero_add, add_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
/-- The vectors `(a x, 0, a x)`, `a = 2^{-1/p}`, have the norm of `x`. -/
theorem norm_tri_scale_smul (x : E) :
    ‖S.tri ((scale p : ℂ) • x) 0 ((scale p : ℂ) • x)‖ = ‖x‖ := by
  have ht := S.toReal_pos'
  have h := S.norm_rpow (S.tri ((scale p : ℂ) • x) 0 ((scale p : ℂ) • x))
  simp only [tri, LinearEquiv.apply_symm_apply, norm_zero, Real.zero_rpow ht.ne', add_zero,
    norm_scale_smul, Real.mul_rpow scale_pos.le (norm_nonneg x), S.scale_rpow'] at h
  simp only [tri]
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne', h]
  ring

/-- The embedding `J x = (a x, 0, a x)`, `a = 2^{-1/p}`. -/
def J : E →ₗᵢ[ℂ] E' where
  toLinearMap := S.equiv.symm.toLinearMap ∘ₗ
    LinearMap.prod ((scale p : ℂ) • LinearMap.id)
      (LinearMap.prod (0 : E →ₗ[ℂ] M) ((scale p : ℂ) • LinearMap.id))
  norm_map' x := by
    change ‖S.tri ((scale p : ℂ) • x) 0 ((scale p : ℂ) • x)‖ = ‖x‖
    exact S.norm_tri_scale_smul x

theorem J_apply (x : E) : S.J x = S.tri ((scale p : ℂ) • x) 0 ((scale p : ℂ) • x) := rfl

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

theorem diag_midVec (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (c : M) :
    S.diag A W B (S.midVec c) = S.midVec (W c) := by
  rw [midVec, midVec, diag_tri, map_zero, map_zero]

theorem norm_diag_le (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    ‖S.diag A W B‖ ≤ max ‖A‖ (max ‖W‖ ‖B‖) := by
  have hK : 0 ≤ max ‖A‖ (max ‖W‖ ‖B‖) := le_max_of_le_left (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun z => ?_
  rw [diag_apply]
  refine S.norm_tri_le hK z ?_ ?_ ?_
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

@[simp] theorem diag_one : S.diag 1 1 1 = 1 := by
  ext z
  rw [diag_apply, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self,
    tri_fst_mid_lst]

@[simp] theorem diag_zero : S.diag 0 0 0 = 0 := by
  ext z
  rw [diag_apply, zero_apply, zero_apply, zero_apply, zero_apply, tri_zero]

theorem diag_mul (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B * S.diag A' W' B' = S.diag (A * A') (W * W') (B * B') := by
  ext z
  rw [mul_apply_eq_comp, S.diag_apply A' W' B' z, diag_tri, diag_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp]

theorem diag_add (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B + S.diag A' W' B' = S.diag (A + A') (W + W') (B + B') := by
  ext z
  rw [add_apply, diag_apply, diag_apply, diag_apply, add_apply, add_apply, add_apply, tri_add]

theorem diag_sub (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B - S.diag A' W' B' = S.diag (A - A') (W - W') (B - B') := by
  ext z
  rw [sub_apply, diag_apply, diag_apply, diag_apply, sub_apply, sub_apply, sub_apply, tri_sub]

theorem diag_smul (r : ℂ) (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    r • S.diag A W B = S.diag (r • A) (r • W) (r • B) := by
  ext z
  rw [smul_apply, diag_apply, diag_apply, smul_apply, smul_apply, smul_apply, tri_smul]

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

theorem diag_J (A : E →L[ℂ] E) (W : M →L[ℂ] M) (x : E) : S.diag A W A (S.J x) = S.J (A x) := by
  rw [J_apply, J_apply, diag_tri, map_smul, map_zero]

theorem diag_mul_diag_inverse {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) :
    S.diag A W B * S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) = 1 := by
  rw [diag_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hW,
    Ring.mul_inverse_cancel _ hB, diag_one]

theorem diag_inverse_mul_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) :
    S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) * S.diag A W B = 1 := by
  rw [diag_mul, Ring.inverse_mul_cancel _ hA, Ring.inverse_mul_cancel _ hW,
    Ring.inverse_mul_cancel _ hB, diag_one]

theorem isUnit_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) : IsUnit (S.diag A W B) :=
  ⟨⟨_, _, S.diag_mul_diag_inverse hA hW hB, S.diag_inverse_mul_diag hA hW hB⟩, rfl⟩

theorem inverse_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) :
    Ring.inverse (S.diag A W B) = S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) :=
  Ring.inverse_unit ⟨_, _, S.diag_mul_diag_inverse hA hW hB, S.diag_inverse_mul_diag hA hW hB⟩

/-- `dmap F (u, c, v) = (F u, 0, F v)`. -/
def dmap (F : E → E) (z : E') : E' := S.tri (F (S.fst z)) 0 (F (S.lst z))

theorem lipschitzWith_dmap {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith L (S.dmap F) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm, dmap, dmap, ← tri_sub, sub_zero]
  refine S.norm_tri_le L.coe_nonneg (z - z') ?_ ?_ ?_
  · rw [fst_sub, ← dist_eq_norm, ← dist_eq_norm]
    exact hF.dist_le_mul _ _
  · rw [norm_zero]
    exact mul_nonneg L.coe_nonneg (norm_nonneg _)
  · rw [lst_sub, ← dist_eq_norm, ← dist_eq_norm]
    exact hF.dist_le_mul _ _

theorem posHom_dmap {F : E → E} (hF : PosHom F) : PosHom (S.dmap F) := by
  intro r hr z
  rw [dmap, dmap, fst_smul, lst_smul, hF r hr, hF r hr, ← tri_smul, smul_zero]

theorem dmap_J {F : E → E} (hF : PosHom F) (x : E) : S.dmap F (S.J x) = S.J (F x) := by
  rw [dmap, J_apply, J_apply, fst_tri, lst_tri, hF _ scale_pos.le]

/-- The manuscript's `F_{n,b}`: `(u, c, v) ↦ (0, 0, 2‖u‖ b)`. -/
def target (b : E) (z : E') : E' := S.tri 0 0 (((2 * ‖S.fst z‖ : ℝ) : ℂ) • b)

theorem lipschitzWith_target (b : E) : LipschitzWith (2 * ‖b‖₊) (S.target b) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h : |2 * ‖S.fst z‖ - 2 * ‖S.fst z'‖| ≤ 2 * ‖z - z'‖ := by
    rw [← mul_sub, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) two_pos.le
    rw [← fst_sub]
    exact S.norm_fst_le _
  rw [dist_eq_norm, dist_eq_norm, target, target, ← tri_sub, sub_zero, sub_zero, ← sub_smul,
    norm_tri_zero_zero, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |2 * ‖S.fst z‖ - 2 * ‖S.fst z'‖| * ‖b‖ ≤ 2 * ‖z - z'‖ * ‖b‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg b)
    _ = ((2 * ‖b‖₊ : ℝ≥0) : ℝ) * ‖z - z'‖ := by push_cast; ring

theorem posHom_target (b : E) : PosHom (S.target b) := by
  intro r hr z
  rw [target, target, fst_smul, norm_smul, Complex.norm_of_nonneg hr, ← tri_smul, smul_zero,
    smul_zero, smul_smul]
  congr 2
  push_cast
  ring

/-- The sign vector `sgn b = (-a b, 0, a b)`. -/
def sgn (b : E) : E' := S.tri (-((scale p : ℂ) • b)) 0 ((scale p : ℂ) • b)

theorem target_J (b y : E) : S.target b (S.J y) = (‖y‖ : ℂ) • (S.J b + S.sgn b) := by
  rw [target, J_apply, J_apply, sgn, fst_tri, norm_scale_smul, ← tri_add, ← tri_smul,
    add_neg_cancel, add_zero, smul_zero, smul_zero, smul_add, smul_smul, ← add_smul]
  congr 2
  push_cast
  ring

/-- The recursion behind `cesaroPsi`. -/
theorem norm_smul_J_add_J_add_sgn (c : ℝ) (x s : E) :
    ‖(c : ℂ) • S.J x + (S.J s + S.sgn x)‖ ^ p.toReal =
      (‖((c - 1 : ℝ) : ℂ) • x + s‖ ^ p.toReal + ‖((c + 1 : ℝ) : ℂ) • x + s‖ ^ p.toReal) / 2 := by
  have ht := S.toReal_pos'
  have hv : (c : ℂ) • S.J x + (S.J s + S.sgn x) =
      S.tri ((scale p : ℂ) • (((c - 1 : ℝ) : ℂ) • x + s)) 0
        ((scale p : ℂ) • (((c + 1 : ℝ) : ℂ) • x + s)) := by
    rw [J_apply, J_apply, sgn, ← tri_add, ← tri_smul, ← tri_add]
    congr 1
    · push_cast
      module
    · simp
    · push_cast
      module
  rw [hv, norm_tri_rpow, norm_zero, Real.zero_rpow ht.ne', add_zero, norm_scale_smul,
    norm_scale_smul, Real.mul_rpow scale_pos.le (norm_nonneg _),
    Real.mul_rpow scale_pos.le (norm_nonneg _), S.scale_rpow']
  ring

/-- One step of the propagation of a test: if `P u ≈ G u` and `Q v ≈ G v` with relative error
`ε`, then `diag P 0 Q ≈ dmap G` at `(u, c, v)` with relative error `ε`. -/
theorem norm_diag_sub_dmap_le (P Q : E →L[ℂ] E) (G : E → E) (z : E') {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ‖P (S.fst z) - G (S.fst z)‖ ≤ ε * ‖S.fst z‖)
    (hv : ‖Q (S.lst z) - G (S.lst z)‖ ≤ ε * ‖S.lst z‖) :
    ‖S.diag P 0 Q z - S.dmap G z‖ ≤ ε * ‖z‖ := by
  rw [diag_apply, dmap, ← tri_sub, zero_apply, sub_zero]
  refine S.norm_tri_le hε z hu ?_ hv
  rw [norm_zero]
  exact mul_nonneg hε (norm_nonneg _)

end OrdStep

/-- A sequence of ordinary steps `E (m + 1) = E m ⊕_p M m ⊕_p E m`. -/
structure StepTower (p : ℝ≥0∞) where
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
  /-- the steps -/
  step : ∀ m, OrdStep p (E m) (M m) (E (m + 1))

attribute [instance] StepTower.nacgE StepTower.nsE StepTower.fdE StepTower.nacgM StepTower.nsM
  StepTower.fdM

namespace StepTower

variable {p : ℝ≥0∞} (𝔖 : StepTower p)

/-- The embeddings `J m = (step m).J`. -/
def J (m : ℕ) : 𝔖.E m →ₗᵢ[ℂ] 𝔖.E (m + 1) := (𝔖.step m).J

/-- The compatible family `A, diag A (W N) A, diag (…) (W (N+1)) (…), …` from level `N` on, with
middles `W`; it is `0` below level `N`. -/
def iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    ∀ m, 𝔖.E m →L[ℂ] 𝔖.E m
  | 0 => if h : N = 0 then h ▸ A else 0
  | m + 1 =>
    if h : N = m + 1 then h ▸ A
    else if N ≤ m then
      (𝔖.step m).diag (iterDiag W N A m) (W m) (iterDiag W N A m)
    else 0

theorem iterDiag_self (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    𝔖.iterDiag W N A N = A := by
  cases N with
  | zero => exact dite_eq_left rfl
  | succ n => exact dite_eq_left rfl

theorem iterDiag_succ (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : N ≤ m) :
    𝔖.iterDiag W N A (m + 1) =
      (𝔖.step m).diag (𝔖.iterDiag W N A m) (W m) (𝔖.iterDiag W N A m) := by
  rw [iterDiag, dite_eq_right (by omega), ite_eq_left hm]

theorem iterDiag_of_lt (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : m < N) : 𝔖.iterDiag W N A m = 0 := by
  cases m with
  | zero => rw [iterDiag, dite_eq_right (by omega)]
  | succ m => rw [iterDiag, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Starting one level later from `diag A (W N) A` gives the same family. -/
theorem iterDiag_succ_base (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : N + 1 ≤ m) :
    𝔖.iterDiag W (N + 1) ((𝔖.step N).diag A (W N) A) m = 𝔖.iterDiag W N A m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_succ _ _ _ le_rfl, iterDiag_self]
  | succ m hm ih => rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ (by omega), ih]

theorem isCompat_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    IsCompat 𝔖.J N fun m => 𝔖.iterDiag W N A m := by
  intro m hm x
  change 𝔖.iterDiag W N A (m + 1) ((𝔖.step m).J x) = (𝔖.step m).J (𝔖.iterDiag W N A m x)
  rw [iterDiag_succ _ _ _ hm, OrdStep.diag_J]

theorem norm_iterDiag_le (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    {C : ℝ} (hA : ‖A‖ ≤ C) (hW : ∀ m, N ≤ m → ‖W m‖ ≤ C) (m : ℕ) (hm : N ≤ m) :
    ‖𝔖.iterDiag W N A m‖ ≤ C := by
  induction m, hm using Nat.le_induction with
  | base => rwa [iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm]
    exact ((𝔖.step m).norm_diag_le _ _ _).trans (max_le ih (max_le (hW m hm) ih))

/-- The middles cancel in differences. -/
theorem iterDiag_sub (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A A' : 𝔖.E N →L[ℂ] 𝔖.E N)
    (m : ℕ) :
    𝔖.iterDiag W N A m - 𝔖.iterDiag W N A' m = 𝔖.iterDiag (fun _ => 0) N (A - A') m := by
  rcases lt_or_ge m N with hm | hm
  · rw [𝔖.iterDiag_of_lt _ _ hm, 𝔖.iterDiag_of_lt _ _ hm, 𝔖.iterDiag_of_lt _ _ hm, sub_zero]
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self, iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm,
      OrdStep.diag_sub, sub_self, ih]

theorem aeval_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (f : ℂ[X]) (m : ℕ) (hm : N ≤ m) :
    aeval (𝔖.iterDiag W N A m) f =
      𝔖.iterDiag (fun k => aeval (W k) f) N (aeval A f) m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self]
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm, OrdStep.aeval_diag, ih]

/-- Inverses: if `A` and all `W m` are invertible, so is every member of the family, with the
family of inverses as inverse. -/
theorem inverse_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hA : IsUnit A) (hW : ∀ m, N ≤ m → IsUnit (W m)) (m : ℕ) (hm : N ≤ m) :
    IsUnit (𝔖.iterDiag W N A m) ∧
      Ring.inverse (𝔖.iterDiag W N A m) =
        𝔖.iterDiag (fun k => Ring.inverse (W k)) N (Ring.inverse A) m := by
  induction m, hm using Nat.le_induction with
  | base => rw [iterDiag_self, iterDiag_self]; exact ⟨hA, rfl⟩
  | succ m hm ih =>
    rw [iterDiag_succ _ _ _ hm, iterDiag_succ _ _ _ hm]
    exact ⟨(𝔖.step m).isUnit_diag ih.1 (hW m hm) ih.1,
      by rw [(𝔖.step m).inverse_diag ih.1 (hW m hm) ih.1, ih.2]⟩

/-- The compatible family `F, dmap F, dmap (dmap F), …` from level `N` on (identity below `N`). -/
def iterDmap (N : ℕ) (F : 𝔖.E N → 𝔖.E N) : ∀ m, 𝔖.E m → 𝔖.E m
  | 0 => if h : N = 0 then h ▸ F else id
  | m + 1 =>
    if h : N = m + 1 then h ▸ F
    else if N ≤ m then (𝔖.step m).dmap (iterDmap N F m)
    else id

theorem iterDmap_self (N : ℕ) (F : 𝔖.E N → 𝔖.E N) : 𝔖.iterDmap N F N = F := by
  cases N with
  | zero => exact dite_eq_left rfl
  | succ n => exact dite_eq_left rfl

theorem iterDmap_succ {N m : ℕ} (F : 𝔖.E N → 𝔖.E N) (hm : N ≤ m) :
    𝔖.iterDmap N F (m + 1) = (𝔖.step m).dmap (𝔖.iterDmap N F m) := by
  rw [iterDmap, dite_eq_right (by omega), ite_eq_left hm]

theorem posHom_iterDmap {N : ℕ} {F : 𝔖.E N → 𝔖.E N} (hF : PosHom F) (m : ℕ) (hm : N ≤ m) :
    PosHom (𝔖.iterDmap N F m) := by
  induction m, hm using Nat.le_induction with
  | base => rwa [iterDmap_self]
  | succ m hm ih =>
    rw [iterDmap_succ _ _ hm]
    exact (𝔖.step m).posHom_dmap ih

theorem isCompat_iterDmap {N : ℕ} {F : 𝔖.E N → 𝔖.E N} (hF : PosHom F) :
    IsCompat 𝔖.J N (𝔖.iterDmap N F) := by
  intro m hm x
  change 𝔖.iterDmap N F (m + 1) ((𝔖.step m).J x) = (𝔖.step m).J (𝔖.iterDmap N F m x)
  rw [iterDmap_succ _ _ hm, OrdStep.dmap_J _ (𝔖.posHom_iterDmap hF m hm)]

theorem lipschitzWith_iterDmap {N : ℕ} {F : 𝔖.E N → 𝔖.E N} {L : ℝ≥0} (hF : LipschitzWith L F)
    (m : ℕ) (hm : N ≤ m) : LipschitzWith L (𝔖.iterDmap N F m) := by
  induction m, hm using Nat.le_induction with
  | base => rwa [iterDmap_self]
  | succ m hm ih =>
    rw [iterDmap_succ _ _ hm]
    exact (𝔖.step m).lipschitzWith_dmap ih

/-- `sgnSum N b K = Σ_{j<K} J^{K-1-j} sgn (J^j b)`, at level `N + K`. -/
def sgnSum (N : ℕ) (b : 𝔖.E N) : ∀ K, 𝔖.E (N + K)
  | 0 => 0
  | K + 1 => 𝔖.J (N + K) (sgnSum N b K) + (𝔖.step (N + K)).sgn (Jpow 𝔖.J N K b)

/-- The finite-level identity `‖c J^K b + sgnSum N b K‖^p = ‖b‖^p ψ_K(c)`. -/
theorem norm_smul_Jpow_add_sgnSum (N : ℕ) (b : 𝔖.E N) (K : ℕ) (c : ℝ) :
    ‖(c : ℂ) • Jpow 𝔖.J N K b + 𝔖.sgnSum N b K‖ ^ p.toReal =
      ‖b‖ ^ p.toReal * cesaroPsi p.toReal K c := by
  induction K generalizing c with
  | zero =>
    change ‖(c : ℂ) • b + 0‖ ^ p.toReal = ‖b‖ ^ p.toReal * cesaroPsi p.toReal 0 c
    rw [add_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg c) (norm_nonneg b), cesaroPsi_zero, mul_comm]
  | succ K ih =>
    change ‖(c : ℂ) • (𝔖.step (N + K)).J (Jpow 𝔖.J N K b) + ((𝔖.step (N + K)).J
      (𝔖.sgnSum N b K) + (𝔖.step (N + K)).sgn (Jpow 𝔖.J N K b))‖ ^ p.toReal = _
    rw [OrdStep.norm_smul_J_add_J_add_sgn, ih, ih, cesaroPsi_succ]
    ring

end StepTower

end TransitiveOperators
