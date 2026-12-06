module

public import TransitiveOperators.Tower.Step

/-!
# Functionals on ordinary steps

For an ordinary step `E' = E ⊕_p M ⊕_p E` with `J x = (a x, 0, a x)`, `a = 2^{-1/p}`:

* `OrdStep.retr f (u, c, v) = (f u + f v) / (2a)` satisfies `retr f ∘ J = f`, vanishes on the
  middle and has norm at most `‖f‖` (power mean inequality `‖u‖ + ‖v‖ ≤ 2a ‖(u, c, v)‖`, from
  `((x + y)/2)^p ≤ (x^p + y^p)/2`); this is the draft's retraction `ρ(u, c, v) = 2^{1/p-1}(u+v)`
  of §8 composed with `f`;
* `OrdStep.midFun g = g ∘ mid` and `OrdStep.fstFun g = g ∘ fst` have norm at most `‖g‖`;
* `1 + diag A W B = diag (1 + A) (1 + W) (1 + B)`, and the inverse powers of a diagonal of
  units are the diagonals of the inverse powers.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

namespace OrdStep

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

set_option linter.unusedSectionVars false

/-- The power mean inequality on an ordinary step: `‖u‖ + ‖v‖ ≤ 2a ‖(u, c, v)‖`. -/
theorem norm_fst_add_norm_lst_le (hp1 : 1 ≤ p.toReal) (z : E') :
    ‖S.fst z‖ + ‖S.lst z‖ ≤ 2 * scale p * ‖z‖ := by
  set q := p.toReal
  have hq : 0 < q := lt_of_lt_of_le one_pos hp1
  set x := ‖S.fst z‖
  set y := ‖S.lst z‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  -- convexity: `((x + y) / 2)^q ≤ (x^q + y^q) / 2`
  have hconv : ((x + y) / 2) ^ q ≤ (x ^ q + y ^ q) / 2 := by
    have h := (convexOn_rpow hp1).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    convert h using 1 <;> ring_nf
  have hz : x ^ q + y ^ q ≤ ‖z‖ ^ q := by
    have := S.norm_rpow_eq z
    have := Real.rpow_nonneg (norm_nonneg (S.mid z)) q
    linarith
  have h2 : ((x + y) / 2) ^ q ≤ (‖z‖ * scale p) ^ q := by
    rw [Real.mul_rpow (norm_nonneg _) scale_pos.le, S.scale_rpow]
    linarith
  have h3 : (x + y) / 2 ≤ ‖z‖ * scale p :=
    (Real.rpow_le_rpow_iff (by positivity) (mul_nonneg (norm_nonneg _) scale_pos.le) hq).1 h2
  linarith

/-- The linear coordinate maps. -/
def fstₗ : E' →ₗ[ℂ] E := LinearMap.fst ℂ E (M × E) ∘ₗ S.equiv.toLinearMap

/-- The linear coordinate maps. -/
def midₗ : E' →ₗ[ℂ] M := LinearMap.fst ℂ M E ∘ₗ LinearMap.snd ℂ E (M × E) ∘ₗ S.equiv.toLinearMap

/-- The linear coordinate maps. -/
def lstₗ : E' →ₗ[ℂ] E := LinearMap.snd ℂ M E ∘ₗ LinearMap.snd ℂ E (M × E) ∘ₗ S.equiv.toLinearMap

theorem fstₗ_apply (z : E') : S.fstₗ z = S.fst z := rfl
theorem midₗ_apply (z : E') : S.midₗ z = S.mid z := rfl
theorem lstₗ_apply (z : E') : S.lstₗ z = S.lst z := rfl

/-- `retr f (u, c, v) = (f u + f v) / (2a)`. -/
def retr (f : E →L[ℂ] ℂ) : E' →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((((2 * scale p : ℝ) : ℂ)⁻¹) • ((f : E →ₗ[ℂ] ℂ) ∘ₗ S.fstₗ + (f : E →ₗ[ℂ] ℂ) ∘ₗ S.lstₗ))

theorem retr_apply (f : E →L[ℂ] ℂ) (z : E') :
    S.retr f z = (((2 * scale p : ℝ) : ℂ))⁻¹ * (f (S.fst z) + f (S.lst z)) := rfl

theorem retr_J (f : E →L[ℂ] ℂ) (x : E) : S.retr f (S.J x) = f x := by
  rw [retr_apply, J_apply, fst_tri, lst_tri, map_smul, smul_eq_mul, ← two_mul, ← mul_assoc,
    ← mul_assoc]
  have ha : ((scale p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 scale_pos.ne'
  have : ((2 * scale p : ℝ) : ℂ)⁻¹ * 2 * (scale p : ℂ) = 1 := by
    push_cast
    field_simp
  rw [this, one_mul]

theorem retr_midVec (f : E →L[ℂ] ℂ) (c : M) : S.retr f (S.midVec c) = 0 := by
  rw [retr_apply, midVec, fst_tri, lst_tri, map_zero, add_zero, mul_zero]

theorem norm_retr_le (hp1 : 1 ≤ p.toReal) (f : E →L[ℂ] ℂ) : ‖S.retr f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have ha : 0 < 2 * scale p := by have := scale_pos (p := p); positivity
  rw [retr_apply, norm_mul, norm_inv, Complex.norm_of_nonneg ha.le]
  have h1 : ‖f (S.fst z) + f (S.lst z)‖ ≤ ‖f‖ * (2 * scale p * ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    have := S.norm_fst_add_norm_lst_le hp1 z
    have h1 := f.le_opNorm (S.fst z)
    have h2 := f.le_opNorm (S.lst z)
    nlinarith [norm_nonneg f]
  rw [inv_mul_le_iff₀ ha]
  linarith

/-- `midFun g = g ∘ mid`. -/
def midFun (g : M →L[ℂ] ℂ) : E' →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((g : M →ₗ[ℂ] ℂ) ∘ₗ S.midₗ)

theorem midFun_apply (g : M →L[ℂ] ℂ) (z : E') : S.midFun g z = g (S.mid z) := rfl

theorem norm_midFun_le (g : M →L[ℂ] ℂ) : ‖S.midFun g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_mid_le z) (norm_nonneg _))

theorem midFun_J (g : M →L[ℂ] ℂ) (x : E) : S.midFun g (S.J x) = 0 := by
  rw [midFun_apply, J_apply, mid_tri, map_zero]

theorem midFun_midVec (g : M →L[ℂ] ℂ) (c : M) : S.midFun g (S.midVec c) = g c := by
  rw [midFun_apply, midVec, mid_tri]

/-- `fstFun g = g ∘ fst`. -/
def fstFun (g : E →L[ℂ] ℂ) : E' →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((g : E →ₗ[ℂ] ℂ) ∘ₗ S.fstₗ)

theorem fstFun_apply (g : E →L[ℂ] ℂ) (z : E') : S.fstFun g z = g (S.fst z) := rfl

theorem norm_fstFun_le (g : E →L[ℂ] ℂ) : ‖S.fstFun g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_fst_le z) (norm_nonneg _))

theorem one_add_diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    1 + S.diag A W B = S.diag (1 + A) (1 + W) (1 + B) := by
  rw [← S.diag_add, diag_one]

theorem inverse_diag_pow {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) (k : ℕ) :
    Ring.inverse (S.diag A W B) ^ k =
      S.diag (Ring.inverse A ^ k) (Ring.inverse W ^ k) (Ring.inverse B ^ k) := by
  rw [S.inverse_diag hA hW hB, diag_pow]

end OrdStep

end TransitiveOperators
