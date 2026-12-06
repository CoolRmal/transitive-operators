module

public import TransitiveOperators.SeqSpace.Tower

/-!
# Analytic helpers for one step of the sequence-space recursion

Auxiliary facts for `exists_resolventBound`, `exists_liftField` and `exists_newField`
(`SeqSpace/StepLemmas.lean`):

* `StepAn.radCut`: the radial cutoff, `1` on the ball of radius `R`, `0` outside the ball of
  radius `R + L`, Lipschitz with constant `1 / L`;
* `StepAn.norm_le_of_lipschitzWith_of_supp`: Lipschitz maps with bounded support are bounded;
* `StepAn.lipschitzWith_ofReal_smul`: products of bounded Lipschitz maps are Lipschitz;
* `StepAn.norm_cle_le`, `StepAn.norm_le_cle_symm`: operator-norm bounds for `e` and `e⁻¹`;
* `StepAn.isUnit_sub_inverse_le_of_pow_eq_zero`: resolvents of nilpotents, by the finite
  Neumann series;
* `StepAn.ny_diag_le`: the auxiliary bound of `diag A W B` at one step
  (`‖diag(A, W, B)‖_Y ≤ C` when `A`, `B` have auxiliary bound `C` and `‖W‖ ≤ C`);
* `StepAn.exists_norm_tri_le`: `(u, c, v) ↦ S.tri u c v` is bounded.

`StepAn.isUnit_sub_inverse_le_of_pow_eq_zero` and `StepAn.ny_diag_le` repeat
`isUnit_sub_of_pow_eq_zero` (`Spectrum/StepLemmas.lean`) and `SeqStep.ny_diag_le_of_ny`
(`SeqSpace/StepAux.lean`): `StepAux` imports `StepLemmas`, and `Spectrum/StepLemmas` would pull
the §7 construction into the sequence-space lemmas.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace StepAn

/-! ### Radial cutoffs -/

section radCut

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The radial cutoff: `1` on the ball of radius `R`, `0` outside the ball of radius `R + L`,
linear in `‖z‖` in between. -/
def radCut (R L : ℝ) (z : X) : ℝ := max 0 (min 1 ((R + L - ‖z‖) / L))

theorem radCut_nonneg (R L : ℝ) (z : X) : 0 ≤ radCut R L z := le_max_left _ _

theorem radCut_le_one (R L : ℝ) (z : X) : radCut R L z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem abs_radCut_le_one (R L : ℝ) (z : X) : |radCut R L z| ≤ 1 := by
  rw [abs_of_nonneg (radCut_nonneg R L z)]
  exact radCut_le_one R L z

theorem radCut_eq_one {R L : ℝ} (hL : 0 < L) {z : X} (hz : ‖z‖ ≤ R) : radCut R L z = 1 := by
  have h : 1 ≤ (R + L - ‖z‖) / L := by
    rw [le_div_iff₀ hL]
    linarith
  rw [radCut, min_eq_left h, max_eq_right zero_le_one]

theorem radCut_eq_zero {R L : ℝ} (hL : 0 < L) {z : X} (hz : R + L ≤ ‖z‖) :
    radCut R L z = 0 := by
  have h : (R + L - ‖z‖) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  rw [radCut, max_eq_left (min_le_of_right_le h)]

theorem lipschitzWith_radCut {R L : ℝ} (hL : 0 < L) :
    LipschitzWith (Real.toNNReal L⁻¹) (radCut (X := X) R L) := by
  have h : LipschitzWith (Real.toNNReal L⁻¹) fun z : X => (R + L - ‖z‖) / L := by
    refine LipschitzWith.of_dist_le' fun z z' => ?_
    rw [Real.dist_eq, dist_eq_norm, ← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
    calc |R + L - ‖z‖ - (R + L - ‖z'‖)| = |‖z'‖ - ‖z‖| := by ring_nf
      _ ≤ ‖z' - z‖ := abs_norm_sub_norm_le _ _
      _ = L⁻¹ * ‖z - z'‖ * L := by
          rw [norm_sub_rev, mul_comm L⁻¹, mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
  exact (h.const_min 1).const_max 0

theorem abs_radCut_sub_le {R L : ℝ} (hL : 0 < L) (z z' : X) :
    |radCut R L z - radCut R L z'| ≤ L⁻¹ * ‖z - z'‖ := by
  have h := (lipschitzWith_radCut (R := R) hL).dist_le_mul z z'
  rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hL.le)] at h

end radCut

/-! ### Bounded Lipschitz maps -/

/-- A Lipschitz map with bounded support is bounded. -/
theorem norm_le_of_lipschitzWith_of_supp {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {F : X → Y} {L : ℝ≥0} (hF : LipschitzWith L F) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → F z = 0) (z : X) : ‖F z‖ ≤ ‖F 0‖ + L * |R| := by
  by_cases hz : R ≤ ‖z‖
  · rw [hR z hz, norm_zero]
    positivity
  · have hz' : ‖z‖ < R := not_le.1 hz
    have h := hF.dist_le_mul z 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    calc ‖F z‖ ≤ ‖F 0‖ + ‖F z - F 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖F 0‖ + L * ‖z‖ := by linarith
      _ ≤ ‖F 0‖ + L * |R| := by
          gcongr
          exact hz'.le.trans (le_abs_self R)

/-- A product of bounded Lipschitz maps is Lipschitz. -/
theorem lipschitzWith_ofReal_smul {X F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {g : X → ℝ} {f : X → F} {Lg Lf : ℝ≥0} {Mg Mf : ℝ}
    (hg : LipschitzWith Lg g) (hf : LipschitzWith Lf f) (hgM : ∀ x, |g x| ≤ Mg)
    (hfM : ∀ x, ‖f x‖ ≤ Mf) :
    LipschitzWith (Real.toNNReal (Lg * Mf + Mg * Lf)) fun x => (g x : ℂ) • f x := by
  refine LipschitzWith.of_dist_le' fun x y => ?_
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans (hgM x)
  have hd : 0 ≤ dist x y := dist_nonneg
  have h1 := hg.dist_le_mul x y
  have h2 := hf.dist_le_mul x y
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm] at h2 ⊢
  have heq : (g x : ℂ) • f x - (g y : ℂ) • f y =
      ((g x - g y : ℝ) : ℂ) • f x + (g y : ℂ) • (f x - f y) := by
    rw [Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  calc ‖(g x : ℂ) • f x - (g y : ℂ) • f y‖ ≤ |g x - g y| * ‖f x‖ + |g y| * ‖f x - f y‖ := by
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ (Lg * dist x y) * Mf + Mg * (Lf * dist x y) :=
        add_le_add (mul_le_mul h1 (hfM x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hgM y) h2 (norm_nonneg _) hMg)
    _ = (Lg * Mf + Mg * Lf) * dist x y := by ring

/-! ### Continuous linear equivalences -/

theorem norm_cle_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) (x : E) :
    ‖e x‖ ≤ ‖(e : E →L[ℂ] F)‖ * ‖x‖ :=
  (e : E →L[ℂ] F).le_opNorm x

theorem norm_le_cle_symm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) (x : E) :
    ‖x‖ ≤ ‖(e.symm : F →L[ℂ] E)‖ * ‖e x‖ := by
  have h := (e.symm : F →L[ℂ] E).le_opNorm (e x)
  rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h

/-! ### Resolvents of nilpotents -/

/-- Resolvents of nilpotents, by the finite Neumann series `∑_{j < d} w^{-(j+1)} t^j`. -/
theorem isUnit_sub_inverse_le_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {t : E →L[ℂ] E} {d : ℕ} (ht : t ^ d = 0) {w : ℂ} (hw : w ≠ 0) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) w - t) ∧
      ‖Ring.inverse (algebraMap ℂ (E →L[ℂ] E) w - t)‖ ≤
        ∑ j ∈ Finset.range d, ‖t‖ ^ j / ‖w‖ ^ (j + 1) := by
  set R := ∑ j ∈ Finset.range d, w⁻¹ ^ (j + 1) • t ^ j with hR
  have hw1 : ∀ j : ℕ, w * w⁻¹ ^ (j + 1) = w⁻¹ ^ j := fun j => by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have htele : ∑ j ∈ Finset.range d, (w⁻¹ ^ j • t ^ j - w⁻¹ ^ (j + 1) • t ^ (j + 1)) = 1 := by
    rw [Finset.sum_range_sub' (fun j => w⁻¹ ^ j • t ^ j), ht, smul_zero, sub_zero, pow_zero,
      pow_zero, one_smul]
  have hR1 : (algebraMap ℂ (E →L[ℂ] E) w - t) * R = 1 := by
    rw [hR, Finset.mul_sum, ← htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, hw1,
      mul_smul_comm, ← pow_succ']
  have hR2 : R * (algebraMap ℂ (E →L[ℂ] E) w - t) = 1 := by
    rw [hR, Finset.sum_mul, ← htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, hw1,
      smul_mul_assoc, ← pow_succ]
  let u : (E →L[ℂ] E)ˣ := ⟨_, R, hR1, hR2⟩
  refine ⟨u.isUnit, ?_⟩
  rw [show algebraMap ℂ (E →L[ℂ] E) w - t = u from rfl, Ring.inverse_unit]
  change ‖R‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_pow, norm_inv, inv_pow, div_eq_inv_mul]
  gcongr
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' t hj

/-! ### One step -/

section step

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {a w : ℝ} {E M E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M]
  [FiniteDimensional ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {ny : E → ℝ} {ny' : E' → ℝ} (S : SeqStep p a w E M E' ny ny')

/-- The auxiliary bound of `diag A W B` at one step. -/
theorem ny_diag_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hny : ∀ y, 0 ≤ ny y)
    {A B : E →L[ℂ] E} {W : M →L[ℂ] M} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ y, ny (A y) ≤ C * ny y)
    (hB : ∀ y, ny (B y) ≤ C * ny y) (hW : ‖W‖ ≤ C) (z : E') :
    ny' (S.diag A W B z) ≤ C * ny' z := by
  have h1 : 0 ≤ pw p a := pw_nonneg p ha0
  have h2 : 0 ≤ pw p (1 - a) := pw_nonneg p (by linarith)
  calc ny' (S.diag A W B z)
      = pcomb p (pw p a * ny (A (S.fst z))) (pw p (1 - a) * ny (B (S.lst z)))
          ‖W (S.mid z)‖ := by rw [S.diag_apply, S.ny_tri]
    _ ≤ pcomb p (C * (pw p a * ny (S.fst z))) (C * (pw p (1 - a) * ny (S.lst z)))
          (C * ‖S.mid z‖) := by
        refine pcomb_le_pcomb ?_ ?_ ?_
        · rw [abs_of_nonneg (mul_nonneg h1 (hny _)),
            abs_of_nonneg (mul_nonneg hC (mul_nonneg h1 (hny _)))]
          calc pw p a * ny (A (S.fst z)) ≤ pw p a * (C * ny (S.fst z)) :=
                mul_le_mul_of_nonneg_left (hA _) h1
            _ = C * (pw p a * ny (S.fst z)) := by ring
        · rw [abs_of_nonneg (mul_nonneg h2 (hny _)),
            abs_of_nonneg (mul_nonneg hC (mul_nonneg h2 (hny _)))]
          calc pw p (1 - a) * ny (B (S.lst z)) ≤ pw p (1 - a) * (C * ny (S.lst z)) :=
                mul_le_mul_of_nonneg_left (hB _) h2
            _ = C * (pw p (1 - a) * ny (S.lst z)) := by ring
        · rw [abs_norm, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact W.le_of_opNorm_le hW _
    _ = C * ny' z := by rw [pcomb_smul hC, S.ny_eq' z]

omit [Fact (1 ≤ p)] [FiniteDimensional ℂ E'] in
/-- `(u, c, v) ↦ S.tri u c v` is bounded. -/
theorem exists_norm_tri_le :
    ∃ C, 0 ≤ C ∧ ∀ u c v, ‖S.tri u c v‖ ≤ C * (‖u‖ + ‖c‖ + ‖v‖) := by
  set T := LinearMap.toContinuousLinearMap S.equiv.symm.toLinearMap
  refine ⟨‖T‖, norm_nonneg _, fun u c v => ?_⟩
  calc ‖S.tri u c v‖ = ‖T (u, c, v)‖ := rfl
    _ ≤ ‖T‖ * ‖(u, c, v)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (‖u‖ + ‖c‖ + ‖v‖) := by
        gcongr
        rw [Prod.norm_def, Prod.norm_def]
        have hu := norm_nonneg u
        have hc := norm_nonneg c
        have hv := norm_nonneg v
        exact max_le (by linarith) (max_le (by linarith) (by linarith))

end step

end StepAn

end TransitiveOperators
