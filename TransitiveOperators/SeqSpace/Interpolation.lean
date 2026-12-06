module

public import Mathlib
public import TransitiveOperators.SeqSpace.InterpLipschitz
public import TransitiveOperators.SeqSpace.InterpCyclic

/-!
# The interpolation lemma

Manuscript §4, l. 674–715 (statement l. 674–682, proof l. 684–715), used with `k = 2d - 1` in
§4 and with `k = 4d - 1` in §7 (l. 1279–1282).

**Statement.** Let `S` be a cyclic nilpotent on a finite-dimensional space `E` and
`I(S) = {f(S) : f(0) = 0}`. If `H : E → E` is Lipschitz with bounded support, its closed
support avoids `ran S^{k+1}` and its values lie in `ran S^{2k+1}`, then for every `η > 0`
there is a Lipschitz, boundedly supported multiplier field `P : E → I(S)` with
`sup ‖P(z) z - H(z)‖ ≤ η` and `Lip(z ↦ P(z) z - H(z)) ≤ η`.

The manuscript states the error as `sup ‖E‖_X + Lip_Y(E) < η` for the two norms of a level;
since all norms of a finite-dimensional space are equivalent, the one-norm statement here
implies it (apply it with `η / C` for the equivalence constant `C`).

**Proof sketch** (l. 684–715). Identify `E` with `R = ℂ[s]/(s^n)` by a cyclic vector, so that
`S` is multiplication by `s`, `I(S) = s R`, `ran S^j = s^j R`, and `ord z` (lowest nonzero
degree) is `≤ k` iff `z ∉ ran S^{k+1}`. Induction on `k`.
*`k = 0`*: on the support `z` is a unit; `P(z) = H(z) z^{-1} ∈ s R` (extended by `0`) is exact,
and Lipschitz because inversion is Lipschitz on compact sets of units and `H` vanishes off its
support.
*`k ≥ 1`*: write `z = w + v` (degrees `< k` and `≥ k`), `v = s^k h`, `H = s^{2k} D₀`,
`D₀ ∈ s R`. Where `w = 0` the constant coefficient of `h` is nonzero; choose `r₀, c₀ > 0` with
`|h₀| ≥ c₀` on the support where `‖w‖ ≤ 2 r₀`, and a compactly supported Lipschitz `L` with
values in `s R` and `L(z) v² = H(z)` there (cut `D₀ h^{-2}` off in `|h₀|`). For `0 < r < r₀` and
the radial cutoff `χ_r(w)` (`1` on `‖w‖ ≤ r`, `0` on `‖w‖ ≥ 2 r`), the multiplier
`χ_r(w) L(z) (v - w)` gives `χ_r H - χ_r L w²`, an error with sup `O(r²)` and Lipschitz constant
`O(r)`; the rest `(1 - χ_r) H` is supported where `‖w‖ ≥ r`, i.e. `ord z ≤ k - 1`, and takes
values in `s^{2k+1} R ⊆ s^{2(k-1)+1} R`, so the induction hypothesis applies to it.

**Formal proof.** `Interp.Hyp S m H` collects the hypotheses at level `m = k + 1` and
`Interp.Concl S H` the conclusion; `Interp.concl_of_hyp` proves `Hyp → Concl` by induction on
`m`. At `m = 0` the field vanishes. The step `Interp.concl_step` is uniform in `m`: the case
`k = 0` above is the step from `m = 0`, where `w = 0`. The field `L` is `Interp.exists_Lambda`.
The cyclic algebra (`E` with the product `M x y`, where `M x = f(S)` for `x = f(S) e`) is set up
in `TransitiveOperators/SeqSpace/InterpCyclic.lean`, the Lipschitz estimates in
`TransitiveOperators/SeqSpace/InterpLipschitz.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial Metric Set
open scoped NNReal

namespace TransitiveOperators

namespace Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The conclusion of the interpolation lemma for the field `H`. -/
def Concl (S : E →L[ℂ] E) (H : E → E) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ P : E → (E →L[ℂ] E), (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ P z = aeval S f) ∧
    (∃ LP : ℝ≥0, LipschitzWith LP P) ∧ (∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → P z = 0) ∧
    (∀ z, ‖P z z - H z‖ ≤ η) ∧ LipschitzWith (Real.toNNReal η) fun z => P z z - H z

/-- The hypotheses of the interpolation lemma at level `m` (`m = k + 1` in the statement). -/
def Hyp (S : E →L[ℂ] E) (m : ℕ) (H : E → E) : Prop :=
  (∃ LH : ℝ≥0, LipschitzWith LH H) ∧ (∃ R : ℝ, ∀ z, R ≤ ‖z‖ → H z = 0) ∧
    (∀ z ∈ tsupport H, z ∉ rg S m) ∧ ∀ z, H z ∈ rg S (2 * m - 1)

/-- The zero field is interpolated by the zero multiplier field. -/
theorem concl_zero (S : E →L[ℂ] E) : Concl S (0 : E → E) := by
  intro η hη
  refine ⟨0, fun z => ⟨0, by simp, by simp⟩, ⟨0, LipschitzWith.const 0⟩,
    ⟨0, fun z _ => rfl⟩, fun z => by simpa using hη.le,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [Pi.zero_apply, zero_apply, sub_self, dist_self]
  positivity

/-- Level `0`: the closed support avoids `ran S⁰ = E`, so the field vanishes. -/
theorem concl_of_hyp_zero {S : E →L[ℂ] E} {H : E → E} (hH : Hyp S 0 H) : Concl S H := by
  have h0 : H = 0 := by
    funext z
    by_contra hz
    exact hH.2.2.1 z (subset_tsupport H hz)
      (mem_rg.2 ⟨z, by rw [pow_zero, one_apply_eq_self]⟩)
  subst h0
  exact concl_zero S

/-- The field `Λ` of the induction step (manuscript l. 693–700). Write `z - w z = S^m (h z)`.
On the part of the support of `H` where `w z` is small, `h z` is a unit of the cyclic algebra,
and `Λ = χ_{r₀}(w) (h z)⁻² D(H z)` satisfies `Λ (z - w z)² = χ_{r₀}(w) H`. -/
theorem exists_Lambda [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S) {e : E}
    {M : E →L[ℂ] (E →L[ℂ] E)} (hM : IsCycMul S e M) {m : ℕ} {w h D : E →L[ℂ] E}
    (hwh : ∀ z, (S ^ m) (h z) = z - w z)
    (hD : ∀ y ∈ rg S (2 * m + 1), (S ^ (2 * m)) (D y) = y ∧ D y ∈ rg S 1)
    {H : E → E} {LH CH : ℝ≥0} (hLH : LipschitzWith LH H) (hCH : ∀ z, ‖H z‖ ≤ CH)
    (hK : IsCompact (tsupport H)) (havoid : ∀ z ∈ tsupport H, z ∉ rg S (m + 1))
    (hval : ∀ z, H z ∈ rg S (2 * m + 1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ Λ : E → E, (∃ L : ℝ≥0, LipschitzWith L Λ) ∧
      (∃ C : ℝ≥0, ∀ z, ‖Λ z‖ ≤ C) ∧ (∀ z ∉ tsupport H, Λ z = 0) ∧ (∀ z, Λ z ∈ rg S 1) ∧
      ∀ z, M (Λ z) (M (z - w z) (z - w z)) = ((cut r₀ (w z) : ℝ) : ℂ) • H z := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  -- the radius: on the support, `h z` is a unit wherever `‖w z‖ < μ`
  have hclosed : IsClosed (h ⁻¹' (rg S 1 : Set E)) :=
    (Submodule.isClosed_of_finiteDimensional _).preimage h.continuous
  obtain ⟨μ, hμ, hμK⟩ := exists_pos_forall_notMem hK hclosed (φ := fun z => ‖w z‖)
    w.continuous.norm fun z hz hzA => by
      rw [Set.mem_preimage, SetLike.mem_coe] at hzA
      refine norm_pos_iff.2 fun hw => havoid z hz ?_
      obtain ⟨y, hy⟩ := mem_rg.1 hzA
      rw [pow_one] at hy
      refine mem_rg.2 ⟨y, ?_⟩
      rw [pow_succ, mul_apply_eq_comp, hy, hwh z, hw, sub_zero]
  obtain ⟨r₀, hr₀, hr₀μ⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < μ :=
    ⟨μ / 4, by positivity, by linarith⟩
  refine ⟨r₀, hr₀, ?_⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Set E, K' = tsupport H ∩ {z | ‖w z‖ ≤ 2 * r₀} := ⟨_, rfl⟩
  have hK'mem : ∀ z, z ∈ K' ↔ z ∈ tsupport H ∧ ‖w z‖ ≤ 2 * r₀ := fun z => by
    simp only [hK', Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hK'cpt : IsCompact K' := by
    rw [hK']
    exact hK.inter_right (isClosed_le w.continuous.norm continuous_const)
  have hK'unit : ∀ z ∈ K', IsUnit (M (h z)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := (hK'mem z).1 hz
    have h1 := hμK z hz1 (show ‖w z‖ < μ by linarith)
    rw [Set.mem_preimage, SetLike.mem_coe] at h1
    exact hM.isUnit hS h1
  have hMh : LipschitzWith (‖M‖₊ * ‖h‖₊) (fun z => M (h z)) := M.lipschitzWith.comp h.lipschitzWith
  obtain ⟨δ, hδ, CG, LG, -, hGb, hGl⟩ := exists_inverse_lipschitzOn hMh hK'cpt hK'unit
  -- the inverse `ι z = (h z)⁻¹` of the unit part, near `K'`
  obtain ⟨ι, hι⟩ : ∃ ι : E → E, ∀ z, ι z = Ring.inverse (M (h z)) e := ⟨_, fun z => rfl⟩
  have hιb : ∀ z ∈ cthickening (δ : ℝ) K', ‖ι z‖ ≤ ↑(CG * ‖e‖₊) := by
    intro z hz
    have h1 : ‖Ring.inverse (M (h z))‖ ≤ CG := hGb z hz
    rw [hι z]
    push_cast
    exact ((Ring.inverse (M (h z))).le_opNorm e).trans (by gcongr)
  have hιL : LipschitzOnWith (LG * ‖e‖₊) ι (cthickening (δ : ℝ) K') := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := hGl.dist_le_mul x hx y hy
    rw [dist_eq_norm] at h1
    rw [dist_eq_norm, hι x, hι y, ← sub_apply]
    calc ‖(Ring.inverse (M (h x)) - Ring.inverse (M (h y))) e‖
        ≤ ‖Ring.inverse (M (h x)) - Ring.inverse (M (h y))‖ * ‖e‖ :=
          (Ring.inverse (M (h x)) - Ring.inverse (M (h y))).le_opNorm e
      _ ≤ LG * dist x y * ‖e‖ := by gcongr
      _ = ↑(LG * ‖e‖₊) * dist x y := by push_cast; ring
  -- the cutoff `χ_{r₀}(w)` and `f₀ = χ_{r₀}(w) D(H)`
  have hρL : LipschitzWith (‖((r₀⁻¹ : ℝ) : ℂ)‖₊ * ‖w‖₊) (fun z => ((cut r₀ (w z) : ℝ) : ℂ)) := by
    have := Complex.isometry_ofReal.lipschitzWith.comp
      ((lipschitzWith_cut (E := E) r₀).comp w.lipschitzWith)
    rwa [one_mul] at this
  have hρb : ∀ z, ‖((cut r₀ (w z) : ℝ) : ℂ)‖ ≤ ((1 : ℝ≥0) : ℝ) := fun z => norm_ofReal_cut_le _ _
  have hzero : ∀ z ∉ K', ((cut r₀ (w z) : ℝ) : ℂ) = 0 ∨ H z = 0 := by
    intro z hz
    by_cases hzK : z ∈ tsupport H
    · left
      have hw : 2 * r₀ < ‖w z‖ := not_le.1 fun hc => hz ((hK'mem z).2 ⟨hzK, hc⟩)
      rw [cut_eq_zero hr₀ hw.le, Complex.ofReal_zero]
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hzK)
  obtain ⟨f₀, hf₀, Lf, hfL⟩ : ∃ f₀ : E → E, (∀ z, f₀ z = ((cut r₀ (w z) : ℝ) : ℂ) • D (H z)) ∧
      ∃ L, LipschitzWith L f₀ :=
    ⟨fun z => ((cut r₀ (w z) : ℝ) : ℂ) • D (H z), fun z => rfl, _,
      lipschitzWith_bilin (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) hρL
        (D.lipschitzWith.comp hLH) hρb fun z => norm_apply_le D (hCH z)⟩
  obtain ⟨Cf, hfb⟩ : ∃ C : ℝ≥0, ∀ z, ‖f₀ z‖ ≤ C := ⟨_, fun z => by
    rw [hf₀ z]
    exact norm_bilin_le (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) (hρb z)
      (norm_apply_le D (hCH z))⟩
  have hfs : ∀ z ∉ K', f₀ z = 0 := by
    intro z hz
    rw [hf₀ z]
    rcases hzero z hz with h0 | h0
    · rw [h0, zero_smul]
    · rw [h0, map_zero, smul_zero]
  -- `Λ₁ = ι f₀` and `Λ = ι Λ₁`
  obtain ⟨Λ₁, hΛ₁, LΛ₁, hΛ₁L⟩ : ∃ Λ₁ : E → E, (∀ z, Λ₁ z = M (ι z) (f₀ z)) ∧
      ∃ L, LipschitzWith L Λ₁ :=
    ⟨fun z => M (ι z) (f₀ z), fun z => rfl, _,
      lipschitzWith_bilin_of_local M hδ hιL hιb hfL hfb hfs⟩
  have hΛ₁b : ∀ z, ‖Λ₁ z‖ ≤ ↑(‖M‖₊ * (CG * ‖e‖₊) * Cf) := fun z => by
    rw [hΛ₁ z]
    exact norm_bilin_le_of_local M hιb hfb hfs z
  have hΛ₁s : ∀ z ∉ K', Λ₁ z = 0 := fun z hz => by rw [hΛ₁ z, hfs z hz, map_zero]
  obtain ⟨Λ, hΛ, LΛ, hΛL⟩ : ∃ Λ : E → E, (∀ z, Λ z = M (ι z) (Λ₁ z)) ∧
      ∃ L, LipschitzWith L Λ :=
    ⟨fun z => M (ι z) (Λ₁ z), fun z => rfl, _,
      lipschitzWith_bilin_of_local M hδ hιL hιb hΛ₁L hΛ₁b hΛ₁s⟩
  have hΛs : ∀ z ∉ K', Λ z = 0 := fun z hz => by rw [hΛ z, hΛ₁s z hz, map_zero]
  refine ⟨Λ, ⟨LΛ, hΛL⟩, ⟨_, fun z => by
      rw [hΛ z]
      exact norm_bilin_le_of_local M hιb hΛ₁b hΛ₁s z⟩,
    fun z hz => hΛs z fun h' => hz ((hK'mem z).1 h').1, fun z => ?_, fun z => ?_⟩
  · rw [hΛ z, hΛ₁ z, hf₀ z]
    exact hM.apply_mem_rg _ (hM.apply_mem_rg _ (Submodule.smul_mem _ _ (hD (H z) (hval z)).2))
  · by_cases hzK : z ∈ K'
    · have hai : M (h z) (ι z) = e := by
        rw [hι z, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hK'unit z hzK),
          one_apply_eq_self]
      rw [← hwh z, hΛ z, hΛ₁ z, hM.key m hai, hf₀ z, map_smul, map_smul,
        ← mul_apply_eq_comp, ← pow_add, ← two_mul, (hD (H z) (hval z)).1]
    · rw [hΛs z hzK, map_zero, zero_apply]
      rcases hzero z hzK with h0 | h0
      · rw [h0, zero_smul]
      · rw [h0, smul_zero]

/-- The induction step `m → m + 1` (manuscript l. 700–715): the multiplier
`χ_r(w) Λ (z - 2 w z)` reproduces `χ_r(w) H` up to an error of size `O(r²)` with Lipschitz
constant `O(r)`, and the rest `(1 - χ_r(w)) H` satisfies the hypotheses at level `m`. -/
theorem concl_step [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S) {e : E}
    {M : E →L[ℂ] (E →L[ℂ] E)} (hM : IsCycMul S e M) (m : ℕ)
    (ih : ∀ H, Hyp S m H → Concl S H) {H : E → E} (hH : Hyp S (m + 1) H) : Concl S H := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  intro η hη
  obtain ⟨⟨LH, hLH⟩, ⟨R₀, hR₀⟩, havoid, hval'⟩ := hH
  have hval : ∀ z, H z ∈ rg S (2 * m + 1) := fun z => by
    have h1 := hval' z
    rwa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h1
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R ≤ ‖z‖ → H z = 0 :=
    ⟨max R₀ 0, le_max_right _ _, fun z hz => hR₀ z ((le_max_left _ _).trans hz)⟩
  have hKR : tsupport H ⊆ closedBall 0 R := tsupport_subset_closedBall hR
  have hK : IsCompact (tsupport H) :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport H) hKR
  obtain ⟨CH, hCH⟩ := exists_bound_of_continuous_of_vanish hLH.continuous hR
  obtain ⟨w, h, hwh, hw0⟩ := exists_split S m
  obtain ⟨D, hD⟩ := exists_div S m
  obtain ⟨r₀, hr₀, Λ, ⟨LΛ, hΛL⟩, ⟨CΛ, hΛb⟩, hΛs, hΛrg, hstar⟩ :=
    exists_Lambda hS hM hwh hD hLH hCH hK havoid hval
  obtain ⟨L₁, C₁, hφL', hφb'⟩ := exists_lipschitzWith_cutoff_smul M
  obtain ⟨φ₁, hφ₁, hφL, hφb⟩ : ∃ φ₁ : E → E, (∀ y, φ₁ y = ((cutoff y : ℝ) : ℂ) • M y y) ∧
      LipschitzWith L₁ φ₁ ∧ ∀ y, ‖φ₁ y‖ ≤ C₁ :=
    ⟨fun y => ((cutoff y : ℝ) : ℂ) • M y y, fun y => rfl, hφL', hφb'⟩
  -- the constants: `r ≤ 1`, `2 r ≤ r₀` and `r κ ≤ η / 2`
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ‖M‖ * CΛ * C₁ ≤ κ ∧
      ‖M‖ * (LΛ * C₁ + CΛ * L₁ * ‖w‖) ≤ κ := by
    have h1 : 0 ≤ ‖M‖ * CΛ * C₁ := by positivity
    have h2 : 0 ≤ ‖M‖ * (LΛ * C₁ + CΛ * L₁ * ‖w‖) := by positivity
    exact ⟨_, add_nonneg h1 h2, le_add_of_nonneg_right h2, le_add_of_nonneg_left h1⟩
  obtain ⟨r, hr, hr1, hrr₀, hrκ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 * r ≤ r₀ ∧ r * κ ≤ η / 2 := by
    obtain ⟨r, hr, hr1, hrr₀, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ r₀ / 2 ∧
        r ≤ η / (2 * (κ + 1)) :=
      ⟨min (r₀ / 2) (min 1 (η / (2 * (κ + 1)))),
        lt_min (half_pos hr₀) (lt_min one_pos (by positivity)),
        (min_le_right _ _).trans (min_le_left _ _), min_le_left _ _,
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (κ + 1))).1 hrη
    refine ⟨r, hr, hr1, by linarith, ?_⟩
    calc r * κ ≤ r * (κ + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = r * (2 * (κ + 1)) / 2 := by ring
      _ ≤ η / 2 := by linarith
  have hr2 : ‖((r ^ 2 : ℝ) : ℂ)‖ = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hrc : ((r ^ 2 : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) = 1 := by
    have hr0 : r ≠ 0 := hr.ne'
    have h1 : r ^ 2 * (r⁻¹ * r⁻¹) = 1 := by field_simp
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]
  -- the cutoff `χ = χ_r(w)`
  obtain ⟨χ, hχ, hχL⟩ : ∃ χ : E → ℂ, (∀ z, χ z = ((cut r (w z) : ℝ) : ℂ)) ∧
      LipschitzWith (‖((r⁻¹ : ℝ) : ℂ)‖₊ * ‖w‖₊) χ := by
    refine ⟨fun z => ((cut r (w z) : ℝ) : ℂ), fun z => rfl, ?_⟩
    have := Complex.isometry_ofReal.lipschitzWith.comp
      ((lipschitzWith_cut (E := E) r).comp w.lipschitzWith)
    rwa [one_mul] at this
  have hχb : ∀ z, ‖χ z‖ ≤ ((1 : ℝ≥0) : ℝ) := fun z => by
    rw [hχ z]
    exact norm_ofReal_cut_le _ _
  have hχρ : ∀ z, χ z * ((cut r₀ (w z) : ℝ) : ℂ) = χ z := by
    intro z
    rcases le_or_gt (2 * r) ‖w z‖ with hz | hz
    · rw [hχ z, cut_eq_zero hr hz, Complex.ofReal_zero, zero_mul]
    · rw [cut_eq_one hr₀ (by linarith), Complex.ofReal_one, mul_one]
  -- the multiplier `p₀ = χ Λ (z - 2 w z)`
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℝ≥0, (Rn : ℝ) = R := ⟨⟨R, hR0⟩, rfl⟩
  have hgL : LipschitzWith (1 + ‖w‖₊ + ‖w‖₊) (fun z => z - w z - w z) :=
    (LipschitzWith.id.sub w.lipschitzWith).sub w.lipschitzWith
  have hgb : ∀ z ∈ tsupport H, ‖z - w z - w z‖ ≤ ↑((1 + 2 * ‖w‖₊) * Rn) := by
    intro z hz
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hz)
    have hwz : ‖w z‖ ≤ ‖w‖ * R := (w.le_opNorm z).trans (by gcongr)
    have h1 : ‖z - w z - w z‖ ≤ ‖z‖ + ‖w z‖ + ‖w z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    push_cast
    rw [hRn]
    nlinarith
  obtain ⟨Lq, hqL⟩ : ∃ L, LipschitzWith L (fun z => M (Λ z) (z - w z - w z)) :=
    ⟨_, lipschitzWith_bilin_of_vanish M hΛL hgL hΛb hgb hΛs⟩
  have hqb : ∀ z, ‖M (Λ z) (z - w z - w z)‖ ≤ ↑(‖M‖₊ * CΛ * ((1 + 2 * ‖w‖₊) * Rn)) := by
    intro z
    by_cases hz : z ∈ tsupport H
    · exact norm_bilin_le M (hΛb z) (hgb z hz)
    · rw [hΛs z hz, map_zero, zero_apply, norm_zero]
      positivity
  obtain ⟨p₀, hp₀, Lp, hpL⟩ : ∃ p₀ : E → E, (∀ z, p₀ z = χ z • M (Λ z) (z - w z - w z)) ∧
      ∃ L, LipschitzWith L p₀ :=
    ⟨fun z => χ z • M (Λ z) (z - w z - w z), fun z => rfl, _,
      lipschitzWith_bilin (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) hχL hqL hχb hqb⟩
  have hprg : ∀ z, p₀ z ∈ rg S 1 := fun z => by
    rw [hp₀ z, hM.apply_comm]
    exact Submodule.smul_mem _ _ (hM.apply_mem_rg _ (hΛrg z))
  -- the error `E₀ = -r² Λ φ₁(w / r)` of the multiplier
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : E → E, ∀ z,
      E₀ z = -(((r ^ 2 : ℝ) : ℂ) • M (Λ z) (φ₁ (((r⁻¹ : ℝ) : ℂ) • w z))) := ⟨_, fun z => rfl⟩
  have hscale : ∀ z,
      χ z • M (w z) (w z) = ((r ^ 2 : ℝ) : ℂ) • φ₁ (((r⁻¹ : ℝ) : ℂ) • w z) := by
    intro z
    rw [hχ z, hφ₁, map_smul, map_smul, smul_apply, smul_smul, smul_smul, smul_smul]
    congr 1
    show ((cutoff (((r⁻¹ : ℝ) : ℂ) • w z) : ℝ) : ℂ) = _
    linear_combination (-((cutoff (((r⁻¹ : ℝ) : ℂ) • w z) : ℝ) : ℂ)) * hrc
  have hp₀z : ∀ z, M (p₀ z) z = χ z • H z + E₀ z := by
    intro z
    have h1 : M (z - w z - w z) z = M (z - w z) (z - w z) - M (w z) (w z) := by
      have h2 := hM.apply_sub_add (z - w z) (w z)
      rwa [sub_add_cancel] at h2
    rw [hp₀ z, map_smul M (χ z), smul_apply, hM.apply_assoc (Λ z) (z - w z - w z) z, h1,
      map_sub (M (Λ z)), hstar z, smul_sub, smul_smul (χ z), hχρ z,
      ← map_smul (M (Λ z)) (χ z), hscale z, map_smul (M (Λ z)), hE₀ z, sub_eq_add_neg]
  have hE₀sup : ∀ z, ‖E₀ z‖ ≤ η / 2 := by
    intro z
    rw [hE₀ z, norm_neg, norm_smul, hr2]
    have h1 := norm_bilin_le M (hΛb z) (hφb (((r⁻¹ : ℝ) : ℂ) • w z))
    simp only [NNReal.coe_mul, coe_nnNorm] at h1
    have hX : 0 ≤ ‖M‖ * CΛ * C₁ := by positivity
    calc r ^ 2 * ‖M (Λ z) (φ₁ (((r⁻¹ : ℝ) : ℂ) • w z))‖ ≤ r ^ 2 * (‖M‖ * CΛ * C₁) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r * (r * (‖M‖ * CΛ * C₁)) := by ring
      _ ≤ r * (‖M‖ * CΛ * C₁) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX hr1) hr.le
      _ ≤ r * κ := mul_le_mul_of_nonneg_left hκ1 hr.le
      _ ≤ η / 2 := hrκ
  have hAL : LipschitzWith (‖M‖₊ * (LΛ * C₁ + CΛ * (L₁ * (‖((r⁻¹ : ℝ) : ℂ)‖₊ * ‖w‖₊))))
      (fun z => M (Λ z) (φ₁ (((r⁻¹ : ℝ) : ℂ) • w z))) :=
    lipschitzWith_bilin M hΛL
      (hφL.comp ((lipschitzWith_smul (β := E) ((r⁻¹ : ℝ) : ℂ)).comp w.lipschitzWith)) hΛb
      fun z => hφb _
  have hE₀lip : LipschitzWith (Real.toNNReal (η / 2)) E₀ := by
    have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    have hKA : r ^ 2 * (‖M‖ * (LΛ * C₁ + CΛ * (L₁ * (r⁻¹ * ‖w‖)))) ≤ η / 2 := by
      have e1 : r ^ 2 * (‖M‖ * (LΛ * C₁ + CΛ * (L₁ * (r⁻¹ * ‖w‖)))) =
          r * (r * (‖M‖ * (LΛ * C₁))) + r * (‖M‖ * (CΛ * L₁ * ‖w‖)) := by
        linear_combination (r * ‖M‖ * CΛ * L₁ * ‖w‖) * hri
      have h1 : r * (r * (‖M‖ * (LΛ * C₁))) ≤ r * (‖M‖ * (LΛ * C₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hr1) hr.le
      have h2 : ‖M‖ * (LΛ * C₁) + ‖M‖ * (CΛ * L₁ * ‖w‖) ≤ κ := by
        have h4 := hκ2
        rw [mul_add] at h4
        exact h4
      have h3 : r * (‖M‖ * (LΛ * C₁)) + r * (‖M‖ * (CΛ * L₁ * ‖w‖)) ≤ r * κ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h2 hr.le
      rw [e1]
      linarith
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [hE₀ x, hE₀ y, dist_neg_neg, dist_smul₀, hr2]
    have h1 := hAL.dist_le_mul x y
    simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, hc] at h1
    calc r ^ 2 * dist (M (Λ x) (φ₁ (((r⁻¹ : ℝ) : ℂ) • w x)))
          (M (Λ y) (φ₁ (((r⁻¹ : ℝ) : ℂ) • w y)))
        ≤ r ^ 2 * (‖M‖ * (LΛ * C₁ + CΛ * (L₁ * (r⁻¹ * ‖w‖))) * dist x y) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ 2 * (‖M‖ * (LΛ * C₁ + CΛ * (L₁ * (r⁻¹ * ‖w‖)))) * dist x y := by ring
      _ ≤ η / 2 * dist x y := mul_le_mul_of_nonneg_right hKA dist_nonneg
  -- the rest `H₁ = (1 - χ) H` goes to the induction hypothesis
  obtain ⟨H₁, hH₁, LH₁, hH₁L⟩ : ∃ H₁ : E → E, (∀ z, H₁ z = H z - χ z • H z) ∧
      ∃ L, LipschitzWith L H₁ :=
    ⟨fun z => H z - χ z • H z, fun z => rfl, _,
      hLH.sub (lipschitzWith_bilin (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)
        hχL hLH hχb hCH)⟩
  have hyp₁ : Hyp S m H₁ := by
    refine ⟨⟨LH₁, hH₁L⟩, ⟨R, fun z hz => ?_⟩, fun z hz => ?_, fun z => ?_⟩
    · rw [hH₁ z, hR z hz, smul_zero, sub_zero]
    · have hsupp : tsupport H₁ ⊆ {y | r ≤ ‖w y‖} := by
        refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const w.continuous.norm)
        show r ≤ ‖w y‖
        by_contra hlt
        refine hy ?_
        rw [hH₁ y, hχ y, cut_eq_one hr (not_le.1 hlt).le, Complex.ofReal_one, one_smul,
          sub_self]
      intro hzm
      have h1 : r ≤ ‖w z‖ := hsupp hz
      rw [(hw0 z).2 hzm, norm_zero] at h1
      linarith
    · rw [hH₁ z]
      exact rg_anti S (by omega)
        (Submodule.sub_mem _ (hval z) (Submodule.smul_mem _ _ (hval z)))
  obtain ⟨P₁, hP₁poly, ⟨LP₁, hP₁L⟩, ⟨R₁, hR₁⟩, hP₁sup, hP₁lip⟩ :=
    ih H₁ hyp₁ (η / 2) (half_pos hη)
  have herr : ∀ z, (M (p₀ z) + P₁ z) z - H z = E₀ z + (P₁ z z - H₁ z) := by
    intro z
    rw [add_apply, hp₀z z, hH₁ z]
    abel
  refine ⟨fun z => M (p₀ z) + P₁ z, fun z => ?_, ⟨_, (M.lipschitzWith.comp hpL).add hP₁L⟩,
    ⟨max (R + 1) R₁, fun z hz => ?_⟩, fun z => ?_, ?_⟩
  · obtain ⟨f, hf0, hf⟩ := hM.exists_poly (hprg z)
    obtain ⟨f₁, hf₁0, hf₁⟩ := hP₁poly z
    refine ⟨f + f₁, by rw [coeff_add, hf0, hf₁0, add_zero], ?_⟩
    show M (p₀ z) + P₁ z = aeval S (f + f₁)
    rw [map_add, hf, hf₁]
  · show M (p₀ z) + P₁ z = 0
    have hzK : z ∉ tsupport H := fun hzK => by
      have h1 := mem_closedBall_zero_iff.1 (hKR hzK)
      have h2 := le_max_left (R + 1) R₁
      linarith
    rw [hp₀ z, hΛs z hzK, map_zero, zero_apply, smul_zero, map_zero, zero_add,
      hR₁ z ((le_max_right _ _).trans hz)]
  · show ‖(M (p₀ z) + P₁ z) z - H z‖ ≤ η
    rw [herr z]
    calc ‖E₀ z + (P₁ z z - H₁ z)‖ ≤ ‖E₀ z‖ + ‖P₁ z z - H₁ z‖ := norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add (hE₀sup z) (hP₁sup z)
      _ = η := add_halves η
  · have h1 := hE₀lip.add hP₁lip
    rw [← Real.toNNReal_add (half_pos hη).le (half_pos hη).le, add_halves] at h1
    have h2 : (fun z => (M (p₀ z) + P₁ z) z - H z) = fun z => E₀ z + (P₁ z z - H₁ z) :=
      funext herr
    show LipschitzWith _ (fun z => (M (p₀ z) + P₁ z) z - H z)
    rw [h2]
    exact h1

/-- The interpolation lemma at every level `m`, by induction on `m`. -/
theorem concl_of_hyp [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S) {e : E}
    {M : E →L[ℂ] (E →L[ℂ] E)} (hM : IsCycMul S e M) (m : ℕ) :
    ∀ H, Hyp S m H → Concl S H := by
  induction m with
  | zero => exact fun H hH => concl_of_hyp_zero hH
  | succ m ih => exact fun H hH => concl_step hS hM m ih hH

end Interp

/-- **The interpolation lemma** (manuscript l. 674–715). -/
theorem exists_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S)
    (hcyc : ∃ e : E, Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤) (k : ℕ)
    {H : E → E} {LH : ℝ≥0} (hH : LipschitzWith LH H) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → H z = 0)
    (havoid : ∀ z ∈ tsupport H, z ∉ LinearMap.range ((S ^ (k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    (hval : ∀ z, H z ∈ LinearMap.range ((S ^ (2 * k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    {η : ℝ} (hη : 0 < η) :
    ∃ P : E → (E →L[ℂ] E), (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ P z = aeval S f) ∧
      (∃ LP : ℝ≥0, LipschitzWith LP P) ∧ (∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → P z = 0) ∧
      (∀ z, ‖P z z - H z‖ ≤ η) ∧ LipschitzWith (Real.toNNReal η) fun z => P z z - H z := by
  obtain ⟨e, he⟩ := hcyc
  obtain ⟨M, hM⟩ := Interp.exists_isCycMul he
  refine Interp.concl_of_hyp hS hM (k + 1) H ⟨⟨LH, hH⟩, ⟨R, hR⟩, havoid, fun z => ?_⟩ η hη
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  exact hval z

end TransitiveOperators
