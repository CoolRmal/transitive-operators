module

public import TransitiveOperators.SeqSpace.Tower
public import TransitiveOperators.SeqSpace.Embedding
public import TransitiveOperators.SeqSpace.Interpolation
public import TransitiveOperators.Spectrum.RecordDef
public import TransitiveOperators.SeqSpace.StepLemmas.Coord
public import TransitiveOperators.SeqSpace.StepLemmas.Analytic

/-!
# Lemmas for one step of the sequence-space recursion

The levels of the recursion are `ℓ^p(Fin d)` in the (rescaled) difference coordinates, with the
auxiliary norm `‖z‖_Y = ‖G z‖` for a linear automorphism `G` (the change from difference
coordinates to auxiliary coordinates). The lemmas:

* `exists_seqCoordStep` (l. 426–431, 1262–1267): the coordinate step: the new level is
  `ℓ^p(Fin (d + d + k))` with coordinates `(v, w G (u - v), c)`, the new auxiliary
  coordinates are `(a^{1/p} G u, (1-a)^{1/p} G v, c)`, and `J` is extension by zero.
* `exists_resolventBound` (l. 1378–1381): resolvent bounds of a nilpotent on the zones, in
  both norms (finite Neumann series, `|w| ≥ 1/(m+1)` on the zones as `0 ∈ K`).
* `MultField t P`: `P` is a multiplier field for `t`: values in `I(t) = {f(t) : f(0) = 0}`,
  Lipschitz, bounded support (the manuscript's compactly supported Lipschitz `P_m`, l. 719).
* `exists_liftField` (l. 724–751, 1276–1277, 1283–1284): lifting the old multipliers through a
  step with a linear lift `Λ` (`lemma2A_range`) and a large-ball cutoff `ψ`:
  `Q(z) = ψ(z) Λ(P(u), P(v))` approximates `DF` (`F(y) = P(y) y`) on the test ball, its
  auxiliary differences are those of `DF` up to `ε ‖Δz‖_Y`, and its auxiliary bound grows by at
  most `ε` (because `‖diag(P, 0, Q)‖_Y = max(‖P‖_Y, ‖Q‖_Y)`, l. 748–750). As stated it fails
  for `d = 0`; it is proved as `exists_liftField_of_nonneg` (for `0 ≤ Pbd`) and
  `exists_liftField_of_one_le` (for `1 ≤ d`, which forces `0 ≤ Pbd`).
* `exists_newField` (l. 752–759, 1279–1282): the new term `c φ(rd(u)) (0, 0, v₀)` of a group
  is realized by the interpolation lemma with `k = 4d - 1`, given the range conditions of
  `lemma2A_range` (`u ≠ 0 → z ∉ ran t^{4d}`, last slot `⊆ ran t^{8d}`) and a reading `rd`
  vanishing at `0` and Lipschitz in the auxiliary norm.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The coordinate step** (l. 426–431, 1262–1267). -/
theorem exists_seqCoordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] {a w : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hw : 0 < w) {d k : ℕ} (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    ∃ (G' : FinLp p (Fin (d + d + k)) ≃L[ℂ] FinLp p (Fin (d + d + k)))
      (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin (d + d + k)))
        (fun z => ‖G z‖) (fun z => ‖G' z‖)),
      (∀ x, S.Jlin x = zeroExt p x) ∧
      (∀ u c v, S.tri u c v = WithLp.toLp p
        (Fin.append (Fin.append (WithLp.ofLp v) (WithLp.ofLp ((w : ℂ) • G (u - v))))
          (WithLp.ofLp c))) ∧
      ∀ u c v, G' (S.tri u c v) = WithLp.toLp p
        (Fin.append (Fin.append (WithLp.ofLp ((pw p a : ℂ) • G u))
          (WithLp.ofLp ((pw p (1 - a) : ℂ) • G v))) (WithLp.ofLp c)) := by
  have hw0 : w ≠ 0 := hw.ne'
  have hs : pw p a ≠ 0 := (pw_pos p ha0).ne'
  have hs' : pw p (1 - a) ≠ 0 := (pw_pos p (sub_pos.2 ha1)).ne'
  have hnorm : ∀ u c v, ‖(SeqCoord.lvlEquiv p (k := k) hw0 G).symm (u, c, v)‖ =
      pcomb p ‖v‖ (w * ‖G (u - v)‖) ‖c‖ := fun u c v => by
    rw [SeqCoord.lvlEquiv_symm_apply, SeqCoord.norm_blk, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw]
  refine ⟨SeqCoord.auxCLE p (k := k) hw0 hs hs' G,
    ⟨SeqCoord.lvlEquiv p hw0 G, fun z => ?_, fun z => ?_⟩, fun x => ?_, fun u c v => rfl,
    fun u c v => ?_⟩
  · obtain ⟨⟨u, c, v⟩, rfl⟩ : ∃ q, (SeqCoord.lvlEquiv p hw0 G).symm q = z :=
      ⟨_, (SeqCoord.lvlEquiv p hw0 G).symm_apply_apply z⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hnorm u c v
  · beta_reduce
    rw [SeqCoord.auxCLE_apply, SeqCoord.norm_blk, norm_smul, norm_smul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pw_nonneg p ha0.le), abs_of_nonneg (pw_nonneg p (sub_pos.2 ha1).le)]
  · rw [SeqStep.Jlin_apply]
    change SeqCoord.blk p d d k (x, (w : ℂ) • G (x - x), 0) = zeroExt p x
    rw [sub_self, map_zero, smul_zero, SeqCoord.blk_apply]
    ext j
    rw [SeqCoord.zeroExt_apply_dite]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp
      · rw [dite_eq_right (by simp), PiLp.toLp_apply, Fin.append_left, Fin.append_right]
        simp
    · rw [dite_eq_right (by simp; omega), PiLp.toLp_apply, Fin.append_right]
      simp
  · change SeqCoord.auxCLE p hw0 hs hs' G ((SeqCoord.lvlEquiv p hw0 G).symm (u, c, v)) = _
    rw [SeqCoord.auxCLE_apply, LinearEquiv.apply_symm_apply]
    rfl

/-- **Resolvents of a nilpotent on the zones, in both norms** (l. 1378–1381). -/
theorem exists_resolventBound {K : Set ℂ} (h0 : (0 : ℂ) ∈ K) {d : ℕ}
    (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) {T : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    (hT : IsNilpotent T) (m : ℕ) :
    ∃ B : ℝ, 2 * ((m : ℝ) + 1) ≤ B ∧ ∀ w ∈ resolventZone K m,
      IsUnit (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T)‖ ≤ B ∧
      ∀ z, ‖G (Ring.inverse (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T) z)‖ ≤
        B * ‖G z‖ := by
  obtain ⟨n, hn⟩ := hT
  set cG := ‖(G : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖
  set cGi := ‖(G.symm : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖
  set B₀ := max (∑ j ∈ Finset.range n, ‖T‖ ^ j * ((m : ℝ) + 1) ^ (j + 1)) (2 * ((m : ℝ) + 1))
  have hB₀ : 2 * ((m : ℝ) + 1) ≤ B₀ := le_max_right _ _
  have hB₀0 : 0 ≤ B₀ := le_trans (by positivity) hB₀
  have hcc : 0 ≤ cG * cGi := by positivity
  refine ⟨B₀ * (1 + cG * cGi), hB₀.trans (le_mul_of_one_le_right hB₀0 (by linarith)),
    fun w hw => ?_⟩
  have hle : 1 / ((m : ℝ) + 1) ≤ ‖w‖ := by
    refine hw.2.trans ?_
    have h := Metric.infDist_le_dist_of_mem (x := w) h0
    rwa [dist_zero_right] at h
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hle
  have hwinv : ‖w‖⁻¹ ≤ (m : ℝ) + 1 := by
    calc ‖w‖⁻¹ ≤ (1 / ((m : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) hle
      _ = (m : ℝ) + 1 := by rw [one_div, inv_inv]
  obtain ⟨hu, hinv⟩ := StepAn.isUnit_sub_inverse_le_of_pow_eq_zero hn (norm_pos_iff.1 hpos)
  set R := Ring.inverse (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T)
  have hR : ‖R‖ ≤ B₀ := by
    refine hinv.trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (le_max_left _ _))
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hwinv _)
      (by positivity)
  refine ⟨hu, hR.trans (le_mul_of_one_le_right hB₀0 (by linarith)), fun z => ?_⟩
  calc ‖G (R z)‖ ≤ cG * ‖R z‖ := StepAn.norm_cle_le G _
    _ ≤ cG * (B₀ * (cGi * ‖G z‖)) := by
        gcongr
        exact (R.le_opNorm z).trans
          (mul_le_mul hR (StepAn.norm_le_cle_symm G z) (norm_nonneg _) hB₀0)
    _ = B₀ * (cG * cGi) * ‖G z‖ := by ring
    _ ≤ B₀ * (1 + cG * cGi) * ‖G z‖ := by gcongr; linarith

/-- A multiplier field for `t`: values in `{f(t) : f(0) = 0}`, Lipschitz, bounded support. -/
structure MultField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E)
    (P : E → (E →L[ℂ] E)) : Prop where
  mem : ∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ P z = aeval t f
  lip : ∃ L : ℝ≥0, LipschitzWith L P
  supp : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → P z = 0

theorem MultField.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E) :
    MultField t fun _ => 0 :=
  ⟨fun _ => ⟨0, by simp, by simp⟩, ⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ _ => rfl⟩⟩

section fields

variable {a w : ℝ} {d k d' : ℕ} {G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)}
  {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}

-- The statement below fails for `d = 0`: then `hPbd` holds for every `Pbd`, and for
-- `Pbd + ε < 0` the auxiliary bound of `Q` is impossible as soon as `d' ≥ 1` (e.g. `k = d' = 1`,
-- `P = 0`, `Pbd = -2`, `ε = 1`, `t' = 0`, `Λ = 0`). `exists_liftField_of_one_le` proves it under
-- the additional hypothesis `1 ≤ d`.
/-- **Lifting the old multipliers** (l. 724–751, 1276–1277, 1283–1284). For every tolerance
`ε` and test radius `ρ` there is `η > 0` such that any linear lift `Λ` of the pairs of actions
of `t`, `η`-close to `diag(·, 0, ·)` and with values in `I(t')`, yields a multiplier field `Q`
for `t'` which approximates `DF` on the test ball, has the auxiliary differences of `DF` up to
`ε ‖Δz‖_Y`, and auxiliary bound at most `Pbd + ε`. -/
theorem exists_liftField
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) {t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    {P : FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))} (hP : MultField t P)
    {Pbd : ℝ} (hPbd : ∀ z y, ‖G (P z y)‖ ≤ Pbd * ‖G y‖) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
      (Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) →ₗ[ℂ]
        (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))),
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
        (∃ h : ℂ[X], h.coeff 0 = 0 ∧ Λ (aeval t f, aeval t g) = aeval t' h) ∧
        ‖Λ (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
          η * (‖aeval t f‖ + ‖aeval t g‖)) →
      ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
        (∀ z y, ‖G' (Q z y)‖ ≤ (Pbd + ε) * ‖G' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q z z - S.dmap (fun y => P y y) z‖ ≤ ε) ∧
        ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
          ‖G' (S.dmap (fun y => P y y) z - S.dmap (fun y => P y y) z')‖ + ε * ‖G' (z - z')‖ := by
  sorry

/-- **Lifting the old multipliers, for a nonnegative auxiliary bound** (the content of
`exists_liftField`). `Q z = ψ(z) Λ(P(u), P(v))` with a large-ball cutoff `ψ` of width `Lψ`;
the lift error `Er z = Λ(P(u), P(v)) - diag(P(u), 0, P(v))` has norm at most `2 η sup ‖P‖` and
is `η`-Lipschitz up to a constant, so that `z ↦ ψ(z) Er(z) z` is `η c₀`-Lipschitz; the width
`Lψ` is chosen before `η`. -/
theorem exists_liftField_of_nonneg
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) {t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    {P : FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))} (hP : MultField t P)
    {Pbd : ℝ} (hPbd0 : 0 ≤ Pbd) (hPbd : ∀ z y, ‖G (P z y)‖ ≤ Pbd * ‖G y‖) (ρ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, ∀ (t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
      (Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) →ₗ[ℂ]
        (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))),
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
        (∃ h : ℂ[X], h.coeff 0 = 0 ∧ Λ (aeval t f, aeval t g) = aeval t' h) ∧
        ‖Λ (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
          η * (‖aeval t f‖ + ‖aeval t g‖)) →
      ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
        (∀ z y, ‖G' (Q z y)‖ ≤ (Pbd + ε) * ‖G' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q z z - S.dmap (fun y => P y y) z‖ ≤ ε) ∧
        ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
          ‖G' (S.dmap (fun y => P y y) z - S.dmap (fun y => P y y) z')‖ + ε * ‖G' (z - z')‖ := by
  /- The constants of `P`: Lipschitz constant, support radius, bound. -/
  obtain ⟨LP, hLP⟩ := hP.lip
  obtain ⟨RP, hRP⟩ := hP.supp
  choose fP hfP0 hfP using hP.mem
  have hPlip : ∀ u u', ‖P u - P u'‖ ≤ LP * ‖u - u'‖ := fun u u' => by
    have h := hLP.dist_le_mul u u'
    rwa [dist_eq_norm, dist_eq_norm] at h
  obtain ⟨MP, hMP⟩ : ∃ x : ℝ, x = ‖P 0‖ + LP * |RP| := ⟨_, rfl⟩
  have hPM : ∀ z, ‖P z‖ ≤ MP := fun z =>
    hMP ▸ StepAn.norm_le_of_lipschitzWith_of_supp hLP hRP z
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hPM 0)
  have hPzz : ∀ y, ‖P y y‖ ≤ MP * |RP| := fun y => by
    by_cases hy : RP ≤ ‖y‖
    · rw [hRP y hy, zero_apply, norm_zero]
      positivity
    · exact ((P y).le_opNorm y).trans
        (mul_le_mul (hPM y) ((not_le.1 hy).le.trans (le_abs_self _)) (norm_nonneg _) hMP0)
  /- The norms of `G'`, `G'⁻¹`, of the slots and of `tri`. -/
  obtain ⟨cG, hcG⟩ : ∃ x : ℝ, x = ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  obtain ⟨cGi, hcGi⟩ : ∃ x : ℝ, x = ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  have hcG0 : 0 ≤ cG := hcG ▸ norm_nonneg _
  have hcGi0 : 0 ≤ cGi := hcGi ▸ norm_nonneg _
  have hGle : ∀ x, ‖G' x‖ ≤ cG * ‖x‖ := fun x => hcG ▸ StepAn.norm_cle_le G' x
  have hGile : ∀ x, ‖x‖ ≤ cGi * ‖G' x‖ := fun x => hcGi ▸ StepAn.norm_le_cle_symm G' x
  obtain ⟨cf, hcf⟩ : ∃ x : ℝ, x = ‖S.fstL‖ := ⟨_, rfl⟩
  obtain ⟨cl, hcl⟩ : ∃ x : ℝ, x = ‖S.lstL‖ := ⟨_, rfl⟩
  have hcf0 : 0 ≤ cf := hcf ▸ norm_nonneg _
  have hcl0 : 0 ≤ cl := hcl ▸ norm_nonneg _
  have hfst : ∀ z, ‖S.fst z‖ ≤ cf * ‖z‖ := fun z => hcf ▸ S.fstL.le_opNorm z
  have hlst : ∀ z, ‖S.lst z‖ ≤ cl * ‖z‖ := fun z => hcl ▸ S.lstL.le_opNorm z
  obtain ⟨CT, hCT0, hCT⟩ := StepAn.exists_norm_tri_le S
  /- `DF` is bounded in the auxiliary norm. -/
  obtain ⟨MDF, hMDF⟩ : ∃ x : ℝ, x = cG * (CT * (2 * (MP * |RP|))) := ⟨_, rfl⟩
  have hMDF0 : 0 ≤ MDF := hMDF ▸ by positivity
  have hDF : ∀ z, ‖G' (S.dmap (fun y => P y y) z)‖ ≤ MDF := fun z => by
    rw [hMDF]
    refine (hGle _).trans (mul_le_mul_of_nonneg_left ?_ hcG0)
    simp only [SeqStep.dmap]
    refine (hCT _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hCT0)
    rw [norm_zero, add_zero]
    linarith [hPzz (S.fst z), hPzz (S.lst z)]
  /- The cutoff: radius `R₁ ≥ ρ`, width `Lψ`, chosen before `η`. -/
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = max ρ 0 := ⟨_, rfl⟩
  have hR₁0 : 0 ≤ R₁ := hR₁ ▸ le_max_right _ _
  have hρR₁ : ρ ≤ R₁ := hR₁ ▸ le_max_left _ _
  obtain ⟨Lψ, hLψ⟩ : ∃ x : ℝ, x = 2 * MDF * cGi / ε + 1 := ⟨_, rfl⟩
  have hLψ0 : 0 < Lψ := hLψ ▸ by positivity
  have hA : Lψ⁻¹ * MDF * cGi ≤ ε / 2 := by
    have hε' : ε ≠ 0 := hε.ne'
    rw [mul_assoc, inv_mul_le_iff₀ hLψ0, hLψ]
    have h : (2 * MDF * cGi / ε + 1) * (ε / 2) = MDF * cGi + ε / 2 := by
      field_simp
    rw [h]
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ x : ℝ,
      x = 2 * MP + LP * (cf + cl) * (R₁ + Lψ) + 2 * MP * (R₁ + Lψ) * Lψ⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := hc₀ ▸ by positivity
  obtain ⟨K, hK⟩ : ∃ x : ℝ,
      x = 1 + 2 * (cG * cGi * c₀) + 2 * (MP * cG * cGi) + 2 * (MP * R₁) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  refine ⟨ε / K, div_pos hε hK0, fun t' Λ hΛ => ?_⟩
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = ε / K := ⟨_, rfl⟩
  rw [← hη] at hΛ
  have hη0 : 0 < η := hη ▸ div_pos hε hK0
  have hkey : η + 2 * (η * (cG * cGi * c₀)) + 2 * (η * (MP * cG * cGi)) +
      2 * (η * (MP * R₁)) = ε := by
    calc _ = η * (1 + 2 * (cG * cGi * c₀) + 2 * (MP * cG * cGi) + 2 * (MP * R₁)) := by ring
      _ = ε := by rw [← hK, hη, div_mul_cancel₀ ε hK0.ne']
  have hn1 : 0 ≤ η * (cG * cGi * c₀) := by positivity
  have hn2 : 0 ≤ η * (MP * cG * cGi) := by positivity
  have hn3 : 0 ≤ η * (MP * R₁) := by positivity
  /- The error of the lift. -/
  obtain ⟨Er, hEr⟩ : ∃ Er : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')),
      Er = fun z => Λ (P (S.fst z), P (S.lst z)) - S.diag (P (S.fst z)) 0 (P (S.lst z)) :=
    ⟨_, rfl⟩
  have hErz : ∀ z, Er z = Λ (P (S.fst z), P (S.lst z)) - S.diag (P (S.fst z)) 0 (P (S.lst z)) :=
    fun z => by rw [hEr]
  have hΛz : ∀ z, Λ (P (S.fst z), P (S.lst z)) = S.diag (P (S.fst z)) 0 (P (S.lst z)) + Er z :=
    fun z => by rw [hErz]; abel
  have hDz : ∀ z, S.diag (P (S.fst z)) 0 (P (S.lst z)) z = S.dmap (fun y => P y y) z :=
    fun z => by rw [S.diag_apply, zero_apply]; rfl
  have hErM : ∀ z, ‖Er z‖ ≤ 2 * η * MP := fun z => by
    have h := (hΛ (fP (S.fst z)) (fP (S.lst z)) (hfP0 _) (hfP0 _)).2
    simp only [← hfP] at h
    rw [hErz]
    calc _ ≤ η * (‖P (S.fst z)‖ + ‖P (S.lst z)‖) := h
      _ ≤ η * (MP + MP) := by gcongr <;> exact hPM _
      _ = 2 * η * MP := by ring
  have hErD : ∀ z z', ‖Er z - Er z'‖ ≤ η * (LP * (cf + cl)) * ‖z - z'‖ := fun z z' => by
    have h := (hΛ (fP (S.fst z) - fP (S.fst z')) (fP (S.lst z) - fP (S.lst z'))
      (by rw [coeff_sub, hfP0, hfP0, sub_zero]) (by rw [coeff_sub, hfP0, hfP0, sub_zero])).2
    simp only [map_sub, ← hfP] at h
    have hd' : S.diag (P (S.fst z) - P (S.fst z')) 0 (P (S.lst z) - P (S.lst z')) =
        S.diag (P (S.fst z)) 0 (P (S.lst z)) - S.diag (P (S.fst z')) 0 (P (S.lst z')) := by
      rw [S.diag_sub, sub_zero]
    have hl' : Λ (P (S.fst z) - P (S.fst z'), P (S.lst z) - P (S.lst z')) =
        Λ (P (S.fst z), P (S.lst z)) - Λ (P (S.fst z'), P (S.lst z')) := by
      rw [← map_sub, Prod.mk_sub_mk]
    rw [hl', hd'] at h
    rw [hErz, hErz]
    calc _ = ‖(Λ (P (S.fst z), P (S.lst z)) - Λ (P (S.fst z'), P (S.lst z'))) -
          (S.diag (P (S.fst z)) 0 (P (S.lst z)) - S.diag (P (S.fst z')) 0 (P (S.lst z')))‖ := by
          congr 1
          abel
      _ ≤ η * (‖P (S.fst z) - P (S.fst z')‖ + ‖P (S.lst z) - P (S.lst z')‖) := h
      _ ≤ η * (LP * (cf * ‖z - z'‖) + LP * (cl * ‖z - z'‖)) := by
          gcongr
          · exact (hPlip _ _).trans (by rw [← S.fst_sub]; gcongr; exact hfst _)
          · exact (hPlip _ _).trans (by rw [← S.lst_sub]; gcongr; exact hlst _)
      _ = η * (LP * (cf + cl)) * ‖z - z'‖ := by ring
  /- The cutoff `ψ`. -/
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FinLp p (Fin d') → ℝ, ψ = StepAn.radCut R₁ Lψ := ⟨_, rfl⟩
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => hψ ▸ StepAn.radCut_nonneg _ _ z
  have hψ1 : ∀ z, ψ z ≤ 1 := fun z => hψ ▸ StepAn.radCut_le_one _ _ z
  have hψd : ∀ z z', |ψ z - ψ z'| ≤ Lψ⁻¹ * ‖z - z'‖ := fun z z' =>
    hψ ▸ StepAn.abs_radCut_sub_le hLψ0 z z'
  have hψR : ∀ z, R₁ + Lψ ≤ ‖z‖ → ψ z = 0 := fun z hz => hψ ▸ StepAn.radCut_eq_zero hLψ0 hz
  have hψ1' : ∀ z, ‖z‖ ≤ R₁ → ψ z = 1 := fun z hz => hψ ▸ StepAn.radCut_eq_one hLψ0 hz
  have hψlip : LipschitzWith (Real.toNNReal Lψ⁻¹) ψ := by
    rw [hψ]
    exact StepAn.lipschitzWith_radCut hLψ0
  /- `ψ Er` is `η c₀`-Lipschitz along the diagonal. -/
  have hΦ1 : ∀ z z', ‖z'‖ ≤ ‖z‖ →
      ‖(ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z'‖ ≤ η * c₀ * ‖z - z'‖ := by
    intro z z' hzz
    by_cases hR : R₁ + Lψ ≤ ‖z'‖
    · rw [hψR z (hR.trans hzz), hψR z' hR, Complex.ofReal_zero, zero_smul, zero_smul, sub_zero,
        norm_zero]
      positivity
    · have hz'R : ‖z'‖ ≤ R₁ + Lψ := (not_le.1 hR).le
      have heq : (ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z' = (ψ z : ℂ) • Er z (z - z') +
          (ψ z : ℂ) • (Er z - Er z') z' + ((ψ z - ψ z' : ℝ) : ℂ) • Er z' z' := by
        rw [map_sub, sub_apply, Complex.ofReal_sub, sub_smul, smul_sub,
          smul_sub]
        abel
      rw [heq]
      calc _ ≤ ‖(ψ z : ℂ) • Er z (z - z')‖ + ‖(ψ z : ℂ) • (Er z - Er z') z'‖ +
            ‖((ψ z - ψ z' : ℝ) : ℂ) • Er z' z'‖ := norm_add₃_le
        _ ≤ 1 * (2 * η * MP * ‖z - z'‖) +
            1 * (η * (LP * (cf + cl)) * ‖z - z'‖ * (R₁ + Lψ)) +
            Lψ⁻¹ * ‖z - z'‖ * (2 * η * MP * (R₁ + Lψ)) := by
          gcongr ?_ + ?_ + ?_
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_mul (hψ1 z) (((Er z).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hErM z) (norm_nonneg _))) (norm_nonneg _) zero_le_one
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_mul (hψ1 z) (((Er z - Er z').le_opNorm _).trans
              (mul_le_mul (hErD z z') hz'R (norm_nonneg _) (by positivity))) (norm_nonneg _)
              zero_le_one
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hψd z z') (((Er z').le_opNorm _).trans
              (mul_le_mul (hErM z') hz'R (norm_nonneg _) (by positivity))) (norm_nonneg _)
              (by positivity)
        _ = η * c₀ * ‖z - z'‖ := by rw [hc₀]; ring
  have hΦ : ∀ z z', ‖(ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z'‖ ≤ η * c₀ * ‖z - z'‖ := by
    intro z z'
    rcases le_total ‖z'‖ ‖z‖ with h | h
    · exact hΦ1 z z' h
    · rw [norm_sub_rev, norm_sub_rev z z']
      exact hΦ1 z' z h
  /- The field `Q z = ψ(z) Λ(P(u), P(v))`. -/
  have hQzz : ∀ z, ((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z =
      (ψ z : ℂ) • S.dmap (fun y => P y y) z + (ψ z : ℂ) • Er z z := fun z => by
    rw [smul_apply, hΛz, add_apply, hDz, smul_add]
  refine ⟨fun z => (ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z)), ⟨fun z => ?_, ?_, ?_⟩,
    fun z y => ?_, fun z hz => ?_, fun z z' => ?_⟩
  · obtain ⟨h, hh0, hh⟩ := (hΛ (fP (S.fst z)) (fP (S.lst z)) (hfP0 _) (hfP0 _)).1
    refine ⟨(ψ z : ℂ) • h, by simp [hh0], ?_⟩
    rw [map_smul, ← hh, ← hfP, ← hfP]
  · let Λc := LinearMap.toContinuousLinearMap Λ
    have hFlip : LipschitzWith (‖Λc‖₊ * max (LP * ‖S.fstL‖₊) (LP * ‖S.lstL‖₊))
        fun z => Λ (P (S.fst z), P (S.lst z)) :=
      Λc.lipschitzWith.comp ((hLP.comp S.fstL.lipschitzWith).prodMk
        (hLP.comp S.lstL.lipschitzWith))
    have hFM : ∀ z, ‖Λ (P (S.fst z), P (S.lst z))‖ ≤ ‖Λc‖ * MP := fun z => by
      refine (Λc.le_opNorm (P (S.fst z), P (S.lst z))).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def]
      exact max_le (hPM _) (hPM _)
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul hψlip hFlip
      (fun z => by rw [abs_of_nonneg (hψ0 z)]; exact hψ1 z) hFM⟩
  · refine ⟨R₁ + Lψ, fun z hz => ?_⟩
    show (ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z)) = 0
    rw [hψR z hz, Complex.ofReal_zero]
    exact zero_smul ℂ (Λ (P (S.fst z), P (S.lst z)))
  · have hDy : ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y)‖ ≤ Pbd * ‖G' y‖ :=
      StepAn.ny_diag_le S ha0.le ha1.le (fun _ => norm_nonneg _) hPbd0 (hPbd _) (hPbd _)
        (by rw [norm_zero]; exact hPbd0) y
    have hEy : ‖G' (Er z y)‖ ≤ 2 * η * MP * cG * cGi * ‖G' y‖ := by
      calc ‖G' (Er z y)‖ ≤ cG * ‖Er z y‖ := hGle _
        _ ≤ cG * (2 * η * MP * (cGi * ‖G' y‖)) := by
            gcongr
            exact ((Er z).le_opNorm y).trans
              (mul_le_mul (hErM z) (hGile y) (norm_nonneg _) (by positivity))
        _ = 2 * η * MP * cG * cGi * ‖G' y‖ := by ring
    show ‖G' (((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) y)‖ ≤ (Pbd + ε) * ‖G' y‖
    rw [smul_apply, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ0 z), hΛz, add_apply, map_add]
    have hsum : ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y) + G' (Er z y)‖ ≤
        (Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖ := by
      refine (norm_add_le _ _).trans ?_
      linarith
    have hnn : 0 ≤ (Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖ := by positivity
    calc ψ z * ‖G' (S.diag (P (S.fst z)) 0 (P (S.lst z)) y) + G' (Er z y)‖
        ≤ 1 * ((Pbd + 2 * η * MP * cG * cGi) * ‖G' y‖) :=
          mul_le_mul (hψ1 z) hsum (norm_nonneg _) zero_le_one
      _ ≤ (Pbd + ε) * ‖G' y‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hz1 : ψ z = 1 := hψ1' z (hz.trans hρR₁)
    show ‖((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z - S.dmap (fun y => P y y) z‖ ≤ ε
    rw [hQzz, hz1, Complex.ofReal_one, one_smul, one_smul, add_sub_cancel_left]
    calc ‖Er z z‖ ≤ ‖Er z‖ * ‖z‖ := (Er z).le_opNorm z
      _ ≤ 2 * η * MP * R₁ :=
          mul_le_mul (hErM z) (hz.trans hρR₁) (norm_nonneg _) (by positivity)
      _ ≤ ε := by linarith
  · show ‖G' (((ψ z : ℂ) • Λ (P (S.fst z), P (S.lst z))) z -
        ((ψ z' : ℂ) • Λ (P (S.fst z'), P (S.lst z'))) z')‖ ≤ _
    rw [hQzz, hQzz]
    obtain ⟨DF, hDFdef⟩ : ∃ F, F = S.dmap (fun y => P y y) := ⟨_, rfl⟩
    rw [← hDFdef]
    have hDF' : ∀ z, ‖G' (DF z)‖ ≤ MDF := fun z => hDFdef ▸ hDF z
    have hsplit : (ψ z : ℂ) • DF z + (ψ z : ℂ) • Er z z - ((ψ z' : ℂ) • DF z' +
        (ψ z' : ℂ) • Er z' z') = (ψ z : ℂ) • (DF z - DF z') + ((ψ z - ψ z' : ℝ) : ℂ) • DF z' +
        ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z') := by
      rw [Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [hsplit, map_add, map_add]
    calc _ ≤ ‖G' ((ψ z : ℂ) • (DF z - DF z'))‖ + ‖G' (((ψ z - ψ z' : ℝ) : ℂ) • DF z')‖ +
          ‖G' ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z')‖ := norm_add₃_le
      _ ≤ ‖G' (DF z - DF z')‖ + Lψ⁻¹ * ‖z - z'‖ * MDF + cG * (η * c₀ * ‖z - z'‖) := by
          gcongr ?_ + ?_ + ?_
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]
            exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 z)
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hψd z z') (hDF' z') (norm_nonneg _) (by positivity)
          · exact (hGle _).trans (mul_le_mul_of_nonneg_left (hΦ z z') hcG0)
      _ ≤ ‖G' (DF z - DF z')‖ + ε * ‖G' (z - z')‖ := by
          have hcoef : 0 ≤ Lψ⁻¹ * MDF + cG * (η * c₀) := by positivity
          have h2 : (Lψ⁻¹ * MDF + cG * (η * c₀)) * ‖z - z'‖ ≤
              (Lψ⁻¹ * MDF + cG * (η * c₀)) * (cGi * ‖G' (z - z')‖) :=
            mul_le_mul_of_nonneg_left (hGile _) hcoef
          have h3 : (Lψ⁻¹ * MDF * cGi + cG * cGi * η * c₀) * ‖G' (z - z')‖ ≤
              ε * ‖G' (z - z')‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          nlinarith [h2, h3]

/-- `exists_liftField` under the additional hypothesis `1 ≤ d` (which forces `0 ≤ Pbd`); for
`d = 0` the statement of `exists_liftField` fails when `Pbd + ε < 0` and `d' ≥ 1`. -/
theorem exists_liftField_of_one_le
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (_hw : 0 < w) (hd : 1 ≤ d)
    {t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    {P : FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))} (hP : MultField t P)
    {Pbd : ℝ} (hPbd : ∀ z y, ‖G (P z y)‖ ≤ Pbd * ‖G y‖) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
      (Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) →ₗ[ℂ]
        (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))),
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
        (∃ h : ℂ[X], h.coeff 0 = 0 ∧ Λ (aeval t f, aeval t g) = aeval t' h) ∧
        ‖Λ (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
          η * (‖aeval t f‖ + ‖aeval t g‖)) →
      ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
        (∀ z y, ‖G' (Q z y)‖ ≤ (Pbd + ε) * ‖G' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q z z - S.dmap (fun y => P y y) z‖ ≤ ε) ∧
        ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
          ‖G' (S.dmap (fun y => P y y) z - S.dmap (fun y => P y y) z')‖ + ε * ‖G' (z - z')‖ := by
  have hPbd0 : 0 ≤ Pbd := by
    set y : FinLp p (Fin d) := WithLp.toLp p fun _ => (1 : ℂ)
    have hy : y ≠ 0 := fun h => by
      have h1 := congrArg (fun x : FinLp p (Fin d) => x ⟨0, hd⟩) h
      simp [y] at h1
    have hGy : 0 < ‖G y‖ := norm_pos_iff.2 fun h => hy (G.map_eq_zero_iff.1 h)
    by_contra hneg
    have h1 := hPbd 0 y
    have h2 : Pbd * ‖G y‖ < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hGy
    linarith [norm_nonneg (G (P 0 y))]
  exact exists_liftField_of_nonneg S ha0 ha1 hP hPbd0 hPbd ρ hε

-- `ha0`, `ha1` and `hw` are not needed: the field only uses the coordinates of `S`.
set_option linter.unusedVariables false in
/-- **Realizing a new term** (l. 752–759, 1279–1282): the interpolation lemma with
`k = 4 d - 1` applied to `ψ H`, `H(z) = c φ(rd(u)) (0, 0, v₀)`, `ψ` a large-ball cutoff; the
support of `ψ H` avoids `u = 0` because `rd` vanishes at `0` and `φ = 0` on `[0, 1/2]`. -/
theorem exists_newField
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (hd : 1 ≤ d)
    {t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')} (ht' : IsNilpotent t')
    (hcyc : ∃ e, Submodule.span ℂ (Set.range fun j : ℕ => (t' ^ j) e) = ⊤)
    (hfirst : ∀ z, S.fst z ≠ 0 →
      z ∉ LinearMap.range ((t' ^ (4 * d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    (hlast : ∀ v, S.tri 0 0 v ∈
      LinearMap.range ((t' ^ (8 * d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    {rd : FinLp p (Fin d) → ℝ} {C : ℝ} (hrd : ∀ u u', |rd u - rd u'| ≤ C * ‖G (u - u')‖)
    (hrd0 : rd 0 = 0) (c : ℝ) (v₀ : FinLp p (Fin d)) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
      (∃ Mq : ℝ, ∀ z y, ‖G' (Q z y)‖ ≤ Mq * ‖G' y‖) ∧
      (∀ z, ‖z‖ ≤ ρ → ‖Q z z - ((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀‖ ≤ ε) ∧
      ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
        ‖G' (((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀ -
          ((c * cutoff (rd (S.fst z')) : ℝ) : ℂ) • S.tri 0 0 v₀)‖ + ε * ‖G' (z - z')‖ := by
  have h4 : 4 * d - 1 + 1 = 4 * d := by omega
  have h8 : 8 * d = 2 * (4 * d - 1) + 1 + 1 := by omega
  /- The norms of `G'` and `G'⁻¹`. -/
  obtain ⟨cG, hcG⟩ : ∃ x : ℝ, x = ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  obtain ⟨cGi, hcGi⟩ : ∃ x : ℝ, x = ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ :=
    ⟨_, rfl⟩
  have hcG0 : 0 ≤ cG := hcG ▸ norm_nonneg _
  have hcGi0 : 0 ≤ cGi := hcGi ▸ norm_nonneg _
  have hGle : ∀ x, ‖G' x‖ ≤ cG * ‖x‖ := fun x => hcG ▸ StepAn.norm_cle_le G' x
  have hGile : ∀ x, ‖x‖ ≤ cGi * ‖G' x‖ := fun x => hcGi ▸ StepAn.norm_le_cle_symm G' x
  /- The reading of the first slot is Lipschitz. -/
  obtain ⟨Krd, hKrd⟩ : ∃ x : ℝ,
      x = |C| * (‖(G : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖ * ‖S.fstL‖) := ⟨_, rfl⟩
  have hrdlip : ∀ z z', |rd (S.fst z) - rd (S.fst z')| ≤ Krd * ‖z - z'‖ := fun z z' => by
    calc |rd (S.fst z) - rd (S.fst z')| ≤ C * ‖G (S.fst z - S.fst z')‖ := hrd _ _
      _ ≤ |C| * ‖G (S.fst z - S.fst z')‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (‖(G : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))‖ * (‖S.fstL‖ * ‖z - z'‖)) := by
          gcongr
          rw [← S.fst_sub, ← S.fstL_apply]
          exact (StepAn.norm_cle_le G _).trans (by gcongr; exact S.fstL.le_opNorm _)
      _ = Krd * ‖z - z'‖ := by rw [hKrd]; ring
  have hrdcont : Continuous fun z => rd (S.fst z) :=
    (LipschitzWith.of_dist_le' (K := Krd) fun z z' => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hrdlip z z').continuous
  /- The target `H₀ z = c φ(rd(u)) (0, 0, v₀)`. -/
  obtain ⟨g, hg⟩ : ∃ g : FinLp p (Fin d') → ℝ, g = fun z => c * cutoff (rd (S.fst z)) :=
    ⟨_, rfl⟩
  have hgz : ∀ z, g z = c * cutoff (rd (S.fst z)) := fun z => by rw [hg]
  have hgM : ∀ z, |g z| ≤ |c| := fun z => by
    rw [hgz, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg c) (cutoff_le_one _)
  have hglip : LipschitzWith (Real.toNNReal (|c| * (2 * Krd))) g := by
    refine LipschitzWith.of_dist_le' fun z z' => ?_
    rw [Real.dist_eq, dist_eq_norm, hgz, hgz, ← mul_sub, abs_mul]
    calc |c| * |cutoff (rd (S.fst z)) - cutoff (rd (S.fst z'))|
        ≤ |c| * (2 * (Krd * ‖z - z'‖)) := by
          gcongr
          exact (abs_cutoff_sub_le _ _).trans (by gcongr; exact hrdlip z z')
      _ = |c| * (2 * Krd) * ‖z - z'‖ := by ring
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : FinLp p (Fin d') → FinLp p (Fin d'),
      H₀ = fun z => ((g z : ℝ) : ℂ) • S.tri 0 0 v₀ := ⟨_, rfl⟩
  have hH₀g : ∀ z, H₀ z = ((g z : ℝ) : ℂ) • S.tri 0 0 v₀ := fun z => by rw [hH₀]
  have hH₀z : ∀ z, H₀ z = ((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀ := fun z => by
    rw [hH₀g, hgz]
  obtain ⟨LH₀, hH₀lip⟩ : ∃ L, LipschitzWith L H₀ := by
    rw [hH₀]
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul hglip (LipschitzWith.const (S.tri 0 0 v₀)) hgM
      fun _ => le_rfl⟩
  have hH₀M : ∀ z, ‖H₀ z‖ ≤ |c| * ‖S.tri 0 0 v₀‖ := fun z => by
    rw [hH₀g, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgM z) (norm_nonneg _)
  have hGH₀ : ∀ z, ‖G' (H₀ z)‖ ≤ |c| * ‖G' (S.tri 0 0 v₀)‖ := fun z => by
    rw [hH₀g, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgM z) (norm_nonneg _)
  /- The width `Lψ` of the cutoff and the tolerance `η₀` of the interpolation. -/
  obtain ⟨MH, hMH⟩ : ∃ x : ℝ, x = |c| * ‖G' (S.tri 0 0 v₀)‖ := ⟨_, rfl⟩
  have hMH0 : 0 ≤ MH := hMH ▸ by positivity
  obtain ⟨Lψ, hLψ⟩ : ∃ x : ℝ, x = 2 * MH * cGi / ε + 1 := ⟨_, rfl⟩
  have hLψ0 : 0 < Lψ := hLψ ▸ by positivity
  obtain ⟨η₀, hη₀⟩ : ∃ x : ℝ, x = ε / (2 * cG * cGi + 1) := ⟨_, rfl⟩
  have hD : 0 < 2 * cG * cGi + 1 := by positivity
  have hη₀0 : 0 < η₀ := hη₀ ▸ div_pos hε hD
  have hη₀ε : η₀ ≤ ε := hη₀ ▸ div_le_self hε.le (by nlinarith [mul_nonneg hcG0 hcGi0])
  have hA : Lψ⁻¹ * MH * cGi ≤ ε / 2 := by
    have hε' : ε ≠ 0 := hε.ne'
    rw [mul_assoc, inv_mul_le_iff₀ hLψ0, hLψ]
    have h : (2 * MH * cGi / ε + 1) * (ε / 2) = MH * cGi + ε / 2 := by
      field_simp
    rw [h]
    linarith
  have hB : cG * η₀ * cGi ≤ ε / 2 := by
    rw [hη₀, show cG * (ε / (2 * cG * cGi + 1)) * cGi =
      ε * (cG * cGi) / (2 * cG * cGi + 1) by ring, div_le_div_iff₀ hD two_pos]
    nlinarith [mul_nonneg hcG0 hcGi0]
  /- The cut-off target `H = ψ H₀`. -/
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FinLp p (Fin d') → ℝ, ψ = StepAn.radCut (max ρ 0) Lψ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : FinLp p (Fin d') → FinLp p (Fin d'),
      H = fun z => (ψ z : ℂ) • H₀ z := ⟨_, rfl⟩
  have hHz : ∀ z, H z = (ψ z : ℂ) • H₀ z := fun z => by rw [hH]
  obtain ⟨LH, hHlip⟩ : ∃ L, LipschitzWith L H := by
    rw [hH, hψ]
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul (StepAn.lipschitzWith_radCut hLψ0) hH₀lip
      (StepAn.abs_radCut_le_one _ _) hH₀M⟩
  have hHR : ∀ z, max ρ 0 + Lψ ≤ ‖z‖ → H z = 0 := fun z hz => by
    rw [hHz, hψ, StepAn.radCut_eq_zero hLψ0 hz, Complex.ofReal_zero, zero_smul]
  have havoid : ∀ z ∈ tsupport H, z ∉ LinearMap.range
      ((t' ^ (4 * d - 1 + 1) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')) := by
    have hsupp : tsupport H ⊆ {z | 1 / 2 ≤ rd (S.fst z)} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const hrdcont)
      by_contra hlt
      have hlt' : rd (S.fst z) < 1 / 2 := not_le.1 hlt
      exact (Function.mem_support.1 hz) (by
        rw [hHz, hH₀z, cutoff_eq_zero hlt'.le, mul_zero, Complex.ofReal_zero, zero_smul,
          smul_zero])
    intro z hz
    rw [h4]
    refine hfirst z fun h0 => ?_
    have h1 : (1 : ℝ) / 2 ≤ rd (S.fst z) := hsupp hz
    rw [h0, hrd0] at h1
    norm_num at h1
  have hval : ∀ z, H z ∈ LinearMap.range
      ((t' ^ (2 * (4 * d - 1) + 1) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')) := by
    have hV : S.tri 0 0 v₀ ∈ LinearMap.range
        ((t' ^ (2 * (4 * d - 1) + 1) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
          FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')) := by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (hlast v₀)
      refine LinearMap.mem_range.2 ⟨t' y, ?_⟩
      rw [← hy, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, h8,
        pow_succ _ (2 * (4 * d - 1) + 1), mul_apply_eq_comp]
    intro z
    rw [hHz, hH₀g]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hV)
  /- The interpolation lemma. -/
  obtain ⟨P, hPmem, ⟨LP, hLP⟩, ⟨R', hR'⟩, happ, hElip⟩ :=
    exists_interpolation ht' hcyc (4 * d - 1) hHlip hHR havoid hval hη₀0
  obtain ⟨MP, hMP⟩ : ∃ x : ℝ, x = ‖P 0‖ + LP * |R'| := ⟨_, rfl⟩
  have hPM : ∀ z, ‖P z‖ ≤ MP := fun z =>
    hMP ▸ StepAn.norm_le_of_lipschitzWith_of_supp hLP hR' z
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hPM 0)
  have hEr : ∀ z z', ‖(P z z - H z) - (P z' z' - H z')‖ ≤ η₀ * ‖z - z'‖ := fun z z' => by
    have h := hElip.dist_le_mul z z'
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hη₀0.le] at h
  refine ⟨P, ⟨hPmem, ⟨LP, hLP⟩, ⟨R', hR'⟩⟩, ⟨cG * MP * cGi, fun z y => ?_⟩,
    fun z hz => ?_, fun z z' => ?_⟩
  · calc ‖G' (P z y)‖ ≤ cG * ‖P z y‖ := hGle _
      _ ≤ cG * (MP * (cGi * ‖G' y‖)) := by
          gcongr
          exact ((P z).le_opNorm y).trans
            (mul_le_mul (hPM z) (hGile y) (norm_nonneg _) hMP0)
      _ = cG * MP * cGi * ‖G' y‖ := by ring
  · have hψ1 : ψ z = 1 := hψ ▸ StepAn.radCut_eq_one hLψ0 (hz.trans (le_max_left _ _))
    rw [← hH₀z, show H₀ z = H z by rw [hHz, hψ1, Complex.ofReal_one, one_smul]]
    exact (happ z).trans hη₀ε
  · have hψ0 : 0 ≤ ψ z := hψ ▸ StepAn.radCut_nonneg _ _ z
    have hψ1 : ψ z ≤ 1 := hψ ▸ StepAn.radCut_le_one _ _ z
    have hψd : |ψ z - ψ z'| ≤ Lψ⁻¹ * ‖z - z'‖ := hψ ▸ StepAn.abs_radCut_sub_le hLψ0 z z'
    have hsplit : P z z - P z' z' = ((ψ z : ℂ) • (H₀ z - H₀ z') +
        ((ψ z - ψ z' : ℝ) : ℂ) • H₀ z') + ((P z z - H z) - (P z' z' - H z')) := by
      rw [hHz, hHz, Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [← hH₀z, ← hH₀z]
    calc ‖G' (P z z - P z' z')‖
        ≤ ‖G' ((ψ z : ℂ) • (H₀ z - H₀ z'))‖ + ‖G' (((ψ z - ψ z' : ℝ) : ℂ) • H₀ z')‖ +
            ‖G' ((P z z - H z) - (P z' z' - H z'))‖ := by
          rw [hsplit, map_add, map_add]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖G' (H₀ z - H₀ z')‖ + Lψ⁻¹ * ‖z - z'‖ * MH + cG * (η₀ * ‖z - z'‖) := by
          gcongr ?_ + ?_ + ?_
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hψ0]
            exact mul_le_of_le_one_left (norm_nonneg _) hψ1
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hψd (hMH ▸ hGH₀ z') (norm_nonneg _) (by positivity)
          · exact (hGle _).trans (by gcongr; exact hEr z z')
      _ ≤ ‖G' (H₀ z - H₀ z')‖ + ε * ‖G' (z - z')‖ := by
          have hcoef : 0 ≤ Lψ⁻¹ * MH + cG * η₀ := by positivity
          have h1 : (Lψ⁻¹ * MH + cG * η₀) * ‖z - z'‖ ≤
              (Lψ⁻¹ * MH + cG * η₀) * (cGi * ‖G' (z - z')‖) :=
            mul_le_mul_of_nonneg_left (hGile _) hcoef
          have h3 : (Lψ⁻¹ * MH * cGi + cG * η₀ * cGi) * ‖G' (z - z')‖ ≤
              ε * ‖G' (z - z')‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          nlinarith [h1, h3]

end fields

end TransitiveOperators
