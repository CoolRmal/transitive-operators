module

public import TransitiveOperators.SeqSpace.StepLemmas
public import TransitiveOperators.SeqSpace.StepMiddle
public import TransitiveOperators.Hypercyclic.Exp
public import TransitiveOperators.SeqSpace.HypLemmasAux

/-!
# Lemmas for the power stage of a sequence step (§10 on `ℓ^p` and `c₀`)

The power stage of step `m` (manuscript §10, l. 2134–2178) is merged into the middle of the
ordinary step: the step `S : E × M × E ≃ E'` of `exists_seqStepOut` (at `K = {0}`, with the zero
middle action) is enlarged to `S'' : E × (M ⊕ ℓ^p_N) × E ≃ E''`, where the `N` new middle
coordinates carry the large nilpotent block of the finite power lemma (l. 2036–2121). In the
coordinates of the levels, `E' = ℓ^p(Fin (d + d + k))` and `E'' = ℓ^p(Fin (d + d + (k + N)))`:
the new coordinates are the *last* `N` coordinates, `zeroExt p : E' → E''` is the inclusion and
`zeroExt p : E'' → E'` the restriction (both written `zeroExt`, `Embedding.lean`). The middle
enters both norms of the level unchanged, so the auxiliary coordinates of `E''` are
`G'' = G' ⊕ 1` (`IsExtOne`), and `J` is still extension by zero.

The draft states the power lemma for several norms at once (l. 2036–2121: "for each of the
finitely many norms"); here only two norms occur, the norm of the level and the auxiliary norm
`‖G'' ·‖`, and since `G'' = G' ⊕ 1` commutes with the block decomposition, the two-norm version
follows from the one-norm lemma `exists_powerBlock` by conjugation, with a tolerance divided by
`max (‖G'‖, 1) · max (‖G'⁻¹‖, 1)`, a number that does not depend on `N`.

The leaves:

* `norm_zeroExt_le`: the restriction does not increase the norm (any `p`, also `∞`).
* `exists_seqPowCoordStep` (l. 2147–2167): the coordinate step and its enlargements by `N`
  middle coordinates, with the relations between them.
* `exists_seqPowerBlock` (l. 2036–2121, (P1)–(P2)): the finite power lemma in operator form, in
  both norms, on `ℓ^p(Fin (d' + N))` with `G'' = G' ⊕ 1`.
* `exists_seqPowerFields` (l. 2169–2212): the Taylor degree and the fields `est`, `bnd`,
  `bnd_ny` of the power stage, from the estimates of `exists_seqPowerBlock`.
* `exists_seqTransferField` (l. 2218–2229, "shrink the ball"): multiplier fields for the
  nilpotent `T'` of `E'` transfer to multiplier fields for any `T''` on `E''` close to `T' ⊕ 0`,
  with tolerances that do not depend on `N`. This is what makes the order of choices of the
  step non-circular: the fields of the groups are built on `E'` first (with the exact range
  conditions of `exists_seqCoupling`, which do not survive the perturbation), the power lemma
  comes next, and the transfer last.

`midOp_zero` (proved) is the zero middle action of the sequence coupling.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal NNReal

namespace TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The middle action of the sequence coupling for `U = 0` is `0` (the steps at `K = {0}` have
no middle block). -/
theorem midOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {L : ℕ} :
    midOp p d (0 : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) = 0 := by
  have h : matOp p (midMat ((matOpAlgEquiv p).symm
      (0 : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)))) = 0 := by
    rw [map_zero]
    simp only [midMat, placeMat_zero, add_zero]
    rw [← matOpAlgEquiv_apply, map_zero]
  rw [midOp, h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- **The restriction to the first coordinates does not increase the norm** (any `p`, also
`p = ∞`). `zeroExt p` from `Fin a` to `Fin b` keeps the coordinates `j < min a b` and pads with
zeros; its norm is at most `1`.

Proof sketch: coordinatewise `‖zeroExt p x j‖ ≤ ‖x (castLE j)‖` or `= 0`; for `p < ∞` compare
`∑_j ‖·‖^p` over the injection `Fin (min a b) → Fin a` (`PiLp.norm_eq_sum`), for `p = ∞` the
suprema (`PiLp.norm_eq_ciSup`). About 25 lines. -/
theorem norm_zeroExt_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℕ} (x : FinLp p (Fin a)) :
    ‖zeroExt p (b := b) x‖ ≤ ‖x‖ := by
  rcases le_total a b with h | h
  · exact (norm_zeroExt p h x).le
  · -- for `b ≤ a`, extend back to `Fin a` (an isometry) and compare coordinatewise
    rw [← norm_zeroExt p h (zeroExt p (b := b) x)]
    refine norm_le_norm_of_norm_apply_le fun i => ?_
    rw [SeqCoord.zeroExt_apply_dite]
    split_ifs with hi
    · rw [SeqCoord.zeroExt_apply_dite, dite_eq_left i.2]
    · rw [norm_zero]
      exact norm_nonneg _

/-- The inclusion and the restriction have norm at most `1`. -/
theorem norm_zeroExtL_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℕ) : ‖zeroExtL p a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, zeroExtL_apply]
    exact norm_zeroExt_le p x

/-- `ι t π` (`t ⊕ 0`) is bounded by `‖t‖`. -/
theorem norm_zeroExtL_comp_le {a b : ℕ} (t : FinLp p (Fin a) →L[ℂ] FinLp p (Fin a)) :
    ‖(zeroExtL p a b).comp (t.comp (zeroExtL p b a))‖ ≤ ‖t‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_zeroExtL_le p a b)).trans ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_zeroExtL_le p b a)

/-- `G''` on `ℓ^p(Fin n)` is `G' ⊕ 1` with respect to the first `d'` coordinates: it maps the
first `d'` coordinates by `G'` and fixes the vectors supported on the others. -/
structure IsExtOne {d' n : ℕ} (G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d'))
    (G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)) : Prop where
  proj : ∀ z : FinLp p (Fin n), zeroExt p (G'' z) = G' (zeroExt p z)
  incl : ∀ z : FinLp p (Fin d'), G'' (zeroExt p z) = zeroExt p (G' z)
  rest : ∀ z : FinLp p (Fin n), zeroExt p (b := d') z = 0 → G'' z = z

namespace IsExtOne

variable {d' : ℕ} {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}

omit [Fact (1 ≤ p)] in
/-- The inverse of `G' ⊕ 1` is `G'⁻¹ ⊕ 1`. -/
theorem symm {n : ℕ} {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)} (h : IsExtOne G' G'') :
    IsExtOne G'.symm G''.symm where
  proj z := by
    apply G'.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h.proj, ContinuousLinearEquiv.apply_symm_apply]
  incl z := by
    apply G''.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, h.incl, ContinuousLinearEquiv.apply_symm_apply]
  rest z hz := by
    apply G''.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, h.rest z hz]

/-- **`G' ⊕ 1` as a block matrix**: on `ℓ^p(Fin (d' + N))`, reindexed by `finSumFinEquiv`, the
automorphism `G''` is the block-diagonal matrix with blocks `G'` and `1`. -/
theorem coe_eq {N : ℕ} {G'' : FinLp p (Fin (d' + N)) ≃L[ℂ] FinLp p (Fin (d' + N))}
    (h : IsExtOne G' G'') :
    (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) =
      sumConj p d' N (matOp p (fromBlocks
        ((matOpAlgEquiv p).symm (G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))) 0 0 1)) := by
  ext1 z
  set g := (matOpAlgEquiv p).symm (G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
  have hmg : matOp p g = G' := by
    rw [← matOpAlgEquiv_apply]
    exact AlgEquiv.apply_symm_apply _ _
  have hfb : (fromBlocks g 0 0 1 : Matrix (Fin d' ⊕ Fin N) (Fin d' ⊕ Fin N) ℂ) =
      fromBlocks (g - 1) 0 0 0 + 1 := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp
  -- `z` splits into its restriction and a vector with zero restriction
  have hdec : G'' z = zeroExt p (G' (zeroExt p (b := d') z)) +
      (z - zeroExt p (zeroExt p (b := d') z)) := by
    have h0 : zeroExt p (b := d') (z - zeroExt p (zeroExt p (b := d') z)) = 0 := by
      rw [map_sub, zeroExt_zeroExt (Nat.le_add_right d' N), sub_self]
    conv_lhs => rw [show z = zeroExt p (zeroExt p (b := d') z) +
      (z - zeroExt p (zeroExt p (b := d') z)) by abel]
    rw [map_add, h.incl, h.rest _ h0]
  rw [ContinuousLinearEquiv.coe_coe, hdec, hfb, matOp_add, matOp_one, map_add, map_one,
    add_apply, one_apply_eq_self, sumConj_matOp_fromBlocks_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, matOp_sub, matOp_one,
    sub_apply, one_apply_eq_self, hmg, ContinuousLinearEquiv.coe_coe, zeroExtL_apply,
    zeroExtL_apply, map_sub]
  abel

/-- `‖G' ⊕ 1‖ ≤ max (‖G'‖, 1)`, whatever the number of new coordinates. -/
theorem norm_le {n : ℕ} {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)} (hn : d' ≤ n)
    (h : IsExtOne G' G'') :
    ‖(G'' : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n))‖ ≤
      max ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [h.coe_eq, norm_sumConj, norm_matOp_fromBlocks_diag]
  refine max_le_max (le_of_eq ?_) (norm_matOp_one_le p)
  rw [← matOpAlgEquiv_apply, AlgEquiv.apply_symm_apply]

end IsExtOne

/-- **The coordinate step and its enlargements** (l. 426–431, 1262–1267, 2147–2167).

The step `S` of `exists_seqCoordStep` with a middle of `k` coordinates, and for every `N` the
step `S''` with a middle of `k + N` coordinates (the same `G`, `a`, `w`), related as follows:
`J` is extension by zero for both; the auxiliary coordinates are `G'' = G' ⊕ 1`; the head and
the last slot of `z ∈ E''` are those of its restriction to `E'`; and vectors with zero middle
are the same in both (`S''.tri u 0 v = zeroExt (S.tri u 0 v)`). Consequently
`S''.diag A 0 B = zeroExt ∘ S.diag A 0 B ∘ zeroExt`, `S''.dmap F = zeroExt ∘ S.dmap F ∘ zeroExt`
and `stepH α st S'' N = zeroExt ∘ stepH α st S N ∘ zeroExt` (all three only read `fst`, `lst`
and write vectors with zero middle).

Proof sketch: both steps come from `exists_seqCoordStep` (with `k` and with `k + N`); its
explicit formulas `S.tri u c v = (v, w G (u - v), c)` and
`G' (S.tri u c v) = (a^{1/p} G u, (1-a)^{1/p} G v, c)` (in `Fin.append` form) give each relation
by a computation with `Fin.append` and the coordinates of `zeroExt` (`zeroExt_apply`, private in
`Embedding.lean`: reprove it). About 150 lines. -/
theorem exists_seqPowCoordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] {a w : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hw : 0 < w) {d k : ℕ} (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    ∃ (G' : FinLp p (Fin (d + d + k)) ≃L[ℂ] FinLp p (Fin (d + d + k)))
      (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin (d + d + k)))
        (fun z => ‖G z‖) (fun z => ‖G' z‖)),
      (∀ x, S.Jlin x = zeroExt p x) ∧
      ∀ N : ℕ, ∃ (G'' : FinLp p (Fin (d + d + (k + N))) ≃L[ℂ] FinLp p (Fin (d + d + (k + N))))
        (S'' : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin (k + N)))
          (FinLp p (Fin (d + d + (k + N)))) (fun z => ‖G z‖) (fun z => ‖G'' z‖)),
        (∀ x, S''.Jlin x = zeroExt p x) ∧ IsExtOne G' G'' ∧
        (∀ z, S''.fst z = S.fst (zeroExt p z)) ∧ (∀ z, S''.lst z = S.lst (zeroExt p z)) ∧
        ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v) := by
  obtain ⟨G', S, hJ, htri, hG'⟩ := exists_seqCoordStep p ha0 ha1 hw (k := k) G
  refine ⟨G', S, hJ, fun N => ?_⟩
  obtain ⟨G'', S'', hJ'', htri'', hG''⟩ := exists_seqCoordStep p ha0 ha1 hw (k := k + N) G
  -- the restriction and the inclusion only act on the middle
  have hr : ∀ u c v, zeroExt p (S''.tri u c v) = S.tri u (zeroExt p c) v := fun u c v => by
    rw [htri'', htri, zeroExt_toLp_append]
  have hi : ∀ u c v, zeroExt p (S.tri u c v) = S''.tri u (zeroExt p c) v := fun u c v => by
    rw [htri'', htri, zeroExt_toLp_append]
  have hGr : ∀ u c v, zeroExt p (G'' (S''.tri u c v)) = G' (S.tri u (zeroExt p c) v) :=
    fun u c v => by rw [hG'', hG', zeroExt_toLp_append]
  have hGi : ∀ u c v, zeroExt p (G' (S.tri u c v)) = G'' (S''.tri u (zeroExt p c) v) :=
    fun u c v => by rw [hG'', hG', zeroExt_toLp_append]
  have hz'' : ∀ z, ∃ u c v, z = S''.tri u c v := fun z =>
    ⟨_, _, _, (S''.tri_fst_mid_lst z).symm⟩
  have hz : ∀ z, ∃ u c v, z = S.tri u c v := fun z => ⟨_, _, _, (S.tri_fst_mid_lst z).symm⟩
  refine ⟨G'', S'', hJ'', ⟨fun z => ?_, fun z => ?_, fun z hz0 => ?_⟩, fun z => ?_, fun z => ?_,
    fun u v => ?_⟩
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    rw [hGr, hr]
  · obtain ⟨u, c, v, rfl⟩ := hz z
    rw [hi, hGi]
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    rw [hr] at hz0
    have hu : u = 0 := by
      have h := congrArg S.fst hz0
      rwa [SeqStep.fst_tri, SeqStep.fst_zero] at h
    have hv : v = 0 := by
      have h := congrArg S.lst hz0
      rwa [SeqStep.lst_tri, SeqStep.lst_zero] at h
    rw [hu, hv, hG'', htri'']
    simp
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    rw [hr, SeqStep.fst_tri, SeqStep.fst_tri]
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    rw [hr, SeqStep.lst_tri, SeqStep.lst_tri]
  · rw [hi, map_zero]

/-- **The finite power lemma in both norms, operator form** (§10, (P1)–(P2), l. 2036–2121).

For a nilpotent `T'` on `ℓ^p(Fin d')` bounded by `5` in both norms (`‖·‖` and `‖G' ·‖`), a
polynomial `P` with `P(0) = 0` and `η > 0` there are a time `μ` and a number `N` of new
coordinates such that on `ℓ^p(Fin n)`, `n = d' + N`, with any `G'' = G' ⊕ 1`, some nilpotent
`T''` satisfies, in both norms: `T'' ≈ T' ⊕ 0` within `η`; on the old coordinates
`e^{i μ T''} ≈ 1 + P(T')` within `η` (norm of the level only); and
`‖e^{i μ T''} - 1‖ ≤ max (∑ |P_k| 5^k, C_p + 1) + η`.

Proof: write `T' = matOp p t` (`matOpAlgEquiv`), apply `exists_powerBlock` to `t`, `P` and
`η / c` with `c = max (‖G'‖, 1) · max (‖G'⁻¹‖, 1)` (it does not depend on `N`), take `μ = μ₀` and
the block data `N, s, Z`, and transport `s` to `Fin (d' + N)` by `finSumFinEquiv`
(`T'' = sumConj p d' N (matOp p s)`, an isometric algebra isomorphism). Then
`sumConj (matOp p (fromBlocks A 0 0 0)) z = zeroExt (matOp p A (zeroExt z))`,
`G'' = sumConj (matOp p (fromBlocks G' 0 0 1))` (`IsExtOne.coe_eq`), so `‖G''‖ ≤ max (‖G'‖, 1)`
and `‖G''⁻¹‖ ≤ max (‖G'⁻¹‖, 1)`, and the block-diagonal norm
`‖fromBlocks A 0 0 B‖ = max (‖A‖, ‖B‖)` (`norm_matOp_fromBlocks_diag`, any `p`) applied to
`(1 + P(t)) - 1` and `Z - 1` (`‖Z‖ ≤ C_p`), and to their conjugates by `G' ⊕ 1`
(`G' P(T') G'⁻¹ = P(G' T' G'⁻¹)`, bounded by `∑ |P_k| 5^k` by `norm_aeval_le_sum_coeff`). -/
theorem exists_seqPowerBlock (p : ℝ≥0∞) [Fact (1 ≤ p)] {d' : ℕ}
    (G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')) {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    (hT' : IsNilpotent T') (hT'5 : ‖T'‖ ≤ 5) (hT'y : ∀ y, ‖G' (T' y)‖ ≤ 5 * ‖G' y‖)
    (P : ℂ[X]) (hP : P.coeff 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ μ N : ℕ, ∀ n : ℕ, n = d' + N → ∀ G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n),
      IsExtOne G' G'' → ∃ T'' : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n), IsNilpotent T'' ∧
        (∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖) ∧
        (∀ z, ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ ≤ η * ‖G'' z‖) ∧
        (∀ y, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') (zeroExt p y) -
          zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖) ∧
        (∀ z, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z‖ ≤
          (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖z‖) ∧
        ∀ z, ‖G'' (NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z)‖ ≤
          (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖G'' z‖ := by
  -- the tolerance of the one-norm lemma: `η` divided by the bounds of `G'⁺¹` and `G'⁻¹`
  set c₁ := max ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 with hc₁
  set c₂ := max ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 with hc₂
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₂1 : 1 ≤ c₂ := le_max_right _ _
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos hc₁1
  have hc₂0 : 0 < c₂ := lt_of_lt_of_le one_pos hc₂1
  have hc0 : 0 < c₁ * c₂ := mul_pos hc₁0 hc₂0
  have hc0' : c₁ * c₂ ≠ 0 := hc0.ne'
  set η₀ := η / (c₁ * c₂) with hη₀
  have hη₀0 : 0 < η₀ := div_pos hη hc0
  have hη₀c : c₁ * c₂ * η₀ = η := by
    rw [hη₀]
    field_simp
  have hη₀η : η₀ ≤ η := div_le_self hη.le (one_le_mul_of_one_le_of_one_le hc₁1 hc₂1)
  -- the matrix of `T'` and the block data of the one-norm lemma
  set t := (matOpAlgEquiv p).symm T' with ht
  have hmt : matOp p t = T' := by
    rw [← matOpAlgEquiv_apply]
    exact AlgEquiv.apply_symm_apply _ _
  have htn : IsNilpotent t := by
    rw [← isNilpotent_matOp_iff p, hmt]
    exact hT'
  obtain ⟨μ₀, hμ₀⟩ := exists_powerBlock p t htn P hP hη₀0
  obtain ⟨N, s, Z, hs, hsnear, hsexp, hZ⟩ := hμ₀ μ₀ le_rfl
  refine ⟨μ₀, N, fun n hn G'' hG'' => ?_⟩
  subst hn
  have hdN : d' ≤ d' + N := Nat.le_add_right d' N
  -- an operator `Y` costs `c₁ c₂ ‖Y‖` in the auxiliary norm
  have hG''n : ‖(G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N)))‖ ≤ c₁ :=
    hG''.norm_le hdN
  have hG''in : ‖(G''.symm : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N)))‖ ≤ c₂ :=
    hG''.symm.norm_le hdN
  have hY : ∀ (Y : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) z,
      ‖G'' (Y z)‖ ≤ c₁ * c₂ * ‖Y‖ * ‖G'' z‖ := fun Y z => by
    have h1 : ‖G'' (Y z)‖ ≤ c₁ * (‖Y‖ * ‖z‖) :=
      (StepAn.norm_cle_le G'' (Y z)).trans
        (mul_le_mul hG''n (Y.le_opNorm z) (norm_nonneg _) hc₁0.le)
    have h2 : ‖z‖ ≤ c₂ * ‖G'' z‖ :=
      (StepAn.norm_le_cle_symm G'' z).trans (mul_le_mul_of_nonneg_right hG''in (norm_nonneg _))
    calc ‖G'' (Y z)‖ ≤ c₁ * (‖Y‖ * ‖z‖) := h1
      _ ≤ c₁ * (‖Y‖ * (c₂ * ‖G'' z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hc₁0.le
      _ = c₁ * c₂ * ‖Y‖ * ‖G'' z‖ := by ring
  -- `T''` and `T' ⊕ 0`
  set T'' := sumConj p d' N (matOp p s) with hT''
  set X := sumConj p d' N (matOp p (fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))) with hX
  have hT''n : IsNilpotent T'' := ((isNilpotent_matOp_iff p s).2 hs.1).map (sumConj p d' N)
  have hXz : ∀ z, X z = zeroExt p (T' (zeroExt p z)) := fun z => by
    rw [hX, sumConj_matOp_fromBlocks_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, zeroExtL_apply, zeroExtL_apply, hmt]
  have hTX : ‖T'' - X‖ ≤ η₀ := by
    rw [hT'', hX, ← map_sub (sumConj p d' N), norm_sumConj, ← matOp_sub]
    exact hsnear
  have h2 : ∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖ := fun z => by
    rw [← hXz, ← sub_apply]
    exact ((T'' - X).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hTX.trans hη₀η) (norm_nonneg _))
  have h3 : ∀ z, ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ ≤ η * ‖G'' z‖ := fun z => by
    rw [← hXz, ← sub_apply]
    refine (hY _ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hη₀c]
    exact mul_le_mul_of_nonneg_left hTX hc0.le
  -- the exponential and the block-diagonal matrix `(1 + P(t)) ⊕ Z`
  set B : Matrix (Fin d' ⊕ Fin N) (Fin d' ⊕ Fin N) ℂ := fromBlocks (1 + aeval t P) 0 0 Z
    with hB
  set E := NormedSpace.exp (((μ₀ : ℂ) * Complex.I) • T'') with hE
  have hET : E = sumConj p d' N (NormedSpace.exp (((μ₀ : ℂ) * Complex.I) • matOp p s)) := by
    rw [hE, hT'', sumConj_exp, map_smul]
  have hEB : ‖E - sumConj p d' N (matOp p B)‖ ≤ η₀ := by
    rw [hET, ← map_sub (sumConj p d' N), norm_sumConj]
    exact hsexp
  have hBz : ∀ y, sumConj p d' N (matOp p B) (zeroExt p y) = zeroExt p (y + aeval T' P y) :=
    fun y => by
      rw [hB, sumConj_matOp_fromBlocks_zeroExt, matOp_add, matOp_one, ← aeval_matOp, hmt,
        add_apply, one_apply_eq_self]
  have h4 : ∀ y, ‖E (zeroExt p y) - zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖ := fun y => by
    have h := (E - sumConj p d' N (matOp p B)).le_opNorm (zeroExt p y)
    rw [sub_apply, hBz, norm_zeroExt p hdN] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hEB.trans hη₀η) (norm_nonneg _))
  -- `B - 1 = P(t) ⊕ (Z - 1)` and its norm
  have hB1m : B - 1 = fromBlocks (aeval t P) 0 0 (Z - 1) := by
    rw [sub_eq_iff_eq_add, hB, ← fromBlocks_one, fromBlocks_add]
    simp [add_comm]
  have hB1 : sumConj p d' N (matOp p B) - 1 =
      sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) := by
    rw [← hB1m, matOp_sub, matOp_one, map_sub, map_one]
  set Mx := max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) with hMx
  have hZ1 : ‖matOp p (Z - 1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Cpow + 1 := by
    rw [matOp_sub]
    exact (norm_sub_le _ _).trans (add_le_add hZ (norm_matOp_one_le p))
  have hB1n : ‖sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1)))‖ ≤ Mx := by
    rw [norm_sumConj, norm_matOp_fromBlocks_diag, ← aeval_matOp, hmt]
    exact max_le_max (norm_aeval_le_sum_coeff hT'5 P) hZ1
  have hE1 : E - 1 = (E - sumConj p d' N (matOp p B)) +
      sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) := by
    rw [← hB1]
    abel
  have hE1n : ‖E - 1‖ ≤ Mx + η := by
    rw [hE1]
    refine (norm_add_le _ _).trans ?_
    linarith [hEB, hB1n, hη₀η]
  have h5 : ∀ z, ‖E z - z‖ ≤ (Mx + η) * ‖z‖ := fun z => by
    have h := (E - 1).le_opNorm z
    rw [sub_apply, one_apply_eq_self] at h
    exact h.trans (mul_le_mul_of_nonneg_right hE1n (norm_nonneg _))
  -- the auxiliary norm: conjugate `P(t) ⊕ (Z - 1)` by `G'' = G' ⊕ 1`
  set g := (matOpAlgEquiv p).symm (G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) with hg
  set gi := (matOpAlgEquiv p).symm (G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
    with hgi
  have hmg : matOp p g = G' := by
    rw [← matOpAlgEquiv_apply]
    exact AlgEquiv.apply_symm_apply _ _
  have hmgi : matOp p gi = G'.symm := by
    rw [← matOpAlgEquiv_apply]
    exact AlgEquiv.apply_symm_apply _ _
  have hgig : gi * g = 1 := by
    apply (matOpAlgEquiv p).injective
    rw [map_mul, map_one, matOpAlgEquiv_apply, matOpAlgEquiv_apply, hmgi, hmg]
    ext1 x
    rw [mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hGc : (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) =
      sumConj p d' N (matOp p (fromBlocks g 0 0 1)) := hG''.coe_eq
  set D' := sumConj p d' N (matOp p (fromBlocks (g * aeval t P * gi) 0 0 (Z - 1))) with hD'
  have hconj : ∀ z, G'' (sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) z) =
      D' (G'' z) := fun z => by
    have h1 : (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) *
        sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) =
        D' * (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) := by
      rw [hGc, hD', ← map_mul (sumConj p d' N), ← map_mul (sumConj p d' N), ← matOp_mul,
        ← matOp_mul, fromBlocks_multiply, fromBlocks_multiply]
      simp [mul_assoc, hgig]
    have h2 := DFunLike.congr_fun h1 z
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at h2
  have hD'n : ‖D'‖ ≤ Mx := by
    rw [hD', norm_sumConj, norm_matOp_fromBlocks_diag]
    refine max_le_max ?_ hZ1
    have hTc : ‖G'.conjContinuousAlgEquiv T'‖ ≤ 5 :=
      norm_conjContinuousAlgEquiv_le G' (by norm_num) hT'y
    have heq : matOp p (g * aeval t P * gi) = aeval (G'.conjContinuousAlgEquiv T') P := by
      ext1 x
      rw [matOp_mul, matOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, hmg, hmgi,
        ← aeval_matOp, hmt, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        cle_aeval_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact norm_aeval_le_sum_coeff hTc P
  have h6 : ∀ z, ‖G'' (E z - z)‖ ≤ (Mx + η) * ‖G'' z‖ := fun z => by
    have h1 : E z - z = (E - sumConj p d' N (matOp p B)) z +
        sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) z := by
      rw [← add_apply, ← hE1, sub_apply, one_apply_eq_self]
    rw [h1, map_add, hconj]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖G'' ((E - sumConj p d' N (matOp p B)) z)‖ ≤ η * ‖G'' z‖ := by
      refine (hY _ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← hη₀c]
      exact mul_le_mul_of_nonneg_left hEB hc0.le
    have hB' : ‖D' (G'' z)‖ ≤ Mx * ‖G'' z‖ :=
      (D'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD'n (norm_nonneg _))
    linarith
  exact ⟨T'', hT''n, h2, h3, h4, h5, h6⟩

/-- **The fields of the power stage** (l. 2169–2212): from the estimates of
`exists_seqPowerBlock`, a Taylor degree `deg` with `expTail (6 μ) deg ≤ ξ`, the power estimate
`est` on the old coordinates and the bound `bnd` of the returns in both norms, for the Taylor
polynomial `h = expPoly (μ i) deg` of `z ↦ e^{i μ z}`.

Proof sketch (as `exists_powerFields` in `Hypercyclic/Step.lean`): `deg` with
`expTail (6 μ) deg ≤ ξ / 4` (`exists_expTail_le`); the Taylor tail
`‖e^{i μ T''} - h(T'')‖ ≤ ξ / 4` (`norm_exp_smul_sub_aeval_expPoly_le`, `‖T''‖ ≤ 6`), and the same
in the auxiliary norm for the conjugate `G'' T'' G''⁻¹` (norm `≤ 6`; `exp` and `aeval` commute
with the conjugation). For `est` on `zeroExt y`: split
`(h - 1 - P)(T'') = (h(T'') - e^{iμT''}) + (e^{iμT''} - 1 - P(T' ⊕ 0)) + (P(T' ⊕ 0) - P(T''))`;
`P(T' ⊕ 0) (zeroExt y) = zeroExt (P(T') y)` (`P(0) = 0`), the middle term is `hE1`, the last at
most `lipConst P 6 · η ‖y‖` (`norm_aeval_sub_aeval_le`); total `ξ / 4 + η + lipConst P 6 · η ≤ ξ`.
For `bnd`, `bnd_ny`: `ξ / 4 + max (∑ |P_k| 5^k, C_p + 1) + η ≤ powBound 5 P` as `ξ / 4 + η ≤ 1`.
About 120 lines. -/
theorem exists_seqPowerFields {d' n : ℕ} (hd : d' ≤ n)
    {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)} {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    {T'' : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)}
    (P : ℂ[X]) (hP : P.coeff 0 = 0) (μ : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 ≤ η)
    (hηξ : (lipConst P (5 + 1) + 1) * η ≤ ξ / 4) (hT'5 : ‖T'‖ ≤ 5) (hT''6 : ‖T''‖ ≤ 5 + 1)
    (hT''y : ∀ z, ‖G'' (T'' z)‖ ≤ (5 + 1) * ‖G'' z‖)
    (hnear : ∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖)
    (hE1 : ∀ y, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') (zeroExt p y) -
      zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖)
    (hE2 : ∀ z, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z‖ ≤
      (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖z‖)
    (hE2y : ∀ z, ‖G'' (NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z)‖ ≤
      (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖G'' z‖) :
    ∃ deg : ℕ, expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ ∧
      (∀ y : FinLp p (Fin d'),
        ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1 - P) (zeroExt p y)‖ ≤ ξ * ‖y‖) ∧
      ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 P ∧
      ∀ z, ‖G'' (aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1) z)‖ ≤
        powBound 5 P * ‖G'' z‖ := by
  have hlipP := lipConst_nonneg P (by norm_num : (0 : ℝ) ≤ 5 + 1)
  have : CompleteSpace (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)) :=
    FiniteDimensional.completeSpace ℂ _
  set c : ℂ := (μ : ℂ) * Complex.I with hc_def
  have hc : ‖c‖ = μ := by
    rw [hc_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
  obtain ⟨deg, hdeg⟩ := exists_expTail_le ((μ : ℝ) * (5 + 1)) (by positivity : (0 : ℝ) < ξ / 4)
  -- the Taylor tail, for any operator of norm at most `6`
  have htail : ∀ S : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n), ‖S‖ ≤ 5 + 1 →
      ‖NormedSpace.exp (c • S) - aeval S (expPoly c deg)‖ ≤ ξ / 4 := fun S hS => by
    refine (norm_exp_smul_sub_aeval_expPoly_le c S deg).trans
      ((expTail_mono (by positivity) ?_ deg).trans hdeg)
    rw [hc]
    exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg μ)
  have hHE : ‖aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')‖ ≤ ξ / 4 := by
    rw [norm_sub_rev]
    exact htail T'' hT''6
  -- the same in the auxiliary norm, through the conjugate `G'' T'' G''⁻¹`
  have hTc : ‖G''.conjContinuousAlgEquiv T''‖ ≤ 5 + 1 :=
    norm_conjContinuousAlgEquiv_le G'' (by norm_num) hT''y
  have hHEy : ∀ z, ‖G'' (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z)‖ ≤
      ξ / 4 * ‖G'' z‖ := fun z => by
    rw [map_sub, cle_aeval_apply, cle_exp_apply, map_smul, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact htail _ hTc
  -- `T' ⊕ 0` and its distance to `T''`
  have hTX : ‖T'' - (zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun z => ?_
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      zeroExtL_apply, zeroExtL_apply]
    exact hnear z
  have hX6 : ‖(zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))‖ ≤ 5 + 1 :=
    (norm_zeroExtL_comp_le T').trans (by linarith)
  have hPXT : ‖aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P‖ ≤
      lipConst P (5 + 1) * η := by
    refine (norm_aeval_sub_aeval_le P hX6 hT''6).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hTX hlipP
  -- `‖e^{iμT''} - 1‖`
  set Mx := max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) with hMx
  have hMx0 : 0 ≤ Mx + η := by
    have h1 := Cpow_pos
    have h2 : Cpow + 1 ≤ Mx := le_max_right _ _
    linarith
  have hE1n : ‖NormedSpace.exp (c • T'') - 1‖ ≤ Mx + η :=
    ContinuousLinearMap.opNorm_le_bound _ hMx0 fun z => by
      rw [sub_apply, one_apply_eq_self]
      exact hE2 z
  generalize hA : lipConst P (5 + 1) = A at hηξ hlipP hPXT
  have hη4 : η ≤ ξ / 4 := by linarith [mul_nonneg hlipP hη]
  refine ⟨deg, hdeg.trans (by linarith), fun y => ?_, ?_, fun z => ?_⟩
  · -- `est`: Taylor tail, `hE1`, and `P(T' ⊕ 0) - P(T'')`
    have h1 : aeval T'' (expPoly c deg - 1 - P) (zeroExt p y) =
        (aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y) +
          (NormedSpace.exp (c • T'') (zeroExt p y) - zeroExt p (y + aeval T' P y)) +
          (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
            (zeroExt p y) := by
      simp only [map_sub, map_one, sub_apply, one_apply_eq_self]
      rw [aeval_zeroExtL_conj hd T' hP, zeroExt_zeroExt hd, map_add]
      abel
    rw [h1]
    have hA1 : ‖(aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y)‖ ≤
        ξ / 4 * ‖y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_zeroExt p hd]
      exact mul_le_mul_of_nonneg_right hHE (norm_nonneg _)
    have hA3 : ‖(aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
        (zeroExt p y)‖ ≤ A * η * ‖y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_zeroExt p hd]
      exact mul_le_mul_of_nonneg_right hPXT (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hηξ (norm_nonneg y)
    have h3 := mul_nonneg hξ.le (norm_nonneg y)
    calc _ ≤ ‖(aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y)‖ +
          ‖NormedSpace.exp (c • T'') (zeroExt p y) - zeroExt p (y + aeval T' P y)‖ +
          ‖(aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
            (zeroExt p y)‖ := norm_add₃_le
      _ ≤ ξ / 4 * ‖y‖ + η * ‖y‖ + A * η * ‖y‖ := add_le_add_three hA1 (hE1 y) hA3
      _ ≤ ξ * ‖y‖ := by linarith
  · -- `bnd`
    rw [map_sub, map_one, powBound]
    calc ‖aeval T'' (expPoly c deg) - 1‖ ≤
          ‖aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')‖ +
            ‖NormedSpace.exp (c • T'') - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ξ / 4 + (Mx + η) := add_le_add hHE hE1n
      _ ≤ Mx + 1 := by linarith
  · -- `bnd_ny`
    have h1 : aeval T'' (expPoly c deg - 1) z =
        (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z) +
          (NormedSpace.exp (c • T'') z - z) := by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self]
      abel
    rw [h1, map_add, powBound]
    calc _ ≤ ‖G'' (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z)‖ +
          ‖G'' (NormedSpace.exp (c • T'') z - z)‖ := norm_add_le _ _
      _ ≤ ξ / 4 * ‖G'' z‖ + (Mx + η) * ‖G'' z‖ := add_le_add (hHEy z) (hE2y z)
      _ = (ξ / 4 + η + Mx) * ‖G'' z‖ := by ring
      _ ≤ (Mx + 1) * ‖G'' z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Transfer of multiplier fields to the enlarged level** (l. 2218–2229; the large-ball
cutoff as in `exists_liftField`, l. 724–751).

A multiplier field `Q` of `T'` on `E' = ℓ^p(Fin d')` with auxiliary bound `Qbd` gives, for every
test radius `ρ` and tolerance `δ`, a margin `η > 0` *independent of `n`* such that on every
`E'' = ℓ^p(Fin n)`, `n ≥ d'`, with `G'' = G' ⊕ 1` and any `T''` within `η` of `T' ⊕ 0`, there is
a multiplier field `Q''` of `T''` with auxiliary bound `Qbd + δ`, which on the test ball is
`zeroExt ∘ (y ↦ Q(y) y) ∘ zeroExt` up to `δ`, and whose auxiliary differences are those of
`y ↦ Q(y) y` on the restrictions up to `δ ‖Δz‖_Y`. Applied to the fields `Q_N + Q'_N` of the
groups (lifted and new terms on `E'`), with `S''.dmap F = zeroExt ∘ S.dmap F ∘ zeroExt` and
`stepH α st S'' N = zeroExt ∘ stepH α st S N ∘ zeroExt`, this gives `approx` and `diff` for the
enlarged step.

Proof: `I(T') = {f(T') : f(0) = 0}` is finite-dimensional; fix polynomials `f_i`, `f_i(0) = 0`,
with `f_i(T')` a basis and continuous linear coordinates `c_i` (`exists_coordBasis`). Put
`Q''(z) = ψ(z) ∑ c_i(Q(zeroExt z)) f_i(T'')`, `ψ` the radial cutoff equal to `1` on the ball of
radius `R = max (ρ, 0)` and `0` outside radius `R + L` (Lipschitz constant `1/L`). Since
`f_i(T' ⊕ 0) = f_i(T') ⊕ 0` and `‖f_i(T'') - f_i(T' ⊕ 0)‖ ≤ lipConst f_i (‖T'‖ + 1) · η`,
`Q''(z) w = ψ(z) (zeroExt (Q(y) (zeroExt w)) + Er(z) w)`, `y = zeroExt z`, where the error `Er`
is small and Lipschitz with a small constant, uniformly in `n` (only operator norms and
`‖G''^{±1}‖ ≤ max (‖G'^{±1}‖, 1)` enter). The cutoff costs `sup ‖G'(Q(y) y)‖ · ‖G''⁻¹‖ / L` times
`‖Δz‖_Y` (bounded support of `Q`): choose `L` first, then `η`. The auxiliary bound uses
`‖G' (zeroExt y)‖ = ‖zeroExt (G'' y)‖ ≤ ‖G'' y‖` (`IsExtOne.proj`, `norm_zeroExt_le`) and
`0 ≤ Qbd`, which follows from `1 ≤ d'`. -/
theorem exists_seqTransferField {d' : ℕ} (hd' : 1 ≤ d')
    (G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')) {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    {Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))} (hQ : MultField T' Q)
    {Qbd : ℝ} (hQbd : ∀ z y, ‖G' (Q z y)‖ ≤ Qbd * ‖G' y‖) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ n : ℕ, d' ≤ n → ∀ (G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n))
      (T'' : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)), IsExtOne G' G'' →
      (∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖) →
      ∃ Q'' : FinLp p (Fin n) → (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)), MultField T'' Q'' ∧
        (∀ z y, ‖G'' (Q'' z y)‖ ≤ (Qbd + δ) * ‖G'' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q'' z z - zeroExt p (Q (zeroExt p z) (zeroExt p z))‖ ≤ δ) ∧
        ∀ z z', ‖G'' (Q'' z z - Q'' z' z')‖ ≤
          ‖G' (Q (zeroExt p z) (zeroExt p z) - Q (zeroExt p z') (zeroExt p z'))‖ +
            δ * ‖G'' (z - z')‖ := by
  /- `0 ≤ Qbd`, tested on a nonzero vector (`1 ≤ d'`). -/
  have hQbd0 : 0 ≤ Qbd := by
    set y : FinLp p (Fin d') := WithLp.toLp p fun _ => (1 : ℂ)
    have hy : y ≠ 0 := fun h => by
      have h1 := congrArg (fun x : FinLp p (Fin d') => x ⟨0, hd'⟩) h
      simp [y] at h1
    have hGy : 0 < ‖G' y‖ := norm_pos_iff.2 fun h => hy (G'.map_eq_zero_iff.1 h)
    by_contra hneg
    have h1 := hQbd 0 y
    have h2 : Qbd * ‖G' y‖ < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hGy
    linarith [norm_nonneg (G' (Q 0 y))]
  /- The constants of `Q`: Lipschitz constant, support radius, bound. -/
  obtain ⟨LQ, hLQ⟩ := hQ.lip
  obtain ⟨RQ, hRQ⟩ := hQ.supp
  have hQlip : ∀ u u', ‖Q u - Q u'‖ ≤ LQ * ‖u - u'‖ := fun u u' => by
    have h := hLQ.dist_le_mul u u'
    rwa [dist_eq_norm, dist_eq_norm] at h
  obtain ⟨MQ, hMQ⟩ : ∃ x : ℝ, x = ‖Q 0‖ + LQ * |RQ| := ⟨_, rfl⟩
  have hQM : ∀ z, ‖Q z‖ ≤ MQ := fun z =>
    hMQ ▸ StepAn.norm_le_of_lipschitzWith_of_supp hLQ hRQ z
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQM 0)
  have hQzz : ∀ y, ‖Q y y‖ ≤ MQ * |RQ| := fun y => by
    by_cases hy : RQ ≤ ‖y‖
    · rw [hRQ y hy, zero_apply, norm_zero]
      positivity
    · exact ((Q y).le_opNorm y).trans
        (mul_le_mul (hQM y) ((not_le.1 hy).le.trans (le_abs_self _)) (norm_nonneg _) hMQ0)
  /- A basis `f_i(T')` of `I(T')` with continuous coordinates `cf i`. -/
  obtain ⟨m, fs, cf, hfs0, hrep⟩ := exists_coordBasis T'
  have hQrep : ∀ u, Q u = ∑ i, cf i (Q u) • aeval T' (fs i) := fun u => by
    obtain ⟨f, hf0, hf⟩ := hQ.mem u
    rw [hf]
    exact hrep f hf0
  /- The bounds of `G'` and `G'⁻¹`, which also bound `G''` and `G''⁻¹`. -/
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = max ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 :=
    ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ x : ℝ,
      x = max ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 := ⟨_, rfl⟩
  have hc₁1 : 1 ≤ c₁ := (le_max_right _ _).trans hc₁.ge
  have hc₂1 : 1 ≤ c₂ := (le_max_right _ _).trans hc₂.ge
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  have hc₂0 : 0 ≤ c₂ := zero_le_one.trans hc₂1
  have hG'le : ∀ x, ‖G' x‖ ≤ c₁ * ‖x‖ := fun x =>
    (StepAn.norm_cle_le G' x).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc₁.ge) (norm_nonneg _))
  /- The constants of the transfer: the cutoff width `Lψ` is chosen before `η`. -/
  obtain ⟨CT, hCT⟩ : ∃ x : ℝ, x = ‖T'‖ + 1 := ⟨_, rfl⟩
  have hCT0 : 0 ≤ CT := hCT ▸ by positivity
  obtain ⟨Λf, hΛf⟩ : ∃ x : ℝ, x = ∑ i, ‖cf i‖ * lipConst (fs i) CT := ⟨_, rfl⟩
  have hΛf0 : 0 ≤ Λf := by
    rw [hΛf]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (cf i).opNorm_nonneg (lipConst_nonneg _ hCT0)
  obtain ⟨MDF, hMDF⟩ : ∃ x : ℝ, x = c₁ * (MQ * |RQ|) := ⟨_, rfl⟩
  have hMDF0 : 0 ≤ MDF := hMDF ▸ by positivity
  have hDF : ∀ u, ‖G' (Q u u)‖ ≤ MDF := fun u => by
    rw [hMDF]
    exact (hG'le _).trans (mul_le_mul_of_nonneg_left (hQzz u) hc₁0)
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = max ρ 0 := ⟨_, rfl⟩
  have hR₁0 : 0 ≤ R₁ := hR₁ ▸ le_max_right _ _
  have hρR₁ : ρ ≤ R₁ := hR₁ ▸ le_max_left _ _
  obtain ⟨Lψ, hLψ⟩ : ∃ x : ℝ, x = 2 * MDF * c₂ / δ + 1 := ⟨_, rfl⟩
  have hLψ0 : 0 < Lψ := hLψ ▸ by positivity
  have hA : Lψ⁻¹ * MDF * c₂ ≤ δ / 2 := by
    have hδ' : δ ≠ 0 := hδ.ne'
    rw [mul_assoc, inv_mul_le_iff₀ hLψ0, hLψ]
    have h : (2 * MDF * c₂ / δ + 1) * (δ / 2) = MDF * c₂ + δ / 2 := by
      field_simp
    rw [h]
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ x : ℝ,
      x = MQ * Λf + LQ * Λf * (R₁ + Lψ) + MQ * Λf * (R₁ + Lψ) * Lψ⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := hc₀ ▸ by positivity
  obtain ⟨K, hK⟩ : ∃ x : ℝ,
      x = 1 + 2 * (c₁ * c₂ * c₀) + c₁ * c₂ * (MQ * Λf) + MQ * Λf * R₁ := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  refine ⟨δ / (K + δ), div_pos hδ (add_pos hK0 hδ), fun n hn G'' T'' hG'' hnear => ?_⟩
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = δ / (K + δ) := ⟨_, rfl⟩
  rw [← hη] at hnear
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos hδ (add_pos hK0 hδ)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact (div_le_one (add_pos hK0 hδ)).2 (by linarith)
  have hkey : η + 2 * (η * (c₁ * c₂ * c₀)) + η * (c₁ * c₂ * (MQ * Λf)) +
      η * (MQ * Λf * R₁) ≤ δ := by
    calc _ = η * K := by rw [hK]; ring
      _ ≤ η * (K + δ) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
      _ = δ := by rw [hη, div_mul_cancel₀ δ (add_pos hK0 hδ).ne']
  have hn1 : 0 ≤ η * (c₁ * c₂ * c₀) := by positivity
  have hn2 : 0 ≤ η * (c₁ * c₂ * (MQ * Λf)) := by positivity
  have hn3 : 0 ≤ η * (MQ * Λf * R₁) := by positivity
  /- The bounds of `G''` and `G''⁻¹`, uniform in `n`. -/
  have hG''le : ∀ x, ‖G'' x‖ ≤ c₁ * ‖x‖ := fun x =>
    (StepAn.norm_cle_le G'' x).trans
      (mul_le_mul_of_nonneg_right ((hG''.norm_le hn).trans hc₁.ge) (norm_nonneg _))
  have hG''ile : ∀ x, ‖x‖ ≤ c₂ * ‖G'' x‖ := fun x =>
    (StepAn.norm_le_cle_symm G'' x).trans
      (mul_le_mul_of_nonneg_right ((hG''.symm.norm_le hn).trans hc₂.ge) (norm_nonneg _))
  /- `T₀ = T' ⊕ 0` and the differences `f_i(T'') - f_i(T₀)`. -/
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n),
      T₀ = (zeroExtL p d' n).comp (T'.comp (zeroExtL p n d')) := ⟨_, rfl⟩
  have hTT₀ : ‖T'' - T₀‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη0.le fun z => ?_
    rw [sub_apply, hT₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      zeroExtL_apply, zeroExtL_apply]
    exact hnear z
  have hT₀T' : ‖T₀‖ ≤ ‖T'‖ := hT₀ ▸ norm_zeroExtL_comp_le T'
  have hT₀C : ‖T₀‖ ≤ CT := by
    rw [hCT]
    linarith
  have hT''C : ‖T''‖ ≤ CT := by
    have h := norm_le_norm_add_norm_sub' T'' T₀
    rw [hCT]
    linarith
  have hT₀f : ∀ i w, aeval T₀ (fs i) w = zeroExt p (aeval T' (fs i) (zeroExt p w)) :=
    fun i w => by
      rw [hT₀]
      exact aeval_zeroExtL_conj hn T' (hfs0 i) w
  have hKi : ∀ i, ‖aeval T'' (fs i) - aeval T₀ (fs i)‖ ≤ lipConst (fs i) CT * η := fun i =>
    (norm_aeval_sub_aeval_le (fs i) hT''C hT₀C).trans
      (mul_le_mul_of_nonneg_left hTT₀ (lipConst_nonneg _ hCT0))
  /- The linear map `V ↦ ∑ c_i(V) f_i(T'')` and the error `Er` of the transfer. -/
  obtain ⟨Λc, hΛc⟩ : ∃ Λc : (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) →L[ℂ]
      (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)), ∀ V, Λc V = ∑ i, cf i V • aeval T'' (fs i) :=
    ⟨∑ i, (cf i).smulRight (aeval T'' (fs i)), fun V => by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : FinLp p (Fin n) → (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)),
      ∀ z, Er z = ∑ i, cf i (Q (zeroExt p z)) • (aeval T'' (fs i) - aeval T₀ (fs i)) :=
    ⟨fun z => ∑ i, cf i (Q (zeroExt p z)) • (aeval T'' (fs i) - aeval T₀ (fs i)),
      fun z => rfl⟩
  have hΛz : ∀ z w, Λc (Q (zeroExt p z)) w =
      zeroExt p (Q (zeroExt p z) (zeroExt p w)) + Er z w := by
    intro z w
    have h1 : Λc (Q (zeroExt p z)) =
        ∑ i, cf i (Q (zeroExt p z)) • aeval T₀ (fs i) + Er z := by
      rw [hΛc, hEr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc cf i (Q (zeroExt p z)) • aeval T'' (fs i)
          = cf i (Q (zeroExt p z)) •
              (aeval T₀ (fs i) + (aeval T'' (fs i) - aeval T₀ (fs i))) := by
            congr 1
            abel
        _ = _ := smul_add _ _ _
    have h2 : (∑ i, cf i (Q (zeroExt p z)) • aeval T₀ (fs i)) w =
        zeroExt p (Q (zeroExt p z) (zeroExt p w)) := by
      conv_rhs => rw [hQrep (zeroExt p z)]
      simp only [sum_apply, smul_apply, hT₀f, map_sum, map_smul]
    rw [h1, add_apply, h2]
  have hErM : ∀ z, ‖Er z‖ ≤ η * (MQ * Λf) := fun z => by
    rw [hEr]
    calc ‖∑ i, cf i (Q (zeroExt p z)) • (aeval T'' (fs i) - aeval T₀ (fs i))‖
        ≤ ∑ i, ‖cf i (Q (zeroExt p z)) • (aeval T'' (fs i) - aeval T₀ (fs i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, ‖cf i‖ * MQ * (lipConst (fs i) CT * η) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (((cf i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hQM _) (cf i).opNorm_nonneg)) (hKi i) (norm_nonneg _)
            (mul_nonneg (cf i).opNorm_nonneg hMQ0)
      _ = η * (MQ * Λf) := by
          rw [hΛf, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hErD : ∀ z z', ‖Er z - Er z'‖ ≤ η * (LQ * Λf) * ‖z - z'‖ := fun z z' => by
    have hsub : Er z - Er z' = ∑ i, cf i (Q (zeroExt p z) - Q (zeroExt p z')) •
        (aeval T'' (fs i) - aeval T₀ (fs i)) := by
      rw [hEr, hEr, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub]
      exact (sub_smul _ _ _).symm
    rw [hsub]
    calc ‖∑ i, cf i (Q (zeroExt p z) - Q (zeroExt p z')) •
          (aeval T'' (fs i) - aeval T₀ (fs i))‖
        ≤ ∑ i, ‖cf i (Q (zeroExt p z) - Q (zeroExt p z')) •
          (aeval T'' (fs i) - aeval T₀ (fs i))‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖cf i‖ * (LQ * ‖z - z'‖) * (lipConst (fs i) CT * η) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          refine mul_le_mul (((cf i).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (cf i).opNorm_nonneg)) (hKi i) (norm_nonneg _)
            (mul_nonneg (cf i).opNorm_nonneg (by positivity))
          refine (hQlip _ _).trans (mul_le_mul_of_nonneg_left ?_ LQ.coe_nonneg)
          rw [← map_sub (zeroExt p)]
          exact norm_zeroExt_le p _
      _ = η * (LQ * Λf) * ‖z - z'‖ := by
          rw [hΛf, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  /- The cutoff `ψ`. -/
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FinLp p (Fin n) → ℝ, ψ = StepAn.radCut R₁ Lψ := ⟨_, rfl⟩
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
        rw [map_sub, sub_apply, Complex.ofReal_sub, sub_smul, smul_sub, smul_sub]
        abel
      rw [heq]
      calc _ ≤ ‖(ψ z : ℂ) • Er z (z - z')‖ + ‖(ψ z : ℂ) • (Er z - Er z') z'‖ +
            ‖((ψ z - ψ z' : ℝ) : ℂ) • Er z' z'‖ := norm_add₃_le
        _ ≤ 1 * (η * (MQ * Λf) * ‖z - z'‖) +
            1 * (η * (LQ * Λf) * ‖z - z'‖ * (R₁ + Lψ)) +
            Lψ⁻¹ * ‖z - z'‖ * (η * (MQ * Λf) * (R₁ + Lψ)) := by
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
  /- The field `Q'' z = ψ(z) ∑ c_i(Q(π z)) f_i(T'')`. -/
  have hQzz' : ∀ z, ((ψ z : ℂ) • Λc (Q (zeroExt p z))) z =
      (ψ z : ℂ) • zeroExt p (Q (zeroExt p z) (zeroExt p z)) + (ψ z : ℂ) • Er z z := fun z => by
    rw [smul_apply, hΛz, smul_add]
  refine ⟨fun z => (ψ z : ℂ) • Λc (Q (zeroExt p z)), ⟨fun z => ?_, ?_, ?_⟩,
    fun z y => ?_, fun z hz => ?_, fun z z' => ?_⟩
  · refine ⟨C (ψ z : ℂ) * ∑ i, C (cf i (Q (zeroExt p z))) * fs i, ?_, ?_⟩
    · rw [coeff_C_mul, finsetSum_coeff]
      simp [hfs0]
    · show (ψ z : ℂ) • Λc (Q (zeroExt p z)) = _
      rw [map_mul, aeval_C, map_sum, hΛc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  · have hFlip : LipschitzWith (‖Λc‖₊ * (LQ * ‖zeroExtL p n d'‖₊))
        fun z : FinLp p (Fin n) => Λc (Q (zeroExt p z)) :=
      Λc.lipschitzWith.comp (hLQ.comp (zeroExtL p n d').lipschitzWith)
    have hFM : ∀ z : FinLp p (Fin n), ‖Λc (Q (zeroExt p z))‖ ≤ ‖Λc‖ * MQ := fun z =>
      (Λc.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hQM _) (norm_nonneg _))
    exact ⟨_, StepAn.lipschitzWith_ofReal_smul hψlip hFlip
      (fun z => by rw [abs_of_nonneg (hψ0 z)]; exact hψ1 z) hFM⟩
  · refine ⟨R₁ + Lψ, fun z hz => ?_⟩
    show (ψ z : ℂ) • Λc (Q (zeroExt p z)) = 0
    rw [hψR z hz, Complex.ofReal_zero]
    exact zero_smul ℂ (Λc (Q (zeroExt p z)))
  · -- the auxiliary bound: `G'' (ι Q(π z) π y) = ι G' Q(π z) π y` and `‖G' π y‖ ≤ ‖G'' y‖`
    have hmain : ‖G'' (zeroExt p (Q (zeroExt p z) (zeroExt p y)))‖ ≤ Qbd * ‖G'' y‖ := by
      rw [hG''.incl, norm_zeroExt p hn]
      refine (hQbd _ _).trans (mul_le_mul_of_nonneg_left ?_ hQbd0)
      rw [← hG''.proj]
      exact norm_zeroExt_le p _
    have hEy : ‖G'' (Er z y)‖ ≤ η * (c₁ * c₂ * (MQ * Λf)) * ‖G'' y‖ := by
      calc ‖G'' (Er z y)‖ ≤ c₁ * ‖Er z y‖ := hG''le _
        _ ≤ c₁ * (η * (MQ * Λf) * (c₂ * ‖G'' y‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc₁0
            exact ((Er z).le_opNorm y).trans
              (mul_le_mul (hErM z) (hG''ile y) (norm_nonneg _) (by positivity))
        _ = η * (c₁ * c₂ * (MQ * Λf)) * ‖G'' y‖ := by ring
    show ‖G'' (((ψ z : ℂ) • Λc (Q (zeroExt p z))) y)‖ ≤ (Qbd + δ) * ‖G'' y‖
    rw [smul_apply, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hψ0 z), hΛz, map_add]
    have hsum : ‖G'' (zeroExt p (Q (zeroExt p z) (zeroExt p y))) + G'' (Er z y)‖ ≤
        (Qbd + η * (c₁ * c₂ * (MQ * Λf))) * ‖G'' y‖ := by
      refine (norm_add_le _ _).trans ?_
      linarith
    calc ψ z * ‖G'' (zeroExt p (Q (zeroExt p z) (zeroExt p y))) + G'' (Er z y)‖
        ≤ 1 * ((Qbd + η * (c₁ * c₂ * (MQ * Λf))) * ‖G'' y‖) :=
          mul_le_mul (hψ1 z) hsum (norm_nonneg _) zero_le_one
      _ ≤ (Qbd + δ) * ‖G'' y‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · -- the test ball: `ψ = 1` there and `Er` is small
    have hz1 : ψ z = 1 := hψ1' z (hz.trans hρR₁)
    show ‖((ψ z : ℂ) • Λc (Q (zeroExt p z))) z - zeroExt p (Q (zeroExt p z) (zeroExt p z))‖ ≤ δ
    rw [hQzz', hz1, Complex.ofReal_one, one_smul, one_smul, add_sub_cancel_left]
    calc ‖Er z z‖ ≤ ‖Er z‖ * ‖z‖ := (Er z).le_opNorm z
      _ ≤ η * (MQ * Λf) * R₁ :=
          mul_le_mul (hErM z) (hz.trans hρR₁) (norm_nonneg _) (by positivity)
      _ ≤ δ := by linarith
  · -- the auxiliary differences
    show ‖G'' (((ψ z : ℂ) • Λc (Q (zeroExt p z))) z -
        ((ψ z' : ℂ) • Λc (Q (zeroExt p z'))) z')‖ ≤ _
    rw [hQzz', hQzz']
    obtain ⟨DF, hDF'⟩ : ∃ F : FinLp p (Fin n) → FinLp p (Fin n),
        ∀ z, F z = zeroExt p (Q (zeroExt p z) (zeroExt p z)) := ⟨_, fun z => rfl⟩
    rw [← hDF' z, ← hDF' z']
    have hGDF : ∀ z, ‖G'' (DF z)‖ ≤ MDF := fun z => by
      rw [hDF', hG''.incl, norm_zeroExt p hn]
      exact hDF _
    have hGDD : ‖G'' (DF z - DF z')‖ =
        ‖G' (Q (zeroExt p z) (zeroExt p z) - Q (zeroExt p z') (zeroExt p z'))‖ := by
      rw [hDF', hDF', ← map_sub (zeroExt p), hG''.incl, norm_zeroExt p hn]
    have hsplit : (ψ z : ℂ) • DF z + (ψ z : ℂ) • Er z z - ((ψ z' : ℂ) • DF z' +
        (ψ z' : ℂ) • Er z' z') = (ψ z : ℂ) • (DF z - DF z') + ((ψ z - ψ z' : ℝ) : ℂ) • DF z' +
        ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z') := by
      rw [Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [hsplit, map_add, map_add]
    calc _ ≤ ‖G'' ((ψ z : ℂ) • (DF z - DF z'))‖ + ‖G'' (((ψ z - ψ z' : ℝ) : ℂ) • DF z')‖ +
          ‖G'' ((ψ z : ℂ) • Er z z - (ψ z' : ℂ) • Er z' z')‖ := norm_add₃_le
      _ ≤ ‖G' (Q (zeroExt p z) (zeroExt p z) - Q (zeroExt p z') (zeroExt p z'))‖ +
          Lψ⁻¹ * ‖z - z'‖ * MDF + c₁ * (η * c₀ * ‖z - z'‖) := by
          gcongr ?_ + ?_ + ?_
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z),
              hGDD]
            exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 z)
          · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hψd z z') (hGDF z') (norm_nonneg _) (by positivity)
          · exact (hG''le _).trans (mul_le_mul_of_nonneg_left (hΦ z z') hc₁0)
      _ ≤ ‖G' (Q (zeroExt p z) (zeroExt p z) - Q (zeroExt p z') (zeroExt p z'))‖ +
          δ * ‖G'' (z - z')‖ := by
          have hcoef : 0 ≤ Lψ⁻¹ * MDF + c₁ * (η * c₀) := by positivity
          have h2 : (Lψ⁻¹ * MDF + c₁ * (η * c₀)) * ‖z - z'‖ ≤
              (Lψ⁻¹ * MDF + c₁ * (η * c₀)) * (c₂ * ‖G'' (z - z')‖) :=
            mul_le_mul_of_nonneg_left (hG''ile _) hcoef
          have h3 : (Lψ⁻¹ * MDF * c₂ + c₁ * c₂ * η * c₀) * ‖G'' (z - z')‖ ≤
              δ * ‖G'' (z - z')‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          nlinarith [h2, h3]

end TransitiveOperators
