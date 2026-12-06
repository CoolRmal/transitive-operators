module

public import TransitiveOperators.SeqSpace.ConstructionStep
public import TransitiveOperators.SeqSpace.HypLemmas
public import TransitiveOperators.SeqSpace.HypStepAux
public import TransitiveOperators.Hypercyclic.Step

/-!
# One step of the sequence-space power recursion (§10 merged into the steps of §7 at `K = {0}`)

The recursion of `SeqSpace/Construction.lean` at `K = {0}`, with the power stage of the draft
merged into the middle of each step, exactly as `Hypercyclic/Step.lean` does for `L^p`. The state
at level `m` is a `SeqPowStage`: a `SeqStage` together with the radius `rreq` that the power
stage of step `m - 1` requests of level `m` (field `SeqPowRecord.lip_le`, a requirement on *later*
steps that the numbers of a `SeqStage` cannot carry, since `SeqStepOut.rmin_eq` fixes `rmin` of
the next stage). One step produces a `SeqPowStepOut`: a `SeqStepOut` at `K = {0}` with `V = 0`
and `r ≤ rreq`, plus the data of the power stage: time `μ`, Taylor degree `deg`, tolerance
`ξ ≤ (1/2)^m`, the estimates `est`, `bnd`, `bnd_ny`, and the request `rreq'` for the next level.

`exists_seqPowStepOut` performs the step; its docstring gives the order of choices. It
combines the leaves of `SeqSpace/HypLemmas.lean` with the relations between a step and its
enlargement in `SeqSpace/HypStepAux.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The state of the sequence-space power recursion at level `m`: a stage of the recursion of
§7 and the radius requested of level `m` by the power stage of step `m - 1`. -/
structure SeqPowStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) extends SeqStage p m where
  /-- the radius requested by the previous power stage -/
  rreq : ℝ
  rreq_pos : 0 < rreq

/-- Level `0`: the stage `SeqStage.zero` and no request. -/
def SeqPowStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : SeqPowStage p 0 :=
  ⟨SeqStage.zero p, 1, one_pos⟩

/-- What step `m` of the sequence-space power recursion produces: a step of §7 at `K = {0}`
with `V = 0` that meets the request `st.rreq`, and the power stage of the step. -/
structure SeqPowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) {m : ℕ} (st : SeqPowStage p m)
    extends SeqStepOut p α ω {0} st.toSeqStage where
  V_eq_zero : V = 0
  r_le_rreq : r ≤ st.rreq
  /-- the time of the power stage -/
  μ : ℕ
  /-- the Taylor degree -/
  deg : ℕ
  /-- the tolerance -/
  ξ : ℝ
  ξ_le : ξ ≤ (1 / 2) ^ m
  tail_le : expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ
  /-- the power estimate on the old level -/
  est : ∀ x : FinLp p (Fin st.d),
    ‖aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m) (S.Jlin x)‖ ≤ ξ * ‖x‖
  /-- the bound of the power returns, in the norm of the level -/
  bnd : ‖aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 (sched m)
  /-- the bound of the power returns, in the auxiliary norm of the level -/
  bnd_ny : ∀ z, ‖nx.G (aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1) z)‖ ≤
    powBound 5 (sched m) * ‖nx.G z‖
  /-- the radius requested of level `m + 1` -/
  rreq' : ℝ
  rreq'_pos : 0 < rreq'
  lip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ

/-- The next state of the sequence-space power recursion. -/
def SeqPowStepOut.next {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {m : ℕ} {st : SeqPowStage p m}
    (o : SeqPowStepOut p α ω st) : SeqPowStage p (m + 1) :=
  ⟨o.nx, o.rreq', o.rreq'_pos⟩

/-- **One step of the sequence-space power recursion** (§10, l. 2134–2229, merged into the step
of §7, l. 716–759, 1258–1289, 1349–1388, at `K = {0}`).

Order of the choices (`d = st.d`, `T = st.T`, `‖·‖_Y = ‖st.G ·‖`, `P = sched m`,
`ξ = (1/2)^m`, `ε = (1/2)^(m+1)`); steps 1–8 of `exists_seqStepOut` are repeated with the
changes indicated.

0. *No middle block*: `L = 3 d + 1` (so `2 d ≤ L`, `3 d ≤ L`), `U = 0`, so the middle action of
   the coupling is `midOp p d 0 = 0` (`midOp_zero`) on `k = 4 L - 2 d ≥ 1` coordinates; the
   middle action of the step is `V = 0` on the `k + N` coordinates of the enlarged middle.
   `res_V` (`res_zero`), `eig` (`eig_zero`) and `poly` (`poly_zero`) are immediate, and every
   request of the stage is met.
1. *Resolvents, modified representatives, radius* (`exists_seqStepNumbers`: steps 1–3 of
   `exists_seqStepOut` without `exists_seqMiddle`): `B`, the family `q` of
   `exists_modFamily_uniform` at `K = {0}`, the radius `r` additionally capped by `st.rreq`
   (`r_le_rreq`), the requests `ρreq'`, `ηreq'`, `Dreq'`, `Areq'` and `mod`.
2. *Coordinates* (`exists_seqPowCoordStep` with `a = α m`, `w = ω m`): `G'`, `S` on
   `ℓ^p(Fin (d + d + k))` and, for every `N`, the enlargement `G'' = G' ⊕ 1`, `S''` on
   `ℓ^p(Fin (d + d + (k + N)))`.
3. *Coupling* (`exists_seqCoupling` for `S`, `U = 0`): `θ = (1/2)^(m+2) min st.rmin r`; a cyclic
   nilpotent `T'` with `‖T' - S.diag T 0 T‖ ≤ θ / 2` in both norms, the lift `Λ` with the margin
   `η_lift = min_N` of the margins of `exists_liftField` (tolerance `ε / 4`), and the range
   conditions. Hence `‖T'‖ ≤ 5` in both norms.
4. *Fields on the unenlarged level*: lifted fields `Q_N` (`exists_liftField`) and new terms
   `Q'_N` (`exists_stepHField`), both with tolerance `ε / 4`, test radius `m + 2`; auxiliary
   bounds `st.Pbd N + ε / 4 + Mq_N` (`Mq_N = 0` for the inactive groups).
5. *Transfer margins* (`exists_seqTransferField` for `Q_N + Q'_N`, `MultField.add`, test radius
   `m + 2`, `δ = ε / 2`): `η_N`, chosen before `N` is known; `η_tr = min_N η_N`.
6. *Power stage* (`exists_seqPowerBlock` for `T'`, `G'`, `P`, with
   `η = min (θ / 2) (min η_tr (ξ / 4 / (lipConst P 6 + 1)))`): `μ` and `N`; then `G''`, `S''` of
   step 2 for this `N`, and `T''` on `ℓ^p(Fin (d + d + (k + N)))` (`d + d + (k + N) =
   (d + d + k) + N`). `inc`, `inc_ny`: `‖T'' - S''.diag T 0 T‖ ≤ η + θ / 2 ≤ θ` in both norms,
   since `S''.diag T 0 T = zeroExt ∘ S.diag T 0 T ∘ zeroExt` and `‖G' (zeroExt z)‖ ≤ ‖G'' z‖`
   (`IsExtOne`, `norm_zeroExt_le`); `‖T''‖ ≤ 5 - (1/2)^(m+1)` in both norms as `θ ≤ (1/2)^m / 4`.
7. *Transferred fields and the next stage*: `Q''_N` from step 5 for `T''`; `nx = st.succ S'' …`
   with `T''`, the fields `Q''_N`, auxiliary bounds `st.Pbd N + ε / 4 + Mq_N + ε / 2`,
   `rmin = min st.rmin r` and the requests of step 1. `approx` and `diff`: the estimates of the
   fields on the unenlarged level (`ε / 4 + ε / 4`) plus the transfer (`ε / 2`), with
   `S''.dmap F = zeroExt ∘ S.dmap F ∘ zeroExt`, `stepH α st S'' N = zeroExt ∘ stepH α st S N ∘
   zeroExt` and `‖G'' (zeroExt y)‖ = ‖G' y‖`; `Pbd_le` from `ε / 4 + ε / 2 ≤ ε`.
8. *The power fields* (`exists_seqPowerFields` with `n = d + d + (k + N)`, `ξ`, `η`): `deg`,
   `tail_le`, `est` (with `S''.Jlin x = zeroExt (S.Jlin x)`, both extensions by zero, and
   `‖S.Jlin x‖ = ‖x‖`), `bnd`, `bnd_ny`; `rreq' = ξ / (lipConst (expPoly (μ i) deg - 1) 6 + 1)`
   and `lip_le`.

The relations of step 6–8 between `S` and `S''` are `SeqStep.sub_diag_enlarge_le`,
`norm_approx_enlarge_le`, `norm_diff_enlarge_le` and `SeqStep.Jlin_enlarge`
(`SeqSpace/HypStepAux.lean`). -/
theorem exists_seqPowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {m : ℕ} (st : SeqPowStage p m) :
    Nonempty (SeqPowStepOut p α ω st) := by
  classical
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have hpos1 : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
  have hK1 : ({0} : Set ℂ) ⊆ Metric.closedBall (-1) 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, zero_add,
      norm_one]
  have h6 : (0 : ℝ) ≤ 5 + 1 := by norm_num
  have hP0 : (sched m).coeff 0 = 0 := sched_coeff_zero m
  have hd1 := st.one_le_d
  /- 1. The resolvent bound, the radius `r` (capped by the request `st.rreq`), the requests of
  the next stage and the modified representatives. -/
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hr_le, hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩ :=
    exists_seqStepNumbers p isCompact_singleton h0 hK1 st.toSeqStage st.rreq_pos
  /- 0. No middle block: `L = 3 d + 1`, `U = 0`. -/
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 3 * st.d + 1 := ⟨_, rfl⟩
  have h : 2 * st.d ≤ L := by omega
  have hL : 3 * st.d ≤ L := by omega
  /- 2. The coordinates and their enlargements. -/
  obtain ⟨G', S, hSJ, hEnl⟩ :=
    exists_seqPowCoordStep p (hα0 m) (hα1 m) (hω m) (k := 4 * L - 2 * st.d) st.G
  have hd'1 : 1 ≤ st.d + st.d + (4 * L - 2 * st.d) := by omega
  /- The lift tolerances of the groups (tolerance `ε / 4`, `ε = (1/2)^(m+1)`). -/
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 1) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ hpos1
  have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
  have hε2 : 0 < ε / 2 := div_pos hε (by norm_num)
  choose ηf hηf hliftf using fun N : Fin (m + 1) =>
    exists_liftField S (hα0 m) (hα1 m) (hω m) st.one_le_d (st.P_field N) (st.P_ny N)
      ((m : ℝ) + 2) hε4
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηf := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact (Finset.lt_inf'_iff _).2 fun N _ => hηf N
  have hηle : ∀ N, η ≤ ηf N := fun N => by
    rw [hηdef]
    exact Finset.inf'_le _ (Finset.mem_univ N)
  /- 3. The coupling, with `U = 0` and the increment `θ / 2`. -/
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨T', hT'nil, hcyc, hinc', hinc_ny', ⟨Λ, hΛ⟩, hfirst, hlast⟩ :=
    exists_seqCoupling p h S hL G' st.isNilpotent_T (U := 0) IsNilpotent.zero (half_pos hθ) hη
  rw [midOp_zero] at hinc' hinc_ny'
  have hC5 : (0 : ℝ) ≤ 5 - (1 / 2) ^ m := by linarith
  have hDle : ‖S.diag st.T 0 st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le
      (by rw [norm_zero]; exact hC5)
  have hT'5 : ‖T'‖ ≤ 5 := by
    have h1 := norm_sub_norm_le T' (S.diag st.T 0 st.T)
    linarith
  have hT'y : ∀ y, ‖G' (T' y)‖ ≤ 5 * ‖G' y‖ := by
    intro y
    have h1 : ‖G' (S.diag st.T 0 st.T y)‖ ≤ (5 - (1 / 2) ^ m) * ‖G' y‖ :=
      S.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le (by rw [norm_zero]; exact hC5) y
    have h3 : G' (T' y) = G' (S.diag st.T 0 st.T y) + G' ((T' - S.diag st.T 0 st.T) y) := by
      rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G' (S.diag st.T 0 st.T y)‖ + ‖G' ((T' - S.diag st.T 0 st.T) y)‖ :=
          norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G' y‖ + θ / 2 * ‖G' y‖ := add_le_add h1 (hinc_ny' y)
      _ = (5 - (1 / 2) ^ m + θ / 2) * ‖G' y‖ := by ring
      _ ≤ 5 * ‖G' y‖ := by
        gcongr
        linarith
  /- 4. The lifted fields and the new terms on the unenlarged level (tolerance `ε / 4`). -/
  choose Q hQ hQbd hQapp hQdiff using fun N : Fin (m + 1) =>
    hliftf N T' Λ fun f g hf hg => ⟨(hΛ f g hf hg).1, (hΛ f g hf hg).2.trans
      (mul_le_mul_of_nonneg_right (hηle N) (by positivity))⟩
  choose Q' Mq hQ' hQ'bd hMq hQ'app hQ'diff using fun N : Fin (m + 1) =>
    exists_stepHField st.toSeqStage S α (hα0 m) (hα1 m) (hω m) hT'nil hcyc hfirst hlast N
      ((m : ℝ) + 2) hε4
  have hPny : ∀ N z y, ‖G' ((Q N z + Q' N z) y)‖ ≤ (st.Pbd N + ε / 4 + Mq N) * ‖G' y‖ := by
    intro N z y
    rw [add_apply, map_add]
    calc ‖G' (Q N z y) + G' (Q' N z y)‖ ≤ ‖G' (Q N z y)‖ + ‖G' (Q' N z y)‖ := norm_add_le _ _
      _ ≤ (st.Pbd N + ε / 4) * ‖G' y‖ + Mq N * ‖G' y‖ := add_le_add (hQbd N z y) (hQ'bd N z y)
      _ = (st.Pbd N + ε / 4 + Mq N) * ‖G' y‖ := by ring
  /- 5. The transfer margins (tolerance `ε / 2`), before the number of new coordinates is
  known. -/
  choose ηt hηt htrans using fun N : Fin (m + 1) =>
    exists_seqTransferField hd'1 G' ((hQ N).add (hQ' N)) (hPny N) ((m : ℝ) + 2) hε2
  obtain ⟨ηtr, hηtrdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηt := ⟨_, rfl⟩
  have hηtr : 0 < ηtr := by
    rw [hηtrdef]
    exact (Finset.lt_inf'_iff _).2 fun N _ => hηt N
  have hηtrle : ∀ N, ηtr ≤ ηt N := fun N => by
    rw [hηtrdef]
    exact Finset.inf'_le _ (Finset.mem_univ N)
  /- 6. The power stage: `μ` and the number `Nc` of new coordinates, then the enlargement
  `S''` and the nilpotent `T''` on `ℓ^p(Fin (d + d + (k + Nc)))`. -/
  obtain ⟨ξ, hξdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ m := ⟨_, rfl⟩
  have hξ : 0 < ξ := hξdef ▸ hhalf
  have hξ1 : ξ ≤ 1 := hξdef ▸ hhalf1
  have hlipP := lipConst_nonneg (sched m) h6
  obtain ⟨ηp, hηpdef⟩ : ∃ x : ℝ,
      x = min (θ / 2) (min ηtr (ξ / 4 / (lipConst (sched m) (5 + 1) + 1))) := ⟨_, rfl⟩
  have hηp : 0 < ηp := by
    rw [hηpdef]
    exact lt_min (half_pos hθ) (lt_min hηtr (div_pos (div_pos hξ (by norm_num)) (by linarith)))
  have hηp1 : ηp ≤ θ / 2 := by
    rw [hηpdef]
    exact min_le_left _ _
  have hηp2 : ηp ≤ ηtr := by
    rw [hηpdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hηp3 : (lipConst (sched m) (5 + 1) + 1) * ηp ≤ ξ / 4 := by
    have h1 : ηp ≤ ξ / 4 / (lipConst (sched m) (5 + 1) + 1) := by
      rw [hηpdef]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  obtain ⟨μ, Nc, hpow⟩ := exists_seqPowerBlock p G' hT'nil hT'5 hT'y (sched m) hP0 hηp
  obtain ⟨G'', S'', hS''J, hext, hfst, hlst, htri⟩ := hEnl Nc
  have hdn : st.d + st.d + (4 * L - 2 * st.d) ≤ st.d + st.d + (4 * L - 2 * st.d + Nc) := by
    omega
  obtain ⟨T'', hT''nil, hnear, hnear_ny, hE1, hE2, hE2y⟩ :=
    hpow (st.d + st.d + (4 * L - 2 * st.d + Nc)) (by omega) G'' hext
  have hinc2 := SeqStep.sub_diag_enlarge_le hext hdn hfst hlst htri hinc' hinc_ny' hnear hnear_ny
  have hηθ : ηp + θ / 2 ≤ θ := by linarith
  have hinc : ‖T'' - S''.diag st.T 0 st.T‖ ≤ θ :=
    ContinuousLinearMap.opNorm_le_bound _ hθ.le fun z =>
      (hinc2 z).1.trans (mul_le_mul_of_nonneg_right hηθ (norm_nonneg _))
  have hinc_ny : ∀ z, ‖G'' ((T'' - S''.diag st.T 0 st.T) z)‖ ≤ θ * ‖G'' z‖ := fun z =>
    (hinc2 z).2.trans (mul_le_mul_of_nonneg_right hηθ (norm_nonneg _))
  have hD''le : ‖S''.diag st.T 0 st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S''.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le
      (by rw [norm_zero]; exact hC5)
  have hT''norm : ‖T''‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 := norm_sub_norm_le T'' (S''.diag st.T 0 st.T)
    rw [hpow1]
    linarith
  have hT''ny : ∀ z, ‖G'' (T'' z)‖ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G'' z‖ := by
    intro z
    have h1 : ‖G'' (S''.diag st.T 0 st.T z)‖ ≤ (5 - (1 / 2) ^ m) * ‖G'' z‖ :=
      S''.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le (by rw [norm_zero]; exact hC5) z
    have h3 : G'' (T'' z) = G'' (S''.diag st.T 0 st.T z) +
        G'' ((T'' - S''.diag st.T 0 st.T) z) := by
      rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G'' (S''.diag st.T 0 st.T z)‖ + ‖G'' ((T'' - S''.diag st.T 0 st.T) z)‖ :=
          norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G'' z‖ + θ * ‖G'' z‖ := add_le_add h1 (hinc_ny z)
      _ = (5 - (1 / 2) ^ m + θ) * ‖G'' z‖ := by ring
      _ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G'' z‖ := by
        gcongr
        rw [hpow1]
        linarith
  /- 7. The transferred fields and the next stage. -/
  choose Q'' hQ'' hQ''bd hQ''app hQ''diff using fun N : Fin (m + 1) =>
    htrans N (st.d + st.d + (4 * L - 2 * st.d + Nc)) hdn G'' T'' hext fun z =>
      (hnear z).trans (mul_le_mul_of_nonneg_right (hηp2.trans (hηtrle N)) (norm_nonneg _))
  have happrox : ∀ (N : Fin (m + 1)) (z : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc)))),
      ‖z‖ ≤ (m : ℝ) + 2 →
      ‖Q'' N z z - S''.dmap (fun y => st.P N y y) z - stepH α st.toSeqStage S'' N z‖ ≤
        (1 / 2) ^ (m + 1) := by
    intro N z hz
    rw [SeqStep.dmap_enlarge hfst hlst htri, stepH_enlarge α st.toSeqStage hfst htri]
    refine (norm_approx_enlarge_le (hQapp N) (hQ'app N) (hQ''app N) z hz).trans_eq ?_
    rw [hεdef]
    ring
  have hdiff : ∀ (N : Fin (m + 1)) (z z' : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc)))),
      ‖G'' (Q'' N z z - Q'' N z' z')‖ ≤
        ‖G'' (S''.dmap (fun y => st.P N y y) z - S''.dmap (fun y => st.P N y y) z')‖ +
          ‖G'' (stepH α st.toSeqStage S'' N z - stepH α st.toSeqStage S'' N z')‖ +
            (1 / 2) ^ (m + 1) * ‖G'' (z - z')‖ := by
    intro N z z'
    rw [SeqStep.dmap_enlarge hfst hlst htri, SeqStep.dmap_enlarge hfst hlst htri,
      stepH_enlarge α st.toSeqStage hfst htri, stepH_enlarge α st.toSeqStage hfst htri]
    refine (norm_diff_enlarge_le hext hdn hε4.le hε4.le (hQdiff N) (hQ'diff N) (hQ''diff N)
      z z').trans_eq ?_
    rw [hεdef]
    ring
  have hd'' : 1 ≤ st.d + st.d + (4 * L - 2 * st.d + Nc) := by omega
  let nx : SeqStage p (m + 1) := st.toSeqStage.succ S'' (hα1 m) hd'' hT''nil hT''norm hT''ny
    Q'' hQ'' (fun N => st.Pbd N + ε / 4 + Mq N + ε / 2) hQ''bd (min st.rmin r)
    (lt_min st.rmin_pos hr) ((min_le_left _ _).trans st.rmin_le_one)
    ρreq' hρreq' ηreq' hηreq' Dreq' Areq'
  have hnxP : ∀ N z y, nx.P N.castSucc z y = Q'' N z y := fun N z y => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
    rfl
  have hnxPbd : ∀ N, nx.Pbd N.castSucc = st.Pbd N + ε / 4 + Mq N + ε / 2 := fun N => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
  /- 8. The power fields and the request for the next level. -/
  have hT''6 : ‖T''‖ ≤ 5 + 1 := by linarith
  have hT''y6 : ∀ z, ‖G'' (T'' z)‖ ≤ (5 + 1) * ‖G'' z‖ := fun z =>
    (hT''ny z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨deg, htail, hest, hbnd, hbnd_ny⟩ := exists_seqPowerFields hdn (sched m) hP0 μ hξ hξ1
    hηp.le hηp3 hT'5 hT''6 hT''y6 hnear hE1 hE2 hE2y
  have hest' : ∀ x : FinLp p (Fin st.d),
      ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m) (S''.Jlin x)‖ ≤
        ξ * ‖x‖ := by
    intro x
    rw [SeqStep.Jlin_enlarge htri x]
    refine (hest (S.Jlin x)).trans_eq ?_
    rw [hSJ x, norm_zeroExt p (show st.d ≤ st.d + st.d + (4 * L - 2 * st.d) by omega)]
  obtain ⟨rreq', hrreq'def⟩ : ∃ x : ℝ, x = ξ /
      (lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) + 1) := ⟨_, rfl⟩
  have hlipE := lipConst_nonneg (expPoly ((μ : ℂ) * Complex.I) deg - 1) h6
  have hrreq' : 0 < rreq' := by
    rw [hrreq'def]
    exact div_pos hξ (by linarith)
  have hlip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ := by
    rw [hrreq'def]
    generalize lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) = x at hlipE ⊢
    calc x * (ξ / (x + 1)) = ξ * (x / (x + 1)) := by ring
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hξ.le
      _ = ξ := mul_one ξ
  exact ⟨{
    nx := nx
    k := 4 * L - 2 * st.d + Nc
    S := S''
    S_J := hS''J
    d_lt := by
      show st.d < st.d + st.d + (4 * L - 2 * st.d + Nc)
      omega
    V := 0
    θ := θ
    r := r
    B := B
    norm_V_le := by rw [norm_zero]; norm_num
    inc := hinc
    inc_ny := hinc_ny
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := fun _ _ _ hw => res_zero p hw
    eig := eig_zero p (⟨0, by omega⟩ : Fin (4 * L - 2 * st.d + Nc)) m
    dense_succ := fun n i => by
      simp only [nx, SeqStage.succ, SeqStage.succDense, Fin.lastCases_castSucc]
      rfl
    tgt_succ := fun N => by
      simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
      rfl
    rd_succ := fun N z => by
      simp only [nx, SeqStage.succ, SeqStage.succRd, Fin.lastCases_castSucc]
      rfl
    approx := fun N z hz => by
      rw [hnxP]
      exact happrox N z hz
    diff := fun N z z' => by
      rw [hnxP, hnxP]
      exact hdiff N z z'
    Pbd_le := fun N hN => by
      rw [hnxPbd, hMq N (by omega), ← hεdef]
      linarith
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := fun q hq0 _ _ => poly_zero p hρreq'.le hηreq'.le q hq0
    mod := hmod
    V_eq_zero := rfl
    r_le_rreq := hr_le
    μ := μ
    deg := deg
    ξ := ξ
    ξ_le := hξdef.le
    tail_le := htail
    est := hest'
    bnd := hbnd
    bnd_ny := hbnd_ny
    rreq' := rreq'
    rreq'_pos := hrreq'
    lip_le := hlip_le }⟩

end TransitiveOperators
