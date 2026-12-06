module

public import TransitiveOperators.SeqSpace.StepLemmas
public import TransitiveOperators.SeqSpace.RecordDef
public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Matrix.Lemma2ARange
public import TransitiveOperators.SeqSpace.StepMiddle

/-!
# One step of the sequence-space recursion

The state of the recursion at level `m` (`SeqStage p m`) is level `m` of the tower in
difference coordinates, `ℓ^p(Fin d)` with the auxiliary norm `‖G ·‖`, a nilpotent `T` bounded
by `5 - (1/2)^m` in both norms, and the group data of all groups `N ≤ m` *pushed to level `m`*:

* `dense n` (`n ≤ m`): the dense sequence chosen at level `n`, pushed by `J^{m-n}`;
* `tgt N`: the target `J^{m-N} b N` of group `N`, where `b N` is the scheduled point
  `dense (seqSched N).1 (seqSched N).2` of level `N` (`seqSched` hits every pair infinitely often);
* `rd N`: the reading `z ↦ ‖V z‖_Y` of group `N` (`V` = the last slot taken `m - N` times);
* `P N`: the multiplier field of group `N` (`F N (m - N) z = P N z z`), with an auxiliary
  bound `Pbd N`; the new group `m` has `P m = 0`;

and, as in `Spectrum/ConstructionStep.lean`, `rmin = min (1, r i : i < m)` and the requests
`ρreq`, `ηreq`, `Dreq`, `Areq` on all later middle blocks. The record of
`SeqSpace/RecordDef.lean` is indexed by `(N, K)` with level `N + K`; the stages are indexed by
the level with the groups in `Fin (m + 1)`, and `SeqSpace/Construction.lean` converts.

`exists_seqStepOut` performs step `m`; `SeqStepOut` records what the record needs from it.
`SeqStage.succ` assembles the next stage and `exists_stepHField` realizes the new terms; the
middle block (`exists_seqMiddle`) and the coupling (`exists_seqCoupling`) are in
`SeqSpace/StepMiddle.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The schedule of targets: the target of group `N` is point `(seqSched N).2` of the dense
sequence of level `(seqSched N).1 ≤ N`. -/
def seqSched (N : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair N).1

theorem seqSched_fst_le (N : ℕ) : (seqSched N).1 ≤ N :=
  (Nat.unpair_left_le _).trans (Nat.unpair_left_le _)

/-- Every pair is scheduled at infinitely many levels (`N = pair (pair n i) j`). -/
theorem frequently_seqSched_eq (n i : ℕ) : ∃ᶠ N in atTop, seqSched N = (n, i) := by
  refine frequently_atTop.2 fun a => ⟨Nat.pair (Nat.pair n i) a, Nat.right_le_pair _ _, ?_⟩
  simp [seqSched, Nat.unpair_pair]

/-- The state of the sequence-space recursion at level `m`. -/
structure SeqStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) where
  /-- the number of coordinates of level `m` -/
  d : ℕ
  one_le_d : 1 ≤ d
  /-- the auxiliary coordinates: `‖z‖_Y = ‖G z‖` -/
  G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)
  /-- the nilpotent of level `m` -/
  T : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)
  isNilpotent_T : IsNilpotent T
  norm_T_le : ‖T‖ ≤ 5 - (1 / 2) ^ m
  ny_T_le : ∀ z, ‖G (T z)‖ ≤ (5 - (1 / 2) ^ m) * ‖G z‖
  /-- the dense sequences of the levels `n ≤ m`, pushed to level `m` -/
  dense : Fin (m + 1) → ℕ → FinLp p (Fin d)
  dense_last : DenseRange (dense (Fin.last m))
  /-- the targets of the groups `N ≤ m`, pushed to level `m` -/
  tgt : Fin (m + 1) → FinLp p (Fin d)
  tgt_last : tgt (Fin.last m) =
    dense ⟨(seqSched m).1, Nat.lt_succ_of_le (seqSched_fst_le m)⟩ (seqSched m).2
  /-- the readings of the groups `N ≤ m` -/
  rd : Fin (m + 1) → FinLp p (Fin d) → ℝ
  rd_last : rd (Fin.last m) = fun z => ‖G z‖
  rd_lip : ∀ N, ∃ C : ℝ, ∀ u u', |rd N u - rd N u'| ≤ C * ‖G (u - u')‖
  rd_zero : ∀ N, rd N 0 = 0
  /-- the multiplier fields of the groups `N ≤ m` -/
  P : Fin (m + 1) → FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))
  P_last : P (Fin.last m) = fun _ => 0
  P_field : ∀ N, MultField T (P N)
  /-- auxiliary bounds of the multiplier fields -/
  Pbd : Fin (m + 1) → ℝ
  P_ny : ∀ N z y, ‖G (P N z y)‖ ≤ Pbd N * ‖G y‖
  Pbd_last : Pbd (Fin.last m) = 0
  /-- `min (1, r i : i < m)` -/
  rmin : ℝ
  rmin_pos : 0 < rmin
  rmin_le_one : rmin ≤ 1
  /-- the requests of the earlier steps on all later middle blocks -/
  ρreq : ℝ
  ρreq_pos : 0 < ρreq
  ηreq : ℝ
  ηreq_pos : 0 < ηreq
  Dreq : ℕ
  Areq : ℝ

/-- Level `0`: one coordinate, `G = 1`, `T = 0`, no groups but the empty group `0`. -/
def SeqStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : SeqStage p 0 where
  d := 1
  one_le_d := le_rfl
  G := ContinuousLinearEquiv.refl ℂ _
  T := 0
  isNilpotent_T := IsNilpotent.zero
  norm_T_le := by rw [norm_zero]; norm_num
  ny_T_le z := by simp
  dense _ := TopologicalSpace.denseSeq (FinLp p (Fin 1))
  dense_last := TopologicalSpace.denseRange_denseSeq _
  tgt _ := TopologicalSpace.denseSeq (FinLp p (Fin 1)) (seqSched 0).2
  tgt_last := rfl
  rd _ z := ‖(ContinuousLinearEquiv.refl ℂ (FinLp p (Fin 1))) z‖
  rd_last := rfl
  rd_lip _ := ⟨1, fun u u' => by simpa using abs_norm_sub_norm_le u u'⟩
  rd_zero _ := by simp
  P _ _ := 0
  P_last := rfl
  P_field _ := MultField.zero _
  Pbd _ := 0
  P_ny _ _ _ := by simp
  Pbd_last := rfl
  rmin := 1
  rmin_pos := one_pos
  rmin_le_one := le_rfl
  ρreq := 1
  ρreq_pos := one_pos
  ηreq := 1
  ηreq_pos := one_pos
  Dreq := 0
  Areq := 0

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The new term of group `N` at step `m` ((ispseq-H), l. 527–531): `λ φ(rd(u)) (0, 0, b)` on
the active steps `m ≤ 2 N`, `0` after; `λ = lamW α N m`, `u` the first slot of the input. -/
def stepH (α : ℕ → ℝ) {m : ℕ} (st : SeqStage p m) {a w : ℝ} {k d' : ℕ}
    {ny' : FinLp p (Fin d') → ℝ}
    (S : SeqStep p a w (FinLp p (Fin st.d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖st.G z‖) ny')
    (N : Fin (m + 1)) (z : FinLp p (Fin d')) : FinLp p (Fin d') :=
  if m ≤ 2 * (N : ℕ) then
    ((lamW α N m * cutoff (st.rd N (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 (st.tgt N)
  else 0

/-- What step `m` produces from the stage `st`: the next stage, the coordinate step `S`, the
middle action `V` and the numbers of the record, with their properties. -/
structure SeqStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (K : Set ℂ) {m : ℕ}
    (st : SeqStage p m) where
  /-- the stage at level `m + 1` -/
  nx : SeqStage p (m + 1)
  /-- the size of the middle -/
  k : ℕ
  /-- the coordinate step from level `m` to level `m + 1` -/
  S : SeqStep p (α m) (ω m) (FinLp p (Fin st.d)) (FinLp p (Fin k)) (FinLp p (Fin nx.d))
    (fun z => ‖st.G z‖) (fun z => ‖nx.G z‖)
  S_J : ∀ x, S.Jlin x = zeroExt p x
  d_lt : st.d < nx.d
  /-- the middle action `V m` -/
  V : FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)
  /-- the increment `θ (m + 1)` -/
  θ : ℝ
  /-- the radius `r m` -/
  r : ℝ
  /-- the resolvent bound `B m` -/
  B : ℝ
  norm_V_le : ‖V‖ ≤ 5
  inc : ‖nx.T - S.diag st.T V st.T‖ ≤ θ
  inc_ny : ∀ z, ‖nx.G ((nx.T - S.diag st.T V st.T) z)‖ ≤ θ * ‖nx.G z‖
  θ_le : θ ≤ (1 / 2) ^ (m + 2) * min st.rmin r
  r_pos : 0 < r
  rmin_eq : nx.rmin = min st.rmin r
  res_t : ∀ w ∈ resolventZone K m,
    IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T)‖ ≤ B ∧
      ∀ z, ‖st.G (Ring.inverse
        (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) z)‖ ≤
        B * ‖st.G z‖
  two_mul_le_B : 2 * ((m : ℝ) + 1) ≤ B
  r_mul_B_lt : r * B < 1
  res_V : ∀ j ≤ m, ∀ w ∈ resolventZone K j,
    IsUnit (algebraMap ℂ (FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)) w - V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)) w - V)‖ ≤
        2 * ((j : ℝ) + 1)
  eig : ∀ μ ∈ K, ∃ c : FinLp p (Fin k), ‖c‖ = 1 ∧ ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
  dense_succ : ∀ n i, nx.dense n.castSucc i = S.Jlin (st.dense n i)
  tgt_succ : ∀ N, nx.tgt N.castSucc = S.Jlin (st.tgt N)
  rd_succ : ∀ N z, nx.rd N.castSucc z = st.rd N (S.lst z)
  /-- (ispseq-rec) for every group, on the test ball of level `m + 1` -/
  approx : ∀ N (z : FinLp p (Fin nx.d)), ‖z‖ ≤ (m : ℝ) + 2 →
    ‖nx.P N.castSucc z z - S.dmap (fun y => st.P N y y) z - stepH α st S N z‖ ≤
      (1 / 2) ^ (m + 1)
  /-- (ispseq-diff) for every group -/
  diff : ∀ N (z z' : FinLp p (Fin nx.d)),
    ‖nx.G (nx.P N.castSucc z z - nx.P N.castSucc z' z')‖ ≤
      ‖nx.G (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
        ‖nx.G (stepH α st S N z - stepH α st S N z')‖ + (1 / 2) ^ (m + 1) * ‖nx.G (z - z')‖
  /-- after the active steps the auxiliary bound grows by at most `(1/2)^(m+1)` -/
  Pbd_le : ∀ N : Fin (m + 1), 2 * (N : ℕ) < m → nx.Pbd N.castSucc ≤ st.Pbd N + (1 / 2) ^ (m + 1)
  ρreq_le : nx.ρreq ≤ st.ρreq
  ηreq_le : nx.ηreq ≤ st.ηreq
  Dreq_le : st.Dreq ≤ nx.Dreq
  Areq_le : st.Areq ≤ nx.Areq
  /-- the requests are met by this middle block -/
  poly : ∀ q : ℂ[X], q.coeff 0 = 0 → q.natDegree < nx.Dreq → coeffSum q ≤ nx.Areq →
    ∀ s : ℝ, (∀ z, Metric.infDist z K ≤ nx.ρreq → ‖q.eval z‖ ≤ s) →
      ‖aeval V q‖ ≤ 2 * s + nx.ηreq
  /-- modified representatives of the multipliers on the test ball of level `m`: they meet
  the requests of the next stage -/
  mod : ∀ N (z : FinLp p (Fin st.d)), ‖z‖ ≤ (m : ℝ) + 1 →
    ∃ (n : ℕ) (a : Fin n → ℂ) (q : Fin n → ℂ[X]) (δ : ℝ),
      aeval st.T (∑ i, a i • q i) = st.P N z ∧
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
      (∑ i, ‖a i‖) * (2 * δ + nx.ηreq) ≤ 1 ∧
      ∀ i, (q i).coeff 0 = 0 ∧ (q i).natDegree < nx.Dreq ∧ coeffSum (q i) ≤ nx.Areq ∧
        ∀ w, Metric.infDist w K ≤ nx.ρreq → ‖(q i).eval w‖ ≤ δ

/-! ### The next stage and the new terms -/

section succ

variable {m : ℕ} (st : SeqStage p m) {a w : ℝ} {k d' : ℕ}
  {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}
  (S : SeqStep p a w (FinLp p (Fin st.d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
    (fun z => ‖st.G z‖) (fun z => ‖G' z‖))

/-- The dense sequences of the next stage: those of the old levels pushed by `S`, and
`denseSeq` for the new level. -/
def SeqStage.succDense : Fin (m + 1 + 1) → ℕ → FinLp p (Fin d') := fun n =>
  Fin.lastCases (motive := fun _ => ℕ → FinLp p (Fin d'))
    (TopologicalSpace.denseSeq (FinLp p (Fin d'))) (fun n i => S.Jlin (st.dense n i)) n

/-- The readings of the next stage: those of the old groups, read on the last slot, and
`‖G' ·‖` for the new group. -/
def SeqStage.succRd : Fin (m + 1 + 1) → FinLp p (Fin d') → ℝ := fun N =>
  Fin.lastCases (motive := fun _ => FinLp p (Fin d') → ℝ) (fun z => ‖G' z‖)
    (fun N z => st.rd N (S.lst z)) N

/-- The readings of the next stage are Lipschitz in the auxiliary norm, since
`(1 - a)^{1/p} ‖lst z‖_Y ≤ ‖z‖_Y`. -/
theorem SeqStage.succRd_lip (ha1 : a < 1) (N : Fin (m + 1 + 1)) :
    ∃ C : ℝ, ∀ u u', |st.succRd S N u - st.succRd S N u'| ≤ C * ‖G' (u - u')‖ := by
  cases N using Fin.lastCases with
  | last =>
    refine ⟨1, fun u u' => ?_⟩
    simp only [SeqStage.succRd, Fin.lastCases_last, one_mul, map_sub]
    exact abs_norm_sub_norm_le _ _
  | cast N =>
    obtain ⟨C, hC⟩ := st.rd_lip N
    have hpw : 0 < pw p (1 - a) := pw_pos p (by linarith)
    refine ⟨max C 0 / pw p (1 - a), fun u u' => ?_⟩
    simp only [SeqStage.succRd, Fin.lastCases_castSucc]
    have h1 := S.pw_mul_ny_lst_le_of_ny (u - u')
    beta_reduce at h1
    rw [S.lst_sub] at h1
    have h2 : ‖st.G (S.lst u - S.lst u')‖ ≤ ‖G' (u - u')‖ / pw p (1 - a) := by
      rw [le_div_iff₀ hpw]
      linarith
    calc |st.rd N (S.lst u) - st.rd N (S.lst u')| ≤ C * ‖st.G (S.lst u - S.lst u')‖ := hC _ _
      _ ≤ max C 0 * ‖st.G (S.lst u - S.lst u')‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * (‖G' (u - u')‖ / pw p (1 - a)) :=
        mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max C 0 / pw p (1 - a) * ‖G' (u - u')‖ := by ring

/-- The next stage (step 9 of `exists_seqStepOut`), from the new level `d'` with auxiliary
coordinates `G'`, the new nilpotent `T'`, the fields `Q N` of the old groups with their
auxiliary bounds `Qbd N`, the new `rmin` and the new requests. The new group `m + 1` gets
`denseSeq`, its scheduled target, the reading `‖G' ·‖` and the field `0`. -/
def SeqStage.succ (ha1 : a < 1) (hd' : 1 ≤ d') {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    (hT' : IsNilpotent T') (hT'norm : ‖T'‖ ≤ 5 - (1 / 2) ^ (m + 1))
    (hT'ny : ∀ z, ‖G' (T' z)‖ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G' z‖)
    (Q : Fin (m + 1) → FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')))
    (hQ : ∀ N, MultField T' (Q N)) (Qbd : Fin (m + 1) → ℝ)
    (hQbd : ∀ N z y, ‖G' (Q N z y)‖ ≤ Qbd N * ‖G' y‖) (rmin : ℝ) (hrmin : 0 < rmin)
    (hrmin1 : rmin ≤ 1) (ρreq : ℝ) (hρreq : 0 < ρreq) (ηreq : ℝ) (hηreq : 0 < ηreq)
    (Dreq : ℕ) (Areq : ℝ) : SeqStage p (m + 1) where
  d := d'
  one_le_d := hd'
  G := G'
  T := T'
  isNilpotent_T := hT'
  norm_T_le := hT'norm
  ny_T_le := hT'ny
  dense := st.succDense S
  dense_last := by
    simp only [SeqStage.succDense, Fin.lastCases_last]
    exact TopologicalSpace.denseRange_denseSeq _
  tgt N := Fin.lastCases (motive := fun _ => FinLp p (Fin d'))
    (st.succDense S ⟨(seqSched (m + 1)).1, Nat.lt_succ_of_le (seqSched_fst_le (m + 1))⟩
      (seqSched (m + 1)).2) (fun N => S.Jlin (st.tgt N)) N
  tgt_last := by simp only [Fin.lastCases_last]
  rd := st.succRd S
  rd_last := by simp only [SeqStage.succRd, Fin.lastCases_last]
  rd_lip := st.succRd_lip S ha1
  rd_zero N := by
    cases N using Fin.lastCases with
    | last => simp [SeqStage.succRd]
    | cast N => simp only [SeqStage.succRd, Fin.lastCases_castSucc, S.lst_zero, st.rd_zero]
  P N := Fin.lastCases
    (motive := fun _ => FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')))
    (fun _ => 0) Q N
  P_last := by simp only [Fin.lastCases_last]
  P_field N := by
    cases N using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact MultField.zero T'
    | cast N =>
      simp only [Fin.lastCases_castSucc]
      exact hQ N
  Pbd N := Fin.lastCases (motive := fun _ => ℝ) 0 Qbd N
  P_ny N z y := by
    cases N using Fin.lastCases with
    | last => simp
    | cast N =>
      simp only [Fin.lastCases_castSucc]
      exact hQbd N z y
  Pbd_last := by simp only [Fin.lastCases_last]
  rmin := rmin
  rmin_pos := hrmin
  rmin_le_one := hrmin1
  ρreq := ρreq
  ρreq_pos := hρreq
  ηreq := ηreq
  ηreq_pos := hηreq
  Dreq := Dreq
  Areq := Areq

/-- The new term of a group (step 8 of `exists_seqStepOut`): `exists_newField` on the active
steps `m ≤ 2 N`, `0` after. -/
theorem exists_stepHField (α : ℕ → ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w)
    {t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')} (ht' : IsNilpotent t')
    (hcyc : ∃ e, Submodule.span ℂ (Set.range fun j : ℕ => (t' ^ j) e) = ⊤)
    (hfirst : ∀ z, S.fst z ≠ 0 →
      z ∉ LinearMap.range ((t' ^ (4 * st.d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    (hlast : ∀ v, S.tri 0 0 v ∈
      LinearMap.range ((t' ^ (8 * st.d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    (N : Fin (m + 1)) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))) (Mq : ℝ),
      MultField t' Q ∧ (∀ z y, ‖G' (Q z y)‖ ≤ Mq * ‖G' y‖) ∧ (¬ m ≤ 2 * (N : ℕ) → Mq = 0) ∧
      (∀ z, ‖z‖ ≤ ρ → ‖Q z z - stepH α st S N z‖ ≤ ε) ∧
      ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
        ‖G' (stepH α st S N z - stepH α st S N z')‖ + ε * ‖G' (z - z')‖ := by
  by_cases hN : m ≤ 2 * (N : ℕ)
  · obtain ⟨C, hC⟩ := st.rd_lip N
    obtain ⟨Q, hQ, ⟨Mq, hMq⟩, happ, hdiff⟩ := exists_newField S ha0 ha1 hw st.one_le_d ht'
      hcyc hfirst hlast hC (st.rd_zero N) (lamW α N m) (st.tgt N) ρ hε
    have hH : ∀ z, stepH α st S N z =
        ((lamW α N m * cutoff (st.rd N (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 (st.tgt N) :=
      fun z => by rw [stepH, ite_eq_left hN]
    refine ⟨Q, Mq, hQ, hMq, fun h => absurd hN h, fun z hz => ?_, fun z z' => ?_⟩
    · rw [hH]
      exact happ z hz
    · rw [hH, hH]
      exact hdiff z z'
  · have hH : ∀ z, stepH α st S N z = 0 := fun z => by rw [stepH, ite_eq_right hN]
    refine ⟨fun _ => 0, 0, MultField.zero t', fun z y => by simp, fun _ => rfl,
      fun z _ => by simp [hH, hε.le], fun z z' => ?_⟩
    simp only [hH, sub_self, map_zero, norm_zero, zero_apply, zero_add]
    exact mul_nonneg hε.le (norm_nonneg _)

end succ

/-- **One step of the sequence-space recursion** (l. 716–759, 1258–1289, 1349–1388).

Order of the choices (`d = st.d`, `T = st.T`, `‖·‖_Y = ‖st.G ·‖`):

1. *Resolvents* (`exists_resolventBound`): `B ≥ 2 (m + 1)` bounding `(w - T)⁻¹` on the zone
   `m` in both norms.
2. *Modified representatives* (`exists_modFamily_uniform` for `T`): its constant `C`; the
   bound `Pmax` of all `‖P N z‖` (each `P N` is Lipschitz with bounded support); `A = C Pmax`,
   `δ = 1 / (4 (A + 1))`, the family `q` and radius `ρ'` for `δ`;
   `r = min ((1/2)^m / 2 / (A Λ + 1)) (1 / (2 B))` with `Λ = ∑ lipConst (q i) 6`. This gives
   `mod` (with `P N z = f(T)`, `f(0) = 0`, by `MultField.mem`).
3. *Middle block* (`exists_seqMiddle`): the requests `ρreq' = min st.ρreq ρ'`,
   `ηreq' = min st.ηreq (1/(2(A+1)))`, degree and coefficient bounds covering `q`;
   `exists_pathNilpotent` (any `p`, also `∞`) with
   `κ = 1/(m+1)`, `ρ, η` below the requests and `1/(m+1)`, `1/(8(m+1))`, and `L ≥ 3 d + 1`,
   giving `U` on `Fin L`. The middle has `k = 4 L - 2 d` coordinates: the coordinates of
   `Fin 4 × Fin L` outside the two slots of `lemma2A_range`; `V` is `U` on lists `1` and `3`
   and `0` on the remaining coordinates of lists `0` and `2` (`midOp`). This gives
   `norm_V_le`, `res_V`, `eig`, `poly`, exactly as in `exists_stepOut`.
4. *Coordinates* (`exists_seqCoordStep` with `a = α m`, `w = ω m`): `G'` and `S` on
   `ℓ^p(Fin (d + d + k))`, `J` = extension by zero (`S_J`, `d_lt` as `d ≥ 1`). The change `Ψ`
   from slot coordinates `Fin 4 × Fin L` (`u` at `slotFirst`, `v` at `slotLast`, `c` on the
   rest) to the difference coordinates of `S` is a fixed isomorphism; it carries
   `slotBlocks T U U` to `S.diag T V T` and `slotTarget A B` to `S.diag A 0 B`.
5. *Lift tolerances*: for every group `N ≤ m`, `exists_liftField S (st.P_field N) (st.P_ny N)`
   with test radius `m + 2` and tolerance `(1/2)^(m+1) / 2` gives `η_N`; `η = min η_N`.
6. *Coupling* (`exists_seqCoupling`): `lemma2A_range` with `t` = the matrix of `T`,
   `V₁ = V₂ = U`, `θ` divided by `1 + ‖Ψ‖ ‖Ψ⁻¹‖ (1 + ‖G'‖ ‖G'⁻¹‖)` and `η` divided by
   `1 + ‖Ψ‖ ‖Ψ⁻¹‖`, where `θ = (1/2)^(m+2) min st.rmin r`. Then
   `nx.T = Ψ S Ψ⁻¹` is cyclic nilpotent with `inc`, `inc_ny`, `norm_T_le`, `ny_T_le` (via
   `‖S.diag T V T‖ ≤ max (‖T‖, ‖T‖_Y, ‖V‖)` and the Y-bound `max (‖T‖_Y, ‖V‖)`); the linear
   lift `Λ` becomes a lift into `I(nx.T)` within `η` of `S.diag · 0 ·`; and the ranges give
   `S.fst z ≠ 0 → z ∉ ran nx.T^{4d}` and `S.tri 0 0 v ∈ ran nx.T^{8d}`.
7. *Lifted fields* `Q_N` (`exists_liftField` for `nx.T` and the lift of step 6).
8. *New terms* `Q'_N` for the active groups `m ≤ 2 N` (`exists_newField` with
   `rd = st.rd N` (`st.rd_lip`, `st.rd_zero`), `c = lamW α N m`, `v₀ = st.tgt N`, test radius
   `m + 2`, tolerance `(1/2)^(m+1) / 2`); `Q'_N = 0` otherwise.
9. *The next stage*: `P N = Q_N + Q'_N` for `N ≤ m` and `P (m + 1) = 0`;
   `Pbd N = st.Pbd N + (1/2)^(m+1)/2 + Mq_N` (`Mq_N = 0` when inactive); `dense`, `tgt`, `rd`
   pushed by `S.Jlin` and `S.lst`, `dense (m + 1) = denseSeq`, `tgt (m + 1)` by the schedule,
   `rd (m + 1) = ‖G' ·‖` (Lipschitz constant `1`; the pushed readings are Lipschitz because
   `(1 - α m)^{1/p} ‖S.lst z‖_Y ≤ ‖z‖_Y`); `rmin = min st.rmin r`; the new requests.
   `approx` and `diff` add the estimates of steps 7 and 8. -/
theorem exists_seqStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected K) (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) {m : ℕ}
    (st : SeqStage p m) : Nonempty (SeqStepOut p α ω K st) := by
  classical
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  /- 1. The resolvent bound. -/
  obtain ⟨B, hB2, hres_t⟩ := exists_resolventBound h0 st.G st.isNilpotent_T m
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB2
  /- 2. The modified representatives and the radius `r`. -/
  have hPbound : ∀ N : Fin (m + 1), ∃ c : ℝ, 0 ≤ c ∧
      ∀ z : FinLp p (Fin st.d), ‖z‖ ≤ (m : ℝ) + 1 → ‖st.P N z‖ ≤ c := by
    intro N
    obtain ⟨C₀, C₁, hC₀, hC₁, hle⟩ := (st.P_field N).exists_norm_le
    exact ⟨C₀ + C₁ * ((m : ℝ) + 1), by positivity, fun z hz => (hle z).trans (by gcongr)⟩
  choose Pb hPb0 hPb using hPbound
  obtain ⟨Pmax, hPmaxdef⟩ : ∃ x : ℝ, x = ∑ N, Pb N := ⟨_, rfl⟩
  have hPmax0 : 0 ≤ Pmax := hPmaxdef ▸ Finset.sum_nonneg fun N _ => hPb0 N
  have hPmax : ∀ N z, ‖z‖ ≤ (m : ℝ) + 1 → ‖st.P N z‖ ≤ Pmax := fun N z hz =>
    (hPb N z hz).trans
      (hPmaxdef ▸ Finset.single_le_sum (fun N _ => hPb0 N) (Finset.mem_univ N))
  obtain ⟨N₀, C, hC, hfam⟩ := exists_modFamily_uniform hK h0 hK1 st.T st.isNilpotent_T
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = C * Pmax := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ mul_nonneg hC hPmax0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (4 * (A + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ by positivity
  obtain ⟨ρ', q, hρ', hq0, hqK, hrep⟩ := hfam δ hδ
  obtain ⟨Λc, hΛcdef⟩ : ∃ x : ℝ, x = ∑ i, lipConst (q i) (5 + 1) := ⟨_, rfl⟩
  have hΛc : 0 ≤ Λc := hΛcdef ▸ Finset.sum_nonneg fun i _ => lipConst_nonneg _ (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min ((1 / 2) ^ m / 2 / (A * Λc + 1)) (1 / (2 * B)) :=
    ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min (by positivity) (by positivity)
  have hrB : r * B < 1 := by
    have h1 : r ≤ 1 / (2 * B) := hrdef ▸ min_le_right _ _
    calc r * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right h1 hBpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hrlip : ∀ a : Fin N₀ → ℂ, (∑ i, ‖a i‖) ≤ A →
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 := by
    intro a ha
    have h1 : lipConst (∑ i, a i • q i) (5 + 1) ≤ A * Λc := by
      refine (lipConst_sum_smul_le Finset.univ a q (by norm_num)).trans ?_
      calc ∑ i, ‖a i‖ * lipConst (q i) (5 + 1) ≤ ∑ i, ‖a i‖ * Λc := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [hΛcdef]
            exact Finset.single_le_sum (f := fun j => lipConst (q j) (5 + 1))
              (fun j _ => lipConst_nonneg _ (by norm_num)) (Finset.mem_univ i)
        _ = (∑ i, ‖a i‖) * Λc := by rw [Finset.sum_mul]
        _ ≤ A * Λc := mul_le_mul_of_nonneg_right ha hΛc
    have h2 : r ≤ (1 / 2) ^ m / 2 / (A * Λc + 1) := hrdef ▸ min_le_left _ _
    have hAΛ : 0 ≤ A * Λc := mul_nonneg hA hΛc
    calc lipConst (∑ i, a i • q i) (5 + 1) * r
        ≤ A * Λc * ((1 / 2) ^ m / 2 / (A * Λc + 1)) := mul_le_mul h1 h2 hr.le hAΛ
      _ ≤ (1 / 2) ^ m / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  /- 3. The requests, including the new family, and the middle block. -/
  obtain ⟨ρreq', hρreq'def⟩ : ∃ x : ℝ, x = min st.ρreq ρ' := ⟨_, rfl⟩
  obtain ⟨ηreq', hηreq'def⟩ : ∃ x : ℝ, x = min st.ηreq (1 / (2 * (A + 1))) := ⟨_, rfl⟩
  obtain ⟨Dreq', hDreq'def⟩ : ∃ x : ℕ, x = max st.Dreq (∑ i, ((q i).natDegree + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨Areq', hAreq'def⟩ : ∃ x : ℝ, x = max st.Areq (∑ i, coeffSum (q i)) := ⟨_, rfl⟩
  have hρreq' : 0 < ρreq' := hρreq'def ▸ lt_min st.ρreq_pos hρ'
  have hηreq' : 0 < ηreq' := hηreq'def ▸ lt_min st.ηreq_pos (by positivity)
  have hρreq_le : ρreq' ≤ st.ρreq := hρreq'def ▸ min_le_left _ _
  have hηreq_le : ηreq' ≤ st.ηreq := hηreq'def ▸ min_le_left _ _
  have hDreq_le : st.Dreq ≤ Dreq' := hDreq'def ▸ le_max_left _ _
  have hAreq_le : st.Areq ≤ Areq' := hAreq'def ▸ le_max_left _ _
  obtain ⟨L, U, h, hL, hUnil, hVle, hres_V, heig, hpoly⟩ :=
    exists_seqMiddle hK hKc h0 hK1 p m st.d hρreq' hηreq' Dreq' Areq'
  have hmod : ∀ (N : Fin (m + 1)) (z : FinLp p (Fin st.d)), ‖z‖ ≤ (m : ℝ) + 1 →
      ∃ (n : ℕ) (a : Fin n → ℂ) (q' : Fin n → ℂ[X]) (δ' : ℝ),
        aeval st.T (∑ i, a i • q' i) = st.P N z ∧
        lipConst (∑ i, a i • q' i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
        (∑ i, ‖a i‖) * (2 * δ' + ηreq') ≤ 1 ∧
        ∀ i, (q' i).coeff 0 = 0 ∧ (q' i).natDegree < Dreq' ∧ coeffSum (q' i) ≤ Areq' ∧
          ∀ w, Metric.infDist w K ≤ ρreq' → ‖(q' i).eval w‖ ≤ δ' := by
    intro N z hz
    obtain ⟨f, hf0, hfz⟩ := (st.P_field N).mem z
    obtain ⟨a, ha, haeval⟩ := hrep f hf0
    have hfM : ‖aeval st.T f‖ ≤ Pmax := by
      rw [← hfz]
      exact hPmax N z hz
    have haA : (∑ i, ‖a i‖) ≤ A := ha.trans (hAdef ▸ mul_le_mul_of_nonneg_left hfM hC)
    refine ⟨N₀, a, q, δ, haeval.trans hfz.symm, hrlip a haA, ?_, fun i => ⟨hq0 i, ?_, ?_,
      fun w hw => hqK i w (hw.trans (hρreq'def ▸ min_le_right _ _))⟩⟩
    · have hη' : ηreq' ≤ 1 / (2 * (A + 1)) := hηreq'def ▸ min_le_right _ _
      calc (∑ i, ‖a i‖) * (2 * δ + ηreq') ≤ A * (2 * δ + ηreq') :=
            mul_le_mul_of_nonneg_right haA (by positivity)
        _ ≤ A * (2 * δ + 1 / (2 * (A + 1))) := by gcongr
        _ = A / (A + 1) := by rw [hδdef]; field_simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    · have h1 : (q i).natDegree + 1 ≤ ∑ j, ((q j).natDegree + 1) :=
        Finset.single_le_sum (f := fun j => (q j).natDegree + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [hDreq'def]
      exact lt_of_lt_of_le (Nat.lt_of_succ_le h1) (le_max_right _ _)
    · rw [hAreq'def]
      exact (Finset.single_le_sum (f := fun j => coeffSum (q j))
        (fun j _ => coeffSum_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)
  /- 4. The coordinates. -/
  obtain ⟨G', S, hSJ, -, -⟩ :=
    exists_seqCoordStep p (hα0 m) (hα1 m) (hω m) (k := 4 * L - 2 * st.d) st.G
  /- 5. The lift tolerances of the groups. -/
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 1) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ by positivity
  choose ηf hηf hliftf using fun N : Fin (m + 1) =>
    exists_liftField S (hα0 m) (hα1 m) (hω m) st.one_le_d (st.P_field N) (st.P_ny N)
      ((m : ℝ) + 2) hε
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηf := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact (Finset.lt_inf'_iff _).2 fun N _ => hηf N
  have hηle : ∀ N, η ≤ ηf N := fun N => by
    rw [hηdef]
    exact Finset.inf'_le _ (Finset.mem_univ N)
  /- 6. The coupling. -/
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨T', hT'nil, hcyc, hinc, hinc_ny, ⟨Λ, hΛ⟩, hfirst, hlast⟩ :=
    exists_seqCoupling p h S hL G' st.isNilpotent_T hUnil hθ hη
  have hC5 : (0 : ℝ) ≤ 5 - (1 / 2) ^ m := by linarith
  have hV5 : ‖midOp p st.d U‖ ≤ 5 - (1 / 2) ^ m := hVle.trans (by linarith)
  have hDle : ‖S.diag st.T (midOp p st.d U) st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le hV5
  have hT'norm : ‖T'‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 := norm_sub_norm_le T' (S.diag st.T (midOp p st.d U) st.T)
    rw [hpow1]
    linarith
  have hT'ny : ∀ z, ‖G' (T' z)‖ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G' z‖ := by
    intro z
    have h1 : ‖G' (S.diag st.T (midOp p st.d U) st.T z)‖ ≤ (5 - (1 / 2) ^ m) * ‖G' z‖ :=
      S.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le hV5 z
    have h3 : G' (T' z) = G' (S.diag st.T (midOp p st.d U) st.T z) +
        G' ((T' - S.diag st.T (midOp p st.d U) st.T) z) := by
      rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G' (S.diag st.T (midOp p st.d U) st.T z)‖ +
          ‖G' ((T' - S.diag st.T (midOp p st.d U) st.T) z)‖ := norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G' z‖ + θ * ‖G' z‖ := add_le_add h1 (hinc_ny z)
      _ = (5 - (1 / 2) ^ m + θ) * ‖G' z‖ := by ring
      _ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G' z‖ := by
        gcongr
        rw [hpow1]
        linarith
  /- 7. The lifted fields of the groups. -/
  choose Q hQ hQbd hQapp hQdiff using fun N : Fin (m + 1) =>
    hliftf N T' Λ fun f g hf hg => ⟨(hΛ f g hf hg).1, (hΛ f g hf hg).2.trans
      (mul_le_mul_of_nonneg_right (hηle N) (by positivity))⟩
  /- 8. The new terms of the groups. -/
  choose Q' Mq hQ' hQ'bd hMq hQ'app hQ'diff using fun N : Fin (m + 1) =>
    exists_stepHField st S α (hα0 m) (hα1 m) (hω m) hT'nil hcyc hfirst hlast N ((m : ℝ) + 2) hε
  /- 9. The next stage. -/
  have hd' : 1 ≤ st.d + st.d + (4 * L - 2 * st.d) := by
    have := st.one_le_d
    omega
  have hPny : ∀ N z y, ‖G' ((Q N z + Q' N z) y)‖ ≤ (st.Pbd N + ε + Mq N) * ‖G' y‖ := by
    intro N z y
    rw [add_apply, map_add]
    calc ‖G' (Q N z y) + G' (Q' N z y)‖ ≤ ‖G' (Q N z y)‖ + ‖G' (Q' N z y)‖ := norm_add_le _ _
      _ ≤ (st.Pbd N + ε) * ‖G' y‖ + Mq N * ‖G' y‖ := add_le_add (hQbd N z y) (hQ'bd N z y)
      _ = (st.Pbd N + ε + Mq N) * ‖G' y‖ := by ring
  let nx : SeqStage p (m + 1) := st.succ S (hα1 m) hd' hT'nil hT'norm hT'ny
    (fun N z => Q N z + Q' N z) (fun N => (hQ N).add (hQ' N)) (fun N => st.Pbd N + ε + Mq N)
    hPny (min st.rmin r) (lt_min st.rmin_pos hr) ((min_le_left _ _).trans st.rmin_le_one)
    ρreq' hρreq' ηreq' hηreq' Dreq' Areq'
  have hnxP : ∀ N z y, nx.P N.castSucc z y = Q N z y + Q' N z y := fun N z y => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
    rfl
  have hnxPbd : ∀ N, nx.Pbd N.castSucc = st.Pbd N + ε + Mq N := fun N => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
  exact ⟨{
    nx := nx
    k := 4 * L - 2 * st.d
    S := S
    S_J := hSJ
    d_lt := by
      show st.d < st.d + st.d + (4 * L - 2 * st.d)
      have := st.one_le_d
      omega
    V := midOp p st.d U
    θ := θ
    r := r
    B := B
    norm_V_le := hVle.trans (by norm_num)
    inc := hinc
    inc_ny := hinc_ny
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := hres_V
    eig := heig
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
      calc ‖Q N z z + Q' N z z - S.dmap (fun y => st.P N y y) z - stepH α st S N z‖
          = ‖(Q N z z - S.dmap (fun y => st.P N y y) z) + (Q' N z z - stepH α st S N z)‖ := by
            congr 1
            abel
        _ ≤ ‖Q N z z - S.dmap (fun y => st.P N y y) z‖ + ‖Q' N z z - stepH α st S N z‖ :=
            norm_add_le _ _
        _ ≤ ε + ε := add_le_add (hQapp N z hz) (hQ'app N z hz)
        _ = (1 / 2) ^ (m + 1) := by rw [hεdef]; ring
    diff := fun N z z' => by
      rw [hnxP, hnxP]
      calc ‖G' (Q N z z + Q' N z z - (Q N z' z' + Q' N z' z'))‖
          = ‖G' (Q N z z - Q N z' z') + G' (Q' N z z - Q' N z' z')‖ := by
            rw [← map_add]
            congr 2
            abel
        _ ≤ ‖G' (Q N z z - Q N z' z')‖ + ‖G' (Q' N z z - Q' N z' z')‖ := norm_add_le _ _
        _ ≤ (‖G' (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
              ε * ‖G' (z - z')‖) +
            (‖G' (stepH α st S N z - stepH α st S N z')‖ + ε * ‖G' (z - z')‖) :=
            add_le_add (hQdiff N z z') (hQ'diff N z z')
        _ = ‖G' (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
              ‖G' (stepH α st S N z - stepH α st S N z')‖ +
              (1 / 2) ^ (m + 1) * ‖G' (z - z')‖ := by
            rw [hεdef]
            ring
    Pbd_le := fun N hN => by
      rw [hnxPbd, hMq N (by omega), hεdef, hpow1]
      linarith
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := hpoly
    mod := hmod }⟩

end TransitiveOperators
