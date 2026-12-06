module

public import TransitiveOperators.SeqSpace.StepLemmas
public import TransitiveOperators.SeqSpace.RecordDef
public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Matrix.Lemma2ARange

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

/-- **One step of the sequence-space recursion** (l. 716–759, 1258–1289, 1349–1388).

Order of the choices (`d = st.d`, `T = st.T`, `‖·‖_Y = ‖st.G ·‖`):

1. *Resolvents* (`exists_resolventBound`): `B ≥ 2 (m + 1)` bounding `(w - T)⁻¹` on the zone
   `m` in both norms.
2. *Modified representatives* (`exists_modFamily_uniform` for `T`): its constant `C`; the
   bound `Pmax` of all `‖P N z‖` (each `P N` is Lipschitz with bounded support); `A = C Pmax`,
   `δ = 1 / (4 (A + 1))`, the family `q` and radius `ρ'` for `δ`;
   `r = min ((1/2)^m / 2 / (A Λ + 1)) (1 / (2 B))` with `Λ = ∑ lipConst (q i) 6`. This gives
   `mod` (with `P N z = f(T)`, `f(0) = 0`, by `MultField.mem`).
3. *Middle block*: the requests `ρreq' = min st.ρreq ρ'`, `ηreq' = min st.ηreq (1/(2(A+1)))`,
   degree and coefficient bounds covering `q`; `exists_pathNilpotent` (any `p`, also `∞`) with
   `κ = 1/(m+1)`, `ρ, η` below the requests and `1/(m+1)`, `1/(8(m+1))`, and `L ≥ 3 d + 1`,
   giving `U` on `Fin L`. The middle has `k = 4 L - 2 d` coordinates: the coordinates of
   `Fin 4 × Fin L` outside the two slots of `lemma2A_range`; `V` is `U` on lists `1` and `3`
   and `0` on the remaining coordinates of lists `0` and `2` (as `midStep`). This gives
   `norm_V_le`, `res_V`, `eig`, `poly`, exactly as in `exists_stepOut`.
4. *Coordinates* (`exists_seqCoordStep` with `a = α m`, `w = ω m`): `G'` and `S` on
   `ℓ^p(Fin (d + d + k))`, `J` = extension by zero (`S_J`, `d_lt` as `d ≥ 1`). The change `Ψ`
   from slot coordinates `Fin 4 × Fin L` (`u` at `slotFirst`, `v` at `slotLast`, `c` on the
   rest) to the difference coordinates of `S` is a fixed isomorphism; it carries
   `slotBlocks T U U` to `S.diag T V T` and `slotTarget A B` to `S.diag A 0 B`.
5. *Lift tolerances*: for every group `N ≤ m`, `exists_liftField S (st.P_field N) (st.P_ny N)`
   with test radius `m + 2` and tolerance `(1/2)^(m+1) / 2` gives `η_N`; `η = min η_N`.
6. *Coupling*: `lemma2A_range` with `t` = the matrix of `T`, `V₁ = V₂ = U`, and `θ`, `η`
   divided by `‖Ψ‖ ‖Ψ⁻¹‖ ‖G'‖ ‖G'⁻¹‖ + 1`, where `θ = (1/2)^(m+2) min st.rmin r`. Then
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
  sorry

end TransitiveOperators
