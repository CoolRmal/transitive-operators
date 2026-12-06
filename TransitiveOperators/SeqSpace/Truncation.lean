module

public import TransitiveOperators.SeqSpace.Tower

/-!
# Truncations, difference sequences and detection on the completion

Manuscript l. 438–447 (truncations and differences), l. 457–464 (the tail estimate), l. 466–494
and 995–1015, 942–947 (detection). Let `𝔈 : TowerEmbedding 𝔗.J X` be a dense embedding of a
sequence tower in a Banach space `X`.

* *Truncations* (`Truncation`, `exists_truncation`): contractions `π m : X → E m` with
  `π m ∘ ι m = id`, `lst ∘ π (m+1) = π m`, and `ι m (π m x) → x`. They are the extensions of
  `trunc` (contractions, `SeqTower.norm_trunc_le`) composed with `(ι m)⁻¹` on the closed range of
  `ι m`.
* *Differences*: `diffSeq π x m = ‖u - v‖_Y` where `π (m+1) x = (u, c, v)` (the manuscript's
  `e_{m+1} = ‖d_{m+1}‖_Y`, (ispseq-x)). The weighted differences `ω_m e` form an `ℓ^p`
  sequence of norm `≤ ‖x‖` (`memℓp_diffSeq`, from `norm_blockSum`-type identities on the
  levels) and tend to `0` (`tendsto_diffSeq`: `ω_m e_m ≤ ‖x - ι m (π m x)‖`).
* *Detection* (`exists_le_ny_π`): for `x ≠ 0` the auxiliary norms `a m = ‖π m x‖_Y` are
  eventually bounded below. The sequences `a`, `diffSeq` satisfy (D1)
  (`SeqTower.pw_mul_ny_lst_le`) and (D2) (`SeqTower.ny_lst_sub_le`), and some `a j > 0`; the
  certificate field `SeqWeights.detect` concludes.
* *The tail estimate on `X`* (`norm_sub_π_le`, (ispseq-extension) second half, l. 460,
  1317–1321): if `R` extends `iterDiag W m A`, then
  `‖R (x - ι m (π m x))‖ ≤ max (‖A‖_Y, sup ‖W‖) ‖x - ι m (π m x)‖`; it is the finite-level
  `SeqTower.norm_iterDiag_sub_trunc_le` on the dense union, since
  `ι k (trunc m k z) = ι m (π m (ι k z))`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω) {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding 𝔗.J X)

/-- The truncations of the completion. -/
structure Truncation where
  /-- the truncation through level `m` -/
  π : ∀ m, X →L[ℂ] 𝔗.E m
  norm_le : ∀ m x, ‖π m x‖ ≤ ‖x‖
  π_ι : ∀ m z, π m (𝔈.ι m z) = z
  lst_π : ∀ m x, (𝔗.step m).lst (π (m + 1) x) = π m x
  tendsto : ∀ x, Tendsto (fun m => 𝔈.ι m (π m x)) atTop (𝓝 x)

/-- On level `m + K`, `trunc m` is `J^K ∘ down m K`. -/
private theorem trunc_add_eq (m K : ℕ) (z : 𝔗.E (m + K)) :
    𝔗.trunc m (m + K) z = Jpow 𝔗.J m K (𝔗.down m K z) := by
  induction K with
  | zero =>
    change 𝔗.trunc m m z = z
    rw [𝔗.trunc_of_le le_rfl, one_apply_eq_self]
  | succ K ih =>
    change 𝔗.trunc m (m + K + 1) z =
      𝔗.J (m + K) (Jpow 𝔗.J m K (𝔗.down m K ((𝔗.step (m + K)).lst z)))
    rw [trunc_succ _ (Nat.le_add_right m K), ih]

/-- Truncating through level `m' ≥ m` first changes nothing. -/
private theorem trunc_trunc {m m' : ℕ} (hm : m ≤ m') :
    ∀ k (z : 𝔗.E k), 𝔗.trunc m k (𝔗.trunc m' k z) = 𝔗.trunc m k z
  | 0, _ => rfl
  | k + 1, z => by
    by_cases hk : m' ≤ k
    · rw [trunc_succ _ hk, trunc_succ _ (hm.trans hk), trunc_succ _ (hm.trans hk), lst_J,
        trunc_trunc hm k]
    · rw [𝔗.trunc_of_le (by omega : k + 1 ≤ m'), one_apply_eq_self]

theorem exists_truncation [CompleteSpace X] : Nonempty (𝔗.Truncation 𝔈) := by
  have hnorm (m k : ℕ) : ‖𝔗.trunc m k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; exact 𝔗.norm_trunc_le m k z
  -- `B m : X → X` extends the compatible contractions `trunc m` (from level `m` on)
  have hB (m : ℕ) : ∃ B : X →L[ℂ] X, 𝔈.ExtendsOp m (𝔗.trunc m) B :=
    𝔈.exists_extendsOp (𝔗.isCompat_trunc m) (C := 1) fun k _ => hnorm m k
  choose B hB using hB
  have hBx (m : ℕ) (x : X) : ‖B m x‖ ≤ ‖x‖ :=
    ((B m).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
      (TowerEmbedding.ExtendsOp.norm_le 𝔈 (hB m) fun k _ => hnorm m k))
  have hBι (m K : ℕ) (z : 𝔗.E (m + K)) : B m (𝔈.ι (m + K) z) = 𝔈.ι m (𝔗.down m K z) := by
    rw [hB m (m + K) (Nat.le_add_right m K), trunc_add_eq, 𝔈.ι_Jpow]
  have hBB (m : ℕ) : B m * B (m + 1) = B m := by
    refine TowerEmbedding.ExtendsOp.unique 𝔈
      (TowerEmbedding.ExtendsOp.mul 𝔈 (TowerEmbedding.ExtendsOp.mono 𝔈 (hB m) m.le_succ)
        (hB (m + 1)))
      (TowerEmbedding.ExtendsOp.congr 𝔈 (TowerEmbedding.ExtendsOp.mono 𝔈 (hB m) m.le_succ)
        fun k _ => ?_)
    ext z
    exact trunc_trunc 𝔗 m.le_succ k z
  -- the values of `B m` lie in the (closed) range of `ι m`
  have hmem (m : ℕ) (x : X) : B m x ∈ LinearMap.range (𝔈.ι m).toLinearMap := by
    refine 𝔈.forall_of_forall_ι (N := m)
      (P := fun x => B m x ∈ LinearMap.range (𝔈.ι m).toLinearMap) ?_ (fun k hk z => ?_) x
    · exact (Submodule.isClosed_of_finiteDimensional _).preimage (B m).continuous
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [hBι]
      exact ⟨_, rfl⟩
  let P (m : ℕ) : X →L[ℂ] 𝔗.E m :=
    ((𝔈.ι m).equivRange.symm.toContinuousLinearEquiv : _ →L[ℂ] 𝔗.E m).comp
      ((B m).codRestrict _ (hmem m))
  have hP (m : ℕ) (x : X) : 𝔈.ι m (P m x) = B m x :=
    congrArg Subtype.val ((𝔈.ι m).equivRange.apply_symm_apply ⟨B m x, hmem m x⟩)
  refine ⟨⟨P, fun m x => ?_, fun m z => ?_, fun m x => ?_, fun x => ?_⟩⟩
  · rw [← (𝔈.ι m).norm_map, hP]
    exact hBx m x
  · apply (𝔈.ι m).injective
    rw [hP, hB m m le_rfl, 𝔗.trunc_of_le le_rfl, one_apply_eq_self]
  · apply (𝔈.ι m).injective
    have hJ : 𝔗.J m ((𝔗.step m).lst (P (m + 1) x)) = 𝔗.trunc m (m + 1) (P (m + 1) x) := by
      rw [trunc_succ _ le_rfl, 𝔗.trunc_of_le le_rfl, one_apply_eq_self]
    rw [hP, ← 𝔈.ι_J, hJ, ← hB m (m + 1) m.le_succ, hP]
    exact congrArg (fun T : X →L[ℂ] X => T x) (hBB m)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨x', hx', hxx'⟩ := 𝔈.dense.exists_dist_lt x (half_pos hε)
    obtain ⟨k, z, rfl⟩ := Set.mem_iUnion.1 hx'
    refine ⟨k, fun m hm => ?_⟩
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hfix : B (k + K) (𝔈.ι k z) = 𝔈.ι k z := by
      rw [← 𝔈.ι_Jpow k K z, hB (k + K) (k + K) le_rfl, 𝔗.trunc_of_le le_rfl,
        one_apply_eq_self]
    rw [hP, dist_eq_norm]
    rw [dist_eq_norm] at hxx'
    calc ‖B (k + K) x - x‖ = ‖B (k + K) (x - 𝔈.ι k z) - (x - 𝔈.ι k z)‖ := by
          rw [map_sub, hfix, sub_sub_sub_cancel_right]
      _ ≤ ‖B (k + K) (x - 𝔈.ι k z)‖ + ‖x - 𝔈.ι k z‖ := norm_sub_le _ _
      _ ≤ ‖x - 𝔈.ι k z‖ + ‖x - 𝔈.ι k z‖ := add_le_add (hBx _ _) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hxx' hxx'
      _ = ε := add_halves ε

variable {𝔗 𝔈}

namespace Truncation

variable (π : 𝔗.Truncation 𝔈)

/-- The truncation through level `m` is read from any later truncation by `down`. -/
private theorem π_eq_down (m K : ℕ) (x : X) : π.π m x = 𝔗.down m K (π.π (m + K) x) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [ih]
    change 𝔗.down m K (π.π (m + K) x) =
      𝔗.down m K ((𝔗.step (m + K)).lst (π.π (m + K + 1) x))
    rw [π.lst_π]

/-- On the levels above `m` the truncation is the repeated last slot. -/
theorem π_ι_add (m K : ℕ) (z : 𝔗.E (m + K)) : π.π m (𝔈.ι (m + K) z) = 𝔗.down m K z := by
  rw [π.π_eq_down m K, π.π_ι]

/-- The truncation on the dense union is `trunc`. -/
theorem ι_π_ι (m k : ℕ) (hk : m ≤ k) (z : 𝔗.E k) :
    𝔈.ι m (π.π m (𝔈.ι k z)) = 𝔈.ι k (𝔗.trunc m k z) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [π.π_ι_add, trunc_add_eq, 𝔈.ι_Jpow]

/-- The difference created at step `m`: `‖u - v‖_Y` for `π (m+1) x = (u, c, v)`. -/
def diffSeq (x : X) (m : ℕ) : ℝ :=
  𝔗.ny m ((𝔗.step m).fst (π.π (m + 1) x) - (𝔗.step m).lst (π.π (m + 1) x))

theorem diffSeq_nonneg (x : X) (m : ℕ) : 0 ≤ π.diffSeq x m :=
  𝔗.ny_nonneg _ _

/-- The weighted differences are in `ℓ^p` ((ispseq-x), (endpt-sum), l. 438–444, 990–993). -/
theorem memℓp_diffSeq (x : X) : Memℓp (fun m => ω m * π.diffSeq x m) p := by
  -- one step of the norm in difference coordinates
  have hstep (m : ℕ) : ‖π.π (m + 1) x‖ =
      pcomb p ‖π.π m x‖ (ω m * π.diffSeq x m) ‖(𝔗.step m).mid (π.π (m + 1) x)‖ := by
    rw [← π.lst_π m x]
    exact (𝔗.step m).norm_eq' (π.π (m + 1) x)
  rcases eq_or_ne p ⊤ with rfl | hp
  · refine memℓp_infty_iff.2 ⟨‖x‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    calc ‖ω m * π.diffSeq x m‖ = |ω m * π.diffSeq x m| := Real.norm_eq_abs _
      _ ≤ ‖π.π (m + 1) x‖ := by rw [hstep]; exact abs_le_pcomb_mid _ _ _
      _ ≤ ‖x‖ := π.norm_le _ _
  · have hq := pos_toReal_of_ne_top hp
    -- the partial sums of `‖ω_m e_m‖ ^ p` are bounded by `‖π K x‖ ^ p`
    have hsum (K : ℕ) : ∑ m ∈ Finset.range K, ‖ω m * π.diffSeq x m‖ ^ p.toReal ≤
        ‖π.π K x‖ ^ p.toReal := by
      induction K with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ K ih =>
        rw [Finset.sum_range_succ, hstep, pcomb_rpow_of_ne_top hp, abs_norm, abs_norm,
          Real.norm_eq_abs]
        have := Real.rpow_nonneg (norm_nonneg ((𝔗.step K).mid (π.π (K + 1) x))) p.toReal
        linarith
    refine memℓp_gen (summable_of_sum_range_le (c := ‖x‖ ^ p.toReal) (fun m => by positivity)
      fun K => (hsum K).trans ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) (π.norm_le K x) hq.le

/-- The weighted differences tend to `0` (for `c₀`: l. 942–943). -/
theorem tendsto_diffSeq (x : X) : Tendsto (fun m => ω m * π.diffSeq x m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => 𝔈.ι (m + 1) (π.π (m + 1) x) - 𝔈.ι m (π.π m x)) atTop (𝓝 0) := by
    have := ((π.tendsto x).comp (tendsto_add_atTop_nat 1)).sub (π.tendsto x)
    rwa [sub_self] at this
  refine squeeze_zero (fun m => mul_nonneg (𝔗.ω_pos m).le (π.diffSeq_nonneg x m)) (fun m => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.1 h1)
  -- `ω_m e_m` is part of the norm of `π (m+1) x - J (π m x) = (u - v, c, 0)`
  have hw := 𝔗.ω_mul_ny_sub_le m (π.π (m + 1) x - 𝔗.J m ((𝔗.step m).lst (π.π (m + 1) x)))
  rw [SeqStep.fst_sub, SeqStep.lst_sub, fst_J, lst_J, sub_self, sub_zero] at hw
  calc ω m * π.diffSeq x m
      ≤ ‖π.π (m + 1) x - 𝔗.J m ((𝔗.step m).lst (π.π (m + 1) x))‖ := hw
    _ = ‖𝔈.ι (m + 1) (π.π (m + 1) x) - 𝔈.ι m (π.π m x)‖ := by
      rw [← 𝔈.ι_J m (π.π m x), ← map_sub (𝔈.ι (m + 1)), LinearIsometry.norm_map, π.lst_π]

/-- **Detection** ((ispseq-visible), l. 466–494; l. 995–1015; l. 944–947). -/
theorem exists_le_ny_π (hw : SeqWeights p α ω) {x : X} (hx : x ≠ 0) :
    ∃ c > 0, ∀ᶠ m in atTop, c ≤ 𝔗.ny m (π.π m x) := by
  refine hw.detect (fun m => 𝔗.ny m (π.π m x)) (π.diffSeq x) (fun m => 𝔗.ny_nonneg _ _)
    (π.diffSeq_nonneg x) (fun m => ?_) (fun m => ?_) (π.memℓp_diffSeq x) (π.tendsto_diffSeq x)
    ?_
  · -- (D1): keep the last slot
    have h := 𝔗.pw_mul_ny_lst_le m (π.π (m + 1) x)
    rwa [π.lst_π] at h
  · -- (D2): the power mean inequality
    show 𝔗.ny m (π.π m x) - α m * π.diffSeq x m ≤ 𝔗.ny (m + 1) (π.π (m + 1) x)
    rw [← π.lst_π m x]
    exact 𝔗.ny_lst_sub_le m _
  · -- some truncation of `x ≠ 0` is nonzero
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 (m : ℕ) : π.π m x = 0 :=
      (𝔗.ny_eq_zero_iff m _).1 (le_antisymm (h m) (𝔗.ny_nonneg _ _))
    have := π.tendsto x
    simp only [h0, map_zero] at this
    exact hx (tendsto_nhds_unique tendsto_const_nhds this).symm

/-- **The tail estimate** on the completion (l. 460, 1317–1321). -/
theorem norm_sub_π_le {W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m} {m : ℕ} {A : 𝔗.E m →L[ℂ] 𝔗.E m}
    {R : X →L[ℂ] X} (hR : 𝔈.ExtendsOp m (𝔗.iterDiag W m A) R) {C : ℝ} (hC : 0 ≤ C)
    (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y) (hW : ∀ k, m ≤ k → ‖W k‖ ≤ C) (x : X) :
    ‖R (x - 𝔈.ι m (π.π m x))‖ ≤ C * ‖x - 𝔈.ι m (π.π m x)‖ := by
  have hc : Continuous fun x => x - 𝔈.ι m (π.π m x) :=
    continuous_id.sub ((𝔈.ι m).continuous.comp (π.π m).continuous)
  refine 𝔈.forall_of_forall_ι (N := m)
    (P := fun x => ‖R (x - 𝔈.ι m (π.π m x))‖ ≤ C * ‖x - 𝔈.ι m (π.π m x)‖)
    (isClosed_le (R.continuous.comp hc).norm (continuous_const.mul hc.norm))
    (fun k hk z => ?_) x
  show ‖R (𝔈.ι k z - 𝔈.ι m (π.π m (𝔈.ι k z)))‖ ≤ C * ‖𝔈.ι k z - 𝔈.ι m (π.π m (𝔈.ι k z))‖
  rw [π.ι_π_ι m k hk z, ← map_sub, hR k hk, LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact 𝔗.norm_iterDiag_sub_trunc_le W A hC hAy hW k hk z

end Truncation

end SeqTower

end TransitiveOperators
