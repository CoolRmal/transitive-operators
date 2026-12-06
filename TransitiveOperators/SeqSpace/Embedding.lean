module

public import TransitiveOperators.Statement
public import TransitiveOperators.Tower.Extend
public import TransitiveOperators.Tower.Coord

/-!
# Towers in initial-segment coordinates embed densely into `ℓ^p` and `c₀`

Manuscript l. 426–437 (`ℓ^p`), l. 939–941 (`c₀`), l. 990–992 (`ℓ^1`). In the difference
coordinates `(v, u - v, c)` the norm of a level of a sequence tower is an `ℓ^p` sum of the
head, the weighted differences and the middles, and `J` becomes extension by zero; after
rescaling each scalar coordinate by its weight the level is `ℓ^p` on finitely many
coordinates and `J` is the inclusion of an initial segment. The construction of §7
(`SeqSpace/Construction.lean`) builds its levels directly in these coordinates.

This file only uses that structure (`InitCoords`): isometries `e m : E m ≃ₗᵢ ℓ^p(Fin (d m))`
intertwining `J m` with extension by zero, and `d m → ∞`. Sending a level to the sequences
supported on its initial segment gives a `TowerEmbedding` into `ℓ^p` for `p < ∞` and into `c₀`
for `p = ∞`; density holds because finitely supported sequences are dense in `ℓ^p`, `p < ∞`,
and in `c₀`. The last two statements (`nontrivial_seqLp`, `nontrivial_c0`) are needed for the
necessity half of the main theorems.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- Extension by zero `ℂ^a → ℂ^b` on the plain function spaces. -/
def zeroExtFun {a b : ℕ} : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
  LinearMap.pi fun j : Fin b => if h : (j : ℕ) < a then LinearMap.proj ⟨j, h⟩ else 0

/-- Extension by zero `ℓ^p(Fin a) → ℓ^p(Fin b)` (an isometry when `a ≤ b`,
`norm_zeroExt`). -/
def zeroExt (p : ℝ≥0∞) {a b : ℕ} : FinLp p (Fin a) →ₗ[ℂ] FinLp p (Fin b) :=
  (WithLp.linearEquiv p ℂ (Fin b → ℂ)).symm.toLinearMap ∘ₗ zeroExtFun ∘ₗ
    (WithLp.linearEquiv p ℂ (Fin a → ℂ)).toLinearMap

/-- The coordinates of `zeroExt p x`. -/
private theorem zeroExt_apply (p : ℝ≥0∞) {a b : ℕ} (x : FinLp p (Fin a)) (j : Fin b) :
    zeroExt p (b := b) x j = if hj : (j : ℕ) < a then x ⟨j, hj⟩ else 0 := by
  change (if h : (j : ℕ) < a then LinearMap.proj ⟨j, h⟩ else
    (0 : (Fin a → ℂ) →ₗ[ℂ] ℂ)) (WithLp.ofLp x) = _
  split_ifs <;> rfl

theorem norm_zeroExt (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℕ} (h : a ≤ b) (x : FinLp p (Fin a)) :
    ‖zeroExt p (b := b) x‖ = ‖x‖ := by
  have happ : ∀ i : Fin a, zeroExt p (b := b) x (Fin.castLE h i) = x i := fun i => by
    simp [zeroExt_apply]
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [← PiLp.norm_ofLp, ← PiLp.norm_ofLp]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    · change ‖zeroExt ⊤ (b := b) x j‖ ≤ _
      rw [zeroExt_apply]
      split_ifs
      · exact norm_le_pi_norm (WithLp.ofLp x) _
      · simp
    · change ‖x i‖ ≤ _
      rw [← happ]
      exact norm_le_pi_norm (WithLp.ofLp (zeroExt ⊤ (b := b) x)) _
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP]
    congr 1
    refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _
      (fun j hj => ?_) (fun i => by rw [happ])).symm
    have hja : ¬ (j : ℕ) < a := fun hja => hj ⟨⟨j, hja⟩, Fin.ext rfl⟩
    rw [zeroExt_apply, dite_eq_right hja, norm_zero, Real.zero_rpow hP.ne']

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]

/-- A tower in initial-segment coordinates: level `m` is isometric to `ℓ^p(Fin (d m))`, the
embedding `J m` becomes extension by zero, and the number of coordinates tends to `∞`. -/
structure InitCoords (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) where
  /-- the number of coordinates of level `m` -/
  d : ℕ → ℕ
  d_le : ∀ m, d m ≤ d (m + 1)
  d_tendsto : Tendsto d atTop atTop
  /-- the coordinates of level `m` -/
  e : ∀ m, E m ≃ₗᵢ[ℂ] FinLp p (Fin (d m))
  e_J : ∀ m x, e (m + 1) (J m x) = zeroExt p (e m x)

/-! ### Finite vectors as sequences -/

/-- The sequence `(y 0, …, y (n - 1), 0, 0, …)`. -/
private def finSeq {n : ℕ} (y : Fin n → ℂ) (k : ℕ) : ℂ := if h : k < n then y ⟨k, h⟩ else 0

private theorem finSeq_of_le {n : ℕ} (y : Fin n → ℂ) {k : ℕ} (hk : n ≤ k) : finSeq y k = 0 :=
  dite_eq_right (not_lt.2 hk)

private theorem finSeq_add {n : ℕ} (y z : Fin n → ℂ) : finSeq (y + z) = finSeq y + finSeq z := by
  funext k
  simp only [finSeq, Pi.add_apply]
  split_ifs <;> simp

private theorem finSeq_smul {n : ℕ} (c : ℂ) (y : Fin n → ℂ) : finSeq (c • y) = c • finSeq y := by
  funext k
  simp only [finSeq, Pi.smul_apply]
  split_ifs <;> simp

/-- Extension by zero does not change the sequence. -/
private theorem finSeq_zeroExt (p : ℝ≥0∞) {a b : ℕ} (h : a ≤ b) (y : FinLp p (Fin a)) :
    finSeq (WithLp.ofLp (zeroExt p (b := b) y)) = finSeq (WithLp.ofLp y) := by
  funext k
  unfold finSeq
  by_cases hka : k < a
  · rw [dite_eq_left (lt_of_lt_of_le hka h), dite_eq_left hka]
    exact (zeroExt_apply p y ⟨k, _⟩).trans (dite_eq_left hka)
  · rw [dite_eq_right hka]
    split_ifs with hkb
    · exact (zeroExt_apply p y ⟨k, hkb⟩).trans (dite_eq_right hka)
    · rfl

private theorem memℓp_finSeq (p : ℝ≥0∞) {n : ℕ} (y : Fin n → ℂ) : Memℓp (finSeq y) p :=
  (memℓp_zero ((Set.finite_lt_nat n).subset fun k hk => by
    by_contra h
    exact hk (finSeq_of_le y (not_lt.1 h)))).of_exponent_ge zero_le

/-- `ℓ^p(Fin n) → ℓ^p`: a vector followed by zeros. -/
private def toSeqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : FinLp p (Fin n) →ₗ[ℂ] SeqLp p where
  toFun y := ⟨finSeq (WithLp.ofLp y), memℓp_finSeq p _⟩
  map_add' _ _ := lp.ext (finSeq_add _ _)
  map_smul' _ _ := lp.ext (finSeq_smul _ _)

private theorem toSeqLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (y : FinLp p (Fin n)) (k : ℕ) :
    (toSeqLp p n y : ℕ → ℂ) k = finSeq (WithLp.ofLp y) k := rfl

private theorem norm_toSeqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ)
    (y : FinLp p (Fin n)) : ‖toSeqLp p n y‖ = ‖y‖ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_eq_tsum_rpow hP, PiLp.norm_eq_sum hP]
  congr 1
  rw [tsum_eq_sum (s := Finset.range n) fun k hk => ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [toSeqLp_apply, finSeq, dite_eq_left i.2]
  · rw [toSeqLp_apply, finSeq_of_le _ (not_lt.1 (Finset.mem_range.not.1 hk)), norm_zero,
      Real.zero_rpow hP.ne']

/-- `ℓ^p(Fin n) → ℓ^p` as a linear isometry, `p < ∞`. -/
private def toSeqLpIsom (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    FinLp p (Fin n) →ₗᵢ[ℂ] SeqLp p :=
  { toSeqLp p n with norm_map' := norm_toSeqLp p hp n }

private theorem tendsto_cocompact_iff {f : ℕ → ℂ} :
    Tendsto f (Filter.cocompact ℕ) (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

/-- `ℓ^∞(Fin n) → c₀`: a vector followed by zeros. -/
private def toC0 (n : ℕ) : FinLp ⊤ (Fin n) →ₗ[ℂ] C0 where
  toFun y := ⟨⟨finSeq (WithLp.ofLp y), continuous_of_discreteTopology⟩,
    tendsto_cocompact_iff.2 <| tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨n, fun _ hk => (finSeq_of_le _ hk).symm⟩)⟩
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun k => congrFun (finSeq_add _ _) k
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun k => congrFun (finSeq_smul _ _) k

private theorem toC0_apply (n : ℕ) (y : FinLp ⊤ (Fin n)) (k : ℕ) :
    toC0 n y k = finSeq (WithLp.ofLp y) k := rfl

private theorem norm_toC0 (n : ℕ) (y : FinLp ⊤ (Fin n)) : ‖toC0 n y‖ = ‖y‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← PiLp.norm_ofLp]
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [ZeroAtInftyContinuousMap.toBCF_apply, toC0_apply, finSeq]
    split_ifs
    · exact norm_le_pi_norm (WithLp.ofLp y) _
    · simp
  · have := BoundedContinuousFunction.norm_coe_le_norm (toC0 n y).toBCF i
    rwa [ZeroAtInftyContinuousMap.toBCF_apply, toC0_apply, finSeq, dite_eq_left i.2] at this

/-- `ℓ^∞(Fin n) → c₀` as a linear isometry. -/
private def toC0Isom (n : ℕ) : FinLp ⊤ (Fin n) →ₗᵢ[ℂ] C0 :=
  { toC0 n with norm_map' := norm_toC0 n }

namespace InitCoords

variable {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)}

/-- **Density in `ℓ^p`** (l. 426–437, 990–992): a tower in initial-segment coordinates embeds
densely and isometrically into `ℓ^p`, `1 ≤ p < ∞`. Level `m` goes to the sequences supported
on `{0, …, d m - 1}`; finitely supported sequences are dense in `ℓ^p` for `p < ∞`
(`lp.single`, `lp.hasSum_single`). -/
theorem nonempty_towerEmbedding_seqLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : InitCoords p J)
    (hp : p ≠ ⊤) : Nonempty (TowerEmbedding J (SeqLp p)) := by
  refine ⟨{ ι := fun m => (toSeqLpIsom p hp (c.d m)).comp (c.e m).toLinearIsometry
            ι_J := fun m x => lp.ext ?_
            dense := fun f => ?_ }⟩
  · change finSeq (WithLp.ofLp (c.e (m + 1) (J m x))) = finSeq (WithLp.ofLp (c.e m x))
    rw [c.e_J, finSeq_zeroExt p (c.d_le m)]
  · -- the partial sums `∑_{i < n} f i e_i` lie in the levels with `n ≤ d m`
    refine mem_closure_of_tendsto (lp.hasSum_single hp f).tendsto_sum_nat
      (Eventually.of_forall fun n => ?_)
    obtain ⟨m, hm⟩ := (c.d_tendsto.eventually_ge_atTop n).exists
    refine Set.mem_iUnion.2 ⟨m, (c.e m).symm
      (WithLp.toLp p fun k : Fin (c.d m) => if (k : ℕ) < n then f k else 0), lp.ext ?_⟩
    funext k
    change finSeq (WithLp.ofLp (c.e m ((c.e m).symm _))) k = _
    rw [LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range, finSeq]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- **Density in `c₀`** (l. 939–941): a tower in initial-segment coordinates for `p = ∞`
embeds densely and isometrically into `c₀`. -/
theorem nonempty_towerEmbedding_c0 (c : InitCoords ⊤ J) : Nonempty (TowerEmbedding J C0) := by
  refine ⟨{ ι := fun m => (toC0Isom (c.d m)).comp (c.e m).toLinearIsometry
            ι_J := fun m x => ZeroAtInftyContinuousMap.ext fun k => ?_
            dense := Metric.dense_iff.2 fun f ε hε => ?_ }⟩
  · change finSeq (WithLp.ofLp (c.e (m + 1) (J m x))) k = finSeq (WithLp.ofLp (c.e m x)) k
    rw [c.e_J, finSeq_zeroExt ⊤ (c.d_le m)]
  · -- cut `f` off where it is smaller than `ε / 2`
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1
      (tendsto_cocompact_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' f)) (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := (c.d_tendsto.eventually_ge_atTop n).exists
    set x : FinLp ⊤ (Fin (c.d m)) := WithLp.toLp ⊤ fun k => if (k : ℕ) < n then f k else 0
      with hx
    have hxk : ∀ k, finSeq (WithLp.ofLp x) k = if k < n then f k else 0 := fun k => by
      simp only [finSeq, hx]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    refine ⟨toC0 (c.d m) x, ?_, Set.mem_iUnion.2 ⟨m, (c.e m).symm x, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun k => ?_)
        (half_lt_self hε)
      rw [ZeroAtInftyContinuousMap.toBCF_apply, sub_apply, toC0_apply, hxk]
      split_ifs with hkn
      · simp [(half_pos hε).le]
      · have := hn k (not_lt.1 hkn)
        rw [dist_zero_right] at this
        rw [zero_sub, norm_neg]
        exact this.le
    · change toC0 (c.d m) (c.e m ((c.e m).symm x)) = toC0 (c.d m) x
      rw [LinearIsometryEquiv.apply_symm_apply]

end InitCoords

theorem nontrivial_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Nontrivial (SeqLp p) :=
  nontrivial_of_ne (lp.single p 0 (1 : ℂ) : SeqLp p) 0 fun h => by
    have := congrArg (fun f : SeqLp p => (f : ℕ → ℂ) 0) h
    simp at this

theorem nontrivial_c0 : Nontrivial C0 :=
  nontrivial_of_ne (toC0 1 (WithLp.toLp ⊤ fun _ => 1)) 0 fun h => by
    have := congrArg (fun f : C0 => f 0) h
    simp [toC0_apply, finSeq] at this

end TransitiveOperators
