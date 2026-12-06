module

public import TransitiveOperators.Statement
public import TransitiveOperators.Basic.Transitive

/-!
# The coordinate duality between `c₀` and `ℓ^1`

Manuscript l. 1907–1918. The duals are complex-linear and the pairing is the bilinear coordinate
pairing `⟨f, x⟩ = ∑ f_i x_i` (no conjugation), so the adjoint of `T` on `c₀` is its transpose on
`ℓ^1` and `σ(T^*) = σ(T)`.

* `pairC0 f`: the functional `y ↦ ∑' i, f i * y i` on `c₀` for `f ∈ ℓ^1`, of norm `≤ ‖f‖₁`;
  it determines `f` (`eq_zero_of_pairC0_eq_zero`, tested on the unit vectors `unitC0 i`).
* `exists_adjoint_c0`: every operator on `c₀` has a Banach adjoint on `ℓ^1` for the coordinate
  pairing (`c₀^* = ℓ^1`, the half needed here: `(S f)_i = ⟨f, T e_i⟩`);
  `pairC0_aeval_adjoint` extends the defining identity to polynomials.
* `exists_bounded_rep_seqLp_one`: every functional on `ℓ^1` is `g ↦ ∑' i, g i * x i` for a
  bounded `x` (`(ℓ^1)^* = ℓ^∞`, the easy half: `x i` is the value on the `i`-th unit vector).
* `isTransitive_of_forall_dual` (l. 1910–1916): an operator on a normed space is transitive as
  soon as every functional annihilating the polynomial orbit of a nonzero vector vanishes;
  Hahn–Banach for the closed cyclic subspace (`exists_dual_ne_zero_of_ne_top`). This is how
  norm-closed (not only weak-star closed) invariant subspaces of `ℓ^1` are excluded: the
  annihilating functional is a vector `x ∈ ℓ^∞ = (ℓ^1)^*`, and the weak-star totality of the
  orbit of `x` under `T^{**}` (`SeqRecord.eq_zero_of_thread`) forces `f = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### Summability of the pairing -/

theorem summable_norm_seqLp_one (f : SeqLp 1) : Summable fun i => ‖f i‖ := by
  have h := (lp.memℓp f).summable (p := 1) (by norm_num)
  simpa using h

theorem norm_seqLp_one_eq_tsum (f : SeqLp 1) : ‖f‖ = ∑' i, ‖f i‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp

theorem norm_apply_le_norm_c0 (y : C0) (i : ℕ) : ‖y i‖ ≤ ‖y‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm y.toBCF i
  rwa [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h

theorem summable_seqLp_one_mul (f : SeqLp 1) {x : ℕ → ℂ} {C : ℝ} (hx : ∀ i, ‖x i‖ ≤ C) :
    Summable fun i => f i * x i :=
  Summable.of_norm_bounded ((summable_norm_seqLp_one f).mul_right C) fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

theorem norm_tsum_seqLp_one_mul_le (f : SeqLp 1) {x : ℕ → ℂ} {C : ℝ} (hx : ∀ i, ‖x i‖ ≤ C) :
    ‖∑' i, f i * x i‖ ≤ ‖f‖ * C := by
  have hs := summable_norm_seqLp_one f
  have hb : ∀ i, ‖f i * x i‖ ≤ ‖f i‖ * C := fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  have hs' : Summable fun i => ‖f i * x i‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb (hs.mul_right C)
  rw [norm_seqLp_one_eq_tsum, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hb hs' (hs.mul_right C))

/-! ### The functional of `f ∈ ℓ^1` on `c₀` -/

/-- `y ↦ ∑' i, f i * y i` on `c₀`, for `f ∈ ℓ^1` (the coordinate pairing, l. 1910). -/
def pairC0 (f : SeqLp 1) : C0 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' i, f i * y i
      map_add' := fun y y' => by
        simp only [add_apply, mul_add]
        exact (summable_seqLp_one_mul f (norm_apply_le_norm_c0 y)).tsum_add
          (summable_seqLp_one_mul f (norm_apply_le_norm_c0 y'))
      map_smul' := fun c y => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        exact tsum_congr fun i => by ring }
    ‖f‖ fun y => norm_tsum_seqLp_one_mul_le f (norm_apply_le_norm_c0 y)

theorem pairC0_apply (f : SeqLp 1) (y : C0) : pairC0 f y = ∑' i, f i * y i := rfl

theorem pairC0_add (f g : SeqLp 1) (y : C0) : pairC0 (f + g) y = pairC0 f y + pairC0 g y := by
  simp only [pairC0_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  exact (summable_seqLp_one_mul f (norm_apply_le_norm_c0 y)).tsum_add
    (summable_seqLp_one_mul g (norm_apply_le_norm_c0 y))

theorem pairC0_smul (a : ℂ) (f : SeqLp 1) (y : C0) : pairC0 (a • f) y = a * pairC0 f y := by
  simp only [pairC0_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by ring

/-- A finitely supported sequence as an element of `c₀`. -/
def finC0 (n : ℕ) (y : ℕ → ℂ) : C0 :=
  ⟨⟨fun k => if k < n then y k else 0, continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨n, fun k hk => (ite_eq_right (not_lt.2 hk)).symm⟩)⟩

theorem finC0_apply (n : ℕ) (y : ℕ → ℂ) (k : ℕ) : finC0 n y k = if k < n then y k else 0 := rfl

/-- The `i`-th unit vector of `c₀`. -/
def unitC0 (i : ℕ) : C0 := finC0 (i + 1) fun k => if k = i then 1 else 0

theorem unitC0_apply (i k : ℕ) : unitC0 i k = if k = i then 1 else 0 := by
  rw [unitC0, finC0_apply]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem pairC0_unitC0 (f : SeqLp 1) (i : ℕ) : pairC0 f (unitC0 i) = f i := by
  rw [pairC0_apply]
  simp only [unitC0_apply, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq i _

/-- `f ∈ ℓ^1` is determined by its functional on `c₀`. -/
theorem eq_zero_of_pairC0_eq_zero {f : SeqLp 1} (h : pairC0 f = 0) : f = 0 := by
  ext i
  rw [← pairC0_unitC0, h]
  rfl

theorem finC0_succ (n : ℕ) (y : ℕ → ℂ) : finC0 (n + 1) y = finC0 n y + y n • unitC0 n := by
  ext k
  simp only [add_apply, smul_apply, finC0_apply, unitC0_apply, smul_eq_mul]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [h, h.trans (Nat.lt_succ_self n), h.ne]
  · simp
  · simp [show ¬ k < n + 1 by omega, show ¬ k < n by omega, h.ne']

/-- A finitely supported sequence is a combination of unit vectors. -/
theorem finC0_eq_sum (n : ℕ) (y : ℕ → ℂ) : finC0 n y = ∑ i ∈ Finset.range n, y i • unitC0 i := by
  induction n with
  | zero =>
    ext k
    simp [finC0_apply]
  | succ n ih => rw [finC0_succ, ih, Finset.sum_range_succ]

theorem norm_finC0_le (n : ℕ) {y : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hy : ∀ i, ‖y i‖ ≤ C) :
    ‖finC0 n y‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hC).2 fun k => ?_
  rw [ZeroAtInftyContinuousMap.toBCF_apply, finC0_apply]
  split_ifs
  · exact hy k
  · simpa using hC

/-- The truncations of `x ∈ c₀` converge to `x`. -/
theorem tendsto_finC0 (x : C0) : Tendsto (fun n => finC0 n fun k => x k) atTop (𝓝 x) := by
  have hx : Tendsto (fun k => x k) atTop (𝓝 0) := by
    have h := ZeroAtInftyContinuousMap.zero_at_infty' x
    rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun k => ?_)
    (half_lt_self hε)
  rw [ZeroAtInftyContinuousMap.toBCF_apply, sub_apply, finC0_apply]
  split_ifs with hk
  · simp [(half_pos hε).le]
  · have h := hN k (hn.trans (not_lt.1 hk))
    rw [dist_zero_right] at h
    rw [zero_sub, norm_neg]
    exact h.le

/-! ### Adjoints for the coordinate pairing -/

/-- **The Banach adjoint on `ℓ^1` of an operator on `c₀`** (l. 1910; `c₀^* = ℓ^1`, the half
needed here): `(S f)_i = ⟨f, T e_i⟩`. Testing `T` on `∑_{i<n} sgn((S f)_i)^* e_i`, of norm `≤ 1`,
gives `∑_{i<n} |(S f)_i| ≤ ‖T‖ ‖f‖₁`, so `S f ∈ ℓ^1`; the identity holds on finitely supported
vectors and passes to the limit along the truncations `finC0 n x → x`. -/
theorem exists_adjoint_c0 (T : C0 →L[ℂ] C0) :
    ∃ S : SeqLp 1 →L[ℂ] SeqLp 1, ∀ (f : SeqLp 1) (x : C0),
      ∑' i, (S f) i * x i = ∑' i, f i * (T x) i := by
  set s : SeqLp 1 → ℕ → ℂ := fun f i => pairC0 f (T (unitC0 i)) with hs
  have hsum : ∀ f n (y : ℕ → ℂ),
      pairC0 f (T (finC0 n y)) = ∑ i ∈ Finset.range n, s f i * y i := by
    intro f n y
    rw [finC0_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  -- the partial sums of `|(S f)_i|` are bounded by `‖T‖ ‖f‖`
  have hpart : ∀ f n, ∑ i ∈ Finset.range n, ‖s f i‖ ≤ ‖T‖ * ‖f‖ := by
    intro f n
    set σ : ℕ → ℂ := fun i => if s f i = 0 then 0 else starRingEnd ℂ (s f i) / (‖s f i‖ : ℂ)
      with hσ
    have hσ1 : ∀ i, ‖σ i‖ ≤ 1 := fun i => by
      simp only [hσ]
      split_ifs with h
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.2 h)]
    have hσs : ∀ i, s f i * σ i = (‖s f i‖ : ℂ) := fun i => by
      simp only [hσ]
      split_ifs with h
      · simp [h]
      · have hn : (‖s f i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
        rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn]
        push_cast
        ring
    have h1 : ((∑ i ∈ Finset.range n, ‖s f i‖ : ℝ) : ℂ) = pairC0 f (T (finC0 n σ)) := by
      rw [hsum]
      push_cast
      exact Finset.sum_congr rfl fun i _ => (hσs i).symm
    have h2 : ‖pairC0 f (T (finC0 n σ))‖ ≤ ‖T‖ * ‖f‖ :=
      calc ‖pairC0 f (T (finC0 n σ))‖ ≤ ‖f‖ * ‖T (finC0 n σ)‖ :=
            norm_tsum_seqLp_one_mul_le f (norm_apply_le_norm_c0 _)
        _ ≤ ‖f‖ * (‖T‖ * 1) := by
            gcongr
            exact T.le_opNorm_of_le (norm_finC0_le n zero_le_one hσ1)
        _ = ‖T‖ * ‖f‖ := by ring
    have h3 := congrArg norm h1
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h3
    linarith
  have hmem : ∀ f, Memℓp (s f) 1 := fun f => by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact summable_of_sum_range_le (fun i => norm_nonneg _) (hpart f)
  let S₀ : SeqLp 1 →ₗ[ℂ] SeqLp 1 :=
    { toFun := fun f => ⟨s f, hmem f⟩
      map_add' := fun f g => lp.ext (funext fun i => pairC0_add f g _)
      map_smul' := fun a f => lp.ext (funext fun i => pairC0_smul a f _) }
  have hnorm : ∀ f, ‖S₀ f‖ ≤ ‖T‖ * ‖f‖ := fun f => by
    rw [norm_seqLp_one_eq_tsum]
    exact Real.tsum_le_of_sum_range_le (fun i => norm_nonneg _) (hpart f)
  refine ⟨S₀.mkContinuous ‖T‖ hnorm, fun f x => ?_⟩
  -- both sides are limits of `⟨f, T (finC0 n x)⟩`
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range n, s f i * x i) atTop
      (𝓝 (∑' i, s f i * x i)) :=
    (summable_seqLp_one_mul (S₀ f) (norm_apply_le_norm_c0 x)).tendsto_sum_tsum_nat
  have hr : Tendsto (fun n => pairC0 f (T (finC0 n fun k => x k))) atTop
      (𝓝 (pairC0 f (T x))) :=
    ((pairC0 f).continuous.comp T.continuous).continuousAt.tendsto.comp (tendsto_finC0 x)
  simp only [hsum] at hr
  exact tendsto_nhds_unique hl hr

/-- The adjoint identity for polynomials. -/
theorem pairC0_aeval_adjoint {T : C0 →L[ℂ] C0} {S : SeqLp 1 →L[ℂ] SeqLp 1}
    (hS : ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i) (g : ℂ[X])
    (f : SeqLp 1) (x : C0) : pairC0 (aeval S g f) x = pairC0 f (aeval T g x) := by
  have hS' : ∀ f x, pairC0 (S f) x = pairC0 f (T x) := hS
  induction g using Polynomial.induction_on generalizing f x with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_smul,
      pairC0_smul, smul_eq_mul]
  | add p q hp hq =>
    simp only [map_add, add_apply, pairC0_add, hp, hq]
  | monomial n a h =>
    have eS : aeval S (C a * X ^ (n + 1)) = aeval S (C a * X ^ n) * S := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have eT : aeval T (C a * X ^ (n + 1)) = T * aeval T (C a * X ^ n) := by
      rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X]
    rw [eS, eT, mul_apply_eq_comp, mul_apply_eq_comp, h, hS']

/-! ### `(ℓ^1)^* = ℓ^∞` (the easy half) -/

/-- Every functional on `ℓ^1` is the pairing with a bounded sequence, its values on the unit
vectors. -/
theorem exists_bounded_rep_seqLp_one (ψ : SeqLp 1 →L[ℂ] ℂ) :
    ∃ x : ℕ → ℂ, (∀ i, ‖x i‖ ≤ ‖ψ‖) ∧ ∀ g : SeqLp 1, ψ g = ∑' i, g i * x i := by
  refine ⟨fun i => ψ (lp.single 1 i 1), fun i => ?_, fun g => ?_⟩
  · refine (ψ.le_opNorm _).trans (le_of_eq ?_)
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
  · have h := (lp.hasSum_single ENNReal.one_ne_top g).mapL ψ
    refine h.tsum_eq.symm.trans (tsum_congr fun i => ?_)
    have hs : lp.single (E := fun _ : ℕ => ℂ) 1 i (g i) =
        g i • lp.single (E := fun _ : ℕ => ℂ) 1 i 1 := by
      have := lp.single_smul (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) 1 i (g i) (1 : ℂ)
      simpa using this
    calc ψ (lp.single 1 i (g i)) = ψ (g i • lp.single (E := fun _ : ℕ => ℂ) 1 i 1) :=
          congrArg ψ hs
      _ = g i * ψ (lp.single 1 i 1) := by rw [map_smul, smul_eq_mul]

/-! ### Transitivity from the dual side -/

/-- Hahn–Banach for a closed proper subspace: a nonzero functional vanishing on it. -/
theorem exists_dual_ne_zero_of_ne_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) (hM : IsClosed (M : Set X)) (hne : M ≠ ⊤) :
    ∃ ψ : X →L[ℂ] ℂ, ψ ≠ 0 ∧ ∀ y ∈ M, ψ y = 0 := by
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hne)
  have : IsClosed (M : Set X) := hM
  have hq : (Submodule.Quotient.mk x : X ⧸ M) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hq
  refine ⟨g.comp M.mkQL, fun h => hg ?_, fun y hy => ?_⟩
  · have := congrArg (fun ψ : X →L[ℂ] ℂ => ψ x) h
    simpa using this
  · simp [(Submodule.Quotient.mk_eq_zero M).2 hy]

/-- **Transitivity from the dual side** (l. 1910–1916): if every functional annihilating the
polynomial orbit of a nonzero vector vanishes, the operator is transitive. -/
theorem isTransitive_of_forall_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X)
    (h : ∀ f : X, f ≠ 0 → ∀ ψ : X →L[ℂ] ℂ, (∀ g : ℂ[X], ψ (aeval S g f) = 0) → ψ = 0) :
    IsTransitive S := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro f hf
  by_contra hne
  obtain ⟨ψ, hψ0, hψ⟩ :=
    exists_dual_ne_zero_of_ne_top (cyclicSubspace S f) (isClosed_cyclicSubspace S f) hne
  exact hψ0 (h f hf ψ fun g => hψ _ (aeval_mem_cyclicSubspace S f g))

end TransitiveOperators
