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
* `exists_adjoint_c0` (**leaf**): every operator on `c₀` has a Banach adjoint on `ℓ^1` for the
  coordinate pairing (`c₀^* = ℓ^1`); `pairC0_aeval_adjoint` extends the defining identity to
  polynomials.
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

/-! ### Adjoints for the coordinate pairing -/

/-- **The Banach adjoint on `ℓ^1` of an operator on `c₀`** (l. 1910; the leaf `c₀^* = ℓ^1`).

Proof sketch: put `(S f)_i = ∑'_j f_j (T e_i)_j = pairC0 f (T (unitC0 i))`. For `n` and the
vector `x = ∑_{i<n} conj(sgn (S f)_i) e_i` of norm `≤ 1` in `c₀`,
`∑_{i<n} |(S f)_i| = pairC0 f (T x) ≤ ‖T‖ ‖f‖₁`, so `S f ∈ ℓ^1` with `‖S f‖₁ ≤ ‖T‖ ‖f‖₁`, and `S`
is linear. Both sides of the identity are continuous in `x ∈ c₀` (`norm_tsum_seqLp_one_mul_le`)
and agree on the finitely supported `x` (finite sums); these are dense in `c₀` (as in
`InitCoords.nonempty_towerEmbedding_c0`). -/
theorem exists_adjoint_c0 (T : C0 →L[ℂ] C0) :
    ∃ S : SeqLp 1 →L[ℂ] SeqLp 1, ∀ (f : SeqLp 1) (x : C0),
      ∑' i, (S f) i * x i = ∑' i, f i * (T x) i := by
  sorry

/-- The adjoint identity for polynomials. -/
theorem pairC0_aeval_adjoint {T : C0 →L[ℂ] C0} {S : SeqLp 1 →L[ℂ] SeqLp 1}
    (hS : ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i) (g : ℂ[X])
    (f : SeqLp 1) (x : C0) : pairC0 (aeval S g f) x = pairC0 f (aeval T g x) := by
  have hS' : ∀ f x, pairC0 (S f) x = pairC0 f (T x) := hS
  have hadd : ∀ (f₁ f₂ : SeqLp 1) (y : C0),
      pairC0 (f₁ + f₂) y = pairC0 f₁ y + pairC0 f₂ y := fun f₁ f₂ y => by
    simp only [pairC0_apply, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_seqLp_one_mul f₁ (norm_apply_le_norm_c0 y)).tsum_add
      (summable_seqLp_one_mul f₂ (norm_apply_le_norm_c0 y))
  have hsmul : ∀ (a : ℂ) (f : SeqLp 1) (y : C0), pairC0 (a • f) y = a * pairC0 f y :=
    fun a f y => by
      simp only [pairC0_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [← tsum_mul_left]
      exact tsum_congr fun i => by ring
  induction g using Polynomial.induction_on generalizing f x with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_smul,
      hsmul, smul_eq_mul]
  | add p q hp hq =>
    simp only [map_add, add_apply, hadd, hp, hq]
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
