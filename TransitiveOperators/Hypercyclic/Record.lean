module

public import TransitiveOperators.Spectrum.Record
public import TransitiveOperators.Hypercyclic.Exp
public import TransitiveOperators.Hypercyclic.Orbit

/-!
# The power record, and why it gives a hypercyclic `exp (i Q)`

Section 10 of the manuscript, "Inserting the power stages", in the form used here: the power
stage `k` of the draft is merged into the middle of ordinary step `m` (its new coordinates are
extra roots of the step), so the tower is still a `StepTower` and the construction delivers a
`SpecRecord p {0}` whose limit argument (`Spectrum/Record.lean`) gives a transitive
quasinilpotent `T`. A `PowRecord` adds, for every step `m`:

* `V m = 0`: at `K = {0}` there are no spectral insertions (manuscript, §10, "A simultaneous
  endpoint version": "ordinary … steps with the zero middle matrix");
* a time `μ m`, a Taylor degree `deg m` and a tolerance `ξ m ≤ (1/2)^m` with
  `expTail (μ m (bound + 1)) (deg m) ≤ ξ m`; write `h_m = expPoly (μ m i) (deg m)`, the Taylor
  polynomial of `z ↦ e^{i μ_m z}`, and `P_m = sched m` for the scheduled polynomial;
* `est`: on the old level, `(h_m - 1 - P_m)(t (m+1))` is small on `J m (E m)`: this is the
  finite power lemma, `e^{i μ t'} ≈ (1 + P(t)) ⊕ Z` on the copies of the old level;
* `bnd`: `‖(h_m - 1)(t (m+1))‖ ≤ powBound bound P_m`, the uniform bound of the power returns
  (the draft's `‖e^{i m_k R_k}‖ ≤ 1 + max {‖P_k(t_k)‖, C_p + 1} + 2^{-k}`);
* `lip_le`: the radius `r (m+1)` requested by level `m + 1` is small against the Lipschitz
  constant of `h_m - 1` on the ball of radius `bound + 1` (the draft's "at the new center further
  shrink the ball so that `‖e^{i m_k Q} - e^{i m_k R_k}‖ < 2^{-k}`").

## The limit argument

Let `R m → T` be the reference operators of the `SpecRecord`. For `y` in level `m`, with
`x = ι m y = ι (m+1) (J m y)` (`norm_exp_apply_sub_le`):

  `e^{i μ T} x - x - P(T) x = (e^{i μ T} - h(T)) x + (g(T) - g(R (m+1))) x + g(R (m+1)) x`,
  `g = h - 1 - P`.

The first term is at most `expTail (μ ‖T‖) (deg m) ≤ ξ m` (`‖T‖ ≤ bound + 1/2`); the second at
most `(lipConst (h - 1) + lipConst P) ‖T - R (m+1)‖` with `‖T - R (m+1)‖ ≤ r (m+1) (1/2)^(m+2)`;
the third is `ι (m+1) (g(t (m+1)) (J m y))` (polynomial identities extend), at most `ξ m ‖y‖`.
In the same way `‖e^{i μ T}‖ ≤ powBound bound P_m + 3` (`norm_exp_le`), using `V = 0` to bound
the extension of `(h - 1)(t (m+1))` by its value at level `m + 1`. Along the steps `m` with
`sched m = P` (infinitely many, `exists_sched_eq_ge`) the errors tend to `0` and the bound is
fixed, so `x + P(T) x` is in the closure of the orbit of every `x`
(`mem_closure_range_pow_apply`, `PowRecord.mem_closure_orbit`), and the orbit of every `x ≠ 0` is
dense (`dense_range_pow_apply`). Together with `σ(e^{iT}) = {1}` (`spectrum_exp_smul_eq_one`) this
is `HasHypercyclicExponential X` (`PowRecord.hasHypercyclicExponential`).

The draft's strictly increasing times `m_k` are not needed: density only uses that the returns
`U^{μ m} x` approach `x + P(T) x`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

open TowerEmbedding

/-- **Hypercyclic exponentials from uniformly bounded polynomial returns**: the abstract form of
the limit argument of §10, independent of the construction (so shared by the three targets). If
`Q` is a transitive quasinilpotent on a space of dimension at least two and, for every Gaussian
polynomial `P`, the powers of `e^{iQ}` return to `1 + P(Q)` on a dense set with a uniform bound,
then `Q` witnesses `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_returns {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Q : X →L[ℂ] X} (hspec : spectrum ℂ Q = {0})
    (htr : IsTransitive Q) (hX : 1 < Module.rank ℂ X) {D : Set X} (hD : Dense D)
    (hret : ∀ n : ℕ, ∃ C : ℝ, ∀ y ∈ D, ∀ ε > 0, ∃ k : ℕ,
      ‖NormedSpace.exp (Complex.I • Q) ^ k‖ ≤ C ∧
      ‖(NormedSpace.exp (Complex.I • Q) ^ k) y - y - aeval Q (gaussPoly n) y‖ ≤ ε) :
    HasHypercyclicExponential X := by
  refine ⟨Q, hspec, htr, spectrum_exp_smul_eq_one hspec Complex.I, fun x hx => ?_⟩
  refine dense_range_pow_apply htr hX hx fun n => ?_
  obtain ⟨C, hC⟩ := hret n
  have key := mem_closure_range_pow_apply (NormedSpace.exp (Complex.I • Q))
    (1 + aeval Q (gaussPoly n)) hD (C := C) (fun y hy ε hε => ?_) x
  · simpa using key
  obtain ⟨k, hk, hk'⟩ := hC y hy ε hε
  refine ⟨k, hk, ?_⟩
  calc ‖(NormedSpace.exp (Complex.I • Q) ^ k) y - (1 + aeval Q (gaussPoly n)) y‖
      = ‖(NormedSpace.exp (Complex.I • Q) ^ k) y - y - aeval Q (gaussPoly n) y‖ := by
        congr 1
        simp only [_root_.add_apply, one_apply_eq_self]
        abel
    _ ≤ ε := hk'

namespace SpecRecord

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)

/-- A tower with nonzero middles is at least three-dimensional from level `2` on (one middle
vector at level `1`, its two copies and a new middle vector at level `2`), so any space it
embeds in has dimension at least two. -/
theorem one_lt_rank (hK₀ : K.Nonempty) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (𝔈 : TowerEmbedding 𝔯.J X) : 1 < Module.rank ℂ X := by
  obtain ⟨μ, hμ⟩ := hK₀
  obtain ⟨c₀, hc₀, -⟩ := 𝔯.eig 0 μ hμ
  obtain ⟨c₁, hc₁, -⟩ := 𝔯.eig 1 μ hμ
  have hv0 : (𝔯.step 0).midVec c₀ ≠ 0 := by
    intro h
    have := (𝔯.step 0).norm_midVec c₀
    rw [h, norm_zero, hc₀] at this
    norm_num at this
  generalize (𝔯.step 0).midVec c₀ = v at hv0
  have hc₁0 : c₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc₁
    norm_num at hc₁
  have hs : ((scale p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (OrdStep.scale_pos (p := p)).ne'
  have hli : LinearIndependent ℂ ![𝔈.ι 2 ((𝔯.step 1).J v), 𝔈.ι 2 ((𝔯.step 1).midVec c₁)] := by
    rw [LinearIndependent.pair_iff]
    intro α β hαβ
    have h2 : α • (𝔯.step 1).J v + β • (𝔯.step 1).midVec c₁ = 0 := by
      apply (𝔈.ι 2).injective
      rw [map_add, map_smul, map_smul, hαβ, map_zero]
    have h3 : α • (𝔯.step 1).J v + β • (𝔯.step 1).midVec c₁ =
        (𝔯.step 1).tri (α • (scale p : ℂ) • v) (β • c₁) (α • (scale p : ℂ) • v) := by
      rw [OrdStep.J_apply, OrdStep.midVec, ← OrdStep.tri_smul, ← OrdStep.tri_smul,
        ← OrdStep.tri_add]
      simp
    rw [h3, ← (𝔯.step 1).tri_zero] at h2
    have h4 := (𝔯.step 1).equiv.symm.injective h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨h5, h6, -⟩ := h4
    refine ⟨?_, (smul_eq_zero.1 h6).resolve_right hc₁0⟩
    rcases smul_eq_zero.1 h5 with h | h
    · exact h
    · exact absurd ((smul_eq_zero.1 h).resolve_left hs) hv0
  have h2 := hli.cardinal_lift_le_rank
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h2
  exact lt_of_lt_of_le (by norm_num) h2

end SpecRecord

/-- The record of the construction of §7 at `K = {0}` with the power stages of §10 merged into
the middles (see the module docstring). -/
structure PowRecord (p : ℝ≥0∞) extends SpecRecord p {0} where
  /-- no spectral insertions: the middle actions vanish -/
  V_eq_zero : ∀ m, V m = 0
  /-- the time of the power stage of step `m` -/
  μ : ℕ → ℕ
  /-- the Taylor degree of the power stage of step `m` -/
  deg : ℕ → ℕ
  /-- the tolerance of the power stage of step `m` -/
  ξ : ℕ → ℝ
  ξ_le : ∀ m, ξ m ≤ (1 / 2) ^ m
  tail_le : ∀ m, expTail ((μ m : ℝ) * (bound + 1)) (deg m) ≤ ξ m
  /-- the radius requested by level `m + 1` is small against the exponential of step `m` -/
  lip_le : ∀ m,
    lipConst (expPoly ((μ m : ℂ) * Complex.I) (deg m) - 1) (bound + 1) * r (m + 1) ≤ ξ m
  /-- the finite power lemma: `e^{i μ t (m+1)} ≈ 1 + P(t (m+1))` on the old level -/
  est : ∀ m (x : E m),
    ‖aeval (t (m + 1)) (expPoly ((μ m : ℂ) * Complex.I) (deg m) - 1 - sched m) ((step m).J x)‖ ≤
      ξ m * ‖x‖
  /-- the uniform bound of the power returns -/
  bnd : ∀ m,
    ‖aeval (t (m + 1)) (expPoly ((μ m : ℂ) * Complex.I) (deg m) - 1)‖ ≤ powBound bound (sched m)

namespace PowRecord

variable {p : ℝ≥0∞} (𝔯 : PowRecord p)

theorem ξ_nonneg (m : ℕ) : 0 ≤ 𝔯.ξ m :=
  (expTail_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [𝔯.bound_nonneg])) _).trans
    (𝔯.tail_le m)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔯.J X}
  {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))
include hR hT

theorem norm_T_le : ‖T‖ ≤ 𝔯.bound + 1 := by
  have h1 := 𝔯.toSpecRecord.norm_sub_R_le hR hT 0
  have h2 := 𝔯.toSpecRecord.norm_R_le hR 0
  have h3 : ‖T‖ ≤ ‖T - R 0‖ + ‖R 0‖ := by
    simpa using norm_add_le (T - R 0) (R 0)
  norm_num at h1
  linarith

/-- **The returns on the levels.** For `y` in level `m`, `e^{i μ_m T}` moves `ι m y` to
`ι m y + P_m(T) (ι m y)` up to `(3 ξ m + lipConst P_m (bound + 1) (1/2)^(m+2)) ‖y‖`. -/
theorem norm_exp_apply_sub_le [CompleteSpace X] (m : ℕ) (y : 𝔯.E m) :
    ‖NormedSpace.exp (((𝔯.μ m : ℂ) * Complex.I) • T) (𝔈.ι m y) - 𝔈.ι m y -
        aeval T (sched m) (𝔈.ι m y)‖ ≤
      (3 * 𝔯.ξ m + lipConst (sched m) (𝔯.bound + 1) * (1 / 2) ^ (m + 2)) * ‖y‖ := by
  set c : ℂ := (𝔯.μ m : ℂ) * Complex.I with hc
  set h := expPoly c (𝔯.deg m) with hh
  set P := sched m with hP
  have hb := 𝔯.bound_nonneg
  have hTb := 𝔯.norm_T_le hR hT
  have hR1 : ‖R (m + 1)‖ ≤ 𝔯.bound + 1 :=
    (𝔯.toSpecRecord.norm_R_le hR (m + 1)).trans (by linarith)
  have hξ0 := 𝔯.ξ_nonneg m
  have hnc : ‖c‖ = 𝔯.μ m := by simp [hc]
  -- the Taylor tail
  have h1 : ‖NormedSpace.exp (c • T) - aeval T h‖ ≤ 𝔯.ξ m := by
    refine (norm_exp_smul_sub_aeval_expPoly_le c T _).trans
      ((expTail_mono (by positivity) ?_ _).trans (𝔯.tail_le m))
    rw [hnc]
    exact mul_le_mul_of_nonneg_left hTb (Nat.cast_nonneg _)
  -- the passage from `R (m + 1)` to `T`
  have hTR := 𝔯.toSpecRecord.norm_sub_R_le_mul hR hT (m + 1)
  have hTR' := 𝔯.toSpecRecord.norm_sub_R_le hR hT (m + 1)
  have hhalf : ((1 : ℝ) / 2) ^ (m + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ‖aeval T (h - 1) - aeval (R (m + 1)) (h - 1)‖ ≤ 𝔯.ξ m := by
    refine (norm_aeval_sub_aeval_le _ hTb hR1).trans ?_
    have hL := lipConst_nonneg (h - 1) (C := 𝔯.bound + 1) (by linarith)
    calc lipConst (h - 1) (𝔯.bound + 1) * ‖T - R (m + 1)‖
        ≤ lipConst (h - 1) (𝔯.bound + 1) * (𝔯.r (m + 1) * (1 / 2) ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hTR hL
      _ = lipConst (h - 1) (𝔯.bound + 1) * 𝔯.r (m + 1) * (1 / 2) ^ (m + 1 + 1) := by ring
      _ ≤ 𝔯.ξ m * 1 := mul_le_mul (𝔯.lip_le m) hhalf (by positivity) hξ0
      _ = 𝔯.ξ m := mul_one _
  have h3 : ‖aeval T P - aeval (R (m + 1)) P‖ ≤
      lipConst P (𝔯.bound + 1) * (1 / 2) ^ (m + 2) :=
    (norm_aeval_sub_aeval_le _ hTb hR1).trans
      (mul_le_mul_of_nonneg_left hTR' (lipConst_nonneg _ (by linarith)))
  -- the estimate at level `m + 1`
  have h4 : ‖aeval (R (m + 1)) (h - 1 - P) (𝔈.ι m y)‖ ≤ 𝔯.ξ m * ‖y‖ := by
    have hext := ExtendsOp.aeval 𝔈 (hR (m + 1)) (h - 1 - P)
    rw [← 𝔈.ι_J m y, hext (m + 1) le_rfl, LinearIsometry.norm_map]
    simp only [StepTower.iterDiag_self]
    exact 𝔯.est m y
  have hsplit : NormedSpace.exp (c • T) (𝔈.ι m y) - 𝔈.ι m y - aeval T P (𝔈.ι m y) =
      (NormedSpace.exp (c • T) - aeval T h) (𝔈.ι m y) +
        ((aeval T (h - 1) - aeval (R (m + 1)) (h - 1)) (𝔈.ι m y) -
          (aeval T P - aeval (R (m + 1)) P) (𝔈.ι m y)) +
        aeval (R (m + 1)) (h - 1 - P) (𝔈.ι m y) := by
    simp only [map_sub, map_one, _root_.sub_apply, one_apply_eq_self]
    abel
  have hy : ‖𝔈.ι m y‖ = ‖y‖ := LinearIsometry.norm_map _ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have e1 := ((NormedSpace.exp (c • T) - aeval T h).le_opNorm (𝔈.ι m y)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have e2 := (norm_sub_le _ _).trans (add_le_add
    (((aeval T (h - 1) - aeval (R (m + 1)) (h - 1)).le_opNorm (𝔈.ι m y)).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    (((aeval T P - aeval (R (m + 1)) P).le_opNorm (𝔈.ι m y)).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))))
  rw [hy] at e1 e2
  nlinarith [norm_nonneg y]

/-- **The bound of the returns.** -/
theorem norm_exp_le [CompleteSpace X] (m : ℕ) :
    ‖NormedSpace.exp (((𝔯.μ m : ℂ) * Complex.I) • T)‖ ≤ powBound 𝔯.bound (sched m) + 3 := by
  set c : ℂ := (𝔯.μ m : ℂ) * Complex.I with hc
  set h := expPoly c (𝔯.deg m) with hh
  have hb := 𝔯.bound_nonneg
  have hTb := 𝔯.norm_T_le hR hT
  have hR1 : ‖R (m + 1)‖ ≤ 𝔯.bound + 1 :=
    (𝔯.toSpecRecord.norm_R_le hR (m + 1)).trans (by linarith)
  have hξ0 := 𝔯.ξ_nonneg m
  have hξ1 : 𝔯.ξ m ≤ 1 := (𝔯.ξ_le m).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hnc : ‖c‖ = 𝔯.μ m := by simp [hc]
  have h1 : ‖NormedSpace.exp (c • T) - aeval T h‖ ≤ 𝔯.ξ m := by
    refine (norm_exp_smul_sub_aeval_expPoly_le c T _).trans
      ((expTail_mono (by positivity) ?_ _).trans (𝔯.tail_le m))
    rw [hnc]
    exact mul_le_mul_of_nonneg_left hTb (Nat.cast_nonneg _)
  have hTR := 𝔯.toSpecRecord.norm_sub_R_le_mul hR hT (m + 1)
  have hhalf : ((1 : ℝ) / 2) ^ (m + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ‖aeval T (h - 1) - aeval (R (m + 1)) (h - 1)‖ ≤ 𝔯.ξ m := by
    refine (norm_aeval_sub_aeval_le _ hTb hR1).trans ?_
    have hL := lipConst_nonneg (h - 1) (C := 𝔯.bound + 1) (by linarith)
    calc lipConst (h - 1) (𝔯.bound + 1) * ‖T - R (m + 1)‖
        ≤ lipConst (h - 1) (𝔯.bound + 1) * (𝔯.r (m + 1) * (1 / 2) ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hTR hL
      _ = lipConst (h - 1) (𝔯.bound + 1) * 𝔯.r (m + 1) * (1 / 2) ^ (m + 1 + 1) := by ring
      _ ≤ 𝔯.ξ m * 1 := mul_le_mul (𝔯.lip_le m) hhalf (by positivity) hξ0
      _ = 𝔯.ξ m := mul_one _
  -- the extension of `(h - 1)(t (m + 1))` has the norm of its value at level `m + 1`
  have h5 : ‖aeval (R (m + 1)) (h - 1)‖ ≤ powBound 𝔯.bound (sched m) := by
    have hext := ExtendsOp.aeval 𝔈 (hR (m + 1)) (h - 1)
    refine ExtendsOp.norm_le 𝔈 hext fun k hk => ?_
    rw [𝔯.aeval_iterDiag _ _ _ k hk]
    refine 𝔯.norm_iterDiag_le _ _ (𝔯.bnd m) (fun j _ => ?_) k hk
    rw [𝔯.V_eq_zero j, ← coeff_zero_eq_aeval_zero', expPoly_sub_one_coeff_zero, map_zero,
      norm_zero]
    linarith [one_le_powBound 𝔯.bound (sched m)]
  have hsplit : NormedSpace.exp (c • T) = (NormedSpace.exp (c • T) - aeval T h) + 1 +
      ((aeval T (h - 1) - aeval (R (m + 1)) (h - 1)) + aeval (R (m + 1)) (h - 1)) := by
    simp only [map_sub, map_one]
    abel
  rw [hsplit]
  have hone : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc _ ≤ ‖NormedSpace.exp (c • T) - aeval T h‖ + ‖(1 : X →L[ℂ] X)‖ +
        (‖aeval T (h - 1) - aeval (R (m + 1)) (h - 1)‖ + ‖aeval (R (m + 1)) (h - 1)‖) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _)) (norm_add_le _ _))
    _ ≤ _ := by linarith

/-- **Every Gaussian polynomial is a return.** `x + P(T) x` is in the closure of the orbit of
`x` under `e^{iT}`, for every `x` and every Gaussian polynomial `P`. -/
theorem mem_closure_orbit [CompleteSpace X] (x : X) (n : ℕ) :
    x + aeval T (gaussPoly n) x ∈
      closure (Set.range fun k : ℕ => (NormedSpace.exp (Complex.I • T) ^ k) x) := by
  set P := gaussPoly n with hP
  have hb := 𝔯.bound_nonneg
  have key := mem_closure_range_pow_apply (NormedSpace.exp (Complex.I • T))
    (1 + aeval T P) 𝔈.dense (C := powBound 𝔯.bound P + 3) ?_ x
  · simpa using key
  rintro _ hy ε hε
  obtain ⟨m₀, z, rfl⟩ := Set.mem_iUnion.1 hy
  -- the errors at step `m` are at most `(1/2)^m (3 + lipConst P (bound + 1)) ‖z‖`
  have hL0 : 0 ≤ lipConst P (𝔯.bound + 1) := lipConst_nonneg P (by linarith)
  set A := (3 + lipConst P (𝔯.bound + 1)) * ‖z‖ with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (norm_nonneg _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, A * (1 / 2) ^ N ≤ ε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (A + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    have h1 : A * (1 / 2) ^ N ≤ (A + 1) * (ε / (A + 1)) :=
      mul_le_mul (by linarith) hN.le (by positivity) (by linarith)
    rwa [mul_div_cancel₀ _ (by linarith)] at h1
  obtain ⟨m, hm, hsm⟩ := exists_sched_eq_ge n (max m₀ N)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hm)
  have hpowU : NormedSpace.exp (Complex.I • T) ^ 𝔯.μ (m₀ + K) =
      NormedSpace.exp (((𝔯.μ (m₀ + K) : ℂ) * Complex.I) • T) := exp_smul_pow _ _ _
  refine ⟨𝔯.μ (m₀ + K), ?_, ?_⟩
  · rw [hpowU]
    exact (𝔯.norm_exp_le hR hT (m₀ + K)).trans (by rw [hsm])
  · have hz : 𝔈.ι m₀ z = 𝔈.ι (m₀ + K) (Jpow 𝔯.J m₀ K z) := (𝔈.ι_Jpow m₀ K z).symm
    have hnorm : ‖Jpow 𝔯.J m₀ K z‖ = ‖z‖ := LinearIsometry.norm_map _ _
    have hest := 𝔯.norm_exp_apply_sub_le hR hT (m₀ + K) (Jpow 𝔯.J m₀ K z)
    rw [← hz, hnorm, hsm] at hest
    have hpow : ((1 : ℝ) / 2) ^ (m₀ + K) ≤ (1 / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hm)
    have hpow2 : ((1 : ℝ) / 2) ^ (m₀ + K + 2) ≤ (1 / 2) ^ (m₀ + K) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hξ := 𝔯.ξ_le (m₀ + K)
    have hbound : (3 * 𝔯.ξ (m₀ + K) + lipConst P (𝔯.bound + 1) * (1 / 2) ^ (m₀ + K + 2)) *
        ‖z‖ ≤ A * (1 / 2) ^ N := by
      rw [hA]
      have : 3 * 𝔯.ξ (m₀ + K) + lipConst P (𝔯.bound + 1) * (1 / 2) ^ (m₀ + K + 2) ≤
          (3 + lipConst P (𝔯.bound + 1)) * (1 / 2) ^ N := by
        nlinarith
      nlinarith [norm_nonneg z]
    rw [hpowU]
    calc ‖(NormedSpace.exp (((𝔯.μ (m₀ + K) : ℂ) * Complex.I) • T)) (𝔈.ι m₀ z) -
          (1 + aeval T P) (𝔈.ι m₀ z)‖
        = ‖NormedSpace.exp (((𝔯.μ (m₀ + K) : ℂ) * Complex.I) • T) (𝔈.ι m₀ z) - 𝔈.ι m₀ z -
            aeval T P (𝔈.ι m₀ z)‖ := by
          congr 1
          simp only [_root_.add_apply, one_apply_eq_self]
          abel
      _ ≤ ε := hest.trans (hbound.trans hN)

end PowRecord

/-- **The limit argument of §10.** A power record and a dense embedding of its tower in a
Banach space `X` give a transitive quasinilpotent `Q` on `X` with `σ(e^{iQ}) = {1}` and every
nonzero orbit of `e^{iQ}` dense. -/
theorem PowRecord.hasHypercyclicExponential {p : ℝ≥0∞} (𝔯 : PowRecord p) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (𝔈 : TowerEmbedding 𝔯.J X) :
    HasHypercyclicExponential X := by
  obtain ⟨R, hR⟩ := 𝔯.toSpecRecord.exists_ref 𝔈
  obtain ⟨T, hT⟩ := 𝔯.toSpecRecord.exists_tendsto_R hR
  have hspec : spectrum ℂ T = {0} :=
    (𝔯.toSpecRecord.spectrum_subset hR hT isCompact_singleton (Set.singleton_nonempty 0)).antisymm
      (𝔯.toSpecRecord.subset_spectrum hR hT)
  have htr : IsTransitive T := 𝔯.toSpecRecord.isTransitive hR hT
  refine ⟨T, hspec, htr, spectrum_exp_smul_eq_one hspec Complex.I, fun x hx => ?_⟩
  exact dense_range_pow_apply htr (𝔯.toSpecRecord.one_lt_rank (Set.singleton_nonempty 0) 𝔈) hx
    (𝔯.mem_closure_orbit hR hT x)

end TransitiveOperators
