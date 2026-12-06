module

public import TransitiveOperators.Spectrum.Record
public import TransitiveOperators.Polynomial.ShortStar

/-!
# Twisting symmetries of a record (§12)

Section 12 of the manuscript ("The limit and the square problem", "Preserving the exclusions").
The graded constructions keep, at every level `m ≥ m₀`, an operator `U m` that twists the level
operator by a fixed scalar: `U m · t m = ζ · t m · U m`. For the square problem `U m` is the
grading itself (`ζ = -1`); for an excluded prime `ℓ` it is the power `G ^ (q / ℓ)` of the grading
of order `q` (`ζ = e^{2πi/ℓ}`). The steps act on these operators like on the reference
operators: `U (m + 1) = diag (U m) (Umid m) (U m)` with middle parts of norm at most `1`.

Consequences for the limit operator `T` of a record (see `Spectrum/RecordLimit.lean` for `R` and
`T`):

* the family `U` is `iterDiag Umid m₀ (U m₀)`, hence compatible and bounded, and extends to `Û`;
* `Û R m = ζ R m Û` for `m ≥ m₀` (the reference operators are `t m` copied on both slots with the
  middle actions `V`, which `Umid` twists as well), hence `Û T = ζ T Û` by norm convergence;
* **exclusion**: if `ζ ^ ℓ = 1 ≠ ζ`, then `Û` commutes with `T ^ ℓ`, and its fixed space is a
  closed subspace invariant under every polynomial in `T ^ ℓ`; it contains `ι v` and not
  `ι (t v)` (since `Û ι (t v) = ζ ι (t v)`), so no polynomial in `T ^ ℓ` is transitive.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The root of unity `e^{2πi/q}`. -/
def rootQ (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

theorem isPrimitiveRoot_rootQ {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (rootQ q) q :=
  Complex.isPrimitiveRoot_exp q hq

theorem rootQ_two : rootQ 2 = -1 := by
  rw [rootQ, show (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `(e^{2πi/q}) ^ (q / ℓ) = e^{2πi/ℓ}` for `ℓ ∣ q`. -/
theorem rootQ_pow_div {q ℓ : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) : rootQ q ^ (q / ℓ) = rootQ ℓ := by
  obtain ⟨k, rfl⟩ := hℓ
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hq
  have hk0 : k ≠ 0 := by rintro rfl; simp at hq
  have hℓ0' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ0
  have hk0' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hℓ0), rootQ, rootQ, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

/-- A symmetry of a record from level `m₀` on that twists the level operators by `ζ`. -/
structure TwistData {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K) (ζ : ℂ) where
  /-- the first level of the symmetry -/
  m₀ : ℕ
  /-- the symmetry on the levels -/
  U : ∀ m, 𝔯.E m →L[ℂ] 𝔯.E m
  /-- its middle parts -/
  Umid : ∀ m, 𝔯.M m →L[ℂ] 𝔯.M m
  norm_Umid_le : ∀ m, m₀ ≤ m → ‖Umid m‖ ≤ 1
  U_succ : ∀ m, m₀ ≤ m → U (m + 1) = (𝔯.step m).diag (U m) (Umid m) (U m)
  comm : ∀ m, m₀ ≤ m → U m * 𝔯.t m = ζ • (𝔯.t m * U m)
  comm_V : ∀ m, m₀ ≤ m → Umid m * 𝔯.V m = ζ • (𝔯.V m * Umid m)
  /-- a vector of level `m₀` fixed by the symmetry and not killed by `t m₀` -/
  v : 𝔯.E m₀
  U_v : U m₀ v = v
  t_v : 𝔯.t m₀ v ≠ 0

namespace TwistData

variable {p : ℝ≥0∞} {K : Set ℂ} {𝔯 : SpecRecord p K} {ζ : ℂ} (𝔲 : TwistData 𝔯 ζ)

/-- From level `m₀` on the symmetry is the family `iterDiag Umid m₀ (U m₀)`. -/
theorem U_eq_iterDiag (m : ℕ) (hm : 𝔲.m₀ ≤ m) :
    𝔲.U m = 𝔯.iterDiag 𝔲.Umid 𝔲.m₀ (𝔲.U 𝔲.m₀) m := by
  induction m, hm using Nat.le_induction with
  | base => rw [StepTower.iterDiag_self]
  | succ m hm ih => rw [𝔲.U_succ m hm, StepTower.iterDiag_succ _ _ _ hm, ih]

theorem norm_U_le (m : ℕ) (hm : 𝔲.m₀ ≤ m) : ‖𝔲.U m‖ ≤ max ‖𝔲.U 𝔲.m₀‖ 1 := by
  rw [𝔲.U_eq_iterDiag m hm]
  exact 𝔯.norm_iterDiag_le _ _ (le_max_left _ _)
    (fun k hk => (𝔲.norm_Umid_le k hk).trans (le_max_right _ _)) m hm

/-- The symmetry twists the reference families: `U k · iterDiag V m (t m) k` is `ζ` times the
product in the other order, for `m₀ ≤ m ≤ k`. -/
theorem U_mul_iterDiag {m : ℕ} (hm : 𝔲.m₀ ≤ m) (k : ℕ) (hk : m ≤ k) :
    𝔲.U k * 𝔯.iterDiag 𝔯.V m (𝔯.t m) k = ζ • (𝔯.iterDiag 𝔯.V m (𝔯.t m) k * 𝔲.U k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [StepTower.iterDiag_self]; exact 𝔲.comm m hm
  | succ k hk ih =>
    rw [𝔲.U_succ k (hm.trans hk), StepTower.iterDiag_succ _ _ _ hk, OrdStep.diag_mul,
      OrdStep.diag_mul, ih, 𝔲.comm_V k (hm.trans hk), OrdStep.diag_smul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding 𝔯.J X)

/-- The symmetry extends to the completion. -/
theorem exists_extendsOp [CompleteSpace X] : ∃ Û : X →L[ℂ] X, 𝔈.ExtendsOp 𝔲.m₀ 𝔲.U Û := by
  obtain ⟨Û, hÛ⟩ := 𝔈.exists_extendsOp (𝔯.isCompat_iterDiag 𝔲.Umid 𝔲.m₀ (𝔲.U 𝔲.m₀))
    (fun m hm => 𝔯.norm_iterDiag_le _ _ (le_max_left _ _)
      (fun k hk => (𝔲.norm_Umid_le k hk).trans (le_max_right _ _)) m hm)
  exact ⟨Û, TowerEmbedding.ExtendsOp.congr 𝔈 hÛ fun m hm => 𝔲.U_eq_iterDiag m hm⟩

variable {𝔈} {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {Û : X →L[ℂ] X} (hÛ : 𝔈.ExtendsOp 𝔲.m₀ 𝔲.U Û)
include hR hÛ

/-- `Û R m = ζ R m Û` for `m ≥ m₀`. -/
theorem mul_R (m : ℕ) (hm : 𝔲.m₀ ≤ m) : Û * R m = ζ • (R m * Û) := by
  have h1 := TowerEmbedding.ExtendsOp.mul 𝔈 (TowerEmbedding.ExtendsOp.mono 𝔈 hÛ hm) (hR m)
  have h2 := TowerEmbedding.ExtendsOp.smul 𝔈
    (TowerEmbedding.ExtendsOp.mul 𝔈 (hR m) (TowerEmbedding.ExtendsOp.mono 𝔈 hÛ hm)) ζ
  exact TowerEmbedding.ExtendsOp.unique 𝔈 h1
    (TowerEmbedding.ExtendsOp.congr 𝔈 h2 fun k hk => 𝔲.U_mul_iterDiag hm k hk)

/-- `Û T = ζ T Û` for the limit `T` of the reference operators. -/
theorem mul_T {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T)) : Û * T = ζ • (T * Û) := by
  have h1 : Tendsto (fun m => Û * R m) atTop (𝓝 (Û * T)) := hT.const_mul Û
  have h2 : Tendsto (fun m => ζ • (R m * Û)) atTop (𝓝 (ζ • (T * Û))) :=
    (hT.mul_const Û).const_smul ζ
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  exact eventually_atTop.2 ⟨𝔲.m₀, fun m hm => 𝔲.mul_R hR hÛ m hm⟩

/-- **Exclusion.** If `ζ ^ ℓ = 1` and `ζ ≠ 1`, no polynomial in `T ^ ℓ` is transitive: the fixed
space of `Û` is closed, invariant under `T ^ ℓ`, contains `ι v ≠ 0` and not `ι (t v)`. -/
theorem not_isTransitive_aeval_expand {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T)) {ℓ : ℕ}
    (hζℓ : ζ ^ ℓ = 1) (hζ : ζ ≠ 1) (h : ℂ[X]) : ¬ IsTransitive (aeval T (expand ℂ ℓ h)) := by
  intro htr
  -- `Û T ^ n = ζ ^ n T ^ n Û`, hence `Û` commutes with `T ^ ℓ` and with its polynomials
  have hpow : ∀ n : ℕ, Û * T ^ n = ζ ^ n • (T ^ n * Û) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, mul_one, one_mul]
    | succ n ih =>
      rw [pow_succ T n, ← mul_assoc, ih, smul_mul_assoc, mul_assoc (T ^ n) Û T,
        𝔲.mul_T hR hÛ hT, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]
  have hcomm : Commute (T ^ ℓ) Û := by
    have h1 := hpow ℓ
    rw [hζℓ, one_smul] at h1
    exact h1.symm
  have hcommA : ∀ g : ℂ[X], Commute (aeval (T ^ ℓ) g) Û := by
    intro g
    induction g using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add_left hg
    | monomial n c =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_left c Û).mul_left (hcomm.pow_left n)
  -- the fixed space of `Û`
  set M : Submodule ℂ X := LinearMap.ker ((Û - 1 : X →L[ℂ] X) : X →ₗ[ℂ] X) with hMdef
  have hmem : ∀ x, x ∈ M ↔ Û x = x := fun x => by
    rw [hMdef, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, _root_.sub_apply,
      one_apply_eq_self, sub_eq_zero]
  have hinv : ∀ x ∈ M, aeval T (expand ℂ ℓ h) x ∈ M := by
    intro x hx
    rw [hmem] at hx ⊢
    rw [expand_aeval]
    calc Û (aeval (T ^ ℓ) h x) = (Û * aeval (T ^ ℓ) h) x := rfl
      _ = (aeval (T ^ ℓ) h * Û) x := by rw [(hcommA h).eq]
      _ = aeval (T ^ ℓ) h x := by rw [mul_apply_eq_comp, hx]
  -- it contains `ι v ≠ 0` and not `ι (t v)`
  have hv : 𝔈.ι 𝔲.m₀ 𝔲.v ∈ M := by
    rw [hmem, hÛ 𝔲.m₀ le_rfl, 𝔲.U_v]
  have hv0 : 𝔈.ι 𝔲.m₀ 𝔲.v ≠ 0 := by
    intro h0
    apply 𝔲.t_v
    have h1 : 𝔲.v = 0 := (𝔈.ι 𝔲.m₀).injective (h0.trans (map_zero _).symm)
    rw [h1, map_zero]
  have htv : 𝔈.ι 𝔲.m₀ (𝔯.t 𝔲.m₀ 𝔲.v) ∉ M := by
    rw [hmem, hÛ 𝔲.m₀ le_rfl]
    intro heq
    have h1 : 𝔲.U 𝔲.m₀ (𝔯.t 𝔲.m₀ 𝔲.v) = ζ • 𝔯.t 𝔲.m₀ 𝔲.v := by
      have h2 := congrArg (fun A : 𝔯.E 𝔲.m₀ →L[ℂ] 𝔯.E 𝔲.m₀ => A 𝔲.v) (𝔲.comm 𝔲.m₀ le_rfl)
      simp only [mul_apply_eq_comp, _root_.smul_apply, 𝔲.U_v] at h2
      exact h2
    have h3 : 𝔲.U 𝔲.m₀ (𝔯.t 𝔲.m₀ 𝔲.v) = 𝔯.t 𝔲.m₀ 𝔲.v := (𝔈.ι 𝔲.m₀).injective heq
    have h4 : (ζ - 1) • 𝔯.t 𝔲.m₀ 𝔲.v = 0 := by rw [sub_smul, one_smul, ← h1, h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact hζ (sub_eq_zero.1 h5)
    · exact 𝔲.t_v h5
  rcases htr M (ContinuousLinearMap.isClosed_ker (Û - 1)) hinv with hbot | htop
  · rw [hbot, Submodule.mem_bot] at hv
    exact hv0 hv
  · exact htv (htop ▸ Submodule.mem_top)

end TwistData

end TransitiveOperators
