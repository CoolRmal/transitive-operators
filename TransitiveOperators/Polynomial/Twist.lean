module

public import TransitiveOperators.Spectrum.Record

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
  sorry

end TwistData

end TransitiveOperators
