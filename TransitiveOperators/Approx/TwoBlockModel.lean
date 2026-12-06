module

public import TransitiveOperators.Approx.Room
public import TransitiveOperators.Approx.Blocks

/-!
# The two-block model

Let `T` be an operator on a complex Hilbert space `H` such that both `T` and `T†` are *locally
quasitriangular* (`IsLocallyQuasitriangular`): every finite-dimensional subspace lies in a
finite-dimensional subspace that is almost invariant, with error `‖(1 - P_A) T P_A‖` as small as
we like. This file builds an interlaced chain of almost `T`-invariant and almost `T†`-invariant
finite-dimensional subspaces carrying approximate eigenvectors (leaf NEST of the research note
on QN, in the generality of its leaf D2-gen), and from it a compact perturbation `T'` of `T`
with a closed invariant subspace `H₁` such that both corners of `T'` have prescribed approximate
reducing eigenvectors (leaf MODEL, the two-block Voiculescu model). The quasinilpotent case is
`exists_twoBlock_model`.

## Main definitions

* `IsLocallyQuasitriangular T`.
* `TwoBlockModel T lam nu ε`: the block data of the model (blocks `αₖ`, `γₖ`, room vectors
  `eₖ ∈ αₖ`, co-room vectors `fₖ ∈ γₖ`, and the block formulas for `T'`), with the first
  corner `TwoBlockModel.H₁`, the closed span of the `αₖ`.

## Main results

* `exists_roomStep`: one step of the construction.
* `exists_nest` (NEST): the interlaced chain, for an arbitrary sequence of locally
  quasitriangular operators.
* `nonempty_twoBlockModel`: the model exists when `T` and `T†` are locally quasitriangular.
* `exists_twoBlock_model_gen` (D2-gen): the two-block model with `‖T - T'‖ ≤ 4 ∑ εₖ`,
  `T - T'` compact, and defects at most `εₖ` in both corners.
* `exists_twoBlock_model` (D2-QN): the case of a quasinilpotent `Q`, with `λₖ = νₖ = 0`.

## Implementation notes

We follow the "Lean variant" of the research note: a single chain `S 0 = ⊥ ≤ S 1 ≤ ⋯` whose odd
members `S (2 k + 1)` are almost `T`-invariant and whose even members `S (2 k + 2)` are almost
`T†`-invariant, with blocks `αₖ = S (2 k + 1) ⊖ S (2 k)`, `γₖ = S (2 k + 2) ⊖ S (2 k + 1)`
(`chainBlock`), and `T' = T - K` for a norm-summable series `K` of operators each supported on
one block. The bookkeeping lemmas live in `TransitiveOperators.Approx.Blocks`, the room lemma
ROOM-λ in `TransitiveOperators.Approx.Room`.
-/

@[expose] public section

noncomputable section

open Filter Topology ComplexConjugate
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is *locally quasitriangular*: every finite-dimensional subspace `X` lies in a
finite-dimensional subspace `A` that is almost invariant for `T`, with error
`‖(1 - P_A) T P_A‖ ≤ ε` as small as we like. -/
def IsLocallyQuasitriangular (T : H →L[ℂ] H) : Prop :=
  ∀ X : Submodule ℂ H, FiniteDimensional ℂ X → ∀ ε : ℝ, 0 < ε →
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ ε

section Nest

/-- Pythagoras: if `x ⊥ y`, both `‖x‖` and `‖y‖` are at most `‖x + y‖`. -/
theorem norm_le_norm_add_of_inner_eq_zero {x y : H} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x‖ ≤ ‖x + y‖ ∧ ‖y‖ ≤ ‖x + y‖ := by
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h
  constructor <;> nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

/-- The elements of `A ⊔ ℂ u` are the vectors `a + s u` with `a ∈ A`. -/
theorem exists_eq_add_smul_of_mem_sup_span {A : Submodule ℂ H} {u v : H}
    (hv : v ∈ A ⊔ ℂ ∙ u) : ∃ a ∈ A, ∃ s : ℂ, v = a + s • u := by
  obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a, ha, s, rfl⟩

variable [CompleteSpace H]

/-- **One step of the interlaced construction.** Let `T` be locally quasitriangular,
`μ ∈ σₗₑ(T)`, `X` finite-dimensional and `η > 0`. Then there are a finite-dimensional
`A ⊇ X` with error `‖(1 - P_A) T P_A‖ ≤ η` and a unit vector `u ∈ A ⊖ X` with
`‖(T - μ) u‖ ≤ η / 2` and `‖P_A (T - μ)† u‖ ≤ η / 2`.

Proof: take `A₀ ⊇ X` with error `≤ η / 2` (local quasitriangularity), a unit vector
`u ⊥ A₀ + T A₀` with `‖(T - μ) u‖ ≤ η / 2` (ROOM-λ), and `A = A₀ ⊕ ℂ u`. For `v = a + s u` in `A`,
`(1 - P_A) T v = (1 - P_A) T a + s (1 - P_A) (T - μ) u`, which has norm at most
`η / 2 ‖a‖ + η / 2 |s| ≤ η ‖v‖`. For `w = P_A (T - μ)† u = a + s u`,
`‖w‖² = ⟪(T - μ)† u, w⟫ = ⟪u, (T - μ) w⟫ = s ⟪u, (T - μ) u⟫` because `u ⊥ A₀ + T A₀`, so
`‖w‖ ≤ ‖(T - μ) u‖`. -/
theorem exists_roomStep {T : H →L[ℂ] H} (hT : IsLocallyQuasitriangular T) {μ : ℂ}
    (hμ : μ ∈ leftEssentialSpectrum T) (X : Submodule ℂ H) [FiniteDimensional ℂ X] {η : ℝ}
    (hη : 0 < η) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A) (u : H), X ≤ A ∧ u ∈ A ∧ u ∈ Xᗮ ∧
      ‖u‖ = 1 ∧ ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ η ∧
      ‖(T - algebraMap ℂ (H →L[ℂ] H) μ) u‖ ≤ η / 2 ∧
      ‖A.starProjection (ContinuousLinearMap.adjoint (T - algebraMap ℂ (H →L[ℂ] H) μ) u)‖ ≤
        η / 2 := by
  obtain ⟨A₀, hA₀, hXA₀, herr⟩ := hT X inferInstance (η / 2) (by positivity)
  obtain ⟨u, huY, hu1, hTu⟩ := exists_mem_orthogonal_norm_sub_apply_le hμ
    (A₀ ⊔ A₀.map (T : H →ₗ[ℂ] H)) (η := η / 2) (by positivity)
  set R := T - algebraMap ℂ (H →L[ℂ] H) μ with hR
  -- `u ⊥ A₀` and `u ⊥ T A₀`
  have huA₀ : ∀ a ∈ A₀, ⟪a, u⟫_ℂ = 0 := fun a ha =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left ha) huY
  have huTA₀ : ∀ a ∈ A₀, ⟪T a, u⟫_ℂ = 0 := fun a ha =>
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem ha)) huY
  have huRA₀ : ∀ a ∈ A₀, ⟪u, R a⟫_ℂ = 0 := by
    intro a ha
    rw [hR, sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_right,
      inner_smul_right, inner_eq_zero_symm.mp (huTA₀ a ha), inner_eq_zero_symm.mp (huA₀ a ha),
      mul_zero, sub_zero]
  set A : Submodule ℂ H := A₀ ⊔ ℂ ∙ u with hA
  have huA : u ∈ A := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have hcomp : ∀ v ∈ A, ∃ a ∈ A₀, ∃ s : ℂ, v = a + s • u ∧ ‖a‖ ≤ ‖v‖ ∧ ‖s‖ ≤ ‖v‖ := by
    intro v hv
    obtain ⟨a, ha, s, rfl⟩ := exists_eq_add_smul_of_mem_sup_span hv
    have hau : ⟪a, s • u⟫_ℂ = 0 := by rw [inner_smul_right, huA₀ a ha, mul_zero]
    obtain ⟨h1, h2⟩ := norm_le_norm_add_of_inner_eq_zero hau
    refine ⟨a, ha, s, rfl, h1, ?_⟩
    rwa [norm_smul, hu1, mul_one] at h2
  refine ⟨A, inferInstance, u, hXA₀.trans le_sup_left, huA,
    Submodule.orthogonal_le (hXA₀.trans le_sup_left) huY, hu1, ?_, hTu, ?_⟩
  · -- the error of `A`
    refine norm_one_sub_mul_mul_starProjection_le_of_forall hη.le fun v hv => ?_
    obtain ⟨a, ha, s, rfl, hav, hsv⟩ := hcomp v hv
    have hPu : A.starProjection u = u := A.starProjection_eq_self_iff.mpr huA
    have key : T (a + s • u) - A.starProjection (T (a + s • u)) =
        (T a - A.starProjection (T a)) + s • (R u - A.starProjection (R u)) := by
      simp only [hR, map_add, map_smul, sub_apply,
        ContinuousLinearMap.algebraMap_apply, map_sub, hPu]
      module
    have h1 : ‖T a - A.starProjection (T a)‖ ≤ η / 2 * ‖a‖ :=
      (norm_sub_starProjection_le_of_le le_sup_left (T a)).trans
        (norm_sub_starProjection_apply_le_of_norm_le herr ha)
    have h2 : ‖R u - A.starProjection (R u)‖ ≤ η / 2 := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact (Aᗮ.norm_starProjection_apply_le _).trans hTu
    have h3 := mul_le_mul hsv h2 (norm_nonneg _) (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left hav (by positivity : (0 : ℝ) ≤ η / 2)
    calc ‖T (a + s • u) - A.starProjection (T (a + s • u))‖
        ≤ ‖T a - A.starProjection (T a)‖ + ‖s‖ * ‖R u - A.starProjection (R u)‖ := by
          rw [key, ← norm_smul]
          exact norm_add_le _ _
      _ ≤ η * ‖a + s • u‖ := by linarith
  · -- the defect of the adjoint
    have hwA : A.starProjection (ContinuousLinearMap.adjoint R u) ∈ A :=
      A.starProjection_apply_mem _
    obtain ⟨a, ha, s, hwas, -, hsw⟩ := hcomp _ hwA
    have h1 : ‖A.starProjection (ContinuousLinearMap.adjoint R u)‖ ^ 2 ≤
        ‖A.starProjection (ContinuousLinearMap.adjoint R u)‖ * (η / 2) := by
      calc ‖A.starProjection (ContinuousLinearMap.adjoint R u)‖ ^ 2
          = RCLike.re ⟪A.starProjection (ContinuousLinearMap.adjoint R u),
              A.starProjection (ContinuousLinearMap.adjoint R u)⟫_ℂ :=
            (inner_self_eq_norm_sq _).symm
        _ = RCLike.re ⟪ContinuousLinearMap.adjoint R u,
              A.starProjection (ContinuousLinearMap.adjoint R u)⟫_ℂ := by
            rw [Submodule.inner_starProjection_left_eq_right,
              A.starProjection_eq_self_iff.mpr hwA]
        _ = RCLike.re (s * ⟪u, R u⟫_ℂ) := by
            rw [hwas, ContinuousLinearMap.adjoint_inner_left, map_add, map_smul, inner_add_right,
              inner_smul_right, huRA₀ a ha, zero_add]
        _ ≤ ‖s * ⟪u, R u⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖A.starProjection (ContinuousLinearMap.adjoint R u)‖ * (η / 2) := by
            rw [norm_mul]
            refine mul_le_mul hsw ((norm_inner_le_norm u (R u)).trans ?_) (norm_nonneg _)
              (norm_nonneg _)
            rw [hu1, one_mul]
            exact hTu
    rcases (norm_nonneg (A.starProjection (ContinuousLinearMap.adjoint R u))).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · nlinarith

/-- **NEST** (leaf Q4, in the generality of D2-gen). Let `opₙ` be locally quasitriangular
operators, `μₙ ∈ σₗₑ(opₙ)`, `ηₙ > 0` and `bₙ` arbitrary vectors. There are finite-dimensional
subspaces `S 0 = ⊥ ≤ S 1 ≤ S 2 ≤ ⋯` and unit vectors `uₙ ∈ S (n + 1) ⊖ S n` such that
`bₙ ∈ S (n + 1)`, the error of `S (n + 1)` for `opₙ` is at most `ηₙ`, and
`‖(opₙ - μₙ) uₙ‖ ≤ ηₙ / 2`, `‖P_{S (n + 1)} (opₙ - μₙ)† uₙ‖ ≤ ηₙ / 2`.

Step `n` applies `exists_roomStep` to `opₙ` and `S n ⊔ ℂ bₙ`. The two-block model uses
`op (2 k) = T`, `op (2 k + 1) = T†`, so that the chain interlaces the almost `T`-invariant
subspaces `S (2 k + 1)` with the almost `T†`-invariant subspaces `S (2 k + 2)`. -/
theorem exists_nest {op : ℕ → H →L[ℂ] H} (hop : ∀ n, IsLocallyQuasitriangular (op n))
    {μ : ℕ → ℂ} (hμ : ∀ n, μ n ∈ leftEssentialSpectrum (op n)) {η : ℕ → ℝ}
    (hη : ∀ n, 0 < η n) (b : ℕ → H) :
    ∃ (S : ℕ → Submodule ℂ H) (_ : ∀ n, FiniteDimensional ℂ (S n)) (u : ℕ → H),
      S 0 = ⊥ ∧ (∀ n, S n ≤ S (n + 1)) ∧ (∀ n, b n ∈ S (n + 1)) ∧ (∀ n, ‖u n‖ = 1) ∧
      (∀ n, u n ∈ S (n + 1)) ∧ (∀ n, u n ∈ (S n)ᗮ) ∧
      (∀ n, ‖(1 - (S (n + 1)).starProjection) * op n * (S (n + 1)).starProjection‖ ≤ η n) ∧
      (∀ n, ‖(op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) (u n)‖ ≤ η n / 2) ∧
      ∀ n, ‖(S (n + 1)).starProjection
        (ContinuousLinearMap.adjoint (op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) (u n))‖ ≤
          η n / 2 := by
  have key : ∀ (X : Submodule ℂ H) (n : ℕ), ∃ (A : Submodule ℂ H) (u : H),
      FiniteDimensional ℂ X → ∃ (_ : FiniteDimensional ℂ A), X ≤ A ∧ u ∈ A ∧ u ∈ Xᗮ ∧
        ‖u‖ = 1 ∧ ‖(1 - A.starProjection) * op n * A.starProjection‖ ≤ η n ∧
        ‖(op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) u‖ ≤ η n / 2 ∧
        ‖A.starProjection
          (ContinuousLinearMap.adjoint (op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) u)‖ ≤
            η n / 2 := by
    intro X n
    by_cases hX : FiniteDimensional ℂ X
    · obtain ⟨A, hA, u, h⟩ := exists_roomStep (hop n) (hμ n) X (hη n)
      exact ⟨A, u, fun _ => ⟨hA, h⟩⟩
    · exact ⟨⊥, 0, fun h => absurd h hX⟩
  choose A u hAu using key
  let S : ℕ → Submodule ℂ H := fun n =>
    Nat.rec (motive := fun _ => Submodule ℂ H) ⊥ (fun k Sk => A (Sk ⊔ ℂ ∙ b k) k) n
  have hS0 : S 0 = ⊥ := rfl
  have hSs : ∀ n, S (n + 1) = A (S n ⊔ ℂ ∙ b n) n := fun n => rfl
  have hfin : ∀ n, FiniteDimensional ℂ (S n) := by
    intro n
    induction n with
    | zero => rw [hS0]; infer_instance
    | succ n ih => rw [hSs]; exact (hAu _ n inferInstance).1
  have hstep : ∀ n, ∃ (_ : FiniteDimensional ℂ (S (n + 1))),
      S n ⊔ ℂ ∙ b n ≤ S (n + 1) ∧ u (S n ⊔ ℂ ∙ b n) n ∈ S (n + 1) ∧
      u (S n ⊔ ℂ ∙ b n) n ∈ (S n ⊔ ℂ ∙ b n)ᗮ ∧ ‖u (S n ⊔ ℂ ∙ b n) n‖ = 1 ∧
      ‖(1 - (S (n + 1)).starProjection) * op n * (S (n + 1)).starProjection‖ ≤ η n ∧
      ‖(op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) (u (S n ⊔ ℂ ∙ b n) n)‖ ≤ η n / 2 ∧
      ‖(S (n + 1)).starProjection (ContinuousLinearMap.adjoint
        (op n - algebraMap ℂ (H →L[ℂ] H) (μ n)) (u (S n ⊔ ℂ ∙ b n) n))‖ ≤ η n / 2 := by
    intro n
    have := hfin n
    exact hAu (S n ⊔ ℂ ∙ b n) n inferInstance
  refine ⟨S, hfin, fun n => u (S n ⊔ ℂ ∙ b n) n, hS0, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;>
    obtain ⟨_, hXA, huA, huX, hu1, herr, hd1, hd2⟩ := hstep n
  · exact le_sup_left.trans hXA
  · exact hXA (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact hu1
  · exact huA
  · exact Submodule.orthogonal_le le_sup_left huX
  · exact herr
  · exact hd1
  · exact hd2

end Nest

section Model

variable [CompleteSpace H]

/-- **The two-block model** of `T` (leaf D2-gen) with eigenvalue sequences `lam`, `nu` and
tolerances `ε`: an operator `T'` with `T - T'` compact of norm at most `4 ∑ₖ εₖ`, and two
families of finite-dimensional, mutually orthogonal blocks `αₖ`, `γₖ` with dense span, such that
`T'` acts on the blocks by the block formulas

* `T' x = P_{αₖ} T x` for `x ∈ αₖ`,
* `T' x = P_{αₖ} T x + P_{γₖ} T x + P_{αₖ₊₁} T x` for `x ∈ γₖ`.

So `T'` maps each `αₖ` into itself (`apply_mem_α`), the closed span `H₁` of the `αₖ` is
`T'`-invariant (`apply_mem_H₁`), `H₁ᗮ` is the closed span of the `γₖ` (`orthogonal_H₁_eq`), and
each `γₖ` is `T'†`-invariant (`adjoint_apply_of_mem_γ`). The block `αₖ` contains
a unit *room vector* `eₖ` with `‖(T - λₖ) eₖ‖ ≤ εₖ / 2` and `‖P_{αₖ} (T† - conj λₖ) eₖ‖ ≤ εₖ / 2`,
and `γₖ` a unit *co-room vector* `fₖ` with `‖(T† - νₖ) fₖ‖ ≤ εₖ / 2` and
`‖P_{γₖ} (T - conj νₖ) fₖ‖ ≤ εₖ / 2`. -/
structure TwoBlockModel (T : H →L[ℂ] H) (lam nu : ℕ → ℂ) (ε : ℕ → ℝ) where
  /-- The perturbed operator `T' = T - K`. -/
  T' : H →L[ℂ] H
  /-- The blocks of the first corner. -/
  α : ℕ → Submodule ℂ H
  /-- The blocks of the second corner. -/
  γ : ℕ → Submodule ℂ H
  /-- The room vectors, `eₖ ∈ αₖ`. -/
  e : ℕ → H
  /-- The co-room vectors, `fₖ ∈ γₖ`. -/
  f : ℕ → H
  finiteDimensional_α : ∀ k, FiniteDimensional ℂ (α k)
  finiteDimensional_γ : ∀ k, FiniteDimensional ℂ (γ k)
  isOrtho_α : Pairwise fun i j => α i ⟂ α j
  isOrtho_γ : Pairwise fun i j => γ i ⟂ γ j
  isOrtho_α_γ : ∀ i j, α i ⟂ γ j
  topologicalClosure_sup_eq_top : ((⨆ k, α k) ⊔ ⨆ k, γ k).topologicalClosure = ⊤
  norm_e : ∀ k, ‖e k‖ = 1
  norm_f : ∀ k, ‖f k‖ = 1
  e_mem : ∀ k, e k ∈ α k
  f_mem : ∀ k, f k ∈ γ k
  apply_of_mem_α : ∀ k, ∀ x ∈ α k, T' x = (α k).starProjection (T x)
  apply_of_mem_γ : ∀ k, ∀ x ∈ γ k, T' x = (α k).starProjection (T x) +
    (γ k).starProjection (T x) + (α (k + 1)).starProjection (T x)
  norm_sub_le : ‖T - T'‖ ≤ 4 * ∑' k, ε k
  isCompactOperator_sub : IsCompactOperator (T - T')
  norm_sub_apply_e_le : ∀ k, ‖(T - algebraMap ℂ (H →L[ℂ] H) (lam k)) (e k)‖ ≤ ε k / 2
  norm_starProjection_adjoint_sub_apply_e_le : ∀ k, ‖(α k).starProjection
    ((ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (conj (lam k))) (e k))‖ ≤ ε k / 2
  norm_adjoint_sub_apply_f_le : ∀ k,
    ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (nu k)) (f k)‖ ≤ ε k / 2
  norm_starProjection_sub_apply_f_le : ∀ k, ‖(γ k).starProjection
    ((T - algebraMap ℂ (H →L[ℂ] H) (conj (nu k))) (f k))‖ ≤ ε k / 2

namespace TwoBlockModel

variable {T : H →L[ℂ] H} {lam nu : ℕ → ℂ} {ε : ℕ → ℝ} (M : TwoBlockModel T lam nu ε)

instance (k : ℕ) : FiniteDimensional ℂ (M.α k) := M.finiteDimensional_α k

instance (k : ℕ) : FiniteDimensional ℂ (M.γ k) := M.finiteDimensional_γ k

/-- The first corner `H₁`: the closed span of the blocks `αₖ`. -/
def H₁ : Submodule ℂ H :=
  (⨆ k, M.α k).topologicalClosure

instance : M.H₁.HasOrthogonalProjection := by
  unfold H₁
  infer_instance

/-- The first corner `H₁` is closed. -/
theorem isClosed_H₁ : IsClosed (M.H₁ : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Each block `αₖ` lies in the first corner. -/
theorem α_le_H₁ (k : ℕ) : M.α k ≤ M.H₁ :=
  (le_iSup M.α k).trans (Submodule.le_topologicalClosure _)

/-- The room vectors lie in the first corner. -/
theorem e_mem_H₁ (k : ℕ) : M.e k ∈ M.H₁ :=
  M.α_le_H₁ k (M.e_mem k)

/-- Each block `γₖ` lies in the second corner `H₁ᗮ`. -/
theorem γ_le_orthogonal_H₁ (k : ℕ) : M.γ k ≤ M.H₁ᗮ :=
  le_orthogonal_topologicalClosure_iSup fun j => M.isOrtho_α_γ j k

/-- The co-room vectors lie in the second corner `H₁ᗮ`. -/
theorem f_mem_orthogonal_H₁ (k : ℕ) : M.f k ∈ M.H₁ᗮ :=
  M.γ_le_orthogonal_H₁ k (M.f_mem k)

/-- The room vectors are orthonormal. -/
theorem orthonormal_e : Orthonormal ℂ M.e :=
  ⟨M.norm_e, fun _ _ hij => (M.isOrtho_α hij).inner_eq (M.e_mem _) (M.e_mem _)⟩

/-- The co-room vectors are orthonormal. -/
theorem orthonormal_f : Orthonormal ℂ M.f :=
  ⟨M.norm_f, fun _ _ hij => (M.isOrtho_γ hij).inner_eq (M.f_mem _) (M.f_mem _)⟩

/-- `T'` maps each block `αₖ` into itself. -/
theorem apply_mem_α {k : ℕ} {x : H} (hx : x ∈ M.α k) : M.T' x ∈ M.α k := by
  rw [M.apply_of_mem_α k x hx]
  exact (M.α k).starProjection_apply_mem _

/-- The first corner is invariant under `T'`. -/
theorem apply_mem_H₁ {x : H} (hx : x ∈ M.H₁) : M.T' x ∈ M.H₁ :=
  mapsTo_topologicalClosure_iSup M.T' M.isClosed_H₁
    (fun k y hy => by
      rw [M.apply_of_mem_α k y hy]
      exact M.α_le_H₁ k ((M.α k).starProjection_apply_mem _)) x hx

/-- Two vectors with the same inner products against all blocks are equal. -/
theorem eq_of_forall_inner_eq {u v : H} (hα : ∀ k, ∀ y ∈ M.α k, ⟪u, y⟫_ℂ = ⟪v, y⟫_ℂ)
    (hγ : ∀ k, ∀ y ∈ M.γ k, ⟪u, y⟫_ℂ = ⟪v, y⟫_ℂ) : u = v := by
  have h1 : u - v ∈ ((⨆ k, M.α k).topologicalClosure)ᗮ :=
    mem_orthogonal_topologicalClosure_iSup fun k y hy => by
      rw [inner_sub_left, hα k y hy, sub_self]
  have h2 : u - v ∈ ((⨆ k, M.γ k).topologicalClosure)ᗮ :=
    mem_orthogonal_topologicalClosure_iSup fun k y hy => by
      rw [inner_sub_left, hγ k y hy, sub_self]
  rw [Submodule.orthogonal_closure] at h1 h2
  have h3 : u - v ∈ (((⨆ k, M.α k) ⊔ ⨆ k, M.γ k).topologicalClosure)ᗮ := by
    rw [Submodule.orthogonal_closure, ← Submodule.inf_orthogonal]
    exact ⟨h1, h2⟩
  rw [M.topologicalClosure_sup_eq_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot,
    sub_eq_zero] at h3
  exact h3

/-- The second corner: `H₁ᗮ` is the closed span of the blocks `γₖ`. -/
theorem orthogonal_H₁_eq : M.H₁ᗮ = (⨆ k, M.γ k).topologicalClosure := by
  set G := (⨆ k, M.γ k).topologicalClosure with hGdef
  have hG : G ≤ M.H₁ᗮ := topologicalClosure_iSup_le M.H₁.isClosed_orthogonal M.γ_le_orthogonal_H₁
  refine le_antisymm (fun x hx => ?_) hG
  have hPx : G.starProjection x ∈ M.H₁ᗮ := hG (G.starProjection_apply_mem x)
  have h : x - G.starProjection x = 0 := by
    refine M.eq_of_forall_inner_eq (fun k y hy => ?_) fun k y hy => ?_
    · rw [inner_zero_left, inner_sub_left,
        Submodule.inner_left_of_mem_orthogonal (M.α_le_H₁ k hy) hx,
        Submodule.inner_left_of_mem_orthogonal (M.α_le_H₁ k hy) hPx, sub_zero]
    · rw [inner_zero_left]
      exact Submodule.inner_left_of_mem_orthogonal
        ((le_iSup M.γ k).trans (Submodule.le_topologicalClosure _) hy)
        (Submodule.sub_starProjection_mem_orthogonal (K := G) x)
  rw [sub_eq_zero] at h
  rw [h]
  exact G.starProjection_apply_mem x

/-- The block formula on `αₖ`, shifted by a scalar: `(T' - c) x = P_{αₖ} (T - c) x`. -/
theorem sub_algebraMap_apply_of_mem_α (c : ℂ) {k : ℕ} {x : H} (hx : x ∈ M.α k) :
    (M.T' - algebraMap ℂ (H →L[ℂ] H) c) x =
      (M.α k).starProjection ((T - algebraMap ℂ (H →L[ℂ] H) c) x) := by
  rw [sub_apply, sub_apply, M.apply_of_mem_α k x hx, ContinuousLinearMap.algebraMap_apply,
    map_sub, map_smul, (M.α k).starProjection_eq_self_iff.mpr hx]

/-- The block formula on `γₖ`, shifted by a scalar:
`(T' - c) x = P_{αₖ} T x + P_{αₖ₊₁} T x + P_{γₖ} (T - c) x`. -/
theorem sub_algebraMap_apply_of_mem_γ (c : ℂ) {k : ℕ} {x : H} (hx : x ∈ M.γ k) :
    (M.T' - algebraMap ℂ (H →L[ℂ] H) c) x = (M.α k).starProjection (T x) +
      (M.α (k + 1)).starProjection (T x) +
        (M.γ k).starProjection ((T - algebraMap ℂ (H →L[ℂ] H) c) x) := by
  rw [sub_apply, sub_apply, M.apply_of_mem_γ k x hx, ContinuousLinearMap.algebraMap_apply,
    map_sub, map_smul, (M.γ k).starProjection_eq_self_iff.mpr hx]
  abel

/-- The compression of `(T' - c)†` to `H₁` on `αₖ`: `P_{H₁} (T' - c)† x = P_{αₖ} (T - c)† x`. -/
theorem starProjection_H₁_adjoint_apply_of_mem_α (c : ℂ) {k : ℕ} {x : H} (hx : x ∈ M.α k) :
    M.H₁.starProjection (ContinuousLinearMap.adjoint (M.T' - algebraMap ℂ (H →L[ℂ] H) c) x) =
      (M.α k).starProjection
        (ContinuousLinearMap.adjoint (T - algebraMap ℂ (H →L[ℂ] H) c) x) := by
  refine starProjection_topologicalClosure_iSup_eq (M.α_le_H₁ k
    ((M.α k).starProjection_apply_mem _)) fun j y hy => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, M.sub_algebraMap_apply_of_mem_α c hy,
    Submodule.inner_starProjection_left_eq_right]
  by_cases hjk : j = k
  · subst hjk
    rw [(M.α j).starProjection_eq_self_iff.mpr hy, ← Submodule.inner_starProjection_left_eq_right,
      (M.α j).starProjection_eq_self_iff.mpr hx, ContinuousLinearMap.adjoint_inner_left]
  · rw [(M.isOrtho_α (Ne.symm hjk)).inner_eq hx ((M.α j).starProjection_apply_mem _),
      ((M.α k).starProjection_apply_eq_zero_iff).mpr ((M.isOrtho_α hjk) hy), inner_zero_right]

/-- The compression of `T' - c` to `H₁ᗮ` on `γₖ`: `P_{H₁ᗮ} (T' - c) x = P_{γₖ} (T - c) x`. -/
theorem starProjection_orthogonal_H₁_sub_algebraMap_apply_of_mem_γ (c : ℂ) {k : ℕ} {x : H}
    (hx : x ∈ M.γ k) :
    M.H₁ᗮ.starProjection ((M.T' - algebraMap ℂ (H →L[ℂ] H) c) x) =
      (M.γ k).starProjection ((T - algebraMap ℂ (H →L[ℂ] H) c) x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal'
    (z := (M.α k).starProjection (T x) + (M.α (k + 1)).starProjection (T x))
    (M.γ_le_orthogonal_H₁ k ((M.γ k).starProjection_apply_mem _))
    (M.H₁.le_orthogonal_orthogonal (M.H₁.add_mem (M.α_le_H₁ k ((M.α k).starProjection_apply_mem _))
      (M.α_le_H₁ (k + 1) ((M.α (k + 1)).starProjection_apply_mem _)))) ?_
  rw [M.sub_algebraMap_apply_of_mem_γ c hx]
  abel

/-- The adjoint of `T' - c` on `γₖ`: `(T' - c)† x = P_{γₖ} (T - c)† x`. In particular `γₖ` is
invariant under `T'†`. -/
theorem adjoint_apply_of_mem_γ (c : ℂ) {k : ℕ} {x : H} (hx : x ∈ M.γ k) :
    ContinuousLinearMap.adjoint (M.T' - algebraMap ℂ (H →L[ℂ] H) c) x =
      (M.γ k).starProjection
        (ContinuousLinearMap.adjoint (T - algebraMap ℂ (H →L[ℂ] H) c) x) := by
  refine M.eq_of_forall_inner_eq (fun j y hy => ?_) fun j y hy => ?_
  · rw [ContinuousLinearMap.adjoint_inner_left, M.sub_algebraMap_apply_of_mem_α c hy,
      Submodule.inner_starProjection_left_eq_right,
      ((M.γ k).starProjection_apply_eq_zero_iff).mpr ((M.isOrtho_α_γ j k) hy), inner_zero_right]
    exact (M.isOrtho_α_γ j k).symm.inner_eq hx ((M.α j).starProjection_apply_mem _)
  · rw [ContinuousLinearMap.adjoint_inner_left, M.sub_algebraMap_apply_of_mem_γ c hy,
      Submodule.inner_starProjection_left_eq_right, inner_add_right, inner_add_right,
      (M.isOrtho_α_γ j k).symm.inner_eq hx ((M.α j).starProjection_apply_mem _),
      (M.isOrtho_α_γ (j + 1) k).symm.inner_eq hx ((M.α (j + 1)).starProjection_apply_mem _),
      zero_add, zero_add]
    by_cases hjk : j = k
    · subst hjk
      rw [(M.γ j).starProjection_eq_self_iff.mpr hy,
        ← Submodule.inner_starProjection_left_eq_right, (M.γ j).starProjection_eq_self_iff.mpr hx,
        ContinuousLinearMap.adjoint_inner_left]
    · rw [(M.isOrtho_γ (Ne.symm hjk)).inner_eq hx ((M.γ j).starProjection_apply_mem _),
        ((M.γ k).starProjection_apply_eq_zero_iff).mpr ((M.isOrtho_γ hjk) hy), inner_zero_right]

end TwoBlockModel

/-- **MODEL** (leaf Q5 in the generality of D2-gen): on a separable space, if `T` and `T†` are
locally quasitriangular, `λₖ ∈ σₗₑ(T)`, `νₖ ∈ σₗₑ(T†)` and `εₖ > 0` is summable, then `T` has a
two-block model.

Run NEST with `T`, `λₖ`, `εₖ` at the step `2 k` and `T†`, `νₖ`, `εₖ` at the step `2 k + 1`, along a
dense sequence. Its chain `S` has blocks `Bₙ = S (n + 1) ⊖ S n`; put `αₖ = B (2 k)`,
`γₖ = B (2 k + 1)`, `eₖ = u (2 k)`, `fₖ = u (2 k + 1)`. The almost `T`-invariant subspaces are the
`S (2 k + 1)`, the almost `T†`-invariant ones the `S (2 k)`. Remove from `T` the norm-summable
series `K = ∑ₖ (Kαₖ + Kγₖ)` of compact operators,

* `Kαₖ = (1 - P_{S (2k+1)}) T P_{B (2k)} + P_{S (2k)} T P_{B (2k)}`,
* `Kγₖ = (1 - P_{S (2k+3)}) T P_{B (2k+1)} + P_{S (2k)} T P_{B (2k+1)}`.

Their norms are bounded by the errors: `‖Kαₖ‖ ≤ εₖ + cₖ` and `‖Kγₖ‖ ≤ εₖ₊₁ + cₖ`, where
`cₖ = ‖(1 - P_{S (2k)}) T† P_{S (2k)}‖` satisfies `c₀ = 0`, `cₖ₊₁ ≤ εₖ`. So `‖K‖ ≤ 4 ∑ εₖ`.
Evaluating the series on a block (only one term survives) gives the block formulas for
`T' = T - K`. -/
theorem nonempty_twoBlockModel [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H}
    (hA : IsLocallyQuasitriangular T)
    (hC : IsLocallyQuasitriangular (ContinuousLinearMap.adjoint T))
    {lam nu : ℕ → ℂ} (hlam : ∀ k, lam k ∈ leftEssentialSpectrum T)
    (hnu : ∀ k, nu k ∈ leftEssentialSpectrum (ContinuousLinearMap.adjoint T))
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hsum : Summable ε) :
    Nonempty (TwoBlockModel T lam nu ε) := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq H
  -- `T`, `λₖ` at the even steps, `T†`, `νₖ` at the odd steps
  set op : ℕ → H →L[ℂ] H := fun n => if Even n then T else ContinuousLinearMap.adjoint T
    with hop_def
  set μ : ℕ → ℂ := fun n => if Even n then lam (n / 2) else nu (n / 2) with hμ_def
  set η : ℕ → ℝ := fun n => ε (n / 2) with hη_def
  have hop0 : ∀ k, op (2 * k) = T := fun k => ite_eq_left (even_two_mul k)
  have hop1 : ∀ k, op (2 * k + 1) = ContinuousLinearMap.adjoint T := fun k =>
    ite_eq_right (Nat.not_even_two_mul_add_one k)
  have hμ0 : ∀ k, μ (2 * k) = lam k := fun k => by
    rw [hμ_def]
    dsimp only
    rw [ite_eq_left (even_two_mul k)]
    exact congrArg lam (by omega)
  have hμ1 : ∀ k, μ (2 * k + 1) = nu k := fun k => by
    rw [hμ_def]
    dsimp only
    rw [ite_eq_right (Nat.not_even_two_mul_add_one k)]
    exact congrArg nu (by omega)
  have hη0 : ∀ k, η (2 * k) = ε k := fun k => congrArg ε (by omega)
  have hη1 : ∀ k, η (2 * k + 1) = ε k := fun k => congrArg ε (by omega)
  have hopL : ∀ n, IsLocallyQuasitriangular (op n) := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [hop0]; exact hA
    · rw [hop1]; exact hC
  have hμL : ∀ n, μ n ∈ leftEssentialSpectrum (op n) := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [hop0, hμ0]; exact hlam k
    · rw [hop1, hμ1]; exact hnu k
  obtain ⟨S, hS, u, hS0, hSs, hbS, hu1, huS, huS', herr, hd1, hd2⟩ :=
    exists_nest hopL hμL (η := η) (fun n => hε (n / 2)) b
  have hmono : Monotone S := monotone_nat_of_le_succ hSs
  -- the errors of the chain
  have herrA : ∀ k, ‖(1 - (S (2 * k + 1)).starProjection) * T *
      (S (2 * k + 1)).starProjection‖ ≤ ε k := by
    intro k
    have h := herr (2 * k)
    rwa [hop0, hη0] at h
  have herrC : ∀ k, ‖(1 - (S (2 * k + 2)).starProjection) * ContinuousLinearMap.adjoint T *
      (S (2 * k + 2)).starProjection‖ ≤ ε k := by
    intro k
    have h : ‖(1 - (S (2 * k + 2)).starProjection) * op (2 * k + 1) *
        (S (2 * k + 2)).starProjection‖ ≤ η (2 * k + 1) := herr (2 * k + 1)
    rwa [hop1, hη1] at h
  -- the defects of the room vectors
  have hdA : ∀ k, ‖(T - algebraMap ℂ (H →L[ℂ] H) (lam k)) (u (2 * k))‖ ≤ ε k / 2 := by
    intro k
    have h := hd1 (2 * k)
    rwa [hop0, hμ0, hη0] at h
  have hdA' : ∀ k, ‖(S (2 * k + 1)).starProjection ((ContinuousLinearMap.adjoint T -
      algebraMap ℂ (H →L[ℂ] H) (conj (lam k))) (u (2 * k)))‖ ≤ ε k / 2 := by
    intro k
    have h := hd2 (2 * k)
    rwa [hop0, hμ0, hη0, adjoint_sub_algebraMap] at h
  have hdC : ∀ k, ‖(ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (nu k))
      (u (2 * k + 1))‖ ≤ ε k / 2 := by
    intro k
    have h := hd1 (2 * k + 1)
    rwa [hop1, hμ1, hη1] at h
  have hdC' : ∀ k, ‖(S (2 * k + 2)).starProjection
      ((T - algebraMap ℂ (H →L[ℂ] H) (conj (nu k))) (u (2 * k + 1)))‖ ≤ ε k / 2 := by
    intro k
    have h : ‖(S (2 * k + 2)).starProjection (ContinuousLinearMap.adjoint
        (op (2 * k + 1) - algebraMap ℂ (H →L[ℂ] H) (μ (2 * k + 1))) (u (2 * k + 1)))‖ ≤
          η (2 * k + 1) / 2 := hd2 (2 * k + 1)
    rwa [hop1, hμ1, hη1, adjoint_sub_algebraMap, ContinuousLinearMap.adjoint_adjoint] at h
  -- the blocks
  have hBproj : ∀ n x, (chainBlock S n).starProjection x =
      (S (n + 1)).starProjection x - (S n).starProjection x :=
    fun n x => starProjection_chainBlock_apply (hSs n) x
  have hBzero : ∀ {n m : ℕ}, n ≠ m → ∀ {x : H}, x ∈ chainBlock S m →
      (chainBlock S n).starProjection x = 0 :=
    fun h _ hx => starProjection_chainBlock_apply_eq_zero hmono h hx
  have hBself : ∀ {n : ℕ} {x : H}, x ∈ chainBlock S n → (chainBlock S n).starProjection x = x :=
    fun hx => (chainBlock S _).starProjection_eq_self_iff.mpr hx
  -- the perturbation
  set Kα : ℕ → H →L[ℂ] H := fun k =>
    (1 - (S (2 * k + 1)).starProjection) * T * (chainBlock S (2 * k)).starProjection +
      (S (2 * k)).starProjection * T * (chainBlock S (2 * k)).starProjection with hKα
  set Kγ : ℕ → H →L[ℂ] H := fun k =>
    (1 - (S (2 * k + 3)).starProjection) * T * (chainBlock S (2 * k + 1)).starProjection +
      (S (2 * k)).starProjection * T * (chainBlock S (2 * k + 1)).starProjection with hKγ
  set c : ℕ → ℝ := fun k => ‖(1 - (S (2 * k)).starProjection) * ContinuousLinearMap.adjoint T *
    (S (2 * k)).starProjection‖ with hc
  have hc0 : c 0 = 0 := by
    rw [hc]
    dsimp only
    simp only [mul_zero, hS0, Submodule.starProjection_bot, norm_zero]
  have hcs : ∀ k, c (k + 1) ≤ ε k := fun k => by
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [hc]
    dsimp only
    rw [e]
    exact herrC k
  have hKα_le : ∀ k, ‖Kα k‖ ≤ ε k + c k := by
    intro k
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_one_sub_mul_mul_starProjection_le_of_le (chainBlock_le_succ (2 * k)) T).trans
        (herrA k)
    · exact norm_starProjection_mul_mul_starProjection_le_of_isOrtho
        (Submodule.isOrtho_iff_le.mpr (chainBlock_le_orthogonal (2 * k))).symm T
  have hKγ_le : ∀ k, ‖Kγ k‖ ≤ ε (k + 1) + c k := by
    intro k
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 : chainBlock S (2 * k + 1) ≤ S (2 * k + 3) := chainBlock_le_of_lt hmono (by omega)
      have h2 := herrA (k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h2
      exact (norm_one_sub_mul_mul_starProjection_le_of_le h1 T).trans h2
    · exact norm_starProjection_mul_mul_starProjection_le_of_isOrtho
        (Submodule.isOrtho_iff_le.mpr
          (chainBlock_le_orthogonal_of_le hmono (by omega : 2 * k ≤ 2 * k + 1))).symm T
  have hsum1 : Summable fun k => ε (k + 1) := (summable_nat_add_iff 1).mpr hsum
  have hcsum : Summable c := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) hcs hsum
  set Kt : ℕ → H →L[ℂ] H := fun k => Kα k + Kγ k with hKt
  have hKt_le : ∀ k, ‖Kt k‖ ≤ ε k + ε (k + 1) + 2 * c k := fun k =>
    (norm_add_le _ _).trans (by linarith [hKα_le k, hKγ_le k])
  have hgsum : Summable fun k => ε k + ε (k + 1) + 2 * c k :=
    (hsum.add hsum1).add (hcsum.mul_left 2)
  have hKs : Summable Kt := Summable.of_norm_bounded hgsum hKt_le
  set K : H →L[ℂ] H := ∑' k, Kt k with hK
  have hKnorm : ‖K‖ ≤ 4 * ∑' k, ε k := by
    have h1 := tsum_of_norm_bounded ((hsum.hasSum.add hsum1.hasSum).add
      (hcsum.hasSum.mul_left 2)) hKt_le
    have h3 : ∑' k, ε (k + 1) ≤ ∑' k, ε k := by
      rw [hsum.tsum_eq_zero_add]
      linarith [hε 0]
    have h4 : ∑' k, c k ≤ ∑' k, ε k := by
      rw [hcsum.tsum_eq_zero_add, hc0, zero_add]
      exact Summable.tsum_le_tsum hcs ((summable_nat_add_iff 1).mpr hcsum) hsum
    linarith
  have hKc : IsCompactOperator K := by
    have hcpt : ∀ (n : ℕ) (X : H →L[ℂ] H),
        IsCompactOperator (X * (chainBlock S n).starProjection) :=
      fun n X => (isCompactOperator_starProjection _).clm_comp X
    refine isCompactOperator_tsum hKs fun k => ?_
    simp only [hKt, hKα, hKγ]
    exact ((hcpt _ _).add (hcpt _ _)).add ((hcpt _ _).add (hcpt _ _))
  -- evaluation of `K` on the blocks
  have hK_α : ∀ m, ∀ x ∈ chainBlock S (2 * m), K x =
      (1 - (S (2 * m + 1)).starProjection) (T x) + (S (2 * m)).starProjection (T x) := by
    intro m x hx
    have hne : ∀ k ≠ m, Kt k x = 0 := by
      intro k hk
      have h1 : (chainBlock S (2 * k)).starProjection x = 0 := hBzero (by omega) hx
      have h2 : (chainBlock S (2 * k + 1)).starProjection x = 0 := hBzero (by omega) hx
      simp [hKt, hKα, hKγ, h1, h2]
    rw [hK, tsum_apply_eq_of_forall_ne hKs m hne]
    have h1 : (chainBlock S (2 * m)).starProjection x = x := hBself hx
    have h2 : (chainBlock S (2 * m + 1)).starProjection x = 0 := hBzero (by omega) hx
    simp [hKt, hKα, hKγ, h1, h2]
  have hK_γ : ∀ m, ∀ x ∈ chainBlock S (2 * m + 1), K x =
      (1 - (S (2 * m + 3)).starProjection) (T x) + (S (2 * m)).starProjection (T x) := by
    intro m x hx
    have hne : ∀ k ≠ m, Kt k x = 0 := by
      intro k hk
      have h1 : (chainBlock S (2 * k)).starProjection x = 0 := hBzero (by omega) hx
      have h2 : (chainBlock S (2 * k + 1)).starProjection x = 0 := hBzero (by omega) hx
      simp [hKt, hKα, hKγ, h1, h2]
    rw [hK, tsum_apply_eq_of_forall_ne hKs m hne]
    have h1 : (chainBlock S (2 * m)).starProjection x = 0 := hBzero (by omega) hx
    have h2 : (chainBlock S (2 * m + 1)).starProjection x = x := hBself hx
    simp [hKt, hKα, hKγ, h1, h2]
  -- the block formulas
  have happ_α : ∀ m, ∀ x ∈ chainBlock S (2 * m),
      (T - K) x = (chainBlock S (2 * m)).starProjection (T x) := by
    intro m x hx
    rw [sub_apply, hK_α m x hx, hBproj, sub_apply, one_apply_eq_self]
    abel
  have happ_γ : ∀ m, ∀ x ∈ chainBlock S (2 * m + 1),
      (T - K) x = (chainBlock S (2 * m)).starProjection (T x) +
        (chainBlock S (2 * m + 1)).starProjection (T x) +
          (chainBlock S (2 * m + 2)).starProjection (T x) := by
    intro m x hx
    have e0 : (chainBlock S (2 * m)).starProjection (T x) =
        (S (2 * m + 1)).starProjection (T x) - (S (2 * m)).starProjection (T x) := hBproj _ _
    have e1 : (chainBlock S (2 * m + 1)).starProjection (T x) =
        (S (2 * m + 2)).starProjection (T x) - (S (2 * m + 1)).starProjection (T x) :=
      hBproj _ _
    have e2 : (chainBlock S (2 * m + 2)).starProjection (T x) =
        (S (2 * m + 3)).starProjection (T x) - (S (2 * m + 2)).starProjection (T x) :=
      hBproj _ _
    rw [sub_apply, hK_γ m x hx, e0, e1, e2, sub_apply, one_apply_eq_self]
    abel
  -- density of the blocks
  have hdense : (⨆ n, chainBlock S n).topologicalClosure = ⊤ :=
    topologicalClosure_iSup_chainBlock_eq_top hS0 hmono hb fun i => ⟨i + 1, hbS i⟩
  have hdense' : ((⨆ k, chainBlock S (2 * k)) ⊔ ⨆ k, chainBlock S (2 * k + 1)).topologicalClosure
      = ⊤ := by
    refine eq_top_iff.mpr (hdense.symm.le.trans (Submodule.topologicalClosure_mono ?_))
    refine iSup_le fun n => ?_
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (le_iSup (fun k => chainBlock S (2 * k)) k).trans le_sup_left
    · exact (le_iSup (fun k => chainBlock S (2 * k + 1)) k).trans le_sup_right
  exact ⟨{
    T' := T - K
    α := fun k => chainBlock S (2 * k)
    γ := fun k => chainBlock S (2 * k + 1)
    e := fun k => u (2 * k)
    f := fun k => u (2 * k + 1)
    finiteDimensional_α := fun _ => inferInstance
    finiteDimensional_γ := fun _ => inferInstance
    isOrtho_α := fun _ _ hij => isOrtho_chainBlock hmono (by omega)
    isOrtho_γ := fun _ _ hij => isOrtho_chainBlock hmono (by omega)
    isOrtho_α_γ := fun _ _ => isOrtho_chainBlock hmono (by omega)
    topologicalClosure_sup_eq_top := hdense'
    norm_e := fun _ => hu1 _
    norm_f := fun _ => hu1 _
    e_mem := fun _ => mem_chainBlock.mpr ⟨huS _, huS' _⟩
    f_mem := fun _ => mem_chainBlock.mpr ⟨huS _, huS' _⟩
    apply_of_mem_α := happ_α
    apply_of_mem_γ := fun k x hx => happ_γ k x hx
    norm_sub_le := by rw [sub_sub_cancel]; exact hKnorm
    isCompactOperator_sub := by rw [sub_sub_cancel]; exact hKc
    norm_sub_apply_e_le := hdA
    norm_starProjection_adjoint_sub_apply_e_le := fun k =>
      (norm_starProjection_apply_le_of_le (chainBlock_le_succ (2 * k)) _).trans (hdA' k)
    norm_adjoint_sub_apply_f_le := hdC
    norm_starProjection_sub_apply_f_le := fun k =>
      (norm_starProjection_apply_le_of_le (chainBlock_le_succ (2 * k + 1)) _).trans (hdC' k) }⟩

/-- **MODEL in the generality of D2-gen** (two-block Voiculescu model). On a separable complex
Hilbert space let `T` and `T†` be locally quasitriangular, `λₖ ∈ σₗₑ(T)`, `νₖ ∈ σₗₑ(T†)` and
`εₖ > 0` summable. Then there are an operator `T'` with `T - T'` compact of norm at most
`4 ∑ₖ εₖ`, a closed `T'`-invariant subspace `H₁`, and orthonormal sequences `eₖ ∈ H₁`,
`fₖ ∈ H₁ᗮ` that are approximate reducing eigenvectors of the two corners of `T'`:
`‖(T' - λₖ) eₖ‖ + ‖P_{H₁} (T'† - conj λₖ) eₖ‖ ≤ εₖ` and
`‖P_{H₁ᗮ} (T' - conj νₖ) fₖ‖ + ‖(T'† - νₖ) fₖ‖ ≤ εₖ`.
See `TwoBlockModel` for the block structure behind it. -/
theorem exists_twoBlock_model_gen [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H}
    (hA : IsLocallyQuasitriangular T)
    (hC : IsLocallyQuasitriangular (ContinuousLinearMap.adjoint T))
    {lam nu : ℕ → ℂ} (hlam : ∀ k, lam k ∈ leftEssentialSpectrum T)
    (hnu : ∀ k, nu k ∈ leftEssentialSpectrum (ContinuousLinearMap.adjoint T))
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hsum : Summable ε) :
    ∃ (T' : H →L[ℂ] H) (H₁ : Submodule ℂ H) (_ : H₁.HasOrthogonalProjection) (e f : ℕ → H),
      ‖T - T'‖ ≤ 4 * ∑' k, ε k ∧ IsCompactOperator (T - T') ∧ (∀ x ∈ H₁, T' x ∈ H₁) ∧
      Orthonormal ℂ e ∧ (∀ k, e k ∈ H₁) ∧ Orthonormal ℂ f ∧ (∀ k, f k ∈ H₁ᗮ) ∧
      (∀ k, ‖(T' - algebraMap ℂ _ (lam k)) (e k)‖ + ‖H₁.starProjection
          ((ContinuousLinearMap.adjoint T' - algebraMap ℂ _ (starRingEnd ℂ (lam k))) (e k))‖
          ≤ ε k) ∧
      (∀ k, ‖H₁ᗮ.starProjection ((T' - algebraMap ℂ _ (starRingEnd ℂ (nu k))) (f k))‖ +
          ‖(ContinuousLinearMap.adjoint T' - algebraMap ℂ _ (nu k)) (f k)‖ ≤ ε k) := by
  obtain ⟨M⟩ := nonempty_twoBlockModel hA hC hlam hnu hε hsum
  refine ⟨M.T', M.H₁, inferInstance, M.e, M.f, M.norm_sub_le, M.isCompactOperator_sub,
    fun x hx => M.apply_mem_H₁ hx, M.orthonormal_e, M.e_mem_H₁, M.orthonormal_f,
    M.f_mem_orthogonal_H₁, fun k => ?_, fun k => ?_⟩
  · rw [M.sub_algebraMap_apply_of_mem_α _ (M.e_mem k), ← adjoint_sub_algebraMap,
      M.starProjection_H₁_adjoint_apply_of_mem_α _ (M.e_mem k), adjoint_sub_algebraMap]
    have h1 := (M.α k).norm_starProjection_apply_le
      ((T - algebraMap ℂ (H →L[ℂ] H) (lam k)) (M.e k))
    linarith [M.norm_sub_apply_e_le k, M.norm_starProjection_adjoint_sub_apply_e_le k]
  · have hadj : ContinuousLinearMap.adjoint M.T' - algebraMap ℂ (H →L[ℂ] H) (nu k) =
        ContinuousLinearMap.adjoint (M.T' - algebraMap ℂ (H →L[ℂ] H) (conj (nu k))) := by
      rw [adjoint_sub_algebraMap, Complex.conj_conj]
    rw [M.starProjection_orthogonal_H₁_sub_algebraMap_apply_of_mem_γ _ (M.f_mem k), hadj,
      M.adjoint_apply_of_mem_γ _ (M.f_mem k), adjoint_sub_algebraMap, Complex.conj_conj]
    have h1 := (M.γ k).norm_starProjection_apply_le
      ((ContinuousLinearMap.adjoint T - algebraMap ℂ (H →L[ℂ] H) (nu k)) (M.f k))
    linarith [M.norm_adjoint_sub_apply_f_le k, M.norm_starProjection_sub_apply_f_le k]

/-- **The two-block model of a quasinilpotent operator** (leaf D2-QN). On a separable
infinite-dimensional complex Hilbert space let `Q` be quasinilpotent with `Q` and `Q†` locally
quasitriangular, and let `δ > 0`. Then there are `Q'` with `‖Q - Q'‖ ≤ δ`, a closed
`Q'`-invariant subspace `H₁` and orthonormal sequences `eₖ ∈ H₁`, `fₖ ∈ H₁ᗮ` with
`‖Q' eₖ‖ + ‖P_{H₁} Q'† eₖ‖ ≤ δ / 3 · 2⁻⁽ᵏ⁺¹⁾` and `‖P_{H₁ᗮ} Q' fₖ‖ + ‖Q'† fₖ‖ ≤ δ / 3 · 2⁻⁽ᵏ⁺¹⁾`.
This is `exists_twoBlock_model_gen` with `λₖ = νₖ = 0` (`0 ∈ σₗₑ(Q) ∩ σₗₑ(Q†)` by the room
lemmas) and `εₖ = δ / 8 · 2⁻ᵏ`. -/
theorem exists_twoBlock_model [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0}) (hA : IsLocallyQuasitriangular Q)
    (hC : IsLocallyQuasitriangular (ContinuousLinearMap.adjoint Q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q' : H →L[ℂ] H) (H₁ : Submodule ℂ H) (_ : H₁.HasOrthogonalProjection) (e f : ℕ → H),
      ‖Q - Q'‖ ≤ δ ∧ (∀ x ∈ H₁, Q' x ∈ H₁) ∧
      Orthonormal ℂ e ∧ (∀ k, e k ∈ H₁) ∧ Orthonormal ℂ f ∧ (∀ k, f k ∈ H₁ᗮ) ∧
      (∀ k, ‖Q' (e k)‖ + ‖H₁.starProjection (ContinuousLinearMap.adjoint Q' (e k))‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1)) ∧
      (∀ k, ‖H₁ᗮ.starProjection (Q' (f k))‖ + ‖ContinuousLinearMap.adjoint Q' (f k)‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1)) := by
  set ε : ℕ → ℝ := fun k => δ / 8 * (1 / 2) ^ k with hεdef
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hsum : Summable ε := summable_geometric_two.mul_left _
  have htsum : ∑' k, ε k = δ / 4 := by
    show ∑' k, δ / 8 * (1 / 2 : ℝ) ^ k = δ / 4
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  have hεle : ∀ k, ε k ≤ δ / 3 * (1 / 2) ^ (k + 1) := fun k => by
    show δ / 8 * (1 / 2 : ℝ) ^ k ≤ δ / 3 * (1 / 2) ^ (k + 1)
    rw [pow_succ]
    have : (0 : ℝ) ≤ δ * (1 / 2) ^ k := mul_nonneg hδ.le (by positivity)
    nlinarith
  obtain ⟨Q', H₁, hH₁, e, f, hnorm, -, hinv, he, heH, hf, hfH, hde, hdf⟩ :=
    exists_twoBlock_model_gen hA hC (lam := fun _ => 0) (nu := fun _ => 0)
      (fun _ => zero_mem_leftEssentialSpectrum_of_spectrum_eq_zero hH hQ)
      (fun _ => zero_mem_leftEssentialSpectrum_adjoint_of_spectrum_eq_zero hH hQ) hε hsum
  refine ⟨Q', H₁, hH₁, e, f, ?_, hinv, he, heH, hf, hfH, fun k => ?_, fun k => ?_⟩
  · rw [htsum] at hnorm
    linarith
  · have h := hde k
    simp only [map_zero, sub_zero] at h
    exact h.trans (hεle k)
  · have h := hdf k
    simp only [map_zero, sub_zero] at h
    exact h.trans (hεle k)

end Model

end TransitiveOperators
