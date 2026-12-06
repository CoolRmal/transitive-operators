module

public import Mathlib

/-!
# Transitive operators on classical Banach spaces: the statements

This file imports only Mathlib. It states the main results of the manuscript
*Transitive operators on classical Banach spaces: prescribed spectra, inversion, dense orbits
and norm closure* (unpublished research draft, 5 December 2026). Every theorem below has a
deliberate proof hole; the proofs are in `Solution`, which does not import this file.

All spaces are complex. An operator is *transitive* when its only closed invariant linear
subspaces are `{0}` and the whole space (`IsTransitive`). The classical spaces are
`c₀ = C₀(ℕ, ℂ)` (`C0`), `ℓ^p = ℓ^p(ℕ, ℂ)` (`SeqLp p`) and `L^p[0,1]` for Lebesgue measure
(`FunLp p`), always with `1 ≤ p < ∞`.

The results, by section of the manuscript:

* §1 and §7: on `c₀`, `ℓ^p`, `L^p[0,1]` a set `K ⊆ ℂ` is the spectrum of a transitive operator
  exactly when `K` is nonempty, compact and connected.
* §8: on these spaces and on every separable infinite-dimensional Hilbert space there is an
  invertible transitive `T` with spectrum the unit circle whose inverse is not transitive.
* §9: for every nonempty compact connected `K` there is an operator on `c₀` with spectrum `K`
  which is transitive together with its Banach adjoint on `ℓ¹`.
* §10: on `c₀`, `ℓ^p`, `L^p[0,1]` there is a transitive quasinilpotent `Q` such that every nonzero
  vector has a dense orbit under `exp (i Q)`.
* §11: norm limits of transitive operators on a Banach space have connected spectrum and
  essential spectrum and index zero at semi-Fredholm points; on a separable Hilbert space these
  conditions characterise the norm closure of the transitive operators, *assuming* the two
  classical approximation theorems of Apostol–Foiaş–Voiculescu and of Apostol–Herrero, which
  enter as explicit hypotheses. The transitive operators are nowhere dense on every
  infinite-dimensional Banach space.
* §12: on a separable infinite-dimensional Hilbert space there is a transitive quasinilpotent
  whose square is not transitive; more generally, for any set of primes `P` there is a
  transitive quasinilpotent `T` such that `p(T)` is transitive exactly when `p` is nonconstant
  and not a polynomial in `z^ℓ` for any `ℓ ∈ P`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded operator `T` on a complex normed space `X` is *transitive* when its only closed
invariant linear subspaces are `⊥ = {0}` and `⊤ = X`. -/
def IsTransitive (T : X →L[ℂ] X) : Prop :=
  ∀ M : Submodule ℂ X, IsClosed (M : Set X) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- The essential spectrum of `A`, as in the manuscript: the spectrum of the image of `A` in the
Calkin algebra `L(X)/K(X)`. Thus `z` belongs to it when `A - z` has no inverse modulo the
compact operators, i.e. no `B` with `(A - z)B - 1` and `B(A - z) - 1` both compact. -/
def essentialSpectrum (A : X →L[ℂ] X) : Set ℂ :=
  {z | ¬ ∃ B : X →L[ℂ] X,
    IsCompactOperator (((A - algebraMap ℂ (X →L[ℂ] X) z) * B - 1 : X →L[ℂ] X)) ∧
      IsCompactOperator ((B * (A - algebraMap ℂ (X →L[ℂ] X) z) - 1 : X →L[ℂ] X))}

/-- The index of `A - z` vanishes at every semi-Fredholm point: whenever `A - z` has closed range
and its kernel or its cokernel is finite-dimensional, the kernel and the cokernel have the same
dimension (so both are finite-dimensional and the index `dim ker - dim coker` is `0`). -/
def IndexZeroAtSemiFredholmPoints (A : X →L[ℂ] X) : Prop :=
  ∀ z : ℂ,
    IsClosed ((A - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) →
    (FiniteDimensional ℂ (LinearMap.ker ((A - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) :
        X →ₗ[ℂ] X)) ∨
      FiniteDimensional ℂ (X ⧸ (A - algebraMap ℂ (X →L[ℂ] X) z).range)) →
    Module.rank ℂ (LinearMap.ker ((A - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) :
        X →ₗ[ℂ] X)) =
      Module.rank ℂ (X ⧸ (A - algebraMap ℂ (X →L[ℂ] X) z).range)

/-- The similarity orbit `{V Q V⁻¹ : V invertible}` of `Q`. -/
def similarityOrbit (Q : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  Set.range fun V : (X →L[ℂ] X)ˣ => (V : X →L[ℂ] X) * Q * ((V⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)

end Definitions

section Spaces

/-- Complex `c₀`: complex sequences tending to zero, with the supremum norm. This is Mathlib's
space `C₀(ℕ, ℂ)` of continuous functions vanishing at infinity on the discrete space `ℕ`. -/
abbrev C0 : Type := ZeroAtInftyContinuousMap ℕ ℂ

/-- Complex `ℓ^p = ℓ^p(ℕ, ℂ)`. -/
abbrev SeqLp (p : ENNReal) : Type := lp (fun _ : ℕ => ℂ) p

/-- Complex `L^p[0,1]` for Lebesgue measure on the unit interval. -/
abbrev FunLp (p : ENNReal) : Type :=
  MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

end Spaces

section Properties

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The spectra of the transitive operators on `X` are exactly the nonempty compact connected
subsets of `ℂ` (`IsConnected` includes nonemptiness). -/
def SpectraOfTransitiveAreContinua : Prop :=
  ∀ K : Set ℂ, (∃ T : X →L[ℂ] X, IsTransitive T ∧ spectrum ℂ T = K) ↔ IsCompact K ∧ IsConnected K

/-- Theorem 8.1 and the following proposition of the manuscript on `X`: there are mutually
inverse operators `T`, `S = T⁻¹` such that `σ(T)` is the unit circle, `T` is transitive and `S`
is not; for some `x ≠ 0` the closed linear span of the backward orbit `{T⁻ᵏ x : k ≥ 1}` is
infinite-dimensional and infinite-codimensional; and for `|z| ≠ 1` the resolvent
`(T - z)⁻¹` is transitive exactly when `|z| > 1`. -/
def HasNontransitiveInverse : Prop :=
  ∃ T S : X →L[ℂ] X, T * S = 1 ∧ S * T = 1 ∧
    spectrum ℂ T = Metric.sphere (0 : ℂ) 1 ∧ IsTransitive T ∧ ¬ IsTransitive S ∧
    (∃ x : X, x ≠ 0 ∧
      ¬ FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : ℕ => (S ^ (k + 1)) x)).topologicalClosure ∧
      ¬ FiniteDimensional ℂ
        (X ⧸ (Submodule.span ℂ (Set.range fun k : ℕ => (S ^ (k + 1)) x)).topologicalClosure)) ∧
    ∀ z : ℂ, ‖z‖ ≠ 1 → ∀ R : X →L[ℂ] X,
      R * (T - algebraMap ℂ (X →L[ℂ] X) z) = 1 → (T - algebraMap ℂ (X →L[ℂ] X) z) * R = 1 →
      (IsTransitive R ↔ 1 < ‖z‖)

/-- There is a transitive quasinilpotent `Q` on `X` such that `U = exp (i Q)` has spectrum `{1}`
and every nonzero vector has a dense orbit `{Uⁿ x : n ≥ 0}`. -/
def HasHypercyclicExponential : Prop :=
  ∃ Q : X →L[ℂ] X, spectrum ℂ Q = {0} ∧ IsTransitive Q ∧
    spectrum ℂ (NormedSpace.exp (Complex.I • Q)) = {1} ∧
    ∀ x : X, x ≠ 0 →
      Dense (Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q) ^ n) x)

end Properties

section HilbertHypotheses

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hypothesis**: the nilpotent closure theorem of Apostol, Foiaş and Voiculescu,
*On the norm-closure of nilpotents. II*, Rev. Roumaine Math. Pures Appl. 19 (1974), 549–557,
Theorem 2.7. An operator `B` is a norm limit of nilpotents exactly when its spectrum `σ(B)`
and essential spectrum `σₑ(B)` are connected, `0 ∈ σₑ(B)`, and `B` is biquasitriangular.
The index formulation of biquasitriangularity is from the same authors, *Some results on
non-quasitriangular operators. IV*, Rev. Roumaine Math. Pures Appl. 18 (1973), 487–514. -/
def ClosureOfNilpotentsTheorem : Prop :=
  ∀ B : H →L[ℂ] H, B ∈ closure {N : H →L[ℂ] H | IsNilpotent N} ↔
    IsConnected (spectrum ℂ B) ∧ IsConnected (essentialSpectrum B) ∧
      IndexZeroAtSemiFredholmPoints B ∧ 0 ∈ essentialSpectrum B

/-- **Hypothesis**: the containment from the universal quasinilpotent theorem of
Apostol and Herrero. If `Q` is quasinilpotent and no positive power of `Q` is compact,
then every quasinilpotent operator is a norm limit of operators similar to `Q`.
This is the implication in D. A. Herrero, *Almost every quasinilpotent Hilbert space
operator is a universal quasinilpotent*, Proc. Amer. Math. Soc. 71 (1978), 212–216,
Theorem 1. That theorem assumes `Q` is not a sum of a nilpotent and a compact operator.
If it were such a sum, its image in the Calkin algebra would be nilpotent, so some
positive power of `Q` would be compact. -/
def UniversalQuasinilpotentTheorem : Prop :=
  ∀ Q : H →L[ℂ] H, spectrum ℂ Q = {0} → (∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j)) →
    ∀ B : H →L[ℂ] H, spectrum ℂ B = {0} → B ∈ closure (similarityOrbit Q)

end HilbertHypotheses

/-! ### Prescribed spectra (§1 and §7) -/

/-- On `c₀` the spectra of transitive operators are exactly the nonempty compact connected sets. -/
theorem spectra_c0 : SpectraOfTransitiveAreContinua C0 := by
  sorry

/-- On `ℓ^p`, `1 ≤ p < ∞`, the spectra of transitive operators are exactly the nonempty compact
connected sets. -/
theorem spectra_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (SeqLp p) := by
  sorry

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, the spectra of transitive operators are exactly the nonempty
compact connected sets. -/
theorem spectra_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (FunLp p) := by
  sorry

/-! ### Transitivity under inversion (§8) -/

/-- On `c₀` some invertible transitive operator with spectrum the unit circle has a
non-transitive inverse. -/
theorem nontransitiveInverse_c0 : HasNontransitiveInverse C0 := by
  sorry

/-- On `ℓ^p`, `1 ≤ p < ∞`, some invertible transitive operator with spectrum the unit circle has
a non-transitive inverse. -/
theorem nontransitiveInverse_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (SeqLp p) := by
  sorry

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, some invertible transitive operator with spectrum the unit
circle has a non-transitive inverse. -/
theorem nontransitiveInverse_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (FunLp p) := by
  sorry

/-- On every separable infinite-dimensional complex Hilbert space some invertible transitive
operator with spectrum the unit circle has a non-transitive inverse. -/
theorem nontransitiveInverse_hilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    HasNontransitiveInverse H := by
  sorry

/-! ### An operator on `c₀` transitive together with its adjoint on `ℓ¹` (§9) -/

/-- For every nonempty compact connected `K ⊆ ℂ` there are an operator `T` on `c₀` with spectrum
`K` and its Banach adjoint `S` on `ℓ¹ = c₀*` (the transpose for the pairing
`⟨f, x⟩ = ∑ fᵢ xᵢ`), both transitive. -/
theorem c0_and_adjoint_transitive (K : Set ℂ) (hK : IsCompact K) (hK' : IsConnected K) :
    ∃ (T : C0 →L[ℂ] C0) (S : SeqLp 1 →L[ℂ] SeqLp 1),
      spectrum ℂ T = K ∧ IsTransitive T ∧ IsTransitive S ∧
      ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i := by
  sorry

/-! ### Dense orbits of an exponential (§10) -/

/-- On `c₀` some transitive quasinilpotent `Q` makes every nonzero orbit of `exp (i Q)` dense. -/
theorem hypercyclicExponential_c0 : HasHypercyclicExponential C0 := by
  sorry

/-- On `ℓ^p`, `1 ≤ p < ∞`, some transitive quasinilpotent `Q` makes every nonzero orbit of
`exp (i Q)` dense. -/
theorem hypercyclicExponential_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (SeqLp p) := by
  sorry

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, some transitive quasinilpotent `Q` makes every nonzero orbit of
`exp (i Q)` dense. -/
theorem hypercyclicExponential_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (FunLp p) := by
  sorry

/-! ### The norm closure of the transitive operators (§11) -/

/-- Proposition C1: on an infinite-dimensional complex Banach space, every norm limit of
transitive operators has connected spectrum and connected essential spectrum, and index zero at
every semi-Fredholm point. -/
theorem closure_transitive_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X)
    (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) :
    IsConnected (spectrum ℂ A) ∧ IsConnected (essentialSpectrum A) ∧
      IndexZeroAtSemiFredholmPoints A := by
  sorry

/-- Theorem C2, relative to the two classical approximation theorems taken as hypotheses: on a
separable infinite-dimensional Hilbert space, for any transitive quasinilpotent `Q` and any
operator `A`, the following are equivalent: `A` is a norm limit of transitive operators; `A`
satisfies the conditions of Proposition C1; `A - z` is a norm limit of operators similar to `Q`
for every `z` in the essential spectrum of `A`; `A - z` is a norm limit of nilpotents for some
`z`. -/
theorem closure_transitive_hilbert_tfae (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (hAFV : ClosureOfNilpotentsTheorem H)
    (hAH : UniversalQuasinilpotentTheorem H) (Q : H →L[ℂ] H) (hQ : spectrum ℂ Q = {0})
    (hQT : IsTransitive Q) (A : H →L[ℂ] H) :
    [A ∈ closure {T : H →L[ℂ] H | IsTransitive T},
      IsConnected (spectrum ℂ A) ∧ IsConnected (essentialSpectrum A) ∧
        IndexZeroAtSemiFredholmPoints A,
      ∀ z ∈ essentialSpectrum A, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure (similarityOrbit Q),
      ∃ z : ℂ, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure {N : H →L[ℂ] H | IsNilpotent N}].TFAE := by
  sorry

/-- Theorem C2, second form, relative to the same two hypotheses: the norm closure of the
transitive operators is `ℂ I + closure (similarity orbit of Q)` for any transitive quasinilpotent
`Q`, and also `ℂ I + closure (nilpotents)`; and a transitive quasinilpotent exists. -/
theorem closure_transitive_hilbert_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (hAFV : ClosureOfNilpotentsTheorem H)
    (hAH : UniversalQuasinilpotentTheorem H) :
    (∃ Q : H →L[ℂ] H, spectrum ℂ Q = {0} ∧ IsTransitive Q) ∧
    (∀ Q : H →L[ℂ] H, spectrum ℂ Q = {0} → IsTransitive Q →
      closure {T : H →L[ℂ] H | IsTransitive T} =
        {A | ∃ z : ℂ, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure (similarityOrbit Q)}) ∧
    closure {T : H →L[ℂ] H | IsTransitive T} =
      {A | ∃ z : ℂ, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure {N : H →L[ℂ] H | IsNilpotent N}} := by
  sorry

/-- Proposition C4: on every infinite-dimensional complex Banach space the transitive operators
form a nowhere dense set of operators. -/
theorem transitive_nowhereDense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) :
    IsNowhereDense {T : X →L[ℂ] X | IsTransitive T} := by
  sorry

/-! ### Transitivity of polynomials (§12) -/

/-- Theorem 12.1 (the square problem): on a separable infinite-dimensional Hilbert space there
is a transitive quasinilpotent `T` whose square is not transitive; in fact `T` maps each of two
nonzero mutually orthogonal complementary closed subspaces into the other. -/
theorem square_not_transitive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧ IsTransitive T ∧ ¬ IsTransitive (T ^ 2) ∧
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
        (∀ x ∈ M, T x ∈ Mᗮ) ∧ ∀ x ∈ Mᗮ, T x ∈ M := by
  sorry

/-- Theorem 12.2 (prescribed prime divisors): for any set `P` of primes there is a transitive
quasinilpotent `T` on a separable infinite-dimensional Hilbert space such that, for every
polynomial `p`, the operator `p(T)` is transitive exactly when `p` is nonconstant and is not a
polynomial in `z^ℓ` (that is, not in the image of `expand ℂ ℓ`) for any `ℓ ∈ P`. -/
theorem prescribed_prime_divisors (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    (P : Set ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧
      ∀ p : ℂ[X], IsTransitive (aeval T p) ↔
        0 < p.natDegree ∧ ∀ ℓ ∈ P, p ∉ Set.range (expand ℂ ℓ) := by
  sorry

end TransitiveOperators
