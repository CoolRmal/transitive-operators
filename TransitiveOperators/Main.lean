module

public import TransitiveOperators.Statement
public import TransitiveOperators.Adjoint.Assembly
public import TransitiveOperators.Closure.Main
public import TransitiveOperators.Spectrum.Hilbert
public import TransitiveOperators.Hypercyclic.FunLp
public import TransitiveOperators.Polynomial.Hilbert
public import TransitiveOperators.SeqSpace.Spectra
public import TransitiveOperators.SeqSpace.HypTargets
public import TransitiveOperators.Inversion.Targets

/-!
# The main theorems

The statements are those of `Challenge.lean`, verbatim. Each proof assembles the development.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-! ### Prescribed spectra (§1 and §7) -/

/-- On `c₀` the spectra of transitive operators are exactly the nonempty compact connected sets. -/
theorem spectra_c0 : SpectraOfTransitiveAreContinua C0 :=
  spectraOfTransitiveAreContinua_c0

/-- On `ℓ^p`, `1 ≤ p < ∞`, the spectra of transitive operators are exactly the nonempty compact
connected sets. -/
theorem spectra_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (SeqLp p) :=
  spectraOfTransitiveAreContinua_seqLp p hp

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, the spectra of transitive operators are exactly the nonempty
compact connected sets. -/
theorem spectra_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (FunLp p) :=
  spectraOfTransitiveAreContinua_funLp p hp

/-! ### Transitivity under inversion (§8) -/

/-- On `c₀` some invertible transitive operator with spectrum the unit circle has a
non-transitive inverse. -/
theorem nontransitiveInverse_c0 : HasNontransitiveInverse C0 :=
  hasNontransitiveInverse_c0

/-- On `ℓ^p`, `1 ≤ p < ∞`, some invertible transitive operator with spectrum the unit circle has
a non-transitive inverse. -/
theorem nontransitiveInverse_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (SeqLp p) :=
  hasNontransitiveInverse_seqLp p hp

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, some invertible transitive operator with spectrum the unit
circle has a non-transitive inverse. -/
theorem nontransitiveInverse_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasNontransitiveInverse (FunLp p) :=
  hasNontransitiveInverse_funLp p hp

/-- On every separable infinite-dimensional complex Hilbert space some invertible transitive
operator with spectrum the unit circle has a non-transitive inverse. -/
theorem nontransitiveInverse_hilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    HasNontransitiveInverse H :=
  hasNontransitiveInverse_hilbert H hH

/-! ### An operator on `c₀` transitive together with its adjoint on `ℓ¹` (§9) -/

/-- For every nonempty compact connected `K ⊆ ℂ` there are an operator `T` on `c₀` with spectrum
`K` and its Banach adjoint `S` on `ℓ¹ = c₀*` (the transpose for the pairing
`⟨f, x⟩ = ∑ fᵢ xᵢ`), both transitive. -/
theorem c0_and_adjoint_transitive (K : Set ℂ) (hK : IsCompact K) (hK' : IsConnected K) :
    ∃ (T : C0 →L[ℂ] C0) (S : SeqLp 1 →L[ℂ] SeqLp 1),
      spectrum ℂ T = K ∧ IsTransitive T ∧ IsTransitive S ∧
      ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i :=
  c0AndAdjointTransitive K hK hK'

/-! ### Dense orbits of an exponential (§10) -/

/-- On `c₀` some transitive quasinilpotent `Q` makes every nonzero orbit of `exp (i Q)` dense. -/
theorem hypercyclicExponential_c0 : HasHypercyclicExponential C0 :=
  hasHypercyclicExponential_c0

/-- On `ℓ^p`, `1 ≤ p < ∞`, some transitive quasinilpotent `Q` makes every nonzero orbit of
`exp (i Q)` dense. -/
theorem hypercyclicExponential_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (SeqLp p) :=
  hasHypercyclicExponential_seqLp p hp

/-- On `L^p[0,1]`, `1 ≤ p < ∞`, some transitive quasinilpotent `Q` makes every nonzero orbit of
`exp (i Q)` dense. -/
theorem hypercyclicExponential_funLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (FunLp p) :=
  hasHypercyclicExponential_funLp p hp

/-! ### The norm closure of the transitive operators (§11) -/

/-- Proposition C1: on an infinite-dimensional complex Banach space, every norm limit of
transitive operators has connected spectrum and connected essential spectrum, and index zero at
every semi-Fredholm point. -/
theorem closure_transitive_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X)
    (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) :
    IsConnected (spectrum ℂ A) ∧ IsConnected (essentialSpectrum A) ∧
      IndexZeroAtSemiFredholmPoints A :=
  closure_transitive_subset_aux hX A hA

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
      ∃ z : ℂ, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure {N : H →L[ℂ] H | IsNilpotent N}].TFAE :=
  closure_transitive_hilbert_tfae_aux H hH hAFV hAH Q hQ hQT A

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
  obtain ⟨Q₀, hQ₀, hQ₀T⟩ := exists_transitive_quasinilpotent H hH
  refine ⟨⟨Q₀, hQ₀, hQ₀T⟩, fun Q hQ hQT => Set.ext fun A => ?_, Set.ext fun A => ?_⟩
  · have h := closure_transitive_hilbert_tfae_aux H hH hAFV hAH Q hQ hQT A
    constructor
    · intro hA
      obtain ⟨z, hz⟩ := essentialSpectrum_nonempty hH A
      have h13 := h.out 1 3
      exact ⟨z, h13.mp hA z hz⟩
    · rintro ⟨z, hz⟩
      have h14 := h.out 1 4
      exact h14.mpr ⟨z, closure_similarityOrbit_subset_closure_isNilpotent hH hAFV hQ hQT hz⟩
  · exact (closure_transitive_hilbert_tfae_aux H hH hAFV hAH Q₀ hQ₀ hQ₀T A).out 1 4

/-- Proposition C4: on every infinite-dimensional complex Banach space the transitive operators
form a nowhere dense set of operators. -/
theorem transitive_nowhereDense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) :
    IsNowhereDense {T : X →L[ℂ] X | IsTransitive T} :=
  transitive_nowhereDense_aux hX

/-! ### Transitivity of polynomials (§12) -/

/-- Theorem 12.1 (the square problem): on a separable infinite-dimensional Hilbert space there
is a transitive quasinilpotent `T` whose square is not transitive; in fact `T` maps each of two
nonzero mutually orthogonal complementary closed subspaces into the other. -/
theorem square_not_transitive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧ IsTransitive T ∧ ¬ IsTransitive (T ^ 2) ∧
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
        (∀ x ∈ M, T x ∈ Mᗮ) ∧ ∀ x ∈ Mᗮ, T x ∈ M :=
  square_not_transitive_aux H hH

/-- Theorem 12.2 (prescribed prime divisors): for any set `P` of primes there is a transitive
quasinilpotent `T` on a separable infinite-dimensional Hilbert space such that, for every
polynomial `p`, the operator `p(T)` is transitive exactly when `p` is nonconstant and is not a
polynomial in `z^ℓ` (that is, not in the image of `expand ℂ ℓ`) for any `ℓ ∈ P`. -/
theorem prescribed_prime_divisors (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    (P : Set ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    ∃ T : H →L[ℂ] H, spectrum ℂ T = {0} ∧
      ∀ p : ℂ[X], IsTransitive (aeval T p) ↔
        0 < p.natDegree ∧ ∀ ℓ ∈ P, p ∉ Set.range (expand ℂ ℓ) :=
  prescribed_prime_divisors_aux H hH P hP

end TransitiveOperators
