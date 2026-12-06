module

public import Mathlib

/-!
# Polynomials with prescribed jets and small coefficients at `1` (Lemma `inverse-jet` of §8)

In the unipotent variable `z = 1 + w` a forward test polynomial `f(w)` becomes `f(z - 1)`. For
every order `N` and tolerance `ε` there are a radius `1 + θ` and polynomials `q_j` with
`q_j ≡ w^(j+1) mod w^N` such that `‖q_j(U)‖ ≤ ε` for every `U` in a normed algebra with
`‖1 + U‖ ≤ 1 + θ`. With `h_M(z) = (1 + z + ⋯ + z^(M-1))/M` (so `h_M(1) = 1` and
`(z - 1) h_M(z) = (z^M - 1)/M` has coefficient sum `2/M`), take
`P_k(z) = (z - 1)^k (1 - (1 - h_M(z))^N)`: then `P_k - (z-1)^k` is divisible by `(z - 1)^N`, and
`P_k` has coefficient sum at most `2^(N+k)/M` (expand `1 - (1 - h)^N` in powers of `h`, use
`‖h‖ = 1` and `‖(z - 1) h‖ = 2/M` for the coefficient-sum norm, which is submultiplicative).
Then `q_k(w) = P_k(1 + w)` and `‖q_k(U)‖ ≤ ∑_i |[z^i] P_k| ‖1 + U‖^i`.

Also: for a nilpotent `t` with `t^N = 0` on a finite-dimensional space, every polynomial without
constant term acts as `∑_{j<N} a_j t^(j+1)` with `∑ |a_j| ≤ C ‖f(t)‖`, `C` depending only on `t`
(the same argument as in `Spectrum/ModFamily.lean`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- The norm of a polynomial in an element of a normed algebra is at most the weighted
coefficient sum. -/
theorem norm_aeval_le_sum_coeff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (P : ℂ[X]) (a : A) :
    ‖aeval a P‖ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * ‖a‖ ^ i := by
  sorry

/-- **Lemma `inverse-jet`.** Polynomials with the jets of the monomials `w^(j+1)` at `0` that
are small on every `U` with `‖1 + U‖ ≤ 1 + θ`. -/
theorem exists_jetFamily (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ q : Fin N → ℂ[X], (∀ j, X ^ N ∣ q j - X ^ ((j : ℕ) + 1)) ∧
      (∀ j, (q j).coeff 0 = 0) ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A], ‖(1 : A)‖ ≤ 1 → ∀ U : A,
        ‖1 + U‖ ≤ 1 + θ → ∀ j, ‖aeval U (q j)‖ ≤ ε := by
  sorry

/-- Coefficients of the action of a polynomial on a nilpotent, bounded by its norm. -/
theorem exists_coeff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (t : E →L[ℂ] E) {N : ℕ} (hN : t ^ N = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin N → ℂ,
      (∑ j, ‖a j‖) ≤ C * ‖aeval t f‖ ∧ ∑ j, a j • t ^ ((j : ℕ) + 1) = aeval t f := by
  sorry

end TransitiveOperators
