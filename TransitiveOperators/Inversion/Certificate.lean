module

public import TransitiveOperators.Statement

/-!
# The scalar certificate of §8 and its consequences

Section 8 of the manuscript ("A scalar certificate and the hole in the spectrum" and "What
happens on the two components of the resolvent set?"). Let `T` be an invertible transitive
operator on a Banach space `X` with `σ(T) = 𝕋`, `S = T⁻¹`, and let `x ∈ X`, `Φ ∈ X*` with
`Φ x = 1` and `Φ (S^(k+1) x) = 0` for all `k` (the certificate). Put
`M = closure (span {S^(k+1) x : k ≥ 0})`. Then

* `M` is `S`-invariant, contains `S x ≠ 0` and lies in `ker Φ`, so `S` is not transitive;
* `T M ⊄ M` (since `T (S x) = x ∉ M`); hence `M` is neither finite-dimensional (else `S M = M`
  by injectivity and dimension, so `T M = M`) nor finite-codimensional (else `S M ⊆ M` with
  `codim S M = codim M`, so again `S M = M`);
* for `|z| < 1`, `(T - z)⁻¹ = S (1 - z S)⁻¹` is a norm limit of polynomials in `S`, because the
  spectral radius of `z S` is `|z| < 1`; so it leaves `M` invariant and is not transitive;
* for `|z| > 1`, `R = (T - z)⁻¹` has `σ(z R)` in the open left half-plane, so for small `a > 0`
  the spectral radius of `1 + a z R` is `< 1` and `R⁻¹ = -a z ∑ (1 + a z R)^j` is a norm limit of
  polynomials in `R`; every closed `R`-invariant subspace is then `T = R⁻¹ + z`-invariant, and
  `R` is transitive with `T`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- **The certificate gives the statement of §8.** An invertible transitive operator with
spectrum the unit circle and a pair `x`, `Φ` with `Φ x = 1` and `Φ (T⁻⁽ᵏ⁺¹⁾ x) = 0` for all `k`
witnesses `HasNontransitiveInverse X`. -/
theorem hasNontransitiveInverse_of_certificate {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X)
    (hσ : spectrum ℂ T = Metric.sphere (0 : ℂ) 1) (hT : IsTransitive T) (x : X)
    (Φ : X →L[ℂ] ℂ) (hx : Φ x = 1) (hmom : ∀ k : ℕ, Φ ((Ring.inverse T ^ (k + 1)) x) = 0) :
    HasNontransitiveInverse X := by
  sorry

end TransitiveOperators
