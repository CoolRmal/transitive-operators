module

public import TransitiveOperators.Polynomial.Twist
public import TransitiveOperators.Polynomial.StarApprox

/-!
# Short stars and the polynomial approximation of inverse branches (§12)

Section 12 of the manuscript ("Separating the branches near zero", Lemma `star`, and the
paragraph "Choose the polynomial witnesses before enlarging the space" of Lemma `idle`).

* `star q θ h` is the star `⋃_{k < q} ω^k e^{iθ} [0, h]`, `ω = e^{2πi/q}`.
* `stratum I M` is the compact family of normalized polynomials with support exactly `I` (no
  constant term, trailing coefficient `1`) and coefficients of modulus in `[1/M, M]`.
* `StarFamily q D θ h 𝓕`: `𝓕` is compact in the coefficient topology, of degree at most `D`,
  without constant terms, and every member is injective on the star `star q θ h`;
  `FamilyOK q 𝓕`: `𝓕` is covered by finitely many star families with `q` rays.

Leaves (difficulty in brackets):

* `familyOK_stratum` [medium, ~400 lines]: Lemma `star` (short stars), for `gcd (q, I) = 1`;
* `exists_comp_near_id` [hard, ~2500-3500 lines]: for `f` injective on a star, the inverse of
  `f` on the tree `f(K)` is a uniform limit of polynomials. This is the only place where the
  manuscript uses Mergelyan's theorem. The weakest input that suffices is Lavrentiev's theorem
  (a compact set with empty interior and connected complement has `P(K) = C(K)`) for the
  compact set `f(K)`, plus the facts that `f(K)` (a homeomorphic image of a finite tree) has
  empty interior and does not separate the plane. Neither Runge's, Mergelyan's nor Lavrentiev's
  theorem is in Mathlib. Straight equally spaced stars are elementary (discrete Fourier
  decomposition plus Weierstrass), but `f(K)` is curved and, for `k = min I ≥ 2`, its arcs are
  tangent at `0`, so no elementary reduction is known to us;
* `exists_recoveryList` [medium, ~250 lines]: the compact-family version (continuity in the
  coefficients and a finite subcover).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- The star `⋃_{k < q} ω^k e^{iθ} [0, h]` with `q` equally spaced rays. -/
def star (q : ℕ) (θ h : ℝ) : Set ℂ :=
  {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h,
    z = (s : ℂ) * Complex.exp (θ * Complex.I) * rootQ q ^ k}

/-- The first `D + 1` coefficients of a polynomial. -/
def coeffVec (D : ℕ) (f : ℂ[X]) : Fin (D + 1) → ℂ := fun i => f.coeff i

/-- A compact family of polynomials of degree at most `D`, without constant term, injective on
the common star `star q θ h`. -/
def StarFamily (q D : ℕ) (θ h : ℝ) (𝓕 : Set ℂ[X]) : Prop :=
  0 < h ∧ IsCompact (coeffVec D '' 𝓕) ∧ ∀ f ∈ 𝓕, f.coeff 0 = 0 ∧ f.natDegree ≤ D ∧
    Set.InjOn (fun z => f.eval z) (star q θ h)

/-- A family covered by finitely many star families with `q` rays. -/
def FamilyOK (q : ℕ) (𝓕 : Set ℂ[X]) : Prop :=
  ∃ (n D : ℕ) (piece : Fin n → Set ℂ[X]) (θ h : Fin n → ℝ), 𝓕 ⊆ ⋃ i, piece i ∧
    ∀ i, StarFamily q D (θ i) (h i) (piece i)

theorem FamilyOK.mono {q : ℕ} {𝓕 𝓖 : Set ℂ[X]} (h : FamilyOK q 𝓖) (hsub : 𝓕 ⊆ 𝓖) :
    FamilyOK q 𝓕 := by
  obtain ⟨n, D, piece, θ, h', hcov, hp⟩ := h
  exact ⟨n, D, piece, θ, h', hsub.trans hcov, hp⟩

/-- The empty family is covered by no pieces. -/
theorem familyOK_empty (q : ℕ) : FamilyOK q ∅ :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Set.empty_subset _, fun i => i.elim0⟩

/-- The normalized stratum: support exactly `I`, trailing coefficient `1`, all coefficients of
modulus in `[1/M, M]`. -/
def stratum (I : Finset ℕ) (M : ℕ) : Set ℂ[X] :=
  {f | f.support = I ∧ f.trailingCoeff = 1 ∧
    ∀ i ∈ I, (M : ℝ)⁻¹ ≤ ‖f.coeff i‖ ∧ ‖f.coeff i‖ ≤ M}

/-- **Lemma `star`** (short stars). If `0 ∉ I` and `gcd (q, I) = 1`, the stratum is covered by
finitely many compact pieces, each injective on a common star with `q` rays. -/
theorem familyOK_stratum {q : ℕ} (hq : 0 < q) {I : Finset ℕ} (hI0 : 0 ∉ I)
    (hI : Nat.Coprime q (I.gcd id)) (M : ℕ) : FamilyOK q (stratum I M) := by
  sorry

/-- **Polynomial approximation of an inverse branch** (Mergelyan/Lavrentiev for `f(K)`). If
`f(0) = 0` and `f` is injective on a star `K`, then `r(f(z))` approximates `z` uniformly on `K`
for some polynomial `r` with `r(0) = 0`. -/
theorem exists_comp_near_id {q : ℕ} (hq : 0 < q) {θ h : ℝ} (hh : 0 < h) {f : ℂ[X]}
    (hf0 : f.coeff 0 = 0) (hinj : Set.InjOn (fun z => f.eval z) (star q θ h)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ∀ z ∈ star q θ h, ‖(r.comp f).eval z - z‖ < ε := by
  exact exists_comp_near_id_of_rays hq hh hf0 hinj hε

/-- **The recovery list** of a star family: finitely many polynomials `r` with `r(0) = 0` such
that every member `f` of the family has `r(f(z))` uniformly `ε`-close to `z` on the star for one
of them. -/
theorem exists_recoveryList {q D : ℕ} (hq : 0 < q) {θ h : ℝ} {𝓕 : Set ℂ[X]}
    (h𝓕 : StarFamily q D θ h 𝓕) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝓡 : Finset ℂ[X], (∀ r ∈ 𝓡, r.coeff 0 = 0) ∧
      ∀ f ∈ 𝓕, ∃ r ∈ 𝓡, ∀ z ∈ star q θ h, ‖(r.comp f).eval z - z‖ < ε := by
  sorry

end TransitiveOperators
