module

public import TransitiveOperators.Spectrum.RecordDef
public import TransitiveOperators.Spectrum.RecordTest
public import TransitiveOperators.Spectrum.RecordLimit
public import TransitiveOperators.Spectrum.RecordCyclic

/-!
# What the construction of §7 delivers, and why it gives a transitive operator with spectrum `K`

Sections 3 and 7 of the manuscript, function-space case. The recursion (in `Construction.lean`)
produces a `SpecRecord p K`: a tower of ordinary steps `E (m+1) = E m ⊕_p M m ⊕_p E m` with cyclic
nilpotents `t m` on the levels, nilpotent middle actions `V m` on `M m`, and numbers. Indices:
step `m` goes from level `m` to level `m + 1`; `V m` is the middle action of level `m + 1`;
`t (m + 1)` is close to `diag (t m) (V m) (t m)`; the target family `n` uses unit vectors `b` of
level `n` and the maps `target b` of level `n + 1` (the manuscript's `F_{n+1,b}`).

Given a dense embedding of the tower in a Banach space `X` (`TowerEmbedding`), the limit argument
(`SpecRecord.exists_isTransitive_spectrum_eq`) runs as follows.

* *Reference operators.* `R m` extends `iterDiag V m (t m)` (`t m` at level `m`, then
  `diag (·) (V k) (·)` at every later step). By `inc` and `θ_le`, `‖R (m+1) - R m‖ ≤ θ (m+1)`
  (the middles cancel), so `R m → T` in norm with `‖T - R m‖ ≤ r m / 2`.
* *Spectrum.* For `w` in the zone `resolventZone K m` (`|w| ≤ m + 1`, `dist(w, K) ≥ 1/(m+1)`),
  `(w - R m)⁻¹` extends the family of inverses, of norm `≤ B m` by `res_t`, `res_V`; since
  `r m * B m < 1`, `w - T` is invertible. The zones exhaust `ℂ \ K`. For `λ ∈ K`, the unit vectors
  `c` of `eig` placed in the middle of level `m + 1` give `‖(T - λ) x‖ ≤ ‖T - R m‖ + 2/(m+1)`, so
  `T - λ` is not invertible.
* *Cyclicity.* From `intro` (a new target family is reached at its introduction) and `lift`
  (pairs of polynomial actions on the two slots lift to the next level with tolerance `η`), by
  induction every level `m > n` has, for every unit `b` of level `n` and every `z`, a polynomial
  `f` with `‖f(t m)‖ ≤ 3 Mbd n` and `‖f(t m) z - G z‖ ≤ (ε n / 2) ‖z‖`, `G` the iterated target.
  `mod` (Lemma 7A) replaces `f` by `g` with the same action on `t m`, `‖g(V k)‖ ≤ 1` for `k ≥ m`
  and a Lipschitz constant small against `r m`; hence `g(T)` approximates the extension `F̂` of
  the iterated targets within `ε n ‖x‖`, for every `x ∈ X`. The Cesàro means of `F̂_{n,b}(x)`
  over `n` tend to `‖x‖ b` (`Tower/Cesaro.lean`), so every finite-level unit vector `b` lies in
  `W_x(T)` when `x ≠ 0`, and `T` is transitive.

## Organization

The structure `SpecRecord` and the zones live in `RecordDef.lean`. The induction behind `test`
is `RecordTest.lean`; the reference operators, the limit `T` and `σ(T) = K` are
`RecordLimit.lean`; the cyclicity of `T` is `RecordCyclic.lean`; general facts on steps and
towers (e.g. `1 ≤ p` from the triangle inequality, needed for the Cesàro limit) are
`RecordAux.lean`. This file assembles them.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SpecRecord

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)

/-- The tests: at every level `m > n`, the iterated target maps of family `n` are approximated by
polynomials in `t m` of norm at most `3 Mbd n`, with relative error `ε n / 2`. -/
theorem test (n m : ℕ) (hnm : n < m) (b : 𝔯.E n) (hb : ‖b‖ = 1) (z : 𝔯.E m) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ ‖aeval (𝔯.t m) f‖ ≤ 3 * 𝔯.Mbd n ∧
      ‖aeval (𝔯.t m) f z - 𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m z‖ ≤ 𝔯.ε n / 2 * ‖z‖ :=
  𝔯.exists_aeval_approx n m hnm b hb z

/-- **The limit argument.** A record and a dense embedding of its tower in a Banach space `X`
give a transitive operator on `X` with spectrum `K`. -/
theorem exists_isTransitive_spectrum_eq (hK : IsCompact K) (hK₀ : K.Nonempty) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (𝔈 : TowerEmbedding 𝔯.J X) :
    ∃ T : X →L[ℂ] X, IsTransitive T ∧ spectrum ℂ T = K := by
  obtain ⟨R, hR⟩ := 𝔯.exists_ref 𝔈
  obtain ⟨T, hT⟩ := 𝔯.exists_tendsto_R hR
  exact ⟨T, 𝔯.isTransitive hR hT,
    (𝔯.spectrum_subset hR hT hK hK₀).antisymm (𝔯.subset_spectrum hR hT)⟩

end SpecRecord

end TransitiveOperators
