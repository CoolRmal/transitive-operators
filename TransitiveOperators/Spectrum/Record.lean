module

public import TransitiveOperators.Statement
public import TransitiveOperators.Basic.PolyLip
public import TransitiveOperators.Tower.Step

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
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The zone `{w : |w| ≤ m + 1, dist(w, K) ≥ 1/(m+1)}`; the zones exhaust `ℂ \ K` for compact
`K`. -/
def resolventZone (K : Set ℂ) (m : ℕ) : Set ℂ :=
  {w | ‖w‖ ≤ m + 1 ∧ 1 / ((m : ℝ) + 1) ≤ Metric.infDist w K}

/-- The data delivered by the construction of §7 on `L^p`-type towers. -/
structure SpecRecord (p : ℝ≥0∞) (K : Set ℂ) extends StepTower p where
  /-- the cyclic nilpotents of the levels -/
  t : ∀ m, E m →L[ℂ] E m
  /-- the middle actions: `V m` acts on the middle of level `m + 1` -/
  V : ∀ m, M m →L[ℂ] M m
  /-- a bound for all `t m` and `V m` -/
  bound : ℝ
  norm_t_le : ∀ m, ‖t m‖ ≤ bound
  norm_V_le : ∀ m, ‖V m‖ ≤ bound
  /-- the increments -/
  θ : ℕ → ℝ
  /-- the radii requested by the stages -/
  r : ℕ → ℝ
  r_pos : ∀ m, 0 < r m
  inc : ∀ m, ‖t (m + 1) - (step m).diag (t m) (V m) (t m)‖ ≤ θ (m + 1)
  θ_le_one : ∀ m, θ (m + 1) ≤ (1 / 2) ^ (m + 2)
  θ_le : ∀ m i, i ≤ m → θ (m + 1) ≤ (1 / 2) ^ (m + 2) * r i
  /-- resolvent bounds on the zones -/
  B : ℕ → ℝ
  res_t : ∀ m, ∀ w ∈ resolventZone K m, IsUnit (algebraMap ℂ (E m →L[ℂ] E m) w - t m) ∧
    ‖Ring.inverse (algebraMap ℂ (E m →L[ℂ] E m) w - t m)‖ ≤ B m
  res_V : ∀ m k, m ≤ k → ∀ w ∈ resolventZone K m,
    IsUnit (algebraMap ℂ (M k →L[ℂ] M k) w - V k) ∧
      ‖Ring.inverse (algebraMap ℂ (M k →L[ℂ] M k) w - V k)‖ ≤ B m
  r_mul_B_lt : ∀ m, r m * B m < 1
  /-- approximate eigenvectors in the middles -/
  eig : ∀ m, ∀ μ ∈ K, ∃ c : M m, ‖c‖ = 1 ∧ ‖V m c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
  /-- the tolerances of the target families -/
  ε : ℕ → ℝ
  ε_pos : ∀ n, 0 < ε n
  ε_anti : Antitone ε
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  /-- the witness bounds of the target families -/
  Mbd : ℕ → ℝ
  /-- the lift tolerances -/
  η : ℕ → ℝ
  η_nonneg : ∀ m, 0 ≤ η m
  η_le_one : ∀ m, η (m + 1) ≤ (1 / 2) ^ (m + 2)
  η_le : ∀ m n, n < m → 6 * Mbd n * η (m + 1) ≤ ε n * (1 / 2) ^ (m + 2)
  /-- pairs of polynomial actions on the two slots lift to the next level (Lemma 2A) -/
  lift : ∀ m (f g : ℂ[X]), f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ h : ℂ[X], h.coeff 0 = 0 ∧
    ‖aeval (t (m + 1)) h - (step m).diag (aeval (t m) f) 0 (aeval (t m) g)‖ ≤
      η (m + 1) * (‖aeval (t m) f‖ + ‖aeval (t m) g‖)
  /-- a new target family is reached when it is introduced -/
  intro : ∀ n (b : E n), ‖b‖ = 1 → ∀ z : E (n + 1), ∃ f : ℂ[X], f.coeff 0 = 0 ∧
    ‖aeval (t (n + 1)) f‖ ≤ Mbd n ∧
      ‖aeval (t (n + 1)) f z - (step n).target b z‖ ≤ ε n / 4 * ‖z‖
  /-- the error allowed for the passage from `R m` to `T` -/
  γ : ℕ → ℝ
  γ_le_one : ∀ m, γ m ≤ 1
  γ_le : ∀ m n, n < m → γ m ≤ ε n / 2
  /-- Lemma 7A: witnesses can be replaced by polynomials that stay bounded on the later middles
  and move little under perturbations of size `r m` -/
  mod : ∀ m (f : ℂ[X]), f.coeff 0 = 0 → (∃ n, n < m ∧ ‖aeval (t m) f‖ ≤ 3 * Mbd n) →
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ aeval (t m) g = aeval (t m) f ∧
      (∀ k, m ≤ k → ‖aeval (V k) g‖ ≤ 1) ∧ lipConst g (bound + 1) * r m ≤ γ m

namespace SpecRecord

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)

/-- The embeddings of the tower. -/
abbrev J (m : ℕ) : 𝔯.E m →ₗᵢ[ℂ] 𝔯.E (m + 1) := 𝔯.toStepTower.J m

/-- The tests: at every level `m > n`, the iterated target maps of family `n` are approximated by
polynomials in `t m` of norm at most `3 Mbd n`, with relative error `ε n / 2`. -/
theorem test (n m : ℕ) (hnm : n < m) (b : 𝔯.E n) (hb : ‖b‖ = 1) (z : 𝔯.E m) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ ‖aeval (𝔯.t m) f‖ ≤ 3 * 𝔯.Mbd n ∧
      ‖aeval (𝔯.t m) f z - 𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m z‖ ≤ 𝔯.ε n / 2 * ‖z‖ := by
  sorry

/-- **The limit argument.** A record and a dense embedding of its tower in a Banach space `X`
give a transitive operator on `X` with spectrum `K`. -/
theorem exists_isTransitive_spectrum_eq (hK : IsCompact K) (hK₀ : K.Nonempty) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (𝔈 : TowerEmbedding 𝔯.J X) :
    ∃ T : X →L[ℂ] X, IsTransitive T ∧ spectrum ℂ T = K := by
  sorry

end SpecRecord

end TransitiveOperators
