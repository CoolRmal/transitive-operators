module

public import TransitiveOperators.Statement
public import TransitiveOperators.Basic.PolyLip
public import TransitiveOperators.Tower.Step

/-!
# The record of the construction of §7

The definitions behind `Spectrum/Record.lean`: the zones `resolventZone K m` exhausting `ℂ \ K`
and the structure `SpecRecord p K` of the data delivered by the recursion of §7 (see the module
docstring of `Spectrum/Record.lean` for the meaning of the fields and for the limit argument).
They live in their own module so that the auxiliary modules of the limit argument
(`RecordTest`, `RecordLimit`, `RecordCyclic`) can be imported by `Record.lean`.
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

end SpecRecord

end TransitiveOperators
