module

public import TransitiveOperators.Statement
public import TransitiveOperators.Tower.Extend
public import TransitiveOperators.Tower.Coord

/-!
# Towers in initial-segment coordinates embed densely into `ℓ^p` and `c₀`

Manuscript l. 426–437 (`ℓ^p`), l. 939–941 (`c₀`), l. 990–992 (`ℓ^1`). In the difference
coordinates `(v, u - v, c)` the norm of a level of a sequence tower is an `ℓ^p` sum of the
head, the weighted differences and the middles, and `J` becomes extension by zero; after
rescaling each scalar coordinate by its weight the level is `ℓ^p` on finitely many
coordinates and `J` is the inclusion of an initial segment. The construction of §7
(`SeqSpace/Construction.lean`) builds its levels directly in these coordinates.

This file only uses that structure (`InitCoords`): isometries `e m : E m ≃ₗᵢ ℓ^p(Fin (d m))`
intertwining `J m` with extension by zero, and `d m → ∞`. Sending a level to the sequences
supported on its initial segment gives a `TowerEmbedding` into `ℓ^p` for `p < ∞` and into `c₀`
for `p = ∞`; density holds because finitely supported sequences are dense in `ℓ^p`, `p < ∞`,
and in `c₀`. The last two statements (`nontrivial_seqLp`, `nontrivial_c0`) are needed for the
necessity half of the main theorems.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- Extension by zero `ℂ^a → ℂ^b` on the plain function spaces. -/
def zeroExtFun {a b : ℕ} : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
  LinearMap.pi fun j : Fin b => if h : (j : ℕ) < a then LinearMap.proj ⟨j, h⟩ else 0

/-- Extension by zero `ℓ^p(Fin a) → ℓ^p(Fin b)` (an isometry when `a ≤ b`,
`norm_zeroExt`). -/
def zeroExt (p : ℝ≥0∞) {a b : ℕ} : FinLp p (Fin a) →ₗ[ℂ] FinLp p (Fin b) :=
  (WithLp.linearEquiv p ℂ (Fin b → ℂ)).symm.toLinearMap ∘ₗ zeroExtFun ∘ₗ
    (WithLp.linearEquiv p ℂ (Fin a → ℂ)).toLinearMap

theorem norm_zeroExt (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℕ} (h : a ≤ b) (x : FinLp p (Fin a)) :
    ‖zeroExt p (b := b) x‖ = ‖x‖ := by
  sorry

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]

/-- A tower in initial-segment coordinates: level `m` is isometric to `ℓ^p(Fin (d m))`, the
embedding `J m` becomes extension by zero, and the number of coordinates tends to `∞`. -/
structure InitCoords (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) where
  /-- the number of coordinates of level `m` -/
  d : ℕ → ℕ
  d_le : ∀ m, d m ≤ d (m + 1)
  d_tendsto : Tendsto d atTop atTop
  /-- the coordinates of level `m` -/
  e : ∀ m, E m ≃ₗᵢ[ℂ] FinLp p (Fin (d m))
  e_J : ∀ m x, e (m + 1) (J m x) = zeroExt p (e m x)

namespace InitCoords

variable {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)}

/-- **Density in `ℓ^p`** (l. 426–437, 990–992): a tower in initial-segment coordinates embeds
densely and isometrically into `ℓ^p`, `1 ≤ p < ∞`. Level `m` goes to the sequences supported
on `{0, …, d m - 1}`; finitely supported sequences are dense in `ℓ^p` for `p < ∞`
(`lp.single`, `lp.hasSum_single`). -/
theorem nonempty_towerEmbedding_seqLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : InitCoords p J)
    (hp : p ≠ ⊤) : Nonempty (TowerEmbedding J (SeqLp p)) := by
  sorry

/-- **Density in `c₀`** (l. 939–941): a tower in initial-segment coordinates for `p = ∞`
embeds densely and isometrically into `c₀`. -/
theorem nonempty_towerEmbedding_c0 (c : InitCoords ⊤ J) : Nonempty (TowerEmbedding J C0) := by
  sorry

end InitCoords

theorem nontrivial_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Nontrivial (SeqLp p) := by
  sorry

theorem nontrivial_c0 : Nontrivial C0 := by
  sorry

end TransitiveOperators
