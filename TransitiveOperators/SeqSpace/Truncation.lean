module

public import TransitiveOperators.SeqSpace.Tower

/-!
# Truncations, difference sequences and detection on the completion

Manuscript l. 438–447 (truncations and differences), l. 457–464 (the tail estimate), l. 466–494
and 995–1015, 942–947 (detection). Let `𝔈 : TowerEmbedding 𝔗.J X` be a dense embedding of a
sequence tower in a Banach space `X`.

* *Truncations* (`Truncation`, `exists_truncation`): contractions `π m : X → E m` with
  `π m ∘ ι m = id`, `lst ∘ π (m+1) = π m`, and `ι m (π m x) → x`. They are the extensions of
  `trunc` (contractions, `SeqTower.norm_trunc_le`) composed with `(ι m)⁻¹` on the closed range of
  `ι m`.
* *Differences*: `diffSeq π x m = ‖u - v‖_Y` where `π (m+1) x = (u, c, v)` (the manuscript's
  `e_{m+1} = ‖d_{m+1}‖_Y`, (ispseq-x)). The weighted differences `ω_m e` form an `ℓ^p`
  sequence of norm `≤ ‖x‖` (`memℓp_diffSeq`, from `norm_blockSum`-type identities on the
  levels) and tend to `0` (`tendsto_diffSeq`: `ω_m e_m ≤ ‖x - ι m (π m x)‖`).
* *Detection* (`exists_le_ny_π`): for `x ≠ 0` the auxiliary norms `a m = ‖π m x‖_Y` are
  eventually bounded below. The sequences `a`, `diffSeq` satisfy (D1)
  (`SeqTower.pw_mul_ny_lst_le`) and (D2) (`SeqTower.ny_lst_sub_le`), and some `a j > 0`; the
  certificate field `SeqWeights.detect` concludes.
* *The tail estimate on `X`* (`norm_sub_π_le`, (ispseq-extension) second half, l. 460,
  1317–1321): if `R` extends `iterDiag W m A`, then
  `‖R (x - ι m (π m x))‖ ≤ max (‖A‖_Y, sup ‖W‖) ‖x - ι m (π m x)‖`; it is the finite-level
  `SeqTower.norm_iterDiag_sub_trunc_le` on the dense union, since
  `ι k (trunc m k z) = ι m (π m (ι k z))`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω) {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding 𝔗.J X)

/-- The truncations of the completion. -/
structure Truncation where
  /-- the truncation through level `m` -/
  π : ∀ m, X →L[ℂ] 𝔗.E m
  norm_le : ∀ m x, ‖π m x‖ ≤ ‖x‖
  π_ι : ∀ m z, π m (𝔈.ι m z) = z
  lst_π : ∀ m x, (𝔗.step m).lst (π (m + 1) x) = π m x
  tendsto : ∀ x, Tendsto (fun m => 𝔈.ι m (π m x)) atTop (𝓝 x)

theorem exists_truncation [CompleteSpace X] : Nonempty (𝔗.Truncation 𝔈) := by
  sorry

variable {𝔗 𝔈}

namespace Truncation

variable (π : 𝔗.Truncation 𝔈)

/-- On the levels above `m` the truncation is the repeated last slot. -/
theorem π_ι_add (m K : ℕ) (z : 𝔗.E (m + K)) : π.π m (𝔈.ι (m + K) z) = 𝔗.down m K z := by
  sorry

/-- The truncation on the dense union is `trunc`. -/
theorem ι_π_ι (m k : ℕ) (hk : m ≤ k) (z : 𝔗.E k) :
    𝔈.ι m (π.π m (𝔈.ι k z)) = 𝔈.ι k (𝔗.trunc m k z) := by
  sorry

/-- The difference created at step `m`: `‖u - v‖_Y` for `π (m+1) x = (u, c, v)`. -/
def diffSeq (x : X) (m : ℕ) : ℝ :=
  𝔗.ny m ((𝔗.step m).fst (π.π (m + 1) x) - (𝔗.step m).lst (π.π (m + 1) x))

theorem diffSeq_nonneg (x : X) (m : ℕ) : 0 ≤ π.diffSeq x m :=
  𝔗.ny_nonneg _ _

/-- The weighted differences are in `ℓ^p` ((ispseq-x), (endpt-sum), l. 438–444, 990–993). -/
theorem memℓp_diffSeq (x : X) : Memℓp (fun m => ω m * π.diffSeq x m) p := by
  sorry

/-- The weighted differences tend to `0` (for `c₀`: l. 942–943). -/
theorem tendsto_diffSeq (x : X) : Tendsto (fun m => ω m * π.diffSeq x m) atTop (𝓝 0) := by
  sorry

/-- **Detection** ((ispseq-visible), l. 466–494; l. 995–1015; l. 944–947). -/
theorem exists_le_ny_π (hw : SeqWeights p α ω) {x : X} (hx : x ≠ 0) :
    ∃ c > 0, ∀ᶠ m in atTop, c ≤ 𝔗.ny m (π.π m x) := by
  sorry

/-- **The tail estimate** on the completion (l. 460, 1317–1321). -/
theorem norm_sub_π_le {W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m} {m : ℕ} {A : 𝔗.E m →L[ℂ] 𝔗.E m}
    {R : X →L[ℂ] X} (hR : 𝔈.ExtendsOp m (𝔗.iterDiag W m A) R) {C : ℝ} (hC : 0 ≤ C)
    (hAy : ∀ y, 𝔗.ny m (A y) ≤ C * 𝔗.ny m y) (hW : ∀ k, m ≤ k → ‖W k‖ ≤ C) (x : X) :
    ‖R (x - 𝔈.ι m (π.π m x))‖ ≤ C * ‖x - 𝔈.ι m (π.π m x)‖ := by
  sorry

end Truncation

end SeqTower

end TransitiveOperators
