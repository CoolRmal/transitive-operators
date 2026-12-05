module

public import TransitiveOperators.SeqSpace.RecordDef
public import TransitiveOperators.Spectrum.RecordLimit

/-!
# The reference operators, the limit `T` and `σ(T) = K` on sequence towers

Manuscript §7, l. 1292–1324 (reference operators), l. 1389–1401 (spectrum). This is
`Spectrum/RecordLimit.lean` with every operator bound on a level taken in both norms
(the manuscript's `‖·‖_max`, l. 1271, 1310–1324); the proofs are the same once
`SeqTower.norm_iterDiag_le` replaces `StepTower.norm_iterDiag_le`.

* `R m` extends `iterDiag V m (t m)`; `‖R m‖ ≤ bound` (`norm_t_le`, `ny_t_le`, `norm_V_le`).
* `‖R (m+1) - R m‖ ≤ θ (m+1)`: `R (m+1) - R m` extends `iterDiag 0 (m+1) (t (m+1) - diag …)`
  (`iterDiag_succ_base`, `iterDiag_sub`), bounded by `inc` and `inc_ny` ((refinc), l. 1309).
* `R m → T`, `‖T - R m‖ ≤ r m · 2^{-(m+1)}` (`θ_le`).
* On `resolventZone K m`, `w - R m` is invertible with `‖(w - R m)⁻¹‖ ≤ B m`: the inverses of
  `w - t m` (bounded in both norms by `res_t`) and of `w - V k` (`res_V`) form a compatible
  family (`SeqTower.inverse_iterDiag`) bounded by `SeqTower.norm_iterDiag_le`; with
  `r m B m < 1` the Neumann series gives `σ(T) ⊆ K` (l. 1390–1393).
* For `μ ∈ K`, the unit vectors of `eig` in the middle of level `m + 1` (norm `1` in `X`, as the
  middle norm enters the norm of the level unchanged) give `‖(T - μ) x‖ → 0`, so `K ⊆ σ(T)`
  (l. 1394–1401).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqRecord

open TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord p α ω K)

theorem θ_nonneg (m : ℕ) : 0 ≤ 𝔯.θ (m + 1) := (norm_nonneg _).trans (𝔯.inc m)

theorem bound_nonneg : 0 ≤ 𝔯.bound := (norm_nonneg _).trans (𝔯.norm_t_le 0)

/-- The reference family `iterDiag V m (t m)` is compatible from level `m` on. -/
theorem isCompat_ref (m : ℕ) : IsCompat 𝔯.J m fun k => 𝔯.tower.iterDiag 𝔯.V m (𝔯.t m) k :=
  𝔯.tower.isCompat_iterDiag 𝔯.V m (𝔯.t m)

/-- (refpoly) for `f = z`, l. 1310–1316. -/
theorem norm_ref_le (m k : ℕ) (hk : m ≤ k) : ‖𝔯.tower.iterDiag 𝔯.V m (𝔯.t m) k‖ ≤ 𝔯.bound :=
  𝔯.tower.norm_iterDiag_le 𝔯.V (𝔯.t m) 𝔯.bound_nonneg (𝔯.norm_t_le m) (𝔯.ny_t_le m)
    (fun k _ => 𝔯.norm_V_le k) k hk

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding 𝔯.J X)

/-- The reference operators `R m`. -/
theorem exists_ref [CompleteSpace X] :
    ∃ R : ℕ → X →L[ℂ] X, ∀ m, 𝔈.ExtendsOp m (𝔯.tower.iterDiag 𝔯.V m (𝔯.t m)) (R m) := by
  choose R hR using fun m => 𝔈.exists_extendsOp (𝔯.isCompat_ref m) (𝔯.norm_ref_le m)
  exact ⟨R, hR⟩

variable {𝔈} {R : ℕ → X →L[ℂ] X}
  (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.tower.iterDiag 𝔯.V m (𝔯.t m)) (R m))
include hR

theorem norm_R_le (m : ℕ) : ‖R m‖ ≤ 𝔯.bound :=
  ExtendsOp.norm_le 𝔈 (hR m) (𝔯.norm_ref_le m)

/-- (refinc), l. 1309: the middles cancel. -/
theorem norm_R_succ_sub_le (m : ℕ) : ‖R (m + 1) - R m‖ ≤ 𝔯.θ (m + 1) := by
  sorry

theorem cauchySeq_R : CauchySeq R := by
  refine cauchySeq_of_le_geometric_two (C := 1 / 2) fun m => ?_
  rw [dist_eq_norm, norm_sub_rev]
  refine (𝔯.norm_R_succ_sub_le hR m).trans ((𝔯.θ_le_one m).trans (le_of_eq ?_))
  rw [one_div, inv_pow]
  field_simp
  ring

theorem exists_tendsto_R [CompleteSpace X] : ∃ T : X →L[ℂ] X, Tendsto R atTop (𝓝 T) :=
  cauchySeq_tendsto_of_complete (𝔯.cauchySeq_R hR)

/-- On the zone `m`, `w - R m` is invertible with inverse of norm at most `B m`. -/
theorem isUnit_sub_R [CompleteSpace X] {m : ℕ} {w : ℂ} (hw : w ∈ resolventZone K m) :
    IsUnit (algebraMap ℂ (X →L[ℂ] X) w - R m) ∧
      ‖Ring.inverse (algebraMap ℂ (X →L[ℂ] X) w - R m)‖ ≤ 𝔯.B m := by
  sorry

variable {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))
include hT

theorem norm_sub_R_le_mul (m : ℕ) : ‖T - R m‖ ≤ 𝔯.r m * (1 / 2) ^ (m + 1) := by
  have key := dist_le_of_forall_dist_succ_le hT (m := m) (c := 𝔯.r m) fun k hk => by
    rw [dist_eq_norm, norm_sub_rev, mul_comm]
    exact (𝔯.norm_R_succ_sub_le hR k).trans (𝔯.θ_le k m hk)
  rwa [dist_eq_norm, norm_sub_rev] at key

theorem norm_sub_R_le (m : ℕ) : ‖T - R m‖ ≤ (1 / 2) ^ (m + 1) := by
  have key := dist_le_of_forall_dist_succ_le hT (m := m) (c := 1) fun k _ => by
    rw [dist_eq_norm, norm_sub_rev, one_mul]
    exact (𝔯.norm_R_succ_sub_le hR k).trans (𝔯.θ_le_one k)
  rwa [dist_eq_norm, norm_sub_rev, one_mul] at key

theorem norm_T_le : ‖T‖ ≤ 𝔯.bound :=
  le_of_tendsto (continuous_norm.tendsto T |>.comp hT) (Eventually.of_forall (𝔯.norm_R_le hR))

/-- `σ(T) ⊆ K` (l. 1390–1393). -/
theorem spectrum_subset [CompleteSpace X] (hK : IsCompact K) (hK₀ : K.Nonempty) :
    spectrum ℂ T ⊆ K := by
  sorry

/-- `K ⊆ σ(T)` (l. 1394–1401). -/
theorem subset_spectrum : K ⊆ spectrum ℂ T := by
  sorry

end SeqRecord

end TransitiveOperators
