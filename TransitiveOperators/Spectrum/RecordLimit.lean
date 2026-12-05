module

public import TransitiveOperators.Spectrum.RecordDef
public import TransitiveOperators.Spectrum.RecordAux

/-!
# The limit operator of a record and its spectrum

Let `𝔯 : SpecRecord p K` and let `𝔈` embed its tower densely in a Banach space `X`.

* *Reference operators.* `R m : X →L[ℂ] X` extends the family `iterDiag V m (t m)` (`t m` at
  level `m`, then `diag (·) (V k) (·)` at every later step); such operators exist
  (`exists_ref`) and have norm at most `bound`.
* *Limit.* `R (m + 1) - R m` extends `iterDiag 0 (m + 1) (t (m + 1) - diag (t m) (V m) (t m))`
  (the middles cancel), so `‖R (m + 1) - R m‖ ≤ θ (m + 1)` (`norm_R_succ_sub_le`). Hence `R` is
  Cauchy and its limit `T` satisfies `‖T - R m‖ ≤ r m 2^{-(m+1)}` and `‖T - R m‖ ≤ 2^{-(m+1)}`.
* *Spectrum.* For `w` in the zone `resolventZone K m`, `w - R m` extends the family
  `iterDiag (w - V) m (w - t m)` of invertible operators whose inverses have norm `≤ B m`
  (`res_t`, `res_V`), so `‖(w - R m)⁻¹‖ ≤ B m`; as `B m ‖T - R m‖ < 1`, `w - T` is invertible.
  The zones exhaust `ℂ \ K`, so `σ(T) ⊆ K` (`spectrum_subset`). For `μ ∈ K` the unit vectors
  `c` of `eig` placed in the middle of level `m + 1` satisfy
  `‖(μ - T) x‖ ≤ 2 / (m + 1) + 2^{-(m+1)}`, so `μ - T` is not bounded below and `K ⊆ σ(T)`
  (`subset_spectrum`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The zones exhaust the complement of a nonempty compact set. -/
theorem exists_mem_resolventZone {K : Set ℂ} (hK : IsCompact K) (hK₀ : K.Nonempty) {w : ℂ}
    (hw : w ∉ K) : ∃ m, w ∈ resolventZone K m := by
  have hpos : 0 < Metric.infDist w K := (hK.isClosed.notMem_iff_infDist_pos hK₀).1 hw
  obtain ⟨m, hm⟩ := exists_nat_gt (max ‖w‖ (1 / Metric.infDist w K))
  have hw1 := le_max_left ‖w‖ (1 / Metric.infDist w K)
  have hw2 := le_max_right ‖w‖ (1 / Metric.infDist w K)
  refine ⟨m, by linarith, ?_⟩
  have h1 : 1 < ((m : ℝ) + 1) * Metric.infDist w K := by
    rw [← div_lt_iff₀ hpos]
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

namespace SpecRecord

open TowerEmbedding

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)

theorem θ_nonneg (m : ℕ) : 0 ≤ 𝔯.θ (m + 1) := (norm_nonneg _).trans (𝔯.inc m)

/-- The reference family `iterDiag V m (t m)` is compatible from level `m` on. -/
theorem isCompat_ref (m : ℕ) : IsCompat 𝔯.J m fun k => 𝔯.iterDiag 𝔯.V m (𝔯.t m) k :=
  𝔯.isCompat_iterDiag 𝔯.V m (𝔯.t m)

theorem norm_ref_le (m k : ℕ) (hk : m ≤ k) : ‖𝔯.iterDiag 𝔯.V m (𝔯.t m) k‖ ≤ 𝔯.bound :=
  𝔯.norm_iterDiag_le 𝔯.V (𝔯.t m) (𝔯.norm_t_le m) (fun k _ => 𝔯.norm_V_le k) k hk

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding 𝔯.J X)

/-- Reference operators exist: `R m` extends `iterDiag V m (t m)`. -/
theorem exists_ref [CompleteSpace X] :
    ∃ R : ℕ → X →L[ℂ] X, ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m) := by
  choose R hR using fun m => 𝔈.exists_extendsOp (𝔯.isCompat_ref m) (𝔯.norm_ref_le m)
  exact ⟨R, hR⟩

variable {𝔈} {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m))
include hR

theorem norm_R_le (m : ℕ) : ‖R m‖ ≤ 𝔯.bound :=
  ExtendsOp.norm_le 𝔈 (hR m) (𝔯.norm_ref_le m)

/-- The middles cancel: `R (m + 1) - R m` extends a family with zero middles, so its norm is at
most `‖t (m + 1) - diag (t m) (V m) (t m)‖ ≤ θ (m + 1)`. -/
theorem norm_R_succ_sub_le (m : ℕ) : ‖R (m + 1) - R m‖ ≤ 𝔯.θ (m + 1) := by
  have h1 : 𝔈.ExtendsOp (m + 1)
      (𝔯.iterDiag 𝔯.V (m + 1) ((𝔯.step m).diag (𝔯.t m) (𝔯.V m) (𝔯.t m))) (R m) :=
    ExtendsOp.congr 𝔈 (ExtendsOp.mono 𝔈 (hR m) (Nat.le_succ m))
      fun k hk => 𝔯.iterDiag_succ_base 𝔯.V (𝔯.t m) hk
  have h2 : 𝔈.ExtendsOp (m + 1) (𝔯.iterDiag (fun _ => 0) (m + 1)
      (𝔯.t (m + 1) - (𝔯.step m).diag (𝔯.t m) (𝔯.V m) (𝔯.t m))) (R (m + 1) - R m) :=
    ExtendsOp.congr 𝔈 (ExtendsOp.sub 𝔈 (hR (m + 1)) h1)
      fun k _ => (𝔯.iterDiag_sub _ _ _ k).symm
  refine ExtendsOp.norm_le 𝔈 h2 fun k hk =>
    𝔯.norm_iterDiag_le _ _ (𝔯.inc m) (fun _ _ => ?_) k hk
  simpa using 𝔯.θ_nonneg m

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
  obtain ⟨ht, htB⟩ := 𝔯.res_t m w hw
  have hV := fun k (hk : m ≤ k) => 𝔯.res_V m k hk w hw
  have hext : 𝔈.ExtendsOp m
      (𝔯.iterDiag (fun k => algebraMap ℂ (𝔯.M k →L[ℂ] 𝔯.M k) w - 𝔯.V k) m
        (algebraMap ℂ (𝔯.E m →L[ℂ] 𝔯.E m) w - 𝔯.t m))
      (algebraMap ℂ (X →L[ℂ] X) w - R m) :=
    ExtendsOp.congr 𝔈 (ExtendsOp.sub 𝔈 (ExtendsOp.algebraMap 𝔈 m w) (hR m))
      fun k hk => (𝔯.algebraMap_sub_iterDiag 𝔯.V (𝔯.t m) w k hk).symm
  have hinv := fun k (hk : m ≤ k) =>
    𝔯.inverse_iterDiag _ _ ht (fun k hk => (hV k hk).1) k hk
  obtain ⟨hu, hn, -⟩ := ExtendsOp.isUnit 𝔈 hext (𝔯.isCompat_iterDiag _ _ _)
    (fun k hk => (hinv k hk).1) (C := 𝔯.B m) fun k hk => by
      rw [(hinv k hk).2]
      exact 𝔯.norm_iterDiag_le _ _ htB (fun k hk => (hV k hk).2) k hk
  exact ⟨hu, hn⟩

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

/-- `σ(T) ⊆ K`. -/
theorem spectrum_subset [CompleteSpace X] (hK : IsCompact K) (hK₀ : K.Nonempty) :
    spectrum ℂ T ⊆ K := by
  intro w hw
  by_contra hwK
  obtain ⟨m, hm⟩ := exists_mem_resolventZone hK hK₀ hwK
  obtain ⟨hu, hn⟩ := 𝔯.isUnit_sub_R hR hm
  rw [spectrum.mem_iff] at hw
  apply hw
  refine isUnit_of_norm_inverse_mul_lt hu ?_
  have heq : algebraMap ℂ (X →L[ℂ] X) w - T - (algebraMap ℂ (X →L[ℂ] X) w - R m) =
      -(T - R m) := by abel
  rw [heq, norm_neg]
  have hB : 0 ≤ 𝔯.B m := (norm_nonneg _).trans (𝔯.res_t m w hm).2
  have hr := 𝔯.r_pos m
  have hrB := 𝔯.r_mul_B_lt m
  have hTR := 𝔯.norm_sub_R_le_mul hR hT m
  have h12 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ‖Ring.inverse (algebraMap ℂ (X →L[ℂ] X) w - R m)‖ * ‖T - R m‖
      ≤ 𝔯.B m * (𝔯.r m * (1 / 2) ^ (m + 1)) := mul_le_mul hn hTR (norm_nonneg _) hB
    _ ≤ 𝔯.B m * 𝔯.r m := by
        gcongr
        nlinarith
    _ < 1 := by linarith [mul_comm (𝔯.B m) (𝔯.r m)]

/-- `K ⊆ σ(T)`: the approximate eigenvectors of the middles are approximate eigenvectors of `T`. -/
theorem subset_spectrum : K ⊆ spectrum ℂ T := by
  intro μ hμ
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  set S : X →L[ℂ] X := ↑u⁻¹ with hS
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * ‖S‖)
  obtain ⟨c, hc1, hc⟩ := 𝔯.eig m μ hμ
  set x := 𝔈.ι (m + 1) ((𝔯.step m).midVec c) with hx_def
  have hx : ‖x‖ = 1 := by rw [hx_def, LinearIsometry.norm_map, OrdStep.norm_midVec, hc1]
  have hRx : R m x = 𝔈.ι (m + 1) ((𝔯.step m).midVec (𝔯.V m c)) := by
    rw [hx_def, hR m (m + 1) (Nat.le_succ m), 𝔯.iterDiag_succ 𝔯.V (𝔯.t m) le_rfl,
      OrdStep.diag_midVec]
  have h1 : ‖(algebraMap ℂ (X →L[ℂ] X) μ - R m) x‖ ≤ 2 / ((m : ℝ) + 1) := by
    have : (algebraMap ℂ (X →L[ℂ] X) μ - R m) x =
        -𝔈.ι (m + 1) ((𝔯.step m).midVec (𝔯.V m c - μ • c)) := by
      rw [← OrdStep.midVec_sub_smul, map_sub, map_smul, sub_apply, hRx,
        ContinuousLinearMap.algebraMap_apply, hx_def]
      abel
    rw [this, norm_neg, LinearIsometry.norm_map, OrdStep.norm_midVec]
    exact hc
  have h2 : ‖(R m - T) x‖ ≤ (1 / 2) ^ (m + 1) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hx, mul_one, norm_sub_rev]
    exact 𝔯.norm_sub_R_le hR hT m
  have h3 : ‖(algebraMap ℂ (X →L[ℂ] X) μ - T) x‖ ≤ 2 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 1) := by
    have : (algebraMap ℂ (X →L[ℂ] X) μ - T) x =
        (algebraMap ℂ (X →L[ℂ] X) μ - R m) x + (R m - T) x := by
      simp only [sub_apply]
      abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 : (1 : ℝ) ≤ ‖S‖ * (2 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 1)) := by
    calc (1 : ℝ) = ‖x‖ := hx.symm
      _ = ‖S ((algebraMap ℂ (X →L[ℂ] X) μ - T) x)‖ := by
          rw [← hu, hS, ← mul_apply_eq_comp, Units.inv_mul,
            one_apply_eq_self]
      _ ≤ ‖S‖ * ‖(algebraMap ℂ (X →L[ℂ] X) μ - T) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr
  have hm' : (0 : ℝ) < m + 1 := by positivity
  have h5 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / ((m : ℝ) + 1) := by
    rw [one_div_pow]
    refine one_div_le_one_div_of_le hm' ?_
    exact_mod_cast (m + 1).lt_two_pow_self.le
  have h6 : ‖S‖ * (2 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 1)) ≤ ‖S‖ * (3 / ((m : ℝ) + 1)) := by
    gcongr
    calc 2 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 1) ≤ 2 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
          gcongr
      _ = 3 / ((m : ℝ) + 1) := by ring
  have h7 : ‖S‖ * (3 / ((m : ℝ) + 1)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hm']
    linarith
  linarith

end SpecRecord

end TransitiveOperators
