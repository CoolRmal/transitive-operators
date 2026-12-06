module

public import TransitiveOperators.SeqSpace.RecordDef

/-!
# The uniform Lipschitz bound of the group maps

Manuscript l. 563–605 (`ℓ^p`), l. 951–954 (`c₀`), l. 1059–1083 (`ℓ^1`). For one group `N`
with target `b`, maps `F N K` with `F N 0 = 0` satisfying the difference inequality
(`DiffIneq`, (ispseq-diff)) have auxiliary Lipschitz constants

  `Lip_Y(F N K) ≤ C_b = 2 κ_N^{-1/p} ‖b‖_Y + ∑_{i<K} ε_{N+i+1}` (`ny_F_sub_le`),

uniformly in the starting level of a fixed target once `κ` is bounded below. The proof has
three independent parts.

* *Propagated readings* (`rho`, l. 584–589). `ρ_{j,K}` is the reading seminorm of step `N + j`
  (`h ↦ ‖V u‖_Y`, `u` the first slot) propagated to level `N + K` by the auxiliary norm
  recursion `ρ_{j,K+1}(u, c, v) = ‖(α^{1/p} ρ_{j,K}(u), (1-α)^{1/p} ρ_{j,K}(v), 0)‖_p`.
* *Disjointness* (`disjoint_le`, (ispseq-disjoint), l. 590–598):
  `‖(μ_j^{1/p} ρ_{j,K}(h))_{j<K}, ν^{1/p} ‖down h‖_Y)‖_p ≤ ‖h‖_Y`, by induction on `K` with
  `ν_{K-1} α = μ_K`, `ν_{K-1} (1 - α) = ν_K` (equality at `K = 0`).
* *Iteration* (`ny_F_sub_le_rho`, l. 600–611): the difference inequality, the identity
  `‖Δ(DF)‖_Y = ‖(α^{1/p} ‖ΔF(u)‖_Y, (1-α)^{1/p} ‖ΔF(v)‖_Y, 0)‖_p`, Minkowski for `pcomb` and
  `‖ΔH_K‖_Y ≤ 2 λ ‖b‖_Y ρ_{K,K+1}` (`ny_grpH_sub_le`) give
  `‖ΔF_K‖_Y ≤ 2 ‖b‖_Y ∑_{j} λ_j ρ_{j,K}(h) + (∑ ε) ‖h‖_Y`.
* *Hölder* (`sum_lamW_mul_rho_le`, l. 612–618): with `λ = μ/κ` and `∑_{group} μ = κ`,
  `∑_j λ_j ρ_j ≤ κ^{-1} (∑ μ_j)^{1/q} (∑ μ_j ρ_j^p)^{1/p} ≤ κ^{-1/p} ‖h‖_Y` (for `p = ∞`:
  `∑ λ_j ρ_j ≤ max ρ_j`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω)

/-- The reading seminorm of step `N + j` propagated to level `N + K` (`0` for `K ≤ j`). -/
def rho (N j : ℕ) : ∀ K, 𝔗.E (N + K) → ℝ
  | 0 => fun _ => 0
  | K + 1 => fun h =>
    if K = j then 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst h))
    else if j < K then
      pcomb p (pw p (α (N + K)) * rho N j K ((𝔗.step (N + K)).fst h))
        (pw p (1 - α (N + K)) * rho N j K ((𝔗.step (N + K)).lst h)) 0
    else 0

/-! #### Unfolding `rho`; scalar helpers -/

omit [Fact (1 ≤ p)] in
private theorem rho_succ (N j K : ℕ) (h : 𝔗.E (N + K + 1)) :
    𝔗.rho N j (K + 1) h =
      if K = j then 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst h))
      else if j < K then
        pcomb p (pw p (α (N + K)) * 𝔗.rho N j K ((𝔗.step (N + K)).fst h))
          (pw p (1 - α (N + K)) * 𝔗.rho N j K ((𝔗.step (N + K)).lst h)) 0
      else 0 := rfl

omit [Fact (1 ≤ p)] in
private theorem rho_succ_self (N K : ℕ) (h : 𝔗.E (N + K + 1)) :
    𝔗.rho N K (K + 1) h = 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst h)) := by
  rw [rho_succ, ite_eq_left rfl]

omit [Fact (1 ≤ p)] in
private theorem rho_succ_of_lt {N j K : ℕ} (hj : j < K) (h : 𝔗.E (N + K + 1)) :
    𝔗.rho N j (K + 1) h =
      pcomb p (pw p (α (N + K)) * 𝔗.rho N j K ((𝔗.step (N + K)).fst h))
        (pw p (1 - α (N + K)) * 𝔗.rho N j K ((𝔗.step (N + K)).lst h)) 0 := by
  rw [rho_succ, ite_eq_right hj.ne', ite_eq_left hj]

/-- `‖v‖_∞ ≤ c` from bounds on the entries. -/
private theorem norm_le_of_forall_abs_le {n : ℕ} (hp : p = ⊤) (v : PiLp p (fun _ : Fin n => ℝ))
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ c := by
  subst hp
  rw [PiLp.norm_eq_ciSup]
  exact Real.iSup_le (fun i => by rw [Real.norm_eq_abs]; exact h i) hc

/-- `‖v‖_p ≤ c` from `∑ |v i|^p ≤ c^p` (`p < ∞`). -/
private theorem norm_le_of_sum_rpow_le {n : ℕ} (hp : p ≠ ⊤) (v : PiLp p (fun _ : Fin n => ℝ))
    {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, |v i| ^ p.toReal ≤ c ^ p.toReal) : ‖v‖ ≤ c := by
  have hq := pos_toReal_of_ne_top hp
  rw [PiLp.norm_eq_sum hq]
  calc (∑ i, ‖v i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ (c ^ p.toReal) ^ (1 / p.toReal) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
          ?_ (one_div_nonneg.2 hq.le)
        simpa only [Real.norm_eq_abs] using h
    _ = c := by rw [← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Minkowski's inequality for finite sums of `pcomb` vectors with last entry `0`. -/
private theorem pcomb_sum_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    pcomb p (∑ i ∈ s, x i) (∑ i ∈ s, y i) 0 ≤ ∑ i ∈ s, pcomb p (x i) (y i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pcomb_zero, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h := pcomb_add_le (p := p) (x a) (y a) 0 (∑ i ∈ s, x i) (∑ i ∈ s, y i) 0
    rw [add_zero] at h
    linarith

/-- Minkowski's inequality and homogeneity for a combination with nonnegative coefficients. -/
private theorem pcomb_mul_add_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (c d x₁ x₂ y₁ y₂ : ℝ) :
    pcomb p (c * (r * x₁ + s * y₁)) (d * (r * x₂ + s * y₂)) 0 ≤
      r * pcomb p (c * x₁) (d * x₂) 0 + s * pcomb p (c * y₁) (d * y₂) 0 := by
  have h := pcomb_add_le (p := p) (r * (c * x₁)) (r * (d * x₂)) (r * 0) (s * (c * y₁))
    (s * (d * y₂)) (s * 0)
  rw [pcomb_smul hr, pcomb_smul hs, mul_zero, mul_zero, add_zero] at h
  calc _ = pcomb p (r * (c * x₁) + s * (c * y₁)) (r * (d * x₂) + s * (d * y₂)) 0 := by
        congr 1 <;> ring
    _ ≤ _ := h

/-- The readings of a group carry total weight at most `κ`. -/
private theorem sum_muW_le_kapW (N K : ℕ) (hμ : ∀ m, 0 ≤ muW α N m) :
    ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) ≤ kapW α N := by
  have himg : ∑ m ∈ (Finset.range (min K (N + 1))).image (N + ·), muW α N m =
      ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) :=
    Finset.sum_image fun x _ y _ hxy => by simpa using hxy
  rw [← himg, kapW]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hμ m
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
  simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
  omega

theorem rho_nonneg (N j K : ℕ) (h : 𝔗.E (N + K)) : 0 ≤ 𝔗.rho N j K h := by
  cases K with
  | zero => exact le_rfl
  | succ K =>
    rw [rho_succ]
    split_ifs
    · exact 𝔗.ny_nonneg _ _
    · exact pcomb_nonneg _ _ _
    · exact le_rfl

/-- For `p = ∞` the propagated readings are bounded by the auxiliary norm. -/
private theorem rho_le_ny_of_eq_top (hp : p = ⊤) (N j : ℕ) :
    ∀ K (h : 𝔗.E (N + K)), 𝔗.rho N j K h ≤ 𝔗.ny (N + K) h := by
  subst hp
  intro K
  induction K with
  | zero => intro h; exact 𝔗.ny_nonneg _ _
  | succ K ih =>
    intro h
    have hpa := pw_nonneg ⊤ (𝔗.α_pos (N + K)).le
    have hpb := pw_nonneg ⊤ (sub_nonneg.2 (𝔗.α_lt_one (N + K)).le)
    show _ ≤ 𝔗.ny (N + K + 1) h
    rw [rho_succ]
    split_ifs
    · have e1 := 𝔗.pw_nuW_mul_ny_down_le N K ((𝔗.step (N + K)).fst h)
      have e2 := 𝔗.pw_mul_ny_fst_le (N + K) h
      rw [pw_top, one_mul] at e1 e2
      exact e1.trans e2
    · rw [(𝔗.step (N + K)).ny_eq' h]
      exact pcomb_le_pcomb_of_nonneg (mul_nonneg hpa (𝔗.rho_nonneg _ _ _ _))
        (mul_nonneg hpb (𝔗.rho_nonneg _ _ _ _)) le_rfl (mul_le_mul_of_nonneg_left (ih _) hpa)
        (mul_le_mul_of_nonneg_left (ih _) hpb) (norm_nonneg _)
    · exact 𝔗.ny_nonneg _ _

/-- The `p`-th power form of the disjointness inequality (`p < ∞`): by induction on `K`, with
`ν_{K-1} α = μ_K` and `ν_{K-1} (1 - α) = ν_K`. -/
private theorem sum_rpow_le (hp : p ≠ ⊤) (N : ℕ) : ∀ K (h : 𝔗.E (N + K)),
    ∑ j ∈ Finset.range K, muW α N (N + j) * 𝔗.rho N j K h ^ p.toReal +
        nuW α N (N + K) * 𝔗.ny N (𝔗.down N K h) ^ p.toReal ≤ 𝔗.ny (N + K) h ^ p.toReal := by
  have hq := pos_toReal_of_ne_top hp
  intro K
  induction K with
  | zero =>
    intro h
    show ∑ j ∈ Finset.range 0, muW α N (N + j) * 𝔗.rho N j 0 h ^ p.toReal +
      nuW α N N * 𝔗.ny N h ^ p.toReal ≤ 𝔗.ny N h ^ p.toReal
    rw [Finset.sum_range_zero, zero_add, nuW_self, one_mul]
  | succ K ih =>
    intro h
    have ha := 𝔗.α_pos (N + K)
    have hb := sub_nonneg.2 (𝔗.α_lt_one (N + K)).le
    have hpa := pw_nonneg p ha.le
    have hpb := pw_nonneg p hb
    have ihu := ih ((𝔗.step (N + K)).fst h)
    have ihv := ih ((𝔗.step (N + K)).lst h)
    have hny : 𝔗.ny (N + K + 1) h ^ p.toReal =
        α (N + K) * 𝔗.ny (N + K) ((𝔗.step (N + K)).fst h) ^ p.toReal +
          (1 - α (N + K)) * 𝔗.ny (N + K) ((𝔗.step (N + K)).lst h) ^ p.toReal +
          ‖(𝔗.step (N + K)).mid h‖ ^ p.toReal := by
      rw [(𝔗.step (N + K)).ny_eq', pcomb_rpow_of_ne_top hp,
        abs_of_nonneg (mul_nonneg hpa (𝔗.ny_nonneg _ _)),
        abs_of_nonneg (mul_nonneg hpb (𝔗.ny_nonneg _ _)), abs_norm,
        Real.mul_rpow hpa (𝔗.ny_nonneg _ _), Real.mul_rpow hpb (𝔗.ny_nonneg _ _),
        pw_rpow_of_ne_top hp ha.le, pw_rpow_of_ne_top hp hb]
    have hS : ∑ j ∈ Finset.range K, muW α N (N + j) * 𝔗.rho N j (K + 1) h ^ p.toReal =
        α (N + K) * ∑ j ∈ Finset.range K,
            muW α N (N + j) * 𝔗.rho N j K ((𝔗.step (N + K)).fst h) ^ p.toReal +
          (1 - α (N + K)) * ∑ j ∈ Finset.range K,
            muW α N (N + j) * 𝔗.rho N j K ((𝔗.step (N + K)).lst h) ^ p.toReal := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [𝔗.rho_succ_of_lt (Finset.mem_range.1 hj), pcomb_rpow_of_ne_top hp,
        abs_of_nonneg (mul_nonneg hpa (𝔗.rho_nonneg _ _ _ _)),
        abs_of_nonneg (mul_nonneg hpb (𝔗.rho_nonneg _ _ _ _)), abs_zero, Real.zero_rpow hq.ne',
        add_zero, Real.mul_rpow hpa (𝔗.rho_nonneg _ _ _ _),
        Real.mul_rpow hpb (𝔗.rho_nonneg _ _ _ _), pw_rpow_of_ne_top hp ha.le,
        pw_rpow_of_ne_top hp hb]
      ring
    show ∑ j ∈ Finset.range (K + 1), muW α N (N + j) * 𝔗.rho N j (K + 1) h ^ p.toReal +
        nuW α N (N + K + 1) * 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).lst h)) ^ p.toReal ≤
      𝔗.ny (N + K + 1) h ^ p.toReal
    rw [Finset.sum_range_succ, hS, rho_succ_self, nuW_succ α (Nat.le_add_right N K), hny,
      show muW α N (N + K) = nuW α N (N + K) * α (N + K) from rfl]
    have h1 := mul_le_mul_of_nonneg_left ihu ha.le
    have h2 := mul_le_mul_of_nonneg_left ihv hb
    have h3 := Real.rpow_nonneg (norm_nonneg ((𝔗.step (N + K)).mid h)) p.toReal
    linarith

/-- **Disjointness** ((ispseq-disjoint), l. 590–598). -/
theorem disjoint_le (N K : ℕ) (h : 𝔗.E (N + K)) :
    ‖(WithLp.toLp p (Fin.snoc (α := fun _ => ℝ)
        (fun j : Fin K => pw p (muW α N (N + j)) * 𝔗.rho N j K h)
        (pw p (nuW α N (N + K)) * 𝔗.ny N (𝔗.down N K h))) :
      PiLp p (fun _ : Fin (K + 1) => ℝ))‖ ≤ 𝔗.ny (N + K) h := by
  have hμ (j : ℕ) : 0 ≤ muW α N (N + j) :=
    mul_nonneg (nuW_pos 𝔗.α_lt_one N _).le (𝔗.α_pos _).le
  have hν : 0 ≤ nuW α N (N + K) := (nuW_pos 𝔗.α_lt_one N (N + K)).le
  by_cases hp : p = ⊤
  · refine norm_le_of_forall_abs_le hp _ (𝔗.ny_nonneg _ _) fun i => ?_
    subst hp
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, pw_top, one_mul]
      rw [abs_of_nonneg (𝔗.ny_nonneg _ _)]
      have e := 𝔗.pw_nuW_mul_ny_down_le N K h
      rwa [pw_top, one_mul] at e
    · simp only [Fin.snoc_castSucc, pw_top, one_mul]
      rw [abs_of_nonneg (𝔗.rho_nonneg _ _ _ _)]
      exact 𝔗.rho_le_ny_of_eq_top rfl N j K h
  · refine norm_le_of_sum_rpow_le hp _ (𝔗.ny_nonneg _ _) ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine le_trans (le_of_eq ?_) (𝔗.sum_rpow_le hp N K h)
    rw [← Fin.sum_univ_eq_sum_range (fun j => muW α N (N + j) * 𝔗.rho N j K h ^ p.toReal) K,
      abs_of_nonneg (mul_nonneg (pw_nonneg p hν) (𝔗.ny_nonneg _ _)),
      Real.mul_rpow (pw_nonneg p hν) (𝔗.ny_nonneg _ _), pw_rpow_of_ne_top hp hν]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_of_nonneg (mul_nonneg (pw_nonneg p (hμ j)) (𝔗.rho_nonneg _ _ _ _)),
      Real.mul_rpow (pw_nonneg p (hμ j)) (𝔗.rho_nonneg _ _ _ _), pw_rpow_of_ne_top hp (hμ j)]

/-- **Hölder** (l. 612–618): the averaged readings are bounded by `κ^{-1/p} ‖h‖_Y`. -/
theorem sum_lamW_mul_rho_le (N K : ℕ) (h : 𝔗.E (N + K)) :
    ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j K h ≤
      pw p (kapW α N)⁻¹ * 𝔗.ny (N + K) h := by
  have hκ := kapW_pos 𝔗.α_pos 𝔗.α_lt_one N
  have hκ' := inv_nonneg.2 hκ.le
  have hμ (m : ℕ) : 0 ≤ muW α N m := mul_nonneg (nuW_pos 𝔗.α_lt_one N m).le (𝔗.α_pos m).le
  have hM := sum_muW_le_kapW N K hμ
  have hρ (j : ℕ) := 𝔗.rho_nonneg N j K h
  have hL : ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j K h =
      (kapW α N)⁻¹ * ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) * 𝔗.rho N j K h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lamW, div_eq_inv_mul, mul_assoc]
  rw [hL]
  by_cases hp : p = ⊤
  · subst hp
    rw [pw_top, one_mul]
    calc (kapW α N)⁻¹ * ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) * 𝔗.rho N j K h
        ≤ (kapW α N)⁻¹ *
          ((∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j)) * 𝔗.ny (N + K) h) := by
          rw [Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (𝔗.rho_le_ny_of_eq_top rfl N j K h) (hμ _)) hκ'
      _ ≤ (kapW α N)⁻¹ * (kapW α N * 𝔗.ny (N + K) h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (𝔗.ny_nonneg _ _)) hκ'
      _ = 𝔗.ny (N + K) h := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  · have hq := pos_toReal_of_ne_top hp
    have hq1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
      rwa [ENNReal.toReal_one] at this
    have hH := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.range (min K (N + 1))) hq1
      (fun j => muW α N (N + j)) (fun j => 𝔗.rho N j K h) (fun j => hμ _) hρ
    have hP : 0 ≤ ∑ j ∈ Finset.range (min K (N + 1)),
        muW α N (N + j) * 𝔗.rho N j K h ^ p.toReal :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hμ _) (Real.rpow_nonneg (hρ j) _)
    have h1 : (∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j)) ^ (1 - p.toReal⁻¹) ≤
        kapW α N ^ (1 - p.toReal⁻¹) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hμ _) hM
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hq1))
    have h2 : (∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) * 𝔗.rho N j K h ^ p.toReal) ^
        p.toReal⁻¹ ≤ 𝔗.ny (N + K) h := by
      have e1 : ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) * 𝔗.rho N j K h ^ p.toReal ≤
          𝔗.ny (N + K) h ^ p.toReal := by
        refine le_trans ?_ (𝔗.sum_rpow_le hp N K h)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_left _ _)) fun j _ _ => ?_)
          (le_add_of_nonneg_right ?_)
        · exact mul_nonneg (hμ _) (Real.rpow_nonneg (hρ j) _)
        · exact mul_nonneg (nuW_pos 𝔗.α_lt_one N _).le (Real.rpow_nonneg (𝔗.ny_nonneg _ _) _)
      calc _ ≤ (𝔗.ny (N + K) h ^ p.toReal) ^ p.toReal⁻¹ :=
            Real.rpow_le_rpow hP e1 (inv_nonneg.2 hq.le)
        _ = 𝔗.ny (N + K) h := Real.rpow_rpow_inv (𝔗.ny_nonneg _ _) hq.ne'
    have h3 : (kapW α N)⁻¹ * kapW α N ^ (1 - p.toReal⁻¹) = pw p (kapW α N)⁻¹ := by
      rw [pw, Real.rpow_sub hκ, Real.rpow_one, Real.inv_rpow hκ.le, one_div, ← mul_div_assoc,
        inv_mul_cancel₀ hκ.ne', one_div]
    calc (kapW α N)⁻¹ * ∑ j ∈ Finset.range (min K (N + 1)), muW α N (N + j) * 𝔗.rho N j K h
        ≤ (kapW α N)⁻¹ * (kapW α N ^ (1 - p.toReal⁻¹) * 𝔗.ny (N + K) h) :=
          mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul h1 h2 (Real.rpow_nonneg hP _)
            (Real.rpow_nonneg hκ.le _))) hκ'
      _ = pw p (kapW α N)⁻¹ * 𝔗.ny (N + K) h := by rw [← h3]; ring

/-- The target in the last slot has auxiliary norm at most `‖b‖_Y`. -/
theorem ny_tri_zero_zero_Jpow_le (N K : ℕ) (b : 𝔗.E N) :
    𝔗.ny (N + K + 1) ((𝔗.step (N + K)).tri 0 0 (Jpow 𝔗.J N K b)) ≤ 𝔗.ny N b := by
  have hb := sub_nonneg.2 (𝔗.α_lt_one (N + K)).le
  rw [(𝔗.step (N + K)).ny_tri, 𝔗.ny_zero, mul_zero, norm_zero, 𝔗.ny_Jpow, pcomb_mid,
    abs_of_nonneg (mul_nonneg (pw_nonneg p hb) (𝔗.ny_nonneg _ _))]
  exact mul_le_of_le_one_left (𝔗.ny_nonneg _ _)
    (pw_le_one p hb (by linarith [𝔗.α_pos (N + K)]))

/-- The new terms are Lipschitz in the reading of their step (l. 609–610). -/
theorem ny_grpH_sub_le (b : ∀ N, 𝔗.E N) (N K : ℕ) (z z' : 𝔗.E (N + K + 1)) :
    𝔗.ny (N + K + 1) (𝔗.grpH b N K z - 𝔗.grpH b N K z') ≤
      if K ≤ N then 2 * lamW α N (N + K) * 𝔗.ny N (b N) * 𝔗.rho N K (K + 1) (z - z') else 0 := by
  unfold grpH
  split_ifs with hK
  · have hl := lamW_nonneg 𝔗.α_pos 𝔗.α_lt_one N (N + K)
    rw [← sub_smul, 𝔗.ny_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← mul_sub, abs_mul, abs_of_nonneg hl, rho_succ_self, SeqStep.fst_sub,
      map_sub (𝔗.down N K)]
    have h1 := abs_cutoff_sub_le (𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst z)))
      (𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst z')))
    have h2 := 𝔗.abs_ny_sub_ny_le N (𝔗.down N K ((𝔗.step (N + K)).fst z))
      (𝔗.down N K ((𝔗.step (N + K)).fst z'))
    have h3 := 𝔗.ny_tri_zero_zero_Jpow_le N K (b N)
    have h4 := 𝔗.ny_nonneg (N + K + 1) ((𝔗.step (N + K)).tri 0 0 (Jpow 𝔗.J N K (b N)))
    have h5 := 𝔗.ny_nonneg N
      (𝔗.down N K ((𝔗.step (N + K)).fst z) - 𝔗.down N K ((𝔗.step (N + K)).fst z'))
    have h6 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
      (mul_nonneg hl h4)
    have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hl h5)
    linarith
  · rw [sub_self, 𝔗.ny_zero]

/-- One step of the propagated readings, summed with the weights `λ` (Minkowski). -/
private theorem pcomb_sum_rho_le (N K : ℕ) (h : 𝔗.E (N + K + 1)) :
    pcomb p (pw p (α (N + K)) * ∑ j ∈ Finset.range (min K (N + 1)),
          lamW α N (N + j) * 𝔗.rho N j K ((𝔗.step (N + K)).fst h))
        (pw p (1 - α (N + K)) * ∑ j ∈ Finset.range (min K (N + 1)),
          lamW α N (N + j) * 𝔗.rho N j K ((𝔗.step (N + K)).lst h)) 0 ≤
      ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j (K + 1) h := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (pcomb_sum_le _ _ _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
  have hjK : j < K := by
    rw [Finset.mem_range] at hj
    omega
  rw [𝔗.rho_succ_of_lt hjK, ← pcomb_smul (lamW_nonneg 𝔗.α_pos 𝔗.α_lt_one N (N + j)), mul_zero]
  congr 1 <;> ring

/-- **Iteration** of the difference inequality (l. 600–611). -/
theorem ny_F_sub_le_rho {b : ∀ N, 𝔗.E N} {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {F : ∀ N K, 𝔗.E (N + K) → 𝔗.E (N + K)} (hF0 : ∀ N z, F N 0 z = 0)
    (hdiff : 𝔗.DiffIneq b ε F) (N K : ℕ) (z z' : 𝔗.E (N + K)) :
    𝔗.ny (N + K) (F N K z - F N K z') ≤
      2 * 𝔗.ny N (b N) *
          ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j K (z - z') +
        (∑ i ∈ Finset.range K, ε (N + i + 1)) * 𝔗.ny (N + K) (z - z') := by
  have h2B : 0 ≤ 2 * 𝔗.ny N (b N) := mul_nonneg zero_le_two (𝔗.ny_nonneg N (b N))
  induction K with
  | zero =>
    rw [hF0, hF0, sub_self, 𝔗.ny_zero]
    simp
  | succ K ih =>
    have hpa := pw_nonneg p (𝔗.α_pos (N + K)).le
    have hpb := pw_nonneg p (sub_nonneg.2 (𝔗.α_lt_one (N + K)).le)
    have hE : 0 ≤ ∑ i ∈ Finset.range K, ε (N + i + 1) := Finset.sum_nonneg fun i _ => hε _
    have hu := ih ((𝔗.step (N + K)).fst z) ((𝔗.step (N + K)).fst z')
    have hv := ih ((𝔗.step (N + K)).lst z) ((𝔗.step (N + K)).lst z')
    rw [← SeqStep.fst_sub] at hu
    rw [← SeqStep.lst_sub] at hv
    have hdm : 𝔗.ny (N + K + 1)
          ((𝔗.step (N + K)).dmap (F N K) z - (𝔗.step (N + K)).dmap (F N K) z') ≤
        2 * 𝔗.ny N (b N) * ∑ j ∈ Finset.range (min K (N + 1)),
            lamW α N (N + j) * 𝔗.rho N j (K + 1) (z - z') +
          (∑ i ∈ Finset.range K, ε (N + i + 1)) * 𝔗.ny (N + K + 1) (z - z') := by
      rw [SeqStep.dmap, SeqStep.dmap, ← SeqStep.tri_sub, sub_zero, (𝔗.step (N + K)).ny_tri,
        norm_zero]
      have e2 : pcomb p (pw p (α (N + K)) * 𝔗.ny (N + K) ((𝔗.step (N + K)).fst (z - z')))
          (pw p (1 - α (N + K)) * 𝔗.ny (N + K) ((𝔗.step (N + K)).lst (z - z'))) 0 ≤
          𝔗.ny (N + K + 1) (z - z') := by
        rw [(𝔗.step (N + K)).ny_eq' (z - z')]
        exact pcomb_le_pcomb_of_nonneg (mul_nonneg hpa (𝔗.ny_nonneg _ _))
          (mul_nonneg hpb (𝔗.ny_nonneg _ _)) le_rfl le_rfl le_rfl (norm_nonneg _)
      refine (pcomb_le_pcomb_of_nonneg (mul_nonneg hpa (𝔗.ny_nonneg _ _))
        (mul_nonneg hpb (𝔗.ny_nonneg _ _)) le_rfl (mul_le_mul_of_nonneg_left hu hpa)
        (mul_le_mul_of_nonneg_left hv hpb) le_rfl).trans ?_
      exact (pcomb_mul_add_le h2B hE _ _ _ _ _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left (𝔗.pcomb_sum_rho_le N K (z - z')) h2B)
        (mul_le_mul_of_nonneg_left e2 hE))
    have hH : 𝔗.ny (N + K + 1) (𝔗.grpH b N K z - 𝔗.grpH b N K z') ≤
        if K ≤ N then 2 * lamW α N (N + K) * 𝔗.ny N (b N) * 𝔗.rho N K (K + 1) (z - z')
        else 0 :=
      𝔗.ny_grpH_sub_le b N K z z'
    have hD : 𝔗.ny (N + K + 1) (F N (K + 1) z - F N (K + 1) z') ≤
        𝔗.ny (N + K + 1)
            ((𝔗.step (N + K)).dmap (F N K) z - (𝔗.step (N + K)).dmap (F N K) z') +
          𝔗.ny (N + K + 1) (𝔗.grpH b N K z - 𝔗.grpH b N K z') +
          ε (N + K + 1) * 𝔗.ny (N + K + 1) (z - z') :=
      hdiff N K z z'
    show 𝔗.ny (N + K + 1) (F N (K + 1) z - F N (K + 1) z') ≤
      2 * 𝔗.ny N (b N) * ∑ j ∈ Finset.range (min (K + 1) (N + 1)),
          lamW α N (N + j) * 𝔗.rho N j (K + 1) (z - z') +
        (∑ i ∈ Finset.range (K + 1), ε (N + i + 1)) * 𝔗.ny (N + K + 1) (z - z')
    rw [Finset.sum_range_succ (fun i => ε (N + i + 1))]
    by_cases hK : K ≤ N
    · rw [ite_eq_left hK] at hH
      rw [show min (K + 1) (N + 1) = K + 1 by omega, Finset.sum_range_succ]
      rw [show min K (N + 1) = K by omega] at hdm
      linarith
    · rw [ite_eq_right hK] at hH
      rw [show min (K + 1) (N + 1) = min K (N + 1) by omega]
      linarith

/-- **The uniform Lipschitz bound** ((ispseq-Lip), l. 563–566, 1074–1083):
`Lip_Y(F N K) ≤ 2 κ_N^{-1/p} ‖b N‖_Y + ∑_{i<K} ε_{N+i+1}`. -/
theorem ny_F_sub_le {b : ∀ N, 𝔗.E N} {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {F : ∀ N K, 𝔗.E (N + K) → 𝔗.E (N + K)} (hF0 : ∀ N z, F N 0 z = 0)
    (hdiff : 𝔗.DiffIneq b ε F) (N K : ℕ) (z z' : 𝔗.E (N + K)) :
    𝔗.ny (N + K) (F N K z - F N K z') ≤
      (2 * pw p (kapW α N)⁻¹ * 𝔗.ny N (b N) + ∑ i ∈ Finset.range K, ε (N + i + 1)) *
        𝔗.ny (N + K) (z - z') := by
  have h1 := 𝔗.ny_F_sub_le_rho hε hF0 hdiff N K z z'
  have h2 := mul_le_mul_of_nonneg_left (𝔗.sum_lamW_mul_rho_le N K (z - z'))
    (mul_nonneg zero_le_two (𝔗.ny_nonneg N (b N)))
  linarith

end SeqTower

end TransitiveOperators
