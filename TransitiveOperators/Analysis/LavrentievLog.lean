module

public import Mathlib

/-!
# Continuous logarithms and a winding obstruction

Topological input for the polynomial approximation on trees (`Analysis/Lavrentiev.lean`).

* `exists_log_of_starShaped`: a continuous function without zeros on a compact set which is
  star-shaped with respect to a point has a continuous logarithm. The logarithm is written down
  explicitly: `ψ z = Log φ(c) + ∑_{j<N} Log (φ(z_{j+1}) / φ(z_j))` with `z_j = c + (j/N)(z - c)`;
  for `N` large every quotient lies within `1` of `1`, hence in the slit plane.
* `false_of_ne_zero_of_eq_sub`: no continuous function `ℂ → ℂ` without zeros agrees with
  `w ↦ w - ζ₀` outside a ball: on a large circle about `ζ₀` it would have a continuous logarithm,
  and `θ ↦ (ψ (ζ₀ + R e^{iθ}) - log R - iθ) / 2πi` would be a continuous integer-valued function
  dropping by `1` over `[0, 2π]`.
* `false_of_log_of_frontier_subset`: if `w ↦ w - ζ₀` has a continuous logarithm on a compact set
  `K`, then `ζ₀` lies in no bounded set `V` whose frontier is contained in `K`: extend the
  logarithm (Tietze) and paste `exp ∘ L̃` on `V` with `w - ζ₀` outside `V`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- A continuous function without zeros on a compact set which is star-shaped with respect to `c`
has a continuous logarithm. -/
theorem exists_log_of_starShaped {S : Set ℂ} (hS : IsCompact S) {c : ℂ}
    (hstar : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c + t * (z - c) ∈ S) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ S) (hφ0 : ∀ z ∈ S, φ z ≠ 0) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ S ∧ ∀ z ∈ S, exp (ψ z) = φ z := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun z hz => hz.elim⟩
  -- a lower bound `m = ‖φ z₀‖` for `‖φ‖` and a modulus of uniform continuity `δ` for `m`
  obtain ⟨z₀, hz₀, hmin⟩ := hS.exists_isMinOn hne hφ.norm
  have hm0 : 0 < ‖φ z₀‖ := norm_pos_iff.2 (hφ0 z₀ hz₀)
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hφ) _ hm0
  obtain ⟨D, hD⟩ := hS.isBounded.subset_closedBall c
  obtain ⟨z₁, hz₁⟩ := hne
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD hz₁)
  obtain ⟨N, hN⟩ := exists_nat_gt (D / δ)
  have hNpos : (0 : ℝ) < N := (div_nonneg hD0 hδ.le).trans_lt hN
  -- the points `c + (j / N) (z - c)` on the segment from `c` to `z`
  set pt : ℕ → ℂ → ℂ := fun j z => c + ((j : ℝ) / N : ℝ) * (z - c) with hpt
  have hpt_mem : ∀ z ∈ S, ∀ j ≤ N, pt j z ∈ S := by
    intro z hz j hj
    refine hstar z hz _ (by positivity) ?_
    rw [div_le_one hNpos]
    exact_mod_cast hj
  have hpt_cont : ∀ j, Continuous (pt j) := fun j => by
    simp only [hpt]; fun_prop
  have hpt_dist : ∀ z ∈ S, ∀ j, dist (pt (j + 1) z) (pt j z) < δ := by
    intro z hz j
    have h1 : pt (j + 1) z - pt j z = ((1 / N : ℝ) : ℂ) * (z - c) := by
      simp only [hpt]; push_cast; ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h2 : ‖z - c‖ ≤ D := by rw [← dist_eq_norm]; exact hD hz
    have h3 : D < N * δ := by rwa [div_lt_iff₀ hδ] at hN
    calc 1 / N * ‖z - c‖ ≤ 1 / N * D := by gcongr
      _ < δ := by rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hNpos]; linarith
  -- consecutive quotients lie within `1` of `1`
  set ρ : ℕ → ℂ → ℂ := fun j z => φ (pt (j + 1) z) / φ (pt j z) with hρ
  have hρ_slit : ∀ z ∈ S, ∀ j < N, ρ j z ∈ slitPlane := by
    intro z hz j hj
    have hj0 := hφ0 _ (hpt_mem z hz j hj.le)
    have h1 : ‖ρ j z - 1‖ < 1 := by
      have : ρ j z - 1 = (φ (pt (j + 1) z) - φ (pt j z)) / φ (pt j z) := by
        simp only [hρ]; field_simp
      rw [this, norm_div, div_lt_one (norm_pos_iff.2 hj0)]
      calc ‖φ (pt (j + 1) z) - φ (pt j z)‖ < ‖φ z₀‖ := by
            rw [← dist_eq_norm]
            exact hδφ _ (hpt_mem z hz _ hj) _ (hpt_mem z hz j hj.le) (hpt_dist z hz j)
        _ ≤ ‖φ (pt j z)‖ := isMinOn_iff.1 hmin _ (hpt_mem z hz j hj.le)
    simpa using mem_slitPlane_of_norm_lt_one h1
  refine ⟨fun z => log (φ c) + ∑ j ∈ Finset.range N, log (ρ j z), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    refine ContinuousOn.clog ?_ fun z hz => hρ_slit z hz j hj
    exact (hφ.comp (hpt_cont _).continuousOn fun z hz => hpt_mem z hz _ hj).div
      (hφ.comp (hpt_cont _).continuousOn fun z hz => hpt_mem z hz _ hj.le)
      fun z hz => hφ0 _ (hpt_mem z hz _ hj.le)
  · intro z hz
    have hc : c ∈ S := by simpa using hstar z hz 0 le_rfl zero_le_one
    rw [exp_add, exp_sum, exp_log (hφ0 c hc), Finset.prod_congr rfl fun j hj =>
      exp_log (slitPlane_ne_zero (hρ_slit z hz j (Finset.mem_range.1 hj)))]
    -- the product telescopes
    have htel : ∀ n ≤ N, ∏ j ∈ Finset.range n, ρ j z = φ (pt n z) / φ (pt 0 z) := by
      intro n hn
      induction n with
      | zero => simp [div_self (hφ0 _ (hpt_mem z hz 0 (Nat.zero_le _)))]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih (by omega)]
        have h1 := hφ0 _ (hpt_mem z hz n (by omega))
        simp only [hρ]
        field_simp
    have h0 : pt 0 z = c := by simp [hpt]
    have hN' : pt N z = z := by
      simp only [hpt]; rw [div_self hNpos.ne']; push_cast; ring
    rw [htel N le_rfl, h0, hN']
    field_simp [hφ0 c hc]

/-- A continuous function on `ℂ` without zeros cannot agree with `w ↦ w - ζ₀` outside a ball. -/
theorem false_of_ne_zero_of_eq_sub {F : ℂ → ℂ} (hF : Continuous F) (hF0 : ∀ w, F w ≠ 0)
    {ζ₀ : ℂ} {R : ℝ} (hFeq : ∀ w, R ≤ ‖w - ζ₀‖ → F w = w - ζ₀) : False := by
  set R' : ℝ := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- a continuous logarithm `ψ` of `F` on the closed disc of radius `R'` about `ζ₀`
  obtain ⟨ψ, hψ, hψexp⟩ := exists_log_of_starShaped (isCompact_closedBall ζ₀ R') (c := ζ₀)
    (fun z hz t ht0 ht1 => by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hz)
    hF.continuousOn (fun z _ => hF0 z)
  -- along the circle `γ t = ζ₀ + R' e^{it}`, `ψ ∘ γ - log R' - it` takes values in `2πiℤ`
  set γ : ℝ → ℂ := fun t => ζ₀ + R' * exp (t * I) with hγ
  have hγnorm : ∀ t, ‖γ t - ζ₀‖ = R' := fun t => by
    simp [hγ, norm_exp_ofReal_mul_I, abs_of_pos hR'0]
  have hγmem : ∀ t, γ t ∈ closedBall ζ₀ R' := fun t => by
    rw [mem_closedBall, dist_eq_norm, hγnorm]
  have hγcont : Continuous γ := by simp only [hγ]; fun_prop
  have hu : ∀ t, ∃ n : ℤ, ψ (γ t) - Real.log R' - t * I = n * (2 * Real.pi * I) := by
    intro t
    rw [← exp_eq_one_iff]
    have h1 : exp (ψ (γ t)) = R' * exp (t * I) := by
      rw [hψexp _ (hγmem t), hFeq _ ((le_max_left _ _).trans (hγnorm t).ge)]
      simp [hγ]
    have h2 : exp (Real.log R' : ℂ) = R' := by
      rw [← ofReal_exp, Real.exp_log hR'0]
    rw [exp_sub, exp_sub, h1, h2]
    have h3 : (R' : ℂ) ≠ 0 := ofReal_ne_zero.2 hR'0.ne'
    field_simp [exp_ne_zero]
  choose n hn using hu
  set v : ℝ → ℝ := fun t => (ψ (γ t) - Real.log R' - t * I).im / (2 * Real.pi) with hv
  have hvn : ∀ t, v t = n t := by
    intro t
    simp only [hv, hn t]
    simp [Real.pi_pos.ne']
  have hvcont : Continuous v := by
    simp only [hv]
    exact ((((hψ.comp_continuous hγcont hγmem).sub continuous_const).sub
      (continuous_ofReal.mul continuous_const)).im).div_const _
  have hγ2π : γ (2 * Real.pi) = γ 0 := by
    simp only [hγ]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  have hv2π : v (2 * Real.pi) = v 0 - 1 := by
    simp only [hv, hγ2π]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one, add_zero,
      sub_zero]
    field_simp [Real.pi_pos.ne']
  -- the intermediate value theorem produces a half-integer value
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hvcont.continuousOn (show v 0 - 1 / 2 ∈ Icc (v (2 * Real.pi)) (v 0) by
      rw [hv2π]; constructor <;> linarith)
  rw [hvn, hvn] at ht
  have h1 : ((2 * n t : ℤ) : ℝ) = ((2 * n 0 - 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2 : 2 * n t = 2 * n 0 - 1 := by exact_mod_cast h1
  omega

/-- If `w ↦ w - ζ₀` has a continuous logarithm on a compact set `K`, then `ζ₀` lies in no
bounded set whose frontier is contained in `K`. -/
theorem false_of_log_of_frontier_subset {K V : Set ℂ} (hK : IsCompact K) {ζ₀ : ℂ}
    {L : ℂ → ℂ} (hL : ContinuousOn L K) (hLexp : ∀ w ∈ K, exp (L w) = w - ζ₀)
    (hV : Bornology.IsBounded V) (hfr : frontier V ⊆ K) (hζ₀ : ζ₀ ∈ V) : False := by
  classical
  -- extend `L` from `K` to the plane (Tietze)
  obtain ⟨L', hL'⟩ :=
    ContinuousMap.exists_restrict_eq hK.isClosed ⟨K.domRestrict L, hL.domRestrict⟩
  have hL'K : ∀ w ∈ K, L' w = L w := fun w hw =>
    congrArg (fun g : C(K, ℂ) => g ⟨w, hw⟩) hL'
  obtain ⟨R, hR⟩ := hV.subset_ball ζ₀
  -- paste `exp ∘ L'` on `V` with `w - ζ₀` outside `V`
  refine false_of_ne_zero_of_eq_sub (F := fun w => if w ∈ V then exp (L' w) else w - ζ₀)
    (Continuous.if (fun w hw => ?_) (continuous_exp.comp L'.continuous)
      (continuous_id.sub continuous_const)) (fun w => ?_) (ζ₀ := ζ₀) (R := R) (fun w hw => ?_)
  · rw [hL'K w (hfr hw), hLexp w (hfr hw)]
  · split_ifs with h
    · exact exp_ne_zero _
    · exact sub_ne_zero.2 fun h' => h (h' ▸ hζ₀)
  · have hw' : w ∉ V := fun h => by
      have := hR h
      rw [mem_ball, dist_eq_norm] at this
      linarith
    simp [hw']

end TransitiveOperators.Lavrentiev
