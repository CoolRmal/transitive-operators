module

public import TransitiveOperators.Basic.Transitive

/-!
# No power of a transitive quasinilpotent operator is compact

Used in the proof of Theorem C2 of the manuscript, which argues with Schauder's fixed point
theorem. Here Hilden's argument is used instead. Suppose `K = Q^j` is compact. It is nonzero,
since `Q` is injective. Choose `x₀` with `K x₀ ≠ 0` and `r > 0` with `r ‖K‖ < ‖K x₀‖`, and let
`D` be the closed ball of radius `r` about `x₀`; then `0 ∉ D` and the compact set
`C = closure (K D)` misses `0`. Cyclicity and compactness give finitely many polynomials `pᵢ`
such that every `y ∈ C` has some `pᵢ(Q) y` in the interior of `D`. Starting from `y₀ = x₀` and
putting `yₙ₊₁ = pᵢ(Q) K yₙ ∈ D` gives `yₙ = (∏ pᵢ(Q)) Kⁿ x₀`, of norm at most
`cⁿ ‖Kⁿ‖ ‖x₀‖ → 0` since `K = Q^j` is quasinilpotent. Hence `0 ∈ D`, a contradiction.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An element of a complex Banach algebra with spectrum `{0}` has Gelfand radius `0`, i.e.
`‖aⁿ‖ ^ (1 / n) → 0`. -/
theorem gelfandRadius_eq_zero_of_spectrum_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} (ha : spectrum ℂ a = {0}) : gelfandRadius a = 0 := by
  have h := spectrum.spectralRadius_eq_gelfandRadius a
  rw [spectralRadius_eq_of_unital, ha] at h
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, eNorm_zero] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h.symm) (gelfandRadius_nonneg a)

theorem not_isCompactOperator_pow_of_isTransitive (hX : ¬ FiniteDimensional ℂ X)
    {Q : X →L[ℂ] X} (hQ : spectrum ℂ Q = {0}) (hQT : IsTransitive Q) {j : ℕ} (hj : 1 ≤ j) :
    ¬ IsCompactOperator (Q ^ j) := by
  intro hK
  set K : X →L[ℂ] X := Q ^ j with hKdef
  have hrank := one_lt_rank_of_not_finiteDimensional hX
  have hnt : Nontrivial X := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  -- `K` is injective, hence nonzero on every nonzero vector
  have hQinj : Function.Injective Q := by
    simpa using hQT.injective_sub hrank 0
  have hKinj : Function.Injective K := by
    rw [hKdef, FunLike.coe_pow_eq_iterate]
    exact hQinj.iterate j
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hδ : 0 < ‖K x₀‖ := norm_pos_iff.mpr fun h => hx₀ (hKinj (by rw [h, map_zero]))
  set δ := ‖K x₀‖ with hδdef
  set r := δ / (‖K‖ + 1) with hrdef
  have hr : 0 < r := div_pos hδ (by positivity)
  have hKr : ‖K‖ * r < δ := by
    rw [hrdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg K]
  -- `0 ∉ D`: every point of `D` has norm at least `‖x₀‖ - r > 0`
  have hx₀r : r < ‖x₀‖ := by
    by_contra h
    have h' : ‖x₀‖ ≤ r := not_lt.mp h
    have : δ ≤ ‖K‖ * ‖x₀‖ := K.le_opNorm x₀
    nlinarith [norm_nonneg K]
  set D := Metric.closedBall x₀ r with hDdef
  -- the compact set `C = closure (K '' D)` misses `0`
  set C := closure (K '' D) with hCdef
  have hCc : IsCompact C :=
    hK.isCompact_closure_image_of_bounded (f := (K : X →ₗ[ℂ] X)) Metric.isBounded_closedBall
  have hC0 : ∀ y ∈ C, y ≠ 0 := by
    have hsub : C ⊆ Metric.closedBall (K x₀) (‖K‖ * r) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
      calc ‖K (x - x₀)‖ ≤ ‖K‖ * ‖x - x₀‖ := K.le_opNorm _
        _ ≤ ‖K‖ * r := by
          gcongr
          rwa [← dist_eq_norm]
    intro y hy h0
    have := hsub hy
    rw [h0, Metric.mem_closedBall, dist_comm, dist_zero_right] at this
    linarith
  -- finitely many polynomials bring every point of `C` into the open ball
  have hcover : C ⊆ ⋃ p : Polynomial ℂ, (Polynomial.aeval Q p) ⁻¹' Metric.ball x₀ r := by
    intro y hy
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (hQT.dense_aeval (hC0 y hy)).exists_mem_open
      Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hr⟩
    exact Set.mem_iUnion.mpr ⟨p, hp⟩
  obtain ⟨t, ht⟩ := hCc.elim_finite_subcover _
    (fun p => Metric.isOpen_ball.preimage (Polynomial.aeval Q p).continuous) hcover
  set c := ∑ p ∈ t, ‖Polynomial.aeval Q p‖ with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hct : ∀ p ∈ t, ‖Polynomial.aeval Q p‖ ≤ c := fun p hp =>
    Finset.single_le_sum (f := fun p => ‖Polynomial.aeval Q p‖) (fun _ _ => norm_nonneg _) hp
  have hcomm : ∀ p : Polynomial ℂ, Commute (Polynomial.aeval Q p) K := by
    intro p
    have h := congrArg (Polynomial.aeval Q) (mul_comm p Polynomial.X)
    simp only [map_mul, Polynomial.aeval_X] at h
    exact (show Commute (Polynomial.aeval Q p) Q from h).pow_right j
  -- the orbit: `yₙ = R (Kⁿ x₀) ∈ D` with `R` commuting with `K` and `‖R‖ ≤ cⁿ`
  have key : ∀ n : ℕ, ∃ y ∈ D, ∃ R : X →L[ℂ] X, Commute R K ∧ ‖R‖ ≤ c ^ n ∧
      y = R ((K ^ n) x₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨x₀, Metric.mem_closedBall_self hr.le, 1, Commute.one_left K, ?_, by simp⟩
      simp
    | succ n ih =>
      obtain ⟨y, hyD, R, hRK, hR, rfl⟩ := ih
      have hKy : K (R ((K ^ n) x₀)) ∈ C := subset_closure ⟨_, hyD, rfl⟩
      have hmem := ht hKy
      simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop] at hmem
      obtain ⟨p, hpt, hp⟩ := hmem
      refine ⟨Polynomial.aeval Q p (K (R ((K ^ n) x₀))), Metric.ball_subset_closedBall hp,
        Polynomial.aeval Q p * R, (hcomm p).mul_left hRK, ?_, ?_⟩
      · calc ‖Polynomial.aeval Q p * R‖ ≤ ‖Polynomial.aeval Q p‖ * ‖R‖ := norm_mul_le _ _
          _ ≤ c * c ^ n := mul_le_mul (hct p hpt) hR (norm_nonneg _) hc0
          _ = c ^ (n + 1) := by ring
      · have h := congrArg (fun S : X →L[ℂ] X => S ((K ^ n) x₀)) hRK.eq
        simp only [mul_apply_eq_comp] at h
        rw [mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, h]
  -- quasinilpotence: `‖Kⁿ‖ ≤ C₀ ρⁿ` with `c ρ ≤ 1 / 2`
  have hgK : gelfandRadius K = 0 := by
    rw [hKdef, gelfandRadius_pow_of_ne_zero Q (by omega),
      gelfandRadius_eq_zero_of_spectrum_eq hQ, zero_pow (by omega)]
  set ρ : ℝ := 1 / (2 * (c + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨C₀, hC₀, hbound⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt K (r := ρ) (by rw [hgK]; exact hρ)
  have hcρ : c * ρ ≤ 1 / 2 := by
    rw [hρdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcρ0 : 0 ≤ c * ρ := mul_nonneg hc0 hρ.le
  -- choose `n` with `C₀ (1 / 2)ⁿ ‖x₀‖ < ‖x₀‖ - r`
  have hpos : 0 < (‖x₀‖ - r) / (C₀ * ‖x₀‖) :=
    div_pos (by linarith) (mul_pos hC₀ (norm_pos_iff.mpr hx₀))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (mul_pos hC₀ (norm_pos_iff.mpr hx₀))] at hn
  obtain ⟨y, hyD, R, -, hR, rfl⟩ := key n
  have hy_lower : ‖x₀‖ - r ≤ ‖R ((K ^ n) x₀)‖ := by
    have h1 : ‖R ((K ^ n) x₀) - x₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hyD
    have h2 := norm_sub_norm_le x₀ (R ((K ^ n) x₀))
    rw [norm_sub_rev] at h2
    linarith
  have hy_upper : ‖R ((K ^ n) x₀)‖ ≤ (1 / 2) ^ n * (C₀ * ‖x₀‖) := by
    calc ‖R ((K ^ n) x₀)‖ ≤ ‖R‖ * ‖(K ^ n) x₀‖ := R.le_opNorm _
      _ ≤ c ^ n * (‖K ^ n‖ * ‖x₀‖) :=
          mul_le_mul hR ((K ^ n).le_opNorm _) (norm_nonneg _) (pow_nonneg hc0 n)
      _ ≤ c ^ n * (C₀ * ρ ^ n * ‖x₀‖) := by
          gcongr
          exact hbound n
      _ = (c * ρ) ^ n * (C₀ * ‖x₀‖) := by ring
      _ ≤ (1 / 2) ^ n * (C₀ * ‖x₀‖) := by
          gcongr
  linarith

end TransitiveOperators
