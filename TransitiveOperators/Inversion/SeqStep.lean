module

public import TransitiveOperators.Inversion.SeqStage
public import TransitiveOperators.Inversion.Step

/-!
# One step of the §8 recursion on sequence-space towers

The step of `SeqSpace/ConstructionStep.lean` (`exists_seqStepOut`) for `K = circK` with the
changes of `Inversion/Step.lean`:

* the modified representatives come from the jet families (`exists_jetReps`);
* the middle is `midOp U` for the correction block `U` of `exists_correction` (radii
  `ρ_m < ρ_{m+1}`, `δ = min θreq' (1/(4(m+1)))`, `ε = b_{m+1}/2`, `κ = 1/(m+1)`); its
  resolvents on the zones of `circK` come from `isUnit_sub_of_circ_bounds` and
  `isUnit_sub_midOp`;
* the witnesses are `x' = J x + β (0, e₀', 0)` and `f' = f ∘ lst + β⁻¹ g' ∘ mid` with `e₀'` the
  vector `e₀` on list `1` of the middle and `g' = g ∘ row 1`; for the uncoupled
  `A₀ = 1 + diag(t, midOp U, t)`, `f'(A₀^{-n} x') = f(A^{-n} x) + g((1 + U)^{-n} e₀)`;
* the coupling tolerance is capped by the perturbation radius `ξ` of the inverse moments.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- **One step of the §8 recursion on sequence-space towers.** -/
theorem exists_invSeqStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {m : ℕ} (st : InvSeqStage p m) :
    Nonempty (InvSeqStepOut p α ω st) := by
  classical
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  /- 1. The resolvent bound. -/
  obtain ⟨B, hB2, hres_t⟩ := exists_resolventBound zero_mem_circK st.G st.isNilpotent_T m
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB2
  /- 2. The modified representatives, the radius `r` and the new request. -/
  have hPbound : ∀ N : Fin (m + 1), ∃ c : ℝ, 0 ≤ c ∧
      ∀ z : FinLp p (Fin st.d), ‖z‖ ≤ (m : ℝ) + 1 → ‖st.P N z‖ ≤ c := by
    intro N
    obtain ⟨C₀, C₁, hC₀, hC₁, hle⟩ := (st.P_field N).exists_norm_le
    exact ⟨C₀ + C₁ * ((m : ℝ) + 1), by positivity, fun z hz => (hle z).trans (by gcongr)⟩
  choose Pb hPb0 hPb using hPbound
  obtain ⟨Pmax, hPmaxdef⟩ : ∃ x : ℝ, x = ∑ N, Pb N := ⟨_, rfl⟩
  have hPmax0 : 0 ≤ Pmax := hPmaxdef ▸ Finset.sum_nonneg fun N _ => hPb0 N
  have hPmax : ∀ N z, ‖z‖ ≤ (m : ℝ) + 1 → ‖st.P N z‖ ≤ Pmax := fun N z hz =>
    (hPb N z hz).trans
      (hPmaxdef ▸ Finset.single_le_sum (fun N _ => hPb0 N) (Finset.mem_univ N))
  obtain ⟨r, θreq', hr, hrcap, hθreq', hθreq_le, hrep⟩ :=
    exists_jetReps st.T st.isNilpotent_T hPmax0 st.θreq_pos (γ := (1 / 2) ^ m / 2)
      (by positivity) (rcap := 1 / (2 * B)) (by positivity)
  have hrB : r * B < 1 := by
    calc r * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right hrcap hBpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hmod : ∀ (N : Fin (m + 1)) (z : FinLp p (Fin st.d)), ‖z‖ ≤ (m : ℝ) + 1 →
      ∃ (n : ℕ) (a : Fin n → ℂ) (q : Fin n → ℂ[X]) (ε : ℝ),
        aeval st.T (∑ i, a i • q i) = st.P N z ∧
        lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
        (∑ i, ‖a i‖) * ε ≤ 1 ∧ ∀ i, (q i).coeff 0 = 0 ∧ JetSmall θreq' ε (q i) := by
    intro N z hz
    obtain ⟨f, hf0, hfz⟩ := (st.P_field N).mem z
    have hfM : ‖aeval st.T f‖ ≤ Pmax := by
      rw [← hfz]
      exact hPmax N z hz
    obtain ⟨n, a, q, ε, h1, h2, h3, h4⟩ := hrep f hf0 hfM
    exact ⟨n, a, q, ε, h1.trans hfz.symm, h2, h3, h4⟩
  /- 3. The middle block from the correction lemma. -/
  have htnil := st.isNilpotent_T
  have hA : IsUnit (1 + st.T) := isUnit_of_isNilpotent_sub_one (isNilpotent_one_add_sub_one htnil)
  set s := invRad (m + 1) with hsdef
  have hs0 : 0 < s := invRad_pos _
  have hs1 : s < 1 := invRad_lt_one _
  obtain ⟨ρ', hρ'def⟩ : ∃ x : ℝ, x = 2 / (1 + s) := ⟨_, rfl⟩
  have hρ'1 : 1 < ρ' := by rw [hρ'def, lt_div_iff₀ (by linarith)]; linarith
  have hsρ' : s * ρ' < 1 := by
    rw [hρ'def, mul_div_assoc', div_lt_one (by linarith)]; linarith
  obtain ⟨K₁, hK₁, hpowA⟩ := exists_norm_pow_le_of_isNilpotent_sub_one
    (isNilpotent_inverse_sub_one (isNilpotent_one_add_sub_one htnil)) hρ'1
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℂ,
      a = fun k => st.f ((Ring.inverse (1 + st.T) ^ (k + 1)) st.x) := ⟨_, rfl⟩
  have ha_le : ∀ k, ‖a k‖ ≤ ‖st.f‖ * ‖st.x‖ * (K₁ * ρ' ^ (k + 1)) := by
    intro k
    rw [hadef]
    refine (st.f.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((Ring.inverse (1 + st.T) ^ (k + 1)).le_opNorm _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpowA (k + 1)) (norm_nonneg _)
  have ha : Summable fun k => s ^ (k + 1) * ‖a k‖ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hsρ').mul_left
        (‖st.f‖ * ‖st.x‖ * K₁ * (s * ρ')))
    calc s ^ (k + 1) * ‖a k‖ ≤ s ^ (k + 1) * (‖st.f‖ * ‖st.x‖ * (K₁ * ρ' ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (ha_le k) (by positivity)
      _ = ‖st.f‖ * ‖st.x‖ * K₁ * (s * ρ') * (s * ρ') ^ k := by
          rw [mul_pow, pow_succ, pow_succ]; ring
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = min θreq' (1 / (4 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min hθreq' (by positivity)
  have hδ1 : δ ≤ θreq' := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ 1 / (4 * ((m : ℝ) + 1)) := hδdef ▸ min_le_right _ _
  obtain ⟨L, U, e₀, g, hL, hUnil, he₀, hge₀, hg, hUup, hUlow, hUeig, hmomc⟩ :=
    exists_correction p (invRad_pos m) (invRad_lt_succ m) hs1 hδ
      (half_pos (invBud_pos (m + 1))) (κ := 1 / ((m : ℝ) + 1)) (by positivity) a ha
      (3 * st.d + 1)
  have h : 2 * st.d ≤ L := by omega
  have hL3 : 3 * st.d ≤ L := by omega
  have hB : IsUnit (1 + U) := isUnit_of_isNilpotent_sub_one (isNilpotent_one_add_sub_one hUnil)
  have hδ14 : δ ≤ 1 / 4 := hδ2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have hUle : ‖U‖ ≤ 3 := by
    have h' := norm_sub_le (1 + U) 1
    rw [add_sub_cancel_left] at h'
    linarith [norm_one_clm_le (E := FinLp p (Fin L))]
  set V := midOp p st.d U with hVdef
  have hVle : ‖V‖ ≤ 3 := (norm_midOp_le h U).trans hUle
  have hVnil : IsNilpotent V := isNilpotent_midOp h hUnil
  have hup' : ‖1 + U‖ ≤ 1 + 1 / (4 * ((m : ℝ) + 1)) := hUup.trans (by linarith)
  have hlow' : ∀ y, (1 - 1 / (2 * ((m : ℝ) + 1))) * ‖y‖ ≤ ‖(1 + U) y‖ := by
    intro y
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)) (hUlow y)
    have e : (1 : ℝ) / (2 * ((m : ℝ) + 1)) = 2 * (1 / (4 * ((m : ℝ) + 1))) := by
      field_simp; ring
    unfold invRad
    linarith
  have hres_V : ∀ j ≤ m, ∀ w ∈ resolventZone circK j,
      IsUnit (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * st.d)) →L[ℂ]
        FinLp p (Fin (4 * L - 2 * st.d))) w - V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin (4 * L - 2 * st.d)) →L[ℂ]
        FinLp p (Fin (4 * L - 2 * st.d))) w - V)‖ ≤ 2 * ((j : ℝ) + 1) := by
    intro j hj w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone zero_mem_circK hw
    obtain ⟨hu, hinv⟩ := isUnit_sub_of_circ_bounds U hj hup' hlow' hw
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact isUnit_sub_midOp h U (by positivity) hw0 (hwinv.trans (by linarith)) hu hinv
  have heig : ∀ μ ∈ circK, ∃ c : FinLp p (Fin (4 * L - 2 * st.d)), ‖c‖ = 1 ∧
      ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1) := by
    intro μ hμ
    obtain ⟨c, hc, hcμ⟩ := hUeig (1 + μ) ((mem_circK_iff μ).1 hμ)
    have e : (1 + U) c - (1 + μ) • c = U c - μ • c := by
      simp only [add_apply, one_apply_eq_self, add_smul, one_smul]
      abel
    rw [e] at hcμ
    obtain ⟨c', hc', hc'le⟩ := exists_norm_midOp_sub_smul_le (d := st.d) h U μ hc
    refine ⟨c', hc', hc'le.trans (hcμ.trans ?_)⟩
    rw [div_le_div_iff_of_pos_right hm1]; norm_num
  have hpoly : ∀ q : ℂ[X], q.coeff 0 = 0 → ∀ ε : ℝ, JetSmall θreq' ε q → ‖aeval V q‖ ≤ ε := by
    intro q hq0 ε hq
    exact (norm_aeval_midOp_le h U hq0).trans
      (hq _ norm_one_clm_le U (hUup.trans (by linarith)))
  /- 4. The coordinates. -/
  obtain ⟨G', S, hSJ, -, -⟩ :=
    exists_seqCoordStep p (hα0 m) (hα1 m) (hω m) (k := 4 * L - 2 * st.d) st.G
  /- 5. The witnesses. -/
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = 2 * (1 / 2) ^ m := ⟨_, rfl⟩
  have hβ : 0 < β := hβdef ▸ by positivity
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hny0 : ‖st.G 0‖ = 0 := by rw [map_zero, norm_zero]
  obtain ⟨x', hx'def⟩ : ∃ y : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d))),
      y = S.Jlin st.x + (β : ℂ) • S.tri 0 (midIn p st.d e₀) 0 := ⟨_, rfl⟩
  obtain ⟨f', hf'def⟩ : ∃ φ : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d))) →L[ℂ] ℂ,
      φ = S.retr st.f + (β : ℂ)⁻¹ • S.midFun (g ∘L midOut p st.d) := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀def⟩ : ∃ u : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d))) →L[ℂ]
      FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d))), u = 1 + S.diag st.T V st.T :=
    ⟨_, rfl⟩
  have hW : IsUnit (1 + V) := isUnit_of_isNilpotent_sub_one (isNilpotent_one_add_sub_one hVnil)
  have hA₀eq : A₀ = S.diag (1 + st.T) (1 + V) (1 + st.T) := by
    rw [hA₀def, S.one_add_diag]
  have hA₀u : IsUnit A₀ := hA₀eq ▸ (S.inverse_diag hA hW hA).1
  have hmomId : ∀ n : ℕ, f' ((Ring.inverse A₀ ^ n) x') =
      st.f ((Ring.inverse (1 + st.T) ^ n) st.x) + g ((Ring.inverse (1 + U) ^ n) e₀) := by
    intro n
    rw [hA₀eq, S.inverse_diag_pow hA hW hA, hx'def, hf'def, map_add, map_smul, S.diag_Jlin,
      S.diag_tri, map_zero, hVdef, inverse_one_add_midOp_pow_midIn h U hB hW]
    simp only [add_apply, smul_apply, map_add, map_smul, S.retr_Jlin, S.retr_tri_zero,
      S.midFun_Jlin, S.midFun_tri, ContinuousLinearMap.comp_apply, midOut_midIn h,
      smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [mul_inv_cancel_left₀ hβ0]
  have hfx' : f' x' = 1 := by
    have h' := hmomId 0
    simp only [pow_zero, one_apply_eq_self] at h'
    rw [h', st.f_x, hge₀, add_zero]
  have hfJ : ∀ y, f' (S.Jlin y) = st.f y := by
    intro y
    rw [hf'def, add_apply, smul_apply, S.retr_Jlin, S.midFun_Jlin, smul_zero, add_zero]
  have hxsub : ‖x' - S.Jlin st.x‖ ≤ 2 * (1 / 2) ^ m := by
    rw [hx'def, add_sub_cancel_left, norm_smul, S.norm_tri_zero_mid hny0, norm_midIn h, he₀,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, mul_one, hβdef]
  have hg_le : ‖g‖ ≤ invBud m := by
    refine hg.trans (Real.tsum_le_of_sum_range_le (fun k => by
      have := (invRad_pos m).le; positivity) fun n => ?_)
    rw [hadef]
    exact st.mom n
  have hf'le : ‖f'‖ ≤ 5 - 4 * (1 / 2) ^ (m + 1) := by
    rw [hf'def]
    refine (norm_add_le _ _).trans ?_
    have h1 := S.norm_retr_le st.f
    have h2 : ‖(β : ℂ)⁻¹ • S.midFun (g ∘L midOut p st.d)‖ ≤ β⁻¹ * ‖g‖ := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      refine mul_le_mul_of_nonneg_left ((S.norm_midFun_le _).trans ?_) (by positivity)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
      exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_midOut_le c) (norm_nonneg _))
    have h3 : β⁻¹ * ‖g‖ ≤ 2 * (1 / 2) ^ m := by
      rw [inv_mul_le_iff₀ hβ, hβdef]
      refine hg_le.trans (le_of_eq ?_)
      unfold invBud
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
      ring
    have h4 := st.norm_f_le
    rw [hpow1]
    linarith
  /- 6. The lift tolerances of the groups. -/
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 1) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ by positivity
  choose ηf hηf hliftf using fun N : Fin (m + 1) =>
    exists_liftField S (hα0 m) (hα1 m) (hω m) st.one_le_d (st.P_field N) (st.P_ny N)
      ((m : ℝ) + 2) hε
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηf := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact (Finset.lt_inf'_iff _).2 fun N _ => hηf N
  have hηle : ∀ N, η ≤ ηf N := fun N => by
    rw [hηdef]
    exact Finset.inf'_le _ (Finset.mem_univ N)
  /- 7. The coupling. -/
  have hDnil : IsNilpotent (S.diag st.T V st.T) := by
    obtain ⟨n₁, hn₁⟩ := htnil
    obtain ⟨n₂, hn₂⟩ := hVnil
    refine ⟨max n₁ n₂, ?_⟩
    rw [S.diag_pow, pow_eq_zero_of_le (le_max_left _ _) hn₁,
      pow_eq_zero_of_le (le_max_right _ _) hn₂]
    ext z
    simp [SeqStep.diag_apply, SeqStep.tri_zero]
  obtain ⟨K₀, hK₀, hpowA₀⟩ := exists_norm_pow_le_of_isNilpotent_sub_one
    (isNilpotent_inverse_sub_one (u := A₀) (by rw [hA₀def, add_sub_cancel_left]; exact hDnil))
    hρ'1
  obtain ⟨F, hFdef⟩ : ∃ x : ℝ, x = ‖f'‖ * ‖x'‖ := ⟨_, rfl⟩
  have hF : 0 ≤ F := hFdef ▸ by positivity
  obtain ⟨ξ, hξ, hξprop⟩ := exists_inverse_moment_perturb
    (R := FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d))) →L[ℂ]
      FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d)))) hK₀ (by linarith) hs0.le hsρ'
    (ε := invBud (m + 1) / 2 / (F + 1)) (by have := invBud_pos (m + 1); positivity)
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = min ((1 / 2) ^ (m + 2) * min st.rmin r) ξ := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ lt_min (mul_pos (by positivity) (lt_min st.rmin_pos hr)) hξ
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact (min_le_left _ _).trans
      (mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one))
  obtain ⟨T', hT'nil, hcyc, hinc, hinc_ny, ⟨Λ, hΛ⟩, hfirst, hlast⟩ :=
    exists_seqCoupling p h S hL3 G' st.isNilpotent_T hUnil hθ hη
  have hC5 : (0 : ℝ) ≤ 5 - (1 / 2) ^ m := by linarith
  have hV5 : ‖V‖ ≤ 5 - (1 / 2) ^ m := hVle.trans (by linarith)
  have hDle : ‖S.diag st.T V st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le hV5
  have hT'norm : ‖T'‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 := norm_sub_norm_le T' (S.diag st.T V st.T)
    rw [hpow1]
    linarith
  have hT'ny : ∀ z, ‖G' (T' z)‖ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G' z‖ := by
    intro z
    have h1 : ‖G' (S.diag st.T V st.T z)‖ ≤ (5 - (1 / 2) ^ m) * ‖G' z‖ :=
      S.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le hV5 z
    have h3 : G' (T' z) = G' (S.diag st.T V st.T z) + G' ((T' - S.diag st.T V st.T) z) := by
      rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G' (S.diag st.T V st.T z)‖ + ‖G' ((T' - S.diag st.T V st.T) z)‖ := norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G' z‖ + θ * ‖G' z‖ := add_le_add h1 (hinc_ny z)
      _ = (5 - (1 / 2) ^ m + θ) * ‖G' z‖ := by ring
      _ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G' z‖ := by
        gcongr
        rw [hpow1]
        linarith
  /- The moments of the coupled operator. -/
  have hmom' : ∀ n : ℕ, ∑ k ∈ Finset.range n, invRad (m + 1) ^ (k + 1) *
      ‖f' ((Ring.inverse (1 + T') ^ (k + 1)) x')‖ ≤ invBud (m + 1) := by
    intro n
    obtain ⟨-, hpert⟩ := hξprop (1 + T') A₀ hA₀u hpowA₀
      (by rw [hA₀def, add_sub_add_left_eq_sub]; exact hinc.trans (hθdef ▸ min_le_right _ _))
    have hterm : ∀ k, s ^ (k + 1) * ‖f' ((Ring.inverse (1 + T') ^ (k + 1)) x')‖ ≤
        s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ +
          F * (s ^ (k + 1) * ‖Ring.inverse (1 + T') ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖) := by
      intro k
      have hsplit : f' ((Ring.inverse (1 + T') ^ (k + 1)) x') =
          f' ((Ring.inverse A₀ ^ (k + 1)) x') +
            f' ((Ring.inverse (1 + T') ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)) x') := by
        rw [← map_add, sub_apply, add_sub_cancel]
      have hdiff : ‖f' ((Ring.inverse (1 + T') ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)) x')‖ ≤
          F * ‖Ring.inverse (1 + T') ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖ := by
        refine (f'.le_opNorm _).trans ?_
        rw [hFdef, mul_assoc, mul_comm ‖x'‖]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      rw [hsplit, hmomId, hadef]
      have hs' : 0 ≤ s ^ (k + 1) := by positivity
      calc _ ≤ s ^ (k + 1) * (‖st.f ((Ring.inverse (1 + st.T) ^ (k + 1)) st.x) +
            g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ +
            F * ‖Ring.inverse (1 + T') ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hs'
        _ = _ := by ring
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hmomc n
    have h2 := hpert n
    have hb := invBud_pos (m + 1)
    have h3 : F * (invBud (m + 1) / 2 / (F + 1)) ≤ invBud (m + 1) / 2 := by
      calc F * (invBud (m + 1) / 2 / (F + 1)) = invBud (m + 1) / 2 * (F / (F + 1)) := by
            ring
        _ ≤ invBud (m + 1) / 2 * 1 :=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith))
              (by positivity)
        _ = invBud (m + 1) / 2 := mul_one _
    have h4 := mul_le_mul_of_nonneg_left h2 hF
    linarith only [h1, h3, h4]
  /- 8. The lifted fields of the groups. -/
  choose Q hQ hQbd hQapp hQdiff using fun N : Fin (m + 1) =>
    hliftf N T' Λ fun f g hf hg => ⟨(hΛ f g hf hg).1, (hΛ f g hf hg).2.trans
      (mul_le_mul_of_nonneg_right (hηle N) (by positivity))⟩
  /- 9. The new terms of the groups. -/
  choose Q' Mq hQ' hQ'bd hMq hQ'app hQ'diff using fun N : Fin (m + 1) =>
    exists_stepHField st.toSeqStage S α (hα0 m) (hα1 m) (hω m) hT'nil hcyc hfirst hlast N
      ((m : ℝ) + 2) hε
  /- 10. The next stage. -/
  have hd' : 1 ≤ st.d + st.d + (4 * L - 2 * st.d) := by
    have := st.one_le_d
    omega
  have hPny : ∀ N z y, ‖G' ((Q N z + Q' N z) y)‖ ≤ (st.Pbd N + ε + Mq N) * ‖G' y‖ := by
    intro N z y
    rw [add_apply, map_add]
    calc ‖G' (Q N z y) + G' (Q' N z y)‖ ≤ ‖G' (Q N z y)‖ + ‖G' (Q' N z y)‖ := norm_add_le _ _
      _ ≤ (st.Pbd N + ε) * ‖G' y‖ + Mq N * ‖G' y‖ := add_le_add (hQbd N z y) (hQ'bd N z y)
      _ = (st.Pbd N + ε + Mq N) * ‖G' y‖ := by ring
  let nx0 : SeqStage p (m + 1) := st.toSeqStage.succ S (hα1 m) hd' hT'nil hT'norm hT'ny
    (fun N z => Q N z + Q' N z) (fun N => (hQ N).add (hQ' N)) (fun N => st.Pbd N + ε + Mq N)
    hPny (min st.rmin r) (lt_min st.rmin_pos hr) ((min_le_left _ _).trans st.rmin_le_one)
    st.ρreq st.ρreq_pos st.ηreq st.ηreq_pos st.Dreq st.Areq
  have hnxP : ∀ N z y, nx0.P N.castSucc z y = Q N z y + Q' N z y := fun N z y => by
    simp only [nx0, SeqStage.succ, Fin.lastCases_castSucc]
    rfl
  have hnxPbd : ∀ N, nx0.Pbd N.castSucc = st.Pbd N + ε + Mq N := fun N => by
    simp only [nx0, SeqStage.succ, Fin.lastCases_castSucc]
  let nx : InvSeqStage p (m + 1) :=
    { toSeqStage := nx0
      θreq := θreq'
      θreq_pos := hθreq'
      x := x'
      f := f'
      f_x := hfx'
      norm_f_le := hf'le
      mom := hmom' }
  exact ⟨{
    nx := nx
    k := 4 * L - 2 * st.d
    S := S
    S_J := hSJ
    d_lt := by
      show st.d < st.d + st.d + (4 * L - 2 * st.d)
      have := st.one_le_d
      omega
    V := V
    θ := θ
    r := r
    B := B
    norm_V_le := hVle.trans (by norm_num)
    inc := hinc
    inc_ny := hinc_ny
    θ_le := hθdef ▸ min_le_left _ _
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := hres_V
    eig := heig
    dense_succ := fun n i => by
      simp only [nx, nx0, SeqStage.succ, SeqStage.succDense, Fin.lastCases_castSucc]
      rfl
    tgt_succ := fun N => by
      simp only [nx, nx0, SeqStage.succ, Fin.lastCases_castSucc]
      rfl
    rd_succ := fun N z => by
      simp only [nx, nx0, SeqStage.succ, SeqStage.succRd, Fin.lastCases_castSucc]
      rfl
    approx := fun N z hz => by
      change ‖nx0.P N.castSucc z z - _ - _‖ ≤ _
      rw [hnxP]
      calc ‖Q N z z + Q' N z z - S.dmap (fun y => st.P N y y) z -
            stepH α st.toSeqStage S N z‖
          = ‖(Q N z z - S.dmap (fun y => st.P N y y) z) +
              (Q' N z z - stepH α st.toSeqStage S N z)‖ := by
            congr 1
            abel
        _ ≤ ‖Q N z z - S.dmap (fun y => st.P N y y) z‖ +
              ‖Q' N z z - stepH α st.toSeqStage S N z‖ := norm_add_le _ _
        _ ≤ ε + ε := add_le_add (hQapp N z hz) (hQ'app N z hz)
        _ = (1 / 2) ^ (m + 1) := by rw [hεdef]; ring
    diff := fun N z z' => by
      change ‖G' (nx0.P N.castSucc z z - nx0.P N.castSucc z' z')‖ ≤ _
      rw [hnxP, hnxP]
      calc ‖G' (Q N z z + Q' N z z - (Q N z' z' + Q' N z' z'))‖
          = ‖G' (Q N z z - Q N z' z') + G' (Q' N z z - Q' N z' z')‖ := by
            rw [← map_add]
            congr 2
            abel
        _ ≤ ‖G' (Q N z z - Q N z' z')‖ + ‖G' (Q' N z z - Q' N z' z')‖ := norm_add_le _ _
        _ ≤ (‖G' (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
              ε * ‖G' (z - z')‖) +
            (‖G' (stepH α st.toSeqStage S N z - stepH α st.toSeqStage S N z')‖ +
              ε * ‖G' (z - z')‖) :=
            add_le_add (hQdiff N z z') (hQ'diff N z z')
        _ = ‖G' (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
              ‖G' (stepH α st.toSeqStage S N z - stepH α st.toSeqStage S N z')‖ +
              (1 / 2) ^ (m + 1) * ‖G' (z - z')‖ := by
            rw [hεdef]
            ring
    Pbd_le := fun N hN => by
      change nx0.Pbd N.castSucc ≤ _
      rw [hnxPbd, hMq N (by omega), hεdef, hpow1]
      linarith
    θreq_le := hθreq_le
    poly := hpoly
    mod := hmod
    f_J := hfJ
    x_sub := hxsub }⟩

end TransitiveOperators
