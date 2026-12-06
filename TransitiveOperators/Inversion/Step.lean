module

public import TransitiveOperators.Inversion.Stage
public import TransitiveOperators.Inversion.OrdAux
public import TransitiveOperators.Inversion.Correction

/-!
# One step of the §8 recursion on `L^p` towers

Step `m` (level `m → m + 1`), the draft's Steps 1–4 of §8 in the nilpotent variable:

1. *numbers* (`exists_invStepNumbers`): the resolvent bound `B`, the radius `r`, the new request
   `θreq'` and the modified representatives;
2. *the middle*: the correction lemma (`exists_correction`) with `r = ρ_m`, `s = ρ_{m+1}`,
   `δ = min θreq' (1/(4(m+1)))`, `ε = b_{m+1}/2`, `κ = 1/(m+1)` for the moments
   `a_k = f(A^{-(k+1)} x)` of the stage (`A = 1 + t`; summable at `s` because `A⁻¹` is
   unipotent); the middle action is `V = U ⊕ 0 ⊕ U`; its resolvents on the zones of `circK`
   follow from `‖1 + U‖ ≤ 1 + 1/(4(m+1))` and `‖(1 + U) y‖ ≥ (1 - 1/(2(m+1))) ‖y‖`;
3. *the witnesses*: `x' = J x + β e₀'` and `f' = retr f + β⁻¹ g'` with `β = 2 (1/2)^m = √b_m`
   and `e₀'`, `g'` on the first `U` block of the middle; for the uncoupled
   `A₀ = 1 + diag(t, V, t)` we have `f'(A₀^{-n} x') = f(A^{-n} x) + g((1 + U)^{-n} e₀)`;
4. *the coupling*: Lemma 2A with tolerance `θ ≤ ξ`, where `ξ` comes from the perturbation of
   inverse moments (`exists_inverse_moment_perturb`) for the unipotent `A₀`, so that the moment
   sums of `f'`, `x'` for the coupled `A' = 1 + t'` stay below `b_{m+1}`;
5. *the new target family*, as in §7.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

theorem norm_one_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

theorem isNilpotent_one_add_sub_one {R : Type*} [Ring R] {t : R} (ht : IsNilpotent t) :
    IsNilpotent (1 + t - 1) := by rwa [add_sub_cancel_left]

/-- **One step of the recursion of §8.** -/
theorem exists_invStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : InvStage p m) :
    Nonempty (InvStepOut p hp st) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    simpa using this
  /- 1. Numbers. -/
  obtain ⟨B, r, θreq', hres_t, hB2, hr, hrB, hθreq', hθreq_le, hmod⟩ :=
    exists_invStepNumbers p st
  /- 2. The middle block from the correction lemma. -/
  set tA := matOp p st.T with htA
  have htnil : IsNilpotent tA := (isNilpotent_matOp_iff p st.T).2 st.isNilpotent_T
  have hA : IsUnit (1 + tA) := isUnit_of_isNilpotent_sub_one (isNilpotent_one_add_sub_one htnil)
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
      a = fun k => st.f ((Ring.inverse (1 + tA) ^ (k + 1)) st.x) := ⟨_, rfl⟩
  have ha_le : ∀ k, ‖a k‖ ≤ ‖st.f‖ * ‖st.x‖ * (K₁ * ρ' ^ (k + 1)) := by
    intro k
    rw [hadef]
    refine (st.f.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((Ring.inverse (1 + tA) ^ (k + 1)).le_opNorm _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpowA (k + 1)) (norm_nonneg _)
  have ha : Summable fun k => s ^ (k + 1) * ‖a k‖ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hsρ').mul_left
        (‖st.f‖ * ‖st.x‖ * K₁ * (s * ρ')))
    calc s ^ (k + 1) * ‖a k‖ ≤ s ^ (k + 1) * (‖st.f‖ * ‖st.x‖ * (K₁ * ρ' ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (ha_le k) (by positivity)
      _ = ‖st.f‖ * ‖st.x‖ * K₁ * (s * ρ') * (s * ρ') ^ k := by rw [mul_pow, pow_succ, pow_succ]; ring
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = min θreq' (1 / (4 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min hθreq' (by positivity)
  have hδ1 : δ ≤ θreq' := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ 1 / (4 * ((m : ℝ) + 1)) := hδdef ▸ min_le_right _ _
  obtain ⟨L, Uo, e₀, g, hL, hUnil, he₀, hge₀, hg, hUup, hUlow, hUeig, hmomc⟩ :=
    exists_correction p (invRad_pos m) (invRad_lt_succ m) hs1 hδ
      (half_pos (invBud_pos (m + 1))) (κ := 1 / ((m : ℝ) + 1)) (by positivity) a ha
      (2 * st.d + 1)
  obtain ⟨Um, rfl⟩ := (matOp_bijective p).2 Uo
  have hUm : IsNilpotent Um := (isNilpotent_matOp_iff p Um).1 hUnil
  have h2d : 2 * st.d ≤ L := by omega
  have hB : IsUnit (1 + matOp p Um) :=
    isUnit_of_isNilpotent_sub_one (isNilpotent_one_add_sub_one hUnil)
  have hδ14 : δ ≤ 1 / 4 := hδ2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have hUle : ‖matOp p Um‖ ≤ 3 := by
    have h := norm_sub_le (1 + matOp p Um) 1
    rw [add_sub_cancel_left] at h
    linarith [norm_one_clm_le (E := FinLp p (Fin L))]
  set S1 := coordStep p hp (slotCh h2d) with hS1
  set S2 := midStep p hp h2d with hS2
  set V := S2.diag (matOp p Um) 0 (matOp p Um) with hVdef
  have hVle : ‖V‖ ≤ 3 := (S2.norm_diag_zero_le _).trans hUle
  have hup' : ‖1 + matOp p Um‖ ≤ 1 + 1 / (4 * ((m : ℝ) + 1)) := hUup.trans (by linarith)
  have hlow' : ∀ y, (1 - 1 / (2 * ((m : ℝ) + 1))) * ‖y‖ ≤ ‖(1 + matOp p Um) y‖ := by
    intro y
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)) (hUlow y)
    have e : (1 : ℝ) / (2 * ((m : ℝ) + 1)) = 2 * (1 / (4 * ((m : ℝ) + 1))) := by
      field_simp; ring
    unfold invRad
    linarith
  have hres_V : ∀ j ≤ m, ∀ w ∈ resolventZone circK j,
      IsUnit (algebraMap ℂ (FinLp p (Roots (slotCh h2d)) →L[ℂ] FinLp p (Roots (slotCh h2d))) w -
        V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Roots (slotCh h2d)) →L[ℂ]
        FinLp p (Roots (slotCh h2d))) w - V)‖ ≤ 2 * ((j : ℝ) + 1) := by
    intro j hj w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone zero_mem_circK hw
    obtain ⟨hu, hinv⟩ := isUnit_sub_of_circ_bounds (matOp p Um) hj hup' hlow' hw
    obtain ⟨hV1, hV2⟩ := S2.isUnit_algebraMap_sub_diag_zero (matOp p Um) hw0 hu
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact ⟨hV1, hV2.trans (max_le hinv (by linarith))⟩
  have heig : ∀ μ ∈ circK, ∃ c : FinLp p (Roots (slotCh h2d)), ‖c‖ = 1 ∧
      ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1) := by
    intro μ hμ
    obtain ⟨c, hc, hcμ⟩ := hUeig (1 + μ) ((mem_circK_iff μ).1 hμ)
    have e : (1 + matOp p Um) c - (1 + μ) • c = matOp p Um c - μ • c := by
      simp only [add_apply, one_apply_eq_self, add_smul, one_smul]
      abel
    rw [e] at hcμ
    refine S2.exists_norm_diag_zero_sub_smul_le (matOp p Um) hc (hcμ.trans ?_)
    rw [div_le_div_iff_of_pos_right hm1]; norm_num
  have hpoly : ∀ q : ℂ[X], q.coeff 0 = 0 → ∀ ε : ℝ, JetSmall θreq' ε q → ‖aeval V q‖ ≤ ε := by
    intro q hq0 ε hq
    exact (S2.norm_aeval_diag_zero_le _ hq0).trans
      (hq _ norm_one_clm_le (matOp p Um) (hUup.trans (by linarith)))
  /- 3. The witnesses. -/
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = 2 * (1 / 2) ^ m := ⟨_, rfl⟩
  have hβ : 0 < β := hβdef ▸ by positivity
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  obtain ⟨x', hx'def⟩ : ∃ y : FinLp p (Fin (4 * L)),
      y = S1.J st.x + (β : ℂ) • S1.midVec (S2.tri e₀ 0 0) := ⟨_, rfl⟩
  obtain ⟨f', hf'def⟩ : ∃ φ : FinLp p (Fin (4 * L)) →L[ℂ] ℂ,
      φ = S1.retr st.f + (β : ℂ)⁻¹ • S1.midFun (S2.fstFun g) := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀def⟩ : ∃ u : FinLp p (Fin (4 * L)) →L[ℂ] FinLp p (Fin (4 * L)),
      u = 1 + S1.diag tA V tA := ⟨_, rfl⟩
  have hW : IsUnit (S2.diag (1 + matOp p Um) 1 (1 + matOp p Um)) :=
    S2.isUnit_diag hB isUnit_one hB
  have hA₀eq : A₀ = S1.diag (1 + tA) (S2.diag (1 + matOp p Um) 1 (1 + matOp p Um)) (1 + tA) := by
    rw [hA₀def, S1.one_add_diag, hVdef, S2.one_add_diag, add_zero]
  have hA₀u : IsUnit A₀ := hA₀eq ▸ S1.isUnit_diag hA hW hA
  have hmomId : ∀ n : ℕ, f' ((Ring.inverse A₀ ^ n) x') =
      st.f ((Ring.inverse (1 + tA) ^ n) st.x) +
        g ((Ring.inverse (1 + matOp p Um) ^ n) e₀) := by
    intro n
    rw [hA₀eq, S1.inverse_diag_pow hA hW hA, S2.inverse_diag_pow hB isUnit_one hB,
      Ring.inverse_one, one_pow, hx'def, hf'def]
    simp only [map_add, map_smul, S1.diag_J, S1.diag_midVec, S2.diag_tri, map_zero,
      add_apply, smul_apply, S1.retr_J,
      S1.retr_midVec, S1.midFun_J, S1.midFun_midVec, S2.fstFun_apply, S2.fst_tri,
      smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [mul_inv_cancel_left₀ hβ0]
  have hfx' : f' x' = 1 := by
    have h := hmomId 0
    simp only [pow_zero, one_apply_eq_self] at h
    rw [h, st.f_x, hge₀, add_zero]
  have hfJ : ∀ y, f' (S1.J y) = st.f y := by
    intro y
    rw [hf'def, add_apply, smul_apply, S1.retr_J,
      S1.midFun_J, smul_zero, add_zero]
  have hxsub : ‖x' - S1.J st.x‖ ≤ 2 * (1 / 2) ^ m := by
    rw [hx'def, add_sub_cancel_left, norm_smul, S1.norm_midVec, S2.norm_tri_zero_zero_left, he₀,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, mul_one, hβdef]
  have hg_le : ‖g‖ ≤ invBud m := by
    refine hg.trans (Real.tsum_le_of_sum_range_le (fun k => by
      have := (invRad_pos m).le; positivity) fun n => ?_)
    have := st.mom n
    rw [hadef]
    exact this
  have hf'le : ‖f'‖ ≤ 5 - 4 * (1 / 2) ^ (m + 1) := by
    rw [hf'def]
    refine (norm_add_le _ _).trans ?_
    have h1 := S1.norm_retr_le hp1 st.f
    have h2 : ‖(β : ℂ)⁻¹ • S1.midFun (S2.fstFun g)‖ ≤ β⁻¹ * ‖g‖ := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left
        ((S1.norm_midFun_le _).trans (S2.norm_fstFun_le _)) (by positivity)
    have h3 : β⁻¹ * ‖g‖ ≤ 2 * (1 / 2) ^ m := by
      rw [inv_mul_le_iff₀ hβ, hβdef]
      refine hg_le.trans (le_of_eq ?_)
      unfold invBud
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
      ring
    have h4 := st.norm_f_le
    rw [hpow1]
    linarith
  /- 4. The coupling. -/
  have hDnil : IsNilpotent (S1.diag tA V tA) := by
    obtain ⟨n₁, hn₁⟩ := htnil
    obtain ⟨n₂, hn₂⟩ := hUnil
    refine ⟨max n₁ (n₂ + 1), ?_⟩
    rw [S1.diag_pow, hVdef, S2.diag_pow, pow_eq_zero_of_le (le_max_left _ _) hn₁,
      pow_eq_zero_of_le ((Nat.le_succ n₂).trans (le_max_right _ _)) hn₂,
      zero_pow (by omega), S2.diag_zero, S1.diag_zero]
  obtain ⟨K₀, hK₀, hpowA₀⟩ := exists_norm_pow_le_of_isNilpotent_sub_one
    (isNilpotent_inverse_sub_one (u := A₀) (by rw [hA₀def, add_sub_cancel_left]; exact hDnil))
    hρ'1
  obtain ⟨F, hFdef⟩ : ∃ x : ℝ, x = ‖f'‖ * ‖x'‖ := ⟨_, rfl⟩
  have hF : 0 ≤ F := hFdef ▸ by positivity
  obtain ⟨ξ, hξ, hξprop⟩ := exists_inverse_moment_perturb
    (R := FinLp p (Fin (4 * L)) →L[ℂ] FinLp p (Fin (4 * L))) hK₀ (by linarith) hs0.le hsρ'
    (ε := invBud (m + 1) / 2 / (F + 1)) (by have := invBud_pos (m + 1); positivity)
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = min ((1 / 2) ^ (m + 2) * min st.rmin r) ξ := ⟨_, rfl⟩
  obtain ⟨ηl, hηldef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * st.etaFac := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ lt_min (mul_pos (by positivity) (lt_min st.rmin_pos hr)) hξ
  have hηl : 0 < ηl := hηldef ▸ mul_pos (by positivity) st.etaFac_pos
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact (min_le_left _ _).trans
      (mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one))
  obtain ⟨S, hScyc, hSinc, hSlift, hSreach⟩ :=
    lemma2A_op p h2d st.T st.isNilpotent_T Um Um hUm hUm hθ hηl
  have hdiag := diag_matOp_slotBlocks p hp h2d st.T Um
  have hSB : ‖matOp p (slotBlocks h2d st.T Um Um)‖ ≤ 5 - (1 / 2) ^ m := by
    rw [← norm_matOp_reindex p finProdFinEquiv, ← hdiag]
    refine (S1.norm_diag_le _ _ _).trans
      (max_le st.norm_T_le (max_le (hVle.trans ?_) st.norm_T_le))
    have : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hT'le : ‖matOp p (reindex finProdFinEquiv finProdFinEquiv S)‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    rw [norm_matOp_reindex, hpow1]
    have h1 := norm_sub_norm_le (matOp p S) (matOp p (slotBlocks h2d st.T Um Um))
    linarith
  have hinc : ‖matOp p (reindex finProdFinEquiv finProdFinEquiv S) - S1.diag tA V tA‖ ≤ θ := by
    rw [htA, hdiag, ← matOp_sub, ← reindex_sub, norm_matOp_reindex, matOp_sub]
    exact hSinc
  have hlift : ∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
      ‖aeval (matOp p (reindex finProdFinEquiv finProdFinEquiv S)) k -
        S1.diag (aeval (matOp p st.T) f) 0 (aeval (matOp p st.T) g)‖ ≤
        ηl * (‖aeval (matOp p st.T) f‖ + ‖aeval (matOp p st.T) g‖) := by
    intro f g hf hg
    obtain ⟨k, hk0, hk⟩ := hSlift f g hf hg
    refine ⟨k, hk0, ?_⟩
    simp only [aeval_matOp]
    rw [aeval_reindex, diag_matOp_zero, ← matOp_sub, ← reindex_sub, norm_matOp_reindex,
      matOp_sub]
    exact hk
  /- The moments of the coupled operator. -/
  have hmom' : ∀ n : ℕ, ∑ k ∈ Finset.range n, invRad (m + 1) ^ (k + 1) *
      ‖f' ((Ring.inverse (1 + matOp p (reindex finProdFinEquiv finProdFinEquiv S)) ^ (k + 1))
        x')‖ ≤ invBud (m + 1) := by
    intro n
    obtain ⟨-, hpert⟩ := hξprop (1 + matOp p (reindex finProdFinEquiv finProdFinEquiv S)) A₀
      hA₀u hpowA₀ (by rw [hA₀def, add_sub_add_left_eq_sub]; exact hinc.trans (hθdef ▸
        min_le_right _ _))
    set u := 1 + matOp p (reindex finProdFinEquiv finProdFinEquiv S)
    have hterm : ∀ k, s ^ (k + 1) * ‖f' ((Ring.inverse u ^ (k + 1)) x')‖ ≤
        s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + matOp p Um) ^ (k + 1)) e₀)‖ +
          F * (s ^ (k + 1) * ‖Ring.inverse u ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖) := by
      intro k
      have hsplit : f' ((Ring.inverse u ^ (k + 1)) x') = f' ((Ring.inverse A₀ ^ (k + 1)) x') +
          f' ((Ring.inverse u ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)) x') := by
        rw [← map_add, sub_apply, add_sub_cancel]
      have hdiff : ‖f' ((Ring.inverse u ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)) x')‖ ≤
          F * ‖Ring.inverse u ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖ := by
        refine (f'.le_opNorm _).trans ?_
        rw [hFdef, mul_assoc, mul_comm ‖x'‖]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      rw [hsplit, hmomId, hadef]
      have hs' : 0 ≤ s ^ (k + 1) := by positivity
      calc _ ≤ s ^ (k + 1) * (‖st.f ((Ring.inverse (1 + tA) ^ (k + 1)) st.x) +
            g ((Ring.inverse (1 + matOp p Um) ^ (k + 1)) e₀)‖ +
            F * ‖Ring.inverse u ^ (k + 1) - Ring.inverse A₀ ^ (k + 1)‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hs'
        _ = _ := by ring
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hmomc n
    have h2 := hpert n
    have h3 : F * (invBud (m + 1) / 2 / (F + 1)) ≤ invBud (m + 1) / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have := invBud_pos (m + 1)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 hF
    linarith
  /- 5. The new target family. -/
  obtain ⟨Mbd, hMbd, hintro⟩ := S1.exists_intro_bound
    (matOp p (reindex finProdFinEquiv finProdFinEquiv S)) (reach_slotCh p hp h2d hSreach)
    (ε := (1 / 2) ^ m / 4) (by positivity)
  let nx : InvStage p (m + 1) :=
    { d := 4 * L
      T := reindex finProdFinEquiv finProdFinEquiv S
      isNilpotent_T := isNilpotent_reindex finProdFinEquiv hScyc.1
      norm_T_le := hT'le
      rmin := min st.rmin r
      rmin_pos := lt_min st.rmin_pos hr
      rmin_le_one := (min_le_left _ _).trans st.rmin_le_one
      etaFac := min st.etaFac ((1 / 2) ^ m / (6 * Mbd + 1))
      etaFac_pos := lt_min st.etaFac_pos (div_pos hhalf (by linarith))
      etaFac_le_one := (min_le_left _ _).trans st.etaFac_le_one
      Mmax := max st.Mmax Mbd
      Mmax_nonneg := le_max_of_le_left st.Mmax_nonneg
      θreq := θreq'
      θreq_pos := hθreq'
      x := x'
      f := f'
      f_x := hfx'
      norm_f_le := hf'le
      mom := hmom' }
  exact ⟨{
    nx := nx
    ch := slotCh h2d
    V := V
    θ := θ
    ηl := ηl
    r := r
    B := B
    Mbd := Mbd
    roots := exists_notMem_range_slotCh h2d (by omega)
    norm_V_le := hVle.trans (by norm_num)
    inc := hinc
    θ_le := hθdef ▸ min_le_left _ _
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := hres_V
    eig := heig
    ηl_nonneg := hηl.le
    ηl_le := hηldef.le
    etaFac_le := min_le_left _ _
    etaFac_le_Mbd := min_le_right _ _
    lift := hlift
    Mbd_nonneg := hMbd
    intro := hintro
    Mmax_le := le_max_left _ _
    Mbd_le_Mmax := le_max_right _ _
    θreq_le := hθreq_le
    poly := hpoly
    mod := hmod
    f_J := hfJ
    x_sub := hxsub }⟩

end TransitiveOperators
