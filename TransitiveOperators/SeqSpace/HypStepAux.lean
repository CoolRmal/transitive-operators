module

public import TransitiveOperators.SeqSpace.ConstructionStep
public import TransitiveOperators.SeqSpace.HypLemmas

/-!
# A step and its enlargement by new middle coordinates

The relations of `exists_seqPowCoordStep` between the step `S` on `ℓ^p(Fin d')` and its
enlargement `S''` on `ℓ^p(Fin n)` (the head and the last slot of `z` are those of its
restriction `zeroExt p z`, and vectors with zero middle are the same in both) carry over to the
maps of the recursion that only read the head and the last slot and write vectors with zero
middle: `diag A 0 B`, `dmap F`, `Jlin` and the new terms `stepH`. With `G'' = G' ⊕ 1`
(`IsExtOne`) the auxiliary norm of an extension by zero is the old one, and the auxiliary norm
of a restriction is at most the new one; the increment, (ispseq-rec) and (ispseq-diff) then
transfer from a step to its enlargement.

`exists_seqStepNumbers` collects the numbers of a step (steps 1–3 of `exists_seqStepOut`
without the middle block), with the radius capped by a given number.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- **The numbers of a step of the sequence-space recursion** (steps 1–3 of
`exists_seqStepOut` without the middle block): the resolvent bound `B` in both norms, the
radius `r ≤ rcap` with `r B < 1`, the requests of the next stage, and the modified
representatives of the multipliers on the test ball of level `m`. -/
theorem exists_seqStepNumbers (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : Set ℂ} (hK : IsCompact K)
    (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) {m : ℕ} (st : SeqStage p m) {rcap : ℝ}
    (hrcap : 0 < rcap) :
    ∃ (B r ρreq' ηreq' : ℝ) (Dreq' : ℕ) (Areq' : ℝ),
      (∀ w ∈ resolventZone K m,
        IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) ∧
          ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T)‖ ≤
            B ∧
          ∀ z, ‖st.G (Ring.inverse
            (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) z)‖ ≤
            B * ‖st.G z‖) ∧
      2 * ((m : ℝ) + 1) ≤ B ∧ 0 < r ∧ r ≤ rcap ∧ r * B < 1 ∧
      0 < ρreq' ∧ ρreq' ≤ st.ρreq ∧ 0 < ηreq' ∧ ηreq' ≤ st.ηreq ∧
      st.Dreq ≤ Dreq' ∧ st.Areq ≤ Areq' ∧
      ∀ (N : Fin (m + 1)) (z : FinLp p (Fin st.d)), ‖z‖ ≤ (m : ℝ) + 1 →
        ∃ (n : ℕ) (a : Fin n → ℂ) (q : Fin n → ℂ[X]) (δ : ℝ),
          aeval st.T (∑ i, a i • q i) = st.P N z ∧
          lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
          (∑ i, ‖a i‖) * (2 * δ + ηreq') ≤ 1 ∧
          ∀ i, (q i).coeff 0 = 0 ∧ (q i).natDegree < Dreq' ∧ coeffSum (q i) ≤ Areq' ∧
            ∀ w, Metric.infDist w K ≤ ρreq' → ‖(q i).eval w‖ ≤ δ := by
  classical
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  /- The resolvent bound. -/
  obtain ⟨B, hB2, hres_t⟩ := exists_resolventBound h0 st.G st.isNilpotent_T m
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB2
  /- The modified representatives and the radius `r`, capped by `rcap`. -/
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
  obtain ⟨N₀, C, hC, hfam⟩ := exists_modFamily_uniform hK h0 hK1 st.T st.isNilpotent_T
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = C * Pmax := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ mul_nonneg hC hPmax0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (4 * (A + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ by positivity
  obtain ⟨ρ', q, hρ', hq0, hqK, hrep⟩ := hfam δ hδ
  obtain ⟨Λc, hΛcdef⟩ : ∃ x : ℝ, x = ∑ i, lipConst (q i) (5 + 1) := ⟨_, rfl⟩
  have hΛc : 0 ≤ Λc := hΛcdef ▸ Finset.sum_nonneg fun i _ => lipConst_nonneg _ (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ,
      r = min (min ((1 / 2) ^ m / 2 / (A * Λc + 1)) (1 / (2 * B))) rcap := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min (by positivity) (by positivity)) hrcap
  have hr_le : r ≤ rcap := by
    rw [hrdef]
    exact min_le_right _ _
  have hrB : r * B < 1 := by
    have h1 : r ≤ 1 / (2 * B) := by
      rw [hrdef]
      exact (min_le_left _ _).trans (min_le_right _ _)
    calc r * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right h1 hBpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hrlip : ∀ a : Fin N₀ → ℂ, (∑ i, ‖a i‖) ≤ A →
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 := by
    intro a ha
    have h1 : lipConst (∑ i, a i • q i) (5 + 1) ≤ A * Λc := by
      refine (lipConst_sum_smul_le Finset.univ a q (by norm_num)).trans ?_
      calc ∑ i, ‖a i‖ * lipConst (q i) (5 + 1) ≤ ∑ i, ‖a i‖ * Λc := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [hΛcdef]
            exact Finset.single_le_sum (f := fun j => lipConst (q j) (5 + 1))
              (fun j _ => lipConst_nonneg _ (by norm_num)) (Finset.mem_univ i)
        _ = (∑ i, ‖a i‖) * Λc := by rw [Finset.sum_mul]
        _ ≤ A * Λc := mul_le_mul_of_nonneg_right ha hΛc
    have h2 : r ≤ (1 / 2) ^ m / 2 / (A * Λc + 1) := by
      rw [hrdef]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hAΛ : 0 ≤ A * Λc := mul_nonneg hA hΛc
    calc lipConst (∑ i, a i • q i) (5 + 1) * r
        ≤ A * Λc * ((1 / 2) ^ m / 2 / (A * Λc + 1)) := mul_le_mul h1 h2 hr.le hAΛ
      _ ≤ (1 / 2) ^ m / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  /- The requests of the next stage, including the new family. -/
  obtain ⟨ρreq', hρreq'def⟩ : ∃ x : ℝ, x = min st.ρreq ρ' := ⟨_, rfl⟩
  obtain ⟨ηreq', hηreq'def⟩ : ∃ x : ℝ, x = min st.ηreq (1 / (2 * (A + 1))) := ⟨_, rfl⟩
  obtain ⟨Dreq', hDreq'def⟩ : ∃ x : ℕ, x = max st.Dreq (∑ i, ((q i).natDegree + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨Areq', hAreq'def⟩ : ∃ x : ℝ, x = max st.Areq (∑ i, coeffSum (q i)) := ⟨_, rfl⟩
  refine ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hr_le, hrB,
    hρreq'def ▸ lt_min st.ρreq_pos hρ', hρreq'def ▸ min_le_left _ _,
    hηreq'def ▸ lt_min st.ηreq_pos (by positivity), hηreq'def ▸ min_le_left _ _,
    hDreq'def ▸ le_max_left _ _, hAreq'def ▸ le_max_left _ _, fun N z hz => ?_⟩
  obtain ⟨f, hf0, hfz⟩ := (st.P_field N).mem z
  obtain ⟨a, ha, haeval⟩ := hrep f hf0
  have hfM : ‖aeval st.T f‖ ≤ Pmax := by
    rw [← hfz]
    exact hPmax N z hz
  have haA : (∑ i, ‖a i‖) ≤ A := ha.trans (hAdef ▸ mul_le_mul_of_nonneg_left hfM hC)
  refine ⟨N₀, a, q, δ, haeval.trans hfz.symm, hrlip a haA, ?_, fun i => ⟨hq0 i, ?_, ?_,
    fun w hw => hqK i w (hw.trans (hρreq'def ▸ min_le_right _ _))⟩⟩
  · have hη' : ηreq' ≤ 1 / (2 * (A + 1)) := hηreq'def ▸ min_le_right _ _
    have hηreq' : 0 < ηreq' := hηreq'def ▸ lt_min st.ηreq_pos (by positivity)
    calc (∑ i, ‖a i‖) * (2 * δ + ηreq') ≤ A * (2 * δ + ηreq') :=
          mul_le_mul_of_nonneg_right haA (by positivity)
      _ ≤ A * (2 * δ + 1 / (2 * (A + 1))) := by gcongr
      _ = A / (A + 1) := by rw [hδdef]; field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  · have h1 : (q i).natDegree + 1 ≤ ∑ j, ((q j).natDegree + 1) :=
      Finset.single_le_sum (f := fun j => (q j).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hDreq'def]
    exact lt_of_lt_of_le (Nat.lt_of_succ_le h1) (le_max_right _ _)
  · rw [hAreq'def]
    exact (Finset.single_le_sum (f := fun j => coeffSum (q j))
      (fun j _ => coeffSum_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section enlarge

variable {a w : ℝ} {d k k'' d' n : ℕ} {ny : FinLp p (Fin d) → ℝ} {ny' : FinLp p (Fin d') → ℝ}
  {ny'' : FinLp p (Fin n) → ℝ}
  {S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d')) ny ny'}
  {S'' : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k'')) (FinLp p (Fin n)) ny ny''}

/-- `S''.diag A 0 B = zeroExt ∘ S.diag A 0 B ∘ zeroExt`. -/
theorem SeqStep.diag_zero_enlarge (hfst : ∀ z, S''.fst z = S.fst (zeroExt p z))
    (hlst : ∀ z, S''.lst z = S.lst (zeroExt p z))
    (htri : ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v))
    (A B : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) (z : FinLp p (Fin n)) :
    S''.diag A 0 B z = zeroExt p (S.diag A 0 B (zeroExt p z)) := by
  rw [S''.diag_apply, S.diag_apply, zero_apply, zero_apply, hfst, hlst, htri]

/-- `S''.dmap F = zeroExt ∘ S.dmap F ∘ zeroExt`. -/
theorem SeqStep.dmap_enlarge (hfst : ∀ z, S''.fst z = S.fst (zeroExt p z))
    (hlst : ∀ z, S''.lst z = S.lst (zeroExt p z))
    (htri : ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v))
    (F : FinLp p (Fin d) → FinLp p (Fin d)) (z : FinLp p (Fin n)) :
    S''.dmap F z = zeroExt p (S.dmap F (zeroExt p z)) := by
  rw [SeqStep.dmap, SeqStep.dmap, hfst, hlst, htri]

/-- `S''.Jlin = zeroExt ∘ S.Jlin`. -/
theorem SeqStep.Jlin_enlarge (htri : ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v))
    (x : FinLp p (Fin d)) : S''.Jlin x = zeroExt p (S.Jlin x) := by
  rw [SeqStep.Jlin_apply, SeqStep.Jlin_apply, htri]

end enlarge

/-- `stepH α st S'' N = zeroExt ∘ stepH α st S N ∘ zeroExt`. -/
theorem stepH_enlarge (α : ℕ → ℝ) {m : ℕ} (st : SeqStage p m) {a w : ℝ} {k k'' d' n : ℕ}
    {ny' : FinLp p (Fin d') → ℝ} {ny'' : FinLp p (Fin n) → ℝ}
    {S : SeqStep p a w (FinLp p (Fin st.d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖st.G z‖) ny'}
    {S'' : SeqStep p a w (FinLp p (Fin st.d)) (FinLp p (Fin k'')) (FinLp p (Fin n))
      (fun z => ‖st.G z‖) ny''}
    (hfst : ∀ z, S''.fst z = S.fst (zeroExt p z))
    (htri : ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v)) (N : Fin (m + 1))
    (z : FinLp p (Fin n)) :
    stepH α st S'' N z = zeroExt p (stepH α st S N (zeroExt p z)) := by
  unfold stepH
  split_ifs
  · rw [hfst, htri, map_smul]
  · rw [map_zero]

section extOne

variable {d' n : ℕ} {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}
  {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)}

/-- With `G'' = G' ⊕ 1`, the auxiliary norm of an extension by zero is the old one. -/
theorem IsExtOne.norm_incl (h : IsExtOne G' G'') (hd : d' ≤ n) (y : FinLp p (Fin d')) :
    ‖G'' (zeroExt p y)‖ = ‖G' y‖ := by
  rw [h.incl, norm_zeroExt p hd]

/-- With `G'' = G' ⊕ 1`, the auxiliary norm of a restriction is at most the new one. -/
theorem IsExtOne.norm_proj_le (h : IsExtOne G' G'') (z : FinLp p (Fin n)) :
    ‖G' (zeroExt p z)‖ ≤ ‖G'' z‖ := by
  rw [← h.proj]
  exact norm_zeroExt_le p _

/-- (ispseq-rec) on the enlarged level: a field `Q''` close to `zeroExt ∘ (Q₁ + Q₂) ∘ zeroExt`
on the test ball, where `Q₁`, `Q₂` are close to the targets `F₁`, `F₂` on the test ball. -/
theorem norm_approx_enlarge_le
    {Q₁ Q₂ : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))}
    {F₁ F₂ : FinLp p (Fin d') → FinLp p (Fin d')}
    {Q'' : FinLp p (Fin n) → (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n))} {ρ δ ε₁ ε₂ : ℝ}
    (h₁ : ∀ y, ‖y‖ ≤ ρ → ‖Q₁ y y - F₁ y‖ ≤ ε₁) (h₂ : ∀ y, ‖y‖ ≤ ρ → ‖Q₂ y y - F₂ y‖ ≤ ε₂)
    (htr : ∀ z, ‖z‖ ≤ ρ →
      ‖Q'' z z - zeroExt p ((Q₁ (zeroExt p z) + Q₂ (zeroExt p z)) (zeroExt p z))‖ ≤ δ)
    (z : FinLp p (Fin n)) (hz : ‖z‖ ≤ ρ) :
    ‖Q'' z z - zeroExt p (F₁ (zeroExt p z)) - zeroExt p (F₂ (zeroExt p z))‖ ≤
      δ + (ε₁ + ε₂) := by
  have hy : ‖zeroExt p (b := d') z‖ ≤ ρ := (norm_zeroExt_le p z).trans hz
  have h₀ := htr z hz
  rw [add_apply] at h₀
  have e : Q'' z z - zeroExt p (F₁ (zeroExt p z)) - zeroExt p (F₂ (zeroExt p z)) =
      (Q'' z z - zeroExt p (Q₁ (zeroExt p z) (zeroExt p z) + Q₂ (zeroExt p z) (zeroExt p z))) +
        zeroExt p ((Q₁ (zeroExt p z) (zeroExt p z) - F₁ (zeroExt p z)) +
          (Q₂ (zeroExt p z) (zeroExt p z) - F₂ (zeroExt p z))) := by
    simp only [map_add, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h₀ ((norm_zeroExt_le p _).trans ?_))
  exact (norm_add_le _ _).trans (add_le_add (h₁ _ hy) (h₂ _ hy))

/-- (ispseq-diff) on the enlarged level: the auxiliary differences of a field `Q''` whose
differences are those of `zeroExt ∘ (Q₁ + Q₂) ∘ zeroExt` up to `δ`, where the differences of
`Q₁`, `Q₂` are those of the targets `F₁`, `F₂` up to `ε₁`, `ε₂`. -/
theorem norm_diff_enlarge_le (hext : IsExtOne G' G'') (hdn : d' ≤ n)
    {Q₁ Q₂ : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))}
    {F₁ F₂ : FinLp p (Fin d') → FinLp p (Fin d')}
    {Q'' : FinLp p (Fin n) → (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n))} {δ ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : ∀ y y', ‖G' (Q₁ y y - Q₁ y' y')‖ ≤ ‖G' (F₁ y - F₁ y')‖ + ε₁ * ‖G' (y - y')‖)
    (h₂ : ∀ y y', ‖G' (Q₂ y y - Q₂ y' y')‖ ≤ ‖G' (F₂ y - F₂ y')‖ + ε₂ * ‖G' (y - y')‖)
    (htr : ∀ z z', ‖G'' (Q'' z z - Q'' z' z')‖ ≤
      ‖G' ((Q₁ (zeroExt p z) + Q₂ (zeroExt p z)) (zeroExt p z) -
        (Q₁ (zeroExt p z') + Q₂ (zeroExt p z')) (zeroExt p z'))‖ + δ * ‖G'' (z - z')‖)
    (z z' : FinLp p (Fin n)) :
    ‖G'' (Q'' z z - Q'' z' z')‖ ≤
      ‖G'' (zeroExt p (F₁ (zeroExt p z)) - zeroExt p (F₁ (zeroExt p z')))‖ +
        ‖G'' (zeroExt p (F₂ (zeroExt p z)) - zeroExt p (F₂ (zeroExt p z')))‖ +
          (δ + ε₁ + ε₂) * ‖G'' (z - z')‖ := by
  rw [← map_sub (zeroExt p), ← map_sub (zeroExt p), hext.norm_incl hdn, hext.norm_incl hdn]
  have h₀ := htr z z'
  rw [add_apply, add_apply] at h₀
  have hy : ‖G' (zeroExt p z - zeroExt p z')‖ ≤ ‖G'' (z - z')‖ := by
    rw [← map_sub]
    exact hext.norm_proj_le _
  have e : Q₁ (zeroExt p z) (zeroExt p z) + Q₂ (zeroExt p z) (zeroExt p z) -
      (Q₁ (zeroExt p z') (zeroExt p z') + Q₂ (zeroExt p z') (zeroExt p z')) =
      (Q₁ (zeroExt p z) (zeroExt p z) - Q₁ (zeroExt p z') (zeroExt p z')) +
        (Q₂ (zeroExt p z) (zeroExt p z) - Q₂ (zeroExt p z') (zeroExt p z')) := by
    abel
  rw [e, map_add] at h₀
  have h₃ := (norm_add_le _ _).trans
    (add_le_add (h₁ (zeroExt p z) (zeroExt p z')) (h₂ (zeroExt p z) (zeroExt p z')))
  have h₄ := mul_le_mul_of_nonneg_left hy hε₁
  have h₅ := mul_le_mul_of_nonneg_left hy hε₂
  linarith

end extOne

section increment

variable {a w : ℝ} {d k k'' d' n : ℕ} {ny : FinLp p (Fin d) → ℝ} {ny' : FinLp p (Fin d') → ℝ}
  {ny'' : FinLp p (Fin n) → ℝ}
  {S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d')) ny ny'}
  {S'' : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k'')) (FinLp p (Fin n)) ny ny''}

/-- The increment of the enlarged step: if `T''` is within `η` of `T' ⊕ 0` and `T'` within `θ`
of `S.diag A 0 B`, both in the norm of the level and in the auxiliary norm (`G'' = G' ⊕ 1`),
then `T''` is within `η + θ` of `S''.diag A 0 B` in both norms. -/
theorem SeqStep.sub_diag_enlarge_le {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}
    {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)} (hext : IsExtOne G' G'') (hdn : d' ≤ n)
    (hfst : ∀ z, S''.fst z = S.fst (zeroExt p z)) (hlst : ∀ z, S''.lst z = S.lst (zeroExt p z))
    (htri : ∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v))
    {A B : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)} {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    {T'' : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)} {η θ : ℝ}
    (hinc : ‖T' - S.diag A 0 B‖ ≤ θ)
    (hinc_ny : ∀ y, ‖G' ((T' - S.diag A 0 B) y)‖ ≤ θ * ‖G' y‖)
    (hnear : ∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖)
    (hnear_ny : ∀ z, ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ ≤ η * ‖G'' z‖)
    (z : FinLp p (Fin n)) :
    ‖(T'' - S''.diag A 0 B) z‖ ≤ (η + θ) * ‖z‖ ∧
      ‖G'' ((T'' - S''.diag A 0 B) z)‖ ≤ (η + θ) * ‖G'' z‖ := by
  have hsplit : (T'' - S''.diag A 0 B) z = (T'' z - zeroExt p (T' (zeroExt p z))) +
      zeroExt p ((T' - S.diag A 0 B) (zeroExt p z)) := by
    rw [sub_apply, SeqStep.diag_zero_enlarge hfst hlst htri, sub_apply, map_sub]
    abel
  have hθ : 0 ≤ θ := (norm_nonneg _).trans hinc
  rw [hsplit]
  constructor
  · calc _ ≤ ‖T'' z - zeroExt p (T' (zeroExt p z))‖ +
          ‖zeroExt p ((T' - S.diag A 0 B) (zeroExt p z))‖ := norm_add_le _ _
      _ ≤ η * ‖z‖ + θ * ‖z‖ := by
          refine add_le_add (hnear z) ((norm_zeroExt_le p _).trans ?_)
          refine ((T' - S.diag A 0 B).le_opNorm _).trans ?_
          exact mul_le_mul hinc (norm_zeroExt_le p z) (norm_nonneg _) hθ
      _ = (η + θ) * ‖z‖ := by ring
  · rw [map_add, hext.incl]
    calc _ ≤ ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ +
          ‖zeroExt p (G' ((T' - S.diag A 0 B) (zeroExt p z)))‖ := norm_add_le _ _
      _ ≤ η * ‖G'' z‖ + θ * ‖G'' z‖ := by
          refine add_le_add (hnear_ny z) ?_
          rw [norm_zeroExt p hdn]
          exact (hinc_ny _).trans (mul_le_mul_of_nonneg_left (hext.norm_proj_le z) hθ)
      _ = (η + θ) * ‖G'' z‖ := by ring

end increment

end TransitiveOperators
