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
of a restriction is at most the new one.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace TransitiveOperators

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
