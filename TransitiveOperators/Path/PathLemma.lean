module

public import TransitiveOperators.Basic.PolyLip
public import TransitiveOperators.Path.Chain

/-!
# The finite path lemma (§6) and its net consequence

Section 6 of the manuscript. Let `J` be the forward shift on a list of length `L`, `v` a long flat
unit vector and `f` a long flat unit functional supported away from the first entry, so that
`Jv ≈ v` and `J*f ≈ f`. With `W = I - (e₁ - v) ⊗ (e₁* - f)` (an involution) the nilpotent
`C = W J W` is close to `C̃ = 1 ⊕ D₀`. For a chain `0 = λ₀, λ₁, …, λₙ` with steps
`|λⱼ - λⱼ₋₁| ≤ ρ/100`, the nilpotent
`B = Σⱼ (λⱼ - λⱼ₋₁) P^{⊗(j-1)} ⊗ C ⊗ I^{⊗(n-j)}`
on the `ℓ^p` space of the grid `{1, …, L}ⁿ` is close to a block diagonal `B'` whose blocks are
`λⱼ I + E` with `‖E‖ ≤ ρ/4`, one of them the scalar `λₙ`. Taylor's formula with Cauchy's
estimate bounds polynomials on the blocks, and Neumann series bound the resolvents.

For a compact connected `K ∋ 0`, every point is reached from `0` by such chains inside `K`;
summing the matrices of the chains ending at the points of a finite net of `K` gives the
statement used by the construction of §7 (`exists_pathNilpotent`): arbitrarily large nilpotents
`U` with approximate eigenvalues filling `K`, polynomials bounded by twice their supremum near `K`,
and resolvents bounded off `K`.

Formalization: the grid matrix `B` is built recursively, one tensor factor per step of the chain
(`IsModel.step` in `Path/Chain.lean`, with the one-list model of `Path/ListModel.lean`); the
chains ending at the points of a net are summed blockwise (`IsModel.sum`), padded by a zero block
to reach dimension `L₀`, and reindexed by `Fin L`. The estimates are those of
`Path/Model.lean`, with blocks of width `ε = ρ/4` and the Lipschitz bound of `Basic/PolyLip.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- For `deg f < D` and `C ≥ 1`, `lipConst f C ≤ D C^D Σ_j |a_j|`. -/
theorem lipConst_le_of_natDegree_lt (f : ℂ[X]) {C : ℝ} (hC : 1 ≤ C) {D : ℕ}
    (hD : f.natDegree < D) : lipConst f C ≤ D * C ^ D * ∑ i ∈ f.support, ‖f.coeff i‖ := by
  rw [lipConst, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjD : j < D := (le_natDegree_of_mem_supp j hj).trans_lt hD
  have h1 : (j : ℝ) ≤ D := by exact_mod_cast hjD.le
  have h2 : C ^ (j - 1) ≤ C ^ D := pow_le_pow_right₀ hC (by omega)
  have h3 : 0 ≤ C ^ (j - 1) := pow_nonneg (zero_le_one.trans hC) _
  calc (j : ℝ) * ‖f.coeff j‖ * C ^ (j - 1) ≤ D * ‖f.coeff j‖ * C ^ D :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 h3 (by positivity)
    _ = D * C ^ D * ‖f.coeff j‖ := by ring

/-- **The finite path lemma, net form.** For a compact connected `K ∋ 0`, a net width `κ`, a
neighbourhood width `ρ`, an error `η`, a family of polynomials of degree `< D` with coefficient
sum `≤ A`, and a dimension `L₀`, there is a nilpotent `U` on some `ℓ^p(Fin L)`, `L ≥ L₀`, with
`‖U‖ ≤ R + ρ + η` for every bound `R` of `K`, approximate eigenvalues `κ + η`-close to every
point of `K`, `‖f(U)‖ ≤ 2 sup_{K_ρ} |f| + η` on the family, and `‖(w - U)⁻¹‖ ≤ 2/h` whenever
`dist(w, K) ≥ h ≥ ρ` and `h > 4η`. -/
theorem exists_pathNilpotent {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {κ ρ η : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hη : 0 < η) (D : ℕ)
    (A : ℝ) (L₀ : ℕ) :
    ∃ (L : ℕ) (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)), L₀ ≤ L ∧ IsNilpotent U ∧
      (∀ R : ℝ, (∀ z ∈ K, ‖z‖ ≤ R) → ‖U‖ ≤ R + ρ + η) ∧
      (∀ μ ∈ K, ∃ e : FinLp p (Fin L), ‖e‖ = 1 ∧ ‖U e - μ • e‖ ≤ κ + η) ∧
      (∀ f : ℂ[X], f.natDegree < D → (∑ i ∈ f.support, ‖f.coeff i‖) ≤ A → ∀ s : ℝ,
        (∀ z, Metric.infDist z K ≤ ρ → ‖f.eval z‖ ≤ s) → ‖aeval U f‖ ≤ 2 * s + η) ∧
      (∀ h : ℝ, ∀ w : ℂ, ρ ≤ h → 4 * η < h → h ≤ Metric.infDist w K →
        IsUnit (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U) ∧
          ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) w - U)‖ ≤ 2 / h) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans (hR₀ 0 h0)
  have hε : (0 : ℝ) < ρ / 4 := by positivity
  -- the radius `C₁` of the Lipschitz bound, and the accuracy `δ` of the model
  obtain ⟨C₁, hC₁1, hC₁⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ R₀ + ρ / 4 + 1 ≤ C₁ := ⟨_, by linarith, le_rfl⟩
  have hDC : (0 : ℝ) ≤ D * C₁ ^ D := mul_nonneg (Nat.cast_nonneg D) (pow_nonneg (by linarith) D)
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ D * C₁ ^ D * max A 0 ≤ Λ :=
    ⟨D * C₁ ^ D * max A 0 + 1, add_pos_of_nonneg_of_pos (mul_nonneg hDC (le_max_right A 0))
      one_pos, by linarith⟩
  obtain ⟨δ, hδ0, hδ1, hδη, hΛδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η ∧ Λ * δ ≤ η := by
    refine ⟨min 1 (min η (η / Λ)), lt_min one_pos (lt_min hη (div_pos hη hΛ0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc Λ * min 1 (min η (η / Λ)) ≤ Λ * (η / Λ) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hΛ0.le
      _ = η := mul_div_cancel₀ η hΛ0.ne'
  -- a finite `κ`-net of `K`
  obtain ⟨T, hTK, hTfin, hcover⟩ := hK.finite_cover_balls hκ
  -- a model of size `≥ L₀` with an eigencolumn at every point of a finite subset of `K`
  have hnet : ∀ S : Finset ℂ, (∀ μ ∈ S, μ ∈ K) → ∃ (ι : Type) (_ : Fintype ι)
      (_ : DecidableEq ι) (M M' : Matrix ι ι ℂ) (β : Type) (π : ι → β) (lam : β → ℂ),
      IsModel p K (ρ / 4) δ M M' π lam ∧ (∀ μ ∈ S, ∃ o, ∀ i, M' i o = if i = o then μ else 0) ∧
        L₀ ≤ Fintype.card ι := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Fin L₀, inferInstance, inferInstance, 0, 0, Unit, fun _ => (), fun _ => 0,
        isModel_zero hε.le hδ0.le h0 _, by simp, by simp⟩
    | insert a S _ ih =>
      intro hS
      obtain ⟨ι, _, _, M, M', β, π, lam, hM, heig, hcard⟩ :=
        ih fun μ hμ => hS μ (Finset.mem_insert_of_mem hμ)
      obtain ⟨ι₂, _, _, M₂, M₂', β₂, π₂, lam₂, o, hM₂, halone, hval, -⟩ :=
        isChainEnd_of_mem (p := p) hKc.isPreconnected h0 hε (hS a (Finset.mem_insert_self a S))
          δ hδ0
      refine ⟨ι ⊕ ι₂, inferInstance, inferInstance, _, _, β ⊕ β₂, _, _, hM.sum hM₂, ?_, ?_⟩
      · intro μ hμ
        rcases Finset.mem_insert.1 hμ with rfl | hμ
        · refine ⟨Sum.inr o, ?_⟩
          rintro (i | i)
          · simp
          · simp [col_eq_of_alone hM₂.diag halone hval]
        · obtain ⟨o', ho'⟩ := heig μ hμ
          refine ⟨Sum.inl o', ?_⟩
          rintro (i | i)
          · simp [ho']
          · simp
      · rw [Fintype.card_sum]
        omega
  obtain ⟨ι, _, _, M, M', β, π, lam, hM, heig, hcard⟩ :=
    hnet hTfin.toFinset fun μ hμ => hTK ((Set.Finite.mem_toFinset hTfin).1 hμ)
  -- transfer to `Fin L`
  have hU := hM.reindex (Fintype.equivFin ι)
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, lpOp p (Matrix.reindex e e M), hcard, hU.nil.map (lpOp p), ?_, ?_, ?_,
    ?_⟩
  · -- the norm
    intro R hR
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 h0)
    have := hU.norm_le hR (by linarith)
    linarith
  · -- approximate eigenvalues: the nearest point of the net
    intro μ hμ
    obtain ⟨t, htT, hμt⟩ : ∃ t ∈ T, μ ∈ Metric.ball t κ := by
      simpa using hcover hμ
    obtain ⟨o, ho⟩ := heig t ((Set.Finite.mem_toFinset hTfin).2 htT)
    have ho' : ∀ i, Matrix.reindex e e M' i (e o) = if i = e o then t else 0 := by
      intro i
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, ho]
      simp only [Equiv.symm_apply_eq]
    refine ⟨PiLp.single p (e o) 1, by rw [PiLp.norm_single, norm_one], ?_⟩
    have h1 := hU.norm_lpOp_single_sub_le ho'
    have h2 : ‖(t - μ) • (PiLp.single p (e o) 1 : FinLp p (Fin (Fintype.card ι)))‖ = ‖t - μ‖ := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    rw [Metric.mem_ball, dist_eq_norm] at hμt
    calc _ = ‖(lpOp p (Matrix.reindex e e M) (PiLp.single p (e o) 1) -
            t • PiLp.single p (e o) 1) + (t - μ) • PiLp.single p (e o) 1‖ := by
          congr 1
          rw [sub_smul]
          abel
      _ ≤ δ + ‖t - μ‖ := (norm_add_le _ _).trans (by rw [h2]; linarith)
      _ ≤ κ + η := by
          rw [norm_sub_rev]
          linarith
  · -- polynomials: Cauchy's estimate on the model, and the Lipschitz bound
    intro f hfD hfA s hs
    have hs0 : 0 ≤ s :=
      (norm_nonneg _).trans (hs 0 (by rw [Metric.infDist_zero_of_mem h0]; exact hρ.le))
    have hpoly := hU.norm_aeval_model_le hε f hs0 fun z hz => hs z (by linarith)
    have hnU : ‖lpOp p (Matrix.reindex e e M)‖ ≤ C₁ :=
      (hU.norm_le hR₀ (by linarith)).trans (by linarith)
    have hnU' : ‖lpOp p (Matrix.reindex e e M')‖ ≤ C₁ :=
      (hU.norm_model_le hR₀ (by linarith)).trans (by linarith)
    have hdiff : ‖lpOp p (Matrix.reindex e e M) - lpOp p (Matrix.reindex e e M')‖ ≤ δ := by
      rw [← map_sub]
      exact hU.err
    have hL : lipConst f C₁ ≤ Λ :=
      (lipConst_le_of_natDegree_lt f hC₁1 hfD).trans
        ((mul_le_mul_of_nonneg_left (hfA.trans (le_max_left _ _)) hDC).trans hΛ)
    have hlip := norm_aeval_sub_aeval_le f hnU hnU'
    calc ‖aeval (lpOp p (Matrix.reindex e e M)) f‖
        ≤ ‖aeval (lpOp p (Matrix.reindex e e M')) f‖ +
          ‖aeval (lpOp p (Matrix.reindex e e M)) f - aeval (lpOp p (Matrix.reindex e e M')) f‖ :=
          norm_le_insert' _ _
      _ ≤ 4 / 3 * s + Λ * δ :=
          add_le_add hpoly (hlip.trans (mul_le_mul hL hdiff (norm_nonneg _) hΛ0.le))
      _ ≤ 2 * s + η := by linarith
  · -- resolvents
    intro h w hρh hηh hw
    exact hU.resolvent (by linarith) (by linarith) hw

end TransitiveOperators
