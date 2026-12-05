module

public import TransitiveOperators.Spectrum.Lemma7A

/-!
# Modified representatives with a constant chosen before the tolerance

Section 7 of the manuscript ("modified representatives"). For a nilpotent operator `t` on a
finite-dimensional space, with `t ^ N = 0`, every polynomial `f` without constant term acts on `t`
as a combination `∑ a_j t^(j+1)` of the powers `t, …, t^N`, with coefficients bounded by
`C ‖f(t)‖` (a right inverse of `a ↦ ∑ a_j t^(j+1)` on its range is continuous, the range being
finite-dimensional). Lemma 7A replaces each monomial `z^(j+1)` by a polynomial `q_j` with the same
action on `t` and modulus less than `δ` on `K`, hence at most `δ` on a neighbourhood of `K`.

The point of `exists_modFamily_uniform` is the order of the quantifiers: `C` depends only on `t`,
not on `δ`, so a stage of the construction can choose `δ` small against `C`. (The black box
`exists_modFamily` of `StepLemmas.lean` chooses `C` after `δ`, which is too weak for the
recursion.)
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- Points at distance at most `ρ` from a nonempty set lie in its closed `ρ`-thickening. -/
theorem mem_cthickening_of_infDist_le {K : Set ℂ} (hK : K.Nonempty) {z : ℂ} {ρ : ℝ}
    (hz : Metric.infDist z K ≤ ρ) : z ∈ Metric.cthickening ρ K := by
  rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hK)]
  exact ENNReal.ofReal_le_ofReal hz

/-- Finitely many polynomials of modulus less than `δ` on a compact set have modulus at most `δ`
on a neighbourhood of it. -/
theorem exists_forall_infDist_le_norm_eval_le {K : Set ℂ} (hK : IsCompact K)
    (hK₀ : K.Nonempty) {N : ℕ} (q : Fin N → ℂ[X]) {δ : ℝ}
    (hq : ∀ i, ∀ z ∈ K, ‖(q i).eval z‖ < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i z, Metric.infDist z K ≤ ρ → ‖(q i).eval z‖ ≤ δ := by
  have hopen : IsOpen (⋂ i, {z : ℂ | ‖(q i).eval z‖ < δ}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (q i).continuous.norm continuous_const
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open hopen
    fun z hz => Set.mem_iInter.2 fun i => hq i z hz
  exact ⟨ρ, hρ, fun i z hz =>
    (Set.mem_iInter.1 (hsub (mem_cthickening_of_infDist_le hK₀ hz)) i).le⟩

/-- **Modified representatives**, with the constant `C` chosen before the tolerance `δ`. For a
nilpotent `t` there are `N` and `C` such that for every `δ > 0` there are polynomials `q j`
without constant term, of modulus at most `δ` near `K`, such that every polynomial without
constant term acts on `t` as a combination of the `q j` with coefficients of total size at most
`C ‖f(t)‖`. -/
theorem exists_modFamily_uniform {K : Set ℂ} (hK : IsCompact K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (t : E →L[ℂ] E) (ht : IsNilpotent t) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ (ρ : ℝ) (q : Fin N → ℂ[X]), 0 < ρ ∧
      (∀ j, (q j).coeff 0 = 0) ∧ (∀ j z, Metric.infDist z K ≤ ρ → ‖(q j).eval z‖ ≤ δ) ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin N → ℂ, (∑ j, ‖a j‖) ≤ C * ‖aeval t f‖ ∧
        aeval t (∑ j, a j • q j) = aeval t f := by
  obtain ⟨N, hN⟩ := ht
  -- the combinations `a ↦ ∑ a_j t^(j+1)`; they contain every `f(t)` with `f(0) = 0`
  set Ψ := Fintype.linearCombination ℂ fun j : Fin N => t ^ ((j : ℕ) + 1) with hΨ
  have hmem : ∀ f : ℂ[X], f.coeff 0 = 0 → aeval t f ∈ LinearMap.range Ψ := by
    intro f hf
    rw [hΨ, Fintype.range_linearCombination, aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hf, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    rcases le_or_gt n N with hnN | hnN
    · refine Submodule.subset_span ⟨⟨n - 1, by omega⟩, ?_⟩
      change t ^ (n - 1 + 1) = t ^ n
      rw [Nat.sub_add_cancel hn]
    · rw [show n = N + (n - N) by omega, pow_add, hN, zero_mul]
      exact Submodule.zero_mem _
  -- on a complement `W` of the kernel, `Ψ` is injective, hence antilipschitz
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker Ψ)
  have hker : LinearMap.ker (Ψ ∘ₗ W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext (Submodule.disjoint_def.1 hW.disjoint _ hc c.2)
  obtain ⟨Kc, -, hKc⟩ := (Ψ ∘ₗ W.subtype).exists_antilipschitzWith hker
  have hcoef : ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin N → ℂ,
      (∑ j, ‖a j‖) ≤ N * Kc * ‖aeval t f‖ ∧ Ψ a = aeval t f := by
    intro f hf
    obtain ⟨a, ha⟩ := hmem f hf
    have hatop : a ∈ LinearMap.ker Ψ ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.1 hatop
    have hΨc : Ψ c = aeval t f := by
      rw [← ha, map_add, LinearMap.mem_ker.1 hk, zero_add]
    refine ⟨c, ?_, hΨc⟩
    have hle : ‖c‖ ≤ Kc * ‖aeval t f‖ := by
      have := hKc.le_mul_norm (map_zero _) ⟨c, hc⟩
      simpa [hΨc] using this
    calc (∑ j, ‖c j‖) ≤ ∑ _j : Fin N, ‖c‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm c j
      _ = N * ‖c‖ := by simp
      _ ≤ N * (Kc * ‖aeval t f‖) := by gcongr
      _ = N * Kc * ‖aeval t f‖ := by ring
  refine ⟨N, N * Kc, by positivity, fun δ hδ => ?_⟩
  -- Lemma 7A for the monomials `z^(j+1)`
  have h7A : ∀ j : Fin N, ∃ q : ℂ[X], X ^ N ∣ q - X ^ ((j : ℕ) + 1) ∧ q.coeff 0 = 0 ∧
      ∀ z ∈ K, ‖q.eval z‖ < δ := fun j =>
    exists_X_pow_dvd_sub_forall_norm_eval_lt hK hK1 _ (by simp) N hδ
  choose q hqdvd hq0 hqK using h7A
  obtain ⟨ρ, hρ, hqρ⟩ := exists_forall_infDist_le_norm_eval_le hK ⟨0, h0⟩ q hqK
  have hqt : ∀ j : Fin N, aeval t (q j) = t ^ ((j : ℕ) + 1) := by
    intro j
    obtain ⟨g, hg⟩ := hqdvd j
    rw [← sub_eq_zero, ← aeval_X_pow (R := ℂ), ← map_sub, hg, map_mul, map_pow, aeval_X, hN,
      zero_mul]
  refine ⟨ρ, q, hρ, hq0, hqρ, fun f hf => ?_⟩
  obtain ⟨a, ha, hΨa⟩ := hcoef f hf
  refine ⟨a, ha, ?_⟩
  rw [← hΨa]
  change _ = ∑ j, a j • t ^ ((j : ℕ) + 1)
  rw [map_sum]
  simp only [map_smul, hqt]

end TransitiveOperators
