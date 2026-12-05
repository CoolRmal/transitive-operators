module

public import Mathlib

/-!
# Perturbation of semi-Fredholm operators with unequal defect numbers

Proof of Proposition C1(2) of the manuscript. Let `L` have closed range.

* If `ker L` is finite-dimensional and `dim ker L < dim (X / ran L)`, then every operator near
  `L` has closed range different from `X`. (Choose a closed complement `M` of `ker L` and a
  subspace `E` of dimension `dim ker L + 1` meeting `ran L` only in `0`; the map
  `(u, v) ↦ L u + v` on `M × E` is bounded below, and stays so after a small perturbation.)
* If `X / ran L` is finite-dimensional and `dim (X / ran L) < dim ker L`, then every operator
  near `L` has a nonzero kernel. (With a complement `N` of `ran L`, the map `(x, n) ↦ L x + n`
  is onto, so its perturbations stay onto; an onto perturbation of a map whose kernel contains a
  subspace of dimension `k` has a kernel of dimension at least `k`.)

## Implementation notes

In `eventually_isClosed_range_ne_top` the subspace `E` is replaced by `ℂ^(k+1)` mapped to lifts
`e₀, …, e_k` of independent vectors of `Y ⧸ L.range`: the map `(u, c) ↦ L u + ∑ cᵢ eᵢ` on
`M × ℂ^(k+1)` is injective with closed range, hence bounded below by the open mapping theorem.
For `R` near `L` the map `(u, c) ↦ R u + ∑ cᵢ eᵢ` is still bounded below; so `R` is bounded
below on `M`, `R M` is closed, and `R.range = R M + R (ker L)` is closed. If `R` were onto, then
`Y ⧸ R M` would have dimension at most `k` (it is spanned by the image of `ker L`) and at least
`k + 1` (it contains the independent classes of the `eᵢ`).

In `eventually_ker_ne_bot`, with `d = dim (Y ⧸ L.range)`, choose `d + 1` independent vectors
`f_j ∈ ker L`, a closed complement `G` of their span, and lifts `nᵢ` of a basis of `Y ⧸ L.range`.
The map `(g, c) ↦ L g + ∑ cᵢ nᵢ` on `G × ℂ^d` is onto, so by the open mapping theorem and an
iteration (`surjective_of_norm_sub_mul_le`) the same holds for `R` near `L`. Writing
`R f_j = R g_j + ∑ c_{j,i} nᵢ`, a nontrivial relation `∑ a_j c_j = 0` among the `d + 1` vectors
`c_j ∈ ℂ^d` gives the nonzero kernel vector `∑ a_j (f_j - g_j)` of `R`.
-/

@[expose] public section

noncomputable section

open Filter Topology

universe u

namespace TransitiveOperators

section Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Surjectivity survives small perturbations: if every `y` has a preimage under `f` of norm at
most `C * ‖y‖` and `‖g - f‖ * C ≤ 1 / 2`, then `g` is onto. This is the iteration step of the
proof of the open mapping theorem. -/
theorem surjective_of_norm_sub_mul_le [CompleteSpace E] {f g : E →L[ℂ] F} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) (hg : ‖g - f‖ * C ≤ 1 / 2) :
    Function.Surjective g := by
  choose s hs hsC using hf
  let h : F → F := fun y => y - g (s y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := fun y => by
    have : h y = -((g - f) (s y)) := by simp [h, hs]
    calc ‖h y‖ = ‖(g - f) (s y)‖ := by rw [this, norm_neg]
      _ ≤ ‖g - f‖ * ‖s y‖ := (g - f).le_opNorm _
      _ ≤ ‖g - f‖ * (C * ‖y‖) := by gcongr; exact hsC y
      _ = (‖g - f‖ * C) * ‖y‖ := by ring
      _ ≤ 1 / 2 * ‖y‖ := by gcongr
  intro y
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Function.iterate_succ_apply']
      refine (hle _).trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
  let u : ℕ → E := fun n => s (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n => by
    calc ‖u n‖ ≤ C * ‖h^[n] y‖ := hsC _
      _ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ :=
    .of_nonneg_of_le (fun n => norm_nonneg _) ule (summable_geometric_two.mul_right _)
  have su : Summable u := sNu.of_norm
  have gsum : ∀ n : ℕ, g (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Finset.sum_range_succ, map_add, IH, Function.iterate_succ_apply']
      simp only [h, u]
      abel
  have L₁ : Tendsto (fun n => g (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (g (∑' n, u n))) :=
    (g.continuous.tendsto _).comp su.hasSum.tendsto_sum_nat
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul
      tendsto_const_nhds
  simp only [gsum] at L₁
  exact ⟨∑' n, u n, by simpa using tendsto_nhds_unique L₁ L₂⟩

end Perturbation

section Coprod

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- `(u, w) ↦ R u + V w` on `p × W` depends `1`-Lipschitz on `R`. -/
theorem norm_coprod_sub_coprod_le (p : Submodule ℂ X) (V : W →L[ℂ] Y) (R L : X →L[ℂ] Y) :
    ‖(R.comp p.subtypeL).coprod V - (L.comp p.subtypeL).coprod V‖ ≤ ‖R - L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  calc ‖((R.comp p.subtypeL).coprod V - (L.comp p.subtypeL).coprod V) w‖
      = ‖(R - L) (w.1 : X)‖ := by simp
    _ ≤ ‖R - L‖ * ‖(w.1 : X)‖ := (R - L).le_opNorm _
    _ ≤ ‖R - L‖ * ‖w‖ := by gcongr; exact norm_fst_le w

end Coprod

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem eventually_isClosed_range_ne_top {L : X →L[ℂ] Y} (hL : IsClosed (L.range : Set Y))
    (hker : FiniteDimensional ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y)))
    (hlt : Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y)) < Module.rank ℂ (Y ⧸ L.range)) :
    ∀ᶠ R : X →L[ℂ] Y in 𝓝 L, IsClosed (R.range : Set Y) ∧ R.range ≠ ⊤ := by
  set N : Submodule ℂ X := LinearMap.ker (L : X →ₗ[ℂ] Y)
  set k := Module.finrank ℂ N
  have hrankN : Module.rank ℂ N = k := (Module.finrank_eq_rank ℂ N).symm
  -- `k + 1` independent vectors in the cokernel, lifted to `Y`
  obtain ⟨v, hv⟩ : ∃ v : Fin (k + 1) → Y ⧸ L.range, LinearIndependent ℂ v := by
    apply exists_linearIndependent_of_le_rank
    rw [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff, ← hrankN]
    exact hlt
  choose e he using fun i => Submodule.Quotient.mk_surjective L.range (v i)
  -- a closed complement `M` of the kernel
  obtain ⟨M, hMclosed, hNM⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional N).exists_isClosed_isCompl
  have : CompleteSpace M := hMclosed.completeSpace_coe
  have hMcofg : M.CoFG := (Module.Finite.iff_fg.mp hker).cofg_of_isCompl hNM
  have hsplit : ∀ x : X, ∃ n ∈ N, ∃ m ∈ M, n + m = x := fun x =>
    Submodule.mem_sup.mp (hNM.codisjoint.eq_top.symm ▸ Submodule.mem_top)
  -- the maps `(m, c) ↦ R m + ∑ cᵢ eᵢ`
  let E : (Fin (k + 1) → ℂ) →L[ℂ] Y :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ e)
  have hE : ∀ c, E c = ∑ i, c i • e i := fun c => rfl
  let Φ : (X →L[ℂ] Y) → (M × (Fin (k + 1) → ℂ) →L[ℂ] Y) := fun R =>
    (R.comp M.subtypeL).coprod E
  have hΦ : ∀ R w, Φ R w = R (w.1 : X) + E w.2 := fun R w => rfl
  have hEc : ∀ c, E c ∈ L.range → c = 0 := by
    intro c hc
    have h1 : ∑ i, c i • v i = 0 := by
      have h0 : L.range.mkQ (E c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hc
      rw [hE, map_sum] at h0
      simpa only [map_smul, Submodule.mkQ_apply, he] using h0
    funext i
    exact Fintype.linearIndependent_iff.mp hv c h1 i
  -- `Φ L` is injective with closed range
  have hinj : Function.Injective (Φ L) := by
    rw [← (Φ L).coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨m, c⟩ h
    change L (m : X) + E c = 0 at h
    have hc : c = 0 := hEc c ⟨-(m : X), by
      change L (-(m : X)) = E c
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact h⟩
    subst hc
    have hLm : (m : X) ∈ N := by
      change L (m : X) = 0
      simpa using h
    have hm0 : (m : X) = 0 := (Submodule.disjoint_def.mp hNM.disjoint) _ hLm m.2
    ext <;> simp [hm0]
  have hrange : Set.range (Φ L) =
      ((L.range ⊔ LinearMap.range (E : (Fin (k + 1) → ℂ) →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_sup, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨m, c⟩, rfl⟩
      exact ⟨L m, ⟨m, rfl⟩, E c, ⟨c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      obtain ⟨n, hn, m, hm, rfl⟩ := hsplit x
      refine ⟨(⟨m, hm⟩, c), ?_⟩
      have hn' : L n = 0 := hn
      rw [hΦ]
      simp [hn']
  have hclosed : IsClosed (Set.range (Φ L)) := by
    rw [hrange]
    exact Submodule.isClosed_sup_finiteDimensional _ _ hL
  obtain ⟨K, hK⟩ := (Φ L).antilipschitz_of_injective_of_isClosed_range hinj hclosed
  have hKpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds L (inv_pos.mpr hKpos)] with R hR
  rw [Metric.mem_ball, dist_eq_norm] at hR
  -- `Φ R` is still bounded below
  have hbound : ∀ w, ‖w‖ ≤ 2 * K * ‖Φ R w‖ := by
    intro w
    have h1 : ‖w‖ ≤ K * ‖Φ L w‖ := ZeroHomClass.bound_of_antilipschitz (Φ L) hK w
    have h2 : ‖Φ L w‖ ≤ ‖Φ R w‖ + ‖R - L‖ * ‖w‖ := by
      have : Φ L w = Φ R w - (Φ R - Φ L) w := by simp
      calc ‖Φ L w‖ = ‖Φ R w - (Φ R - Φ L) w‖ := by rw [this]
        _ ≤ ‖Φ R w‖ + ‖(Φ R - Φ L) w‖ := norm_sub_le _ _
        _ ≤ ‖Φ R w‖ + ‖R - L‖ * ‖w‖ := by
          gcongr
          exact ((Φ R - Φ L).le_opNorm w).trans
            (by gcongr; exact norm_coprod_sub_coprod_le M E R L)
    have h3 : (K : ℝ) * ‖R - L‖ ≤ 1 / 2 := by
      have hK1 : (0 : ℝ) < K + 1 := by positivity
      calc (K : ℝ) * ‖R - L‖ ≤ (K + 1) * ‖R - L‖ := by gcongr; linarith
        _ ≤ (K + 1) * (2 * ((K : ℝ) + 1))⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp
    have h4 : ‖w‖ ≤ K * ‖Φ R w‖ + 1 / 2 * ‖w‖ :=
      calc ‖w‖ ≤ K * ‖Φ L w‖ := h1
        _ ≤ K * (‖Φ R w‖ + ‖R - L‖ * ‖w‖) := by gcongr
        _ = K * ‖Φ R w‖ + (K * ‖R - L‖) * ‖w‖ := by ring
        _ ≤ K * ‖Φ R w‖ + 1 / 2 * ‖w‖ := by gcongr
    linarith
  -- `R` is bounded below on `M`, so `R M` is closed and so is the range of `R`
  have hRM : AntilipschitzWith (2 * K) (R.comp M.subtypeL) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun m => ?_
    calc ‖m‖ ≤ ‖((m, 0) : M × (Fin (k + 1) → ℂ))‖ := norm_fst_le (m, (0 : Fin (k + 1) → ℂ))
      _ ≤ 2 * K * ‖Φ R (m, 0)‖ := hbound _
      _ = ((2 * K : NNReal) : ℝ) * ‖(R.comp M.subtypeL) m‖ := by simp [hΦ]
  have hclosedM : IsClosed (M.map (R : X →ₗ[ℂ] Y) : Set Y) := by
    have := hRM.isClosed_range (R.comp M.subtypeL).uniformContinuous
    convert this using 1
    ext y
    simp
  refine ⟨LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient hclosedM, ?_⟩
  -- dimension count: `Y / R M` contains a copy of `ℂ^(k+1)` and is spanned by `R N`
  intro htop
  set P : Submodule ℂ Y := M.map (R : X →ₗ[ℂ] Y)
  have h1 : Cardinal.lift.{u} (Module.rank ℂ (Fin (k + 1) → ℂ)) ≤
      Cardinal.lift.{0} (Module.rank ℂ (Y ⧸ P)) := by
    refine LinearMap.lift_rank_le_of_injective (P.mkQ ∘ₗ (E : (Fin (k + 1) → ℂ) →ₗ[ℂ] Y)) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨m, hm, hmc⟩ := hc
    have h0 : Φ R (-⟨m, hm⟩, c) = 0 := by
      rw [hΦ]
      change R (-m) + E c = 0
      have hmc' : R m = E c := hmc
      rw [map_neg, ← hmc']
      simp
    have := hbound (-⟨m, hm⟩, c)
    rw [h0, norm_zero, mul_zero] at this
    have h00 : ((-⟨m, hm⟩, c) : M × (Fin (k + 1) → ℂ)) = 0 := norm_le_zero_iff.mp this
    exact (Prod.ext_iff.mp h00).2
  have h2 : Module.rank ℂ (Y ⧸ P) ≤ Module.rank ℂ N := by
    refine LinearMap.rank_le_of_surjective ((P.mkQ ∘ₗ (R : X →ₗ[ℂ] Y)).domRestrict N) ?_
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P q
    have hy : y ∈ R.range := htop ▸ Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨n, hn, m, hm, rfl⟩ := hsplit x
    refine ⟨⟨n, hn⟩, ?_⟩
    simp only [LinearMap.domRestrict_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have : (R : X →ₗ[ℂ] Y) n - (R : X →ₗ[ℂ] Y) (n + m) = (R : X →ₗ[ℂ] Y) (-m) := by
      rw [map_add, map_neg]
      abel
    rw [this]
    exact Submodule.mem_map_of_mem (M.neg_mem hm)
  rw [rank_fin_fun, Cardinal.lift_natCast, Cardinal.lift_uzero] at h1
  have := h1.trans h2
  rw [hrankN] at this
  norm_cast at this
  omega

-- The closedness of the range is not needed: the argument only uses that `Y ⧸ L.range` is
-- finite-dimensional.
set_option linter.unusedVariables false in
theorem eventually_ker_ne_bot {L : X →L[ℂ] Y} (hL : IsClosed (L.range : Set Y))
    (hcoker : FiniteDimensional ℂ (Y ⧸ L.range))
    (hlt : Module.rank ℂ (Y ⧸ L.range) < Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] Y))) :
    ∀ᶠ R : X →L[ℂ] Y in 𝓝 L, LinearMap.ker (R : X →ₗ[ℂ] Y) ≠ ⊥ := by
  set d := Module.finrank ℂ (Y ⧸ L.range)
  have hrank : Module.rank ℂ (Y ⧸ L.range) = d := (Module.finrank_eq_rank ℂ _).symm
  -- a basis of the cokernel, lifted to `Y`
  let b := Module.finBasis ℂ (Y ⧸ L.range)
  choose n hn using fun i => Submodule.Quotient.mk_surjective L.range (b i)
  -- `d + 1` independent vectors in the kernel
  obtain ⟨f, hf⟩ : ∃ f : Fin (d + 1) → LinearMap.ker (L : X →ₗ[ℂ] Y), LinearIndependent ℂ f := by
    apply exists_linearIndependent_of_le_rank
    rw [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff, ← hrank]
    exact hlt
  let f' : Fin (d + 1) → X := fun j => (f j : X)
  have hf' : LinearIndependent ℂ f' := hf.map' _ (Submodule.ker_subtype _)
  set F : Submodule ℂ X := Submodule.span ℂ (Set.range f')
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range f')
  have hFker : F ≤ LinearMap.ker (L : X →ₗ[ℂ] Y) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => (f j).2)
  -- a closed complement `G` of `F`
  obtain ⟨G, hGclosed, hFG⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional F).exists_isClosed_isCompl
  have : CompleteSpace G := hGclosed.completeSpace_coe
  -- the maps `(g, c) ↦ R g + ∑ cᵢ nᵢ`
  let Nm : (Fin d → ℂ) →L[ℂ] Y := LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ n)
  have hNm : ∀ c, Nm c = ∑ i, c i • n i := fun c => rfl
  let Ψ : (X →L[ℂ] Y) → (G × (Fin d → ℂ) →L[ℂ] Y) := fun R => (R.comp G.subtypeL).coprod Nm
  have hΨ : ∀ R w, Ψ R w = R (w.1 : X) + Nm w.2 := fun R w => rfl
  -- `Ψ L` is onto
  have hsurj : Function.Surjective (Ψ L) := by
    intro y
    set c : Fin d → ℂ := fun i => b.repr (L.range.mkQ y) i with hc
    have hy : y - Nm c ∈ L.range := by
      have h0 : L.range.mkQ (y - Nm c) = 0 := by
        rw [map_sub, hNm, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hn, hc]
        rw [b.sum_repr, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨x, hx⟩ := hy
    obtain ⟨u, hu, g, hg, rfl⟩ :=
      Submodule.mem_sup.mp (hFG.codisjoint.eq_top.symm ▸ Submodule.mem_top : x ∈ F ⊔ G)
    refine ⟨(⟨g, hg⟩, c), ?_⟩
    have hLu : L u = 0 := hFker hu
    have hx' : L u + L g = y - Nm c := by rw [← map_add]; exact hx
    rw [hΨ]
    change L g + Nm c = y
    rw [hLu, zero_add] at hx'
    rw [hx', sub_add_cancel]
  obtain ⟨C, hC, hCpre⟩ := ContinuousLinearMap.exists_preimage_norm_le (Ψ L) hsurj
  filter_upwards [Metric.ball_mem_nhds L (show (0 : ℝ) < (2 * C)⁻¹ by positivity)] with R hR
  rw [Metric.mem_ball, dist_eq_norm] at hR
  -- `Ψ R` is still onto
  have hsurjR : Function.Surjective (Ψ R) := by
    refine surjective_of_norm_sub_mul_le hC.le hCpre ?_
    calc ‖Ψ R - Ψ L‖ * C ≤ ‖R - L‖ * C := by
          gcongr
          exact norm_coprod_sub_coprod_le G Nm R L
      _ ≤ (2 * C)⁻¹ * C := by gcongr
      _ = 1 / 2 := by field_simp
  -- correct each `f' j` inside `G` modulo the span of the `nᵢ`
  choose w hw using fun j => hsurjR (R (f' j))
  have hdep : ¬ LinearIndependent ℂ (fun j => (w j).2) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨a, ha, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  intro hbot
  have hRw : ∀ j, R (f' j - ((w j).1 : X)) = Nm (w j).2 := by
    intro j
    have := hw j
    rw [hΨ] at this
    rw [map_sub, ← this]
    abel
  have hx : R (∑ j, a j • (f' j - ((w j).1 : X))) = 0 := by
    calc R (∑ j, a j • (f' j - ((w j).1 : X))) = ∑ j, a j • R (f' j - ((w j).1 : X)) := by
          rw [map_sum]
          simp only [map_smul]
      _ = ∑ j, a j • Nm (w j).2 := by simp only [hRw]
      _ = Nm (∑ j, a j • (w j).2) := by
          rw [map_sum]
          simp only [map_smul]
      _ = 0 := by rw [ha, map_zero]
  have hx0 : ∑ j, a j • (f' j - ((w j).1 : X)) = 0 := by
    have hmem : ∑ j, a j • (f' j - ((w j).1 : X)) ∈ LinearMap.ker (R : X →ₗ[ℂ] Y) := hx
    rw [hbot] at hmem
    exact hmem
  have h1 : ∑ j, a j • f' j = ∑ j, a j • ((w j).1 : X) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa [smul_sub] using hx0
  have hFmem : ∑ j, a j • f' j ∈ F :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hGmem : ∑ j, a j • ((w j).1 : X) ∈ G :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w j).1.2
  have h0 : ∑ j, a j • f' j = 0 :=
    (Submodule.disjoint_def.mp hFG.disjoint) _ hFmem (h1 ▸ hGmem)
  exact hj₀ (Fintype.linearIndependent_iff.mp hf' a h0 j₀)

end TransitiveOperators
