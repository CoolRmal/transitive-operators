module

public import TransitiveOperators.Tower.Extend

/-!
# The witnesses of §8 and their limit

Section 8 of the manuscript, "The inverse moments survive". Along a tower `(E, J)` with
nilpotents `t m` on the levels, an `InvData J t` consists of vectors `x m` and functionals `f m`
with

* `f m (x m) = 1`, `f (m + 1) ∘ J m = f m`, `‖f m‖ ≤ 5`, `‖x (m + 1) - J m (x m)‖ ≤ 2 (1/2)^m`;
* the inverse moments of the unipotents `A m = 1 + t m` decay:
  `|f m (A m^{-(k+1)} x m)| ≤ 2^(k+1) · 4 · (1/4)^m`.

**Deviation from the draft.** The draft uses contractive retractions `π m : X → E m` and the
functionals `Φ m = π m^* f m`, which converge in norm. Here the old part of `f (m + 1)` is chosen
as `f m ∘ ρ` with a contractive retraction `ρ` of the step that kills the middle, so that the
functionals are *exactly* compatible, `f (m + 1) ∘ J m = f m`; a bounded compatible family has
one extension `Φ ∈ X*` with `Φ ∘ ι m = f m` (`TowerEmbedding.exists_extendsFun`). No retraction
of `X` is needed.

`InvData.exists_certificate`: if `R m ι m = ι m t m`, `R m → T₀` and `1 + T₀` is invertible, then
`x = lim ι m (x m)` and `Φ` satisfy `Φ x = 1` and `Φ ((1 + T₀)^{-(k+1)} x) = 0` for all `k`
(for each fixed `k`, `(1 + R m)^{-(k+1)} → (1 + T₀)^{-(k+1)}` by continuity of inversion, and
`(1 + R m)^{-(k+1)} ι m = ι m (1 + t m)^{-(k+1)}`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]

namespace TowerEmbedding

variable {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (𝔈 : TowerEmbedding J X)

theorem apply_Jpow_of_compat {f : ∀ m, E m →L[ℂ] ℂ} (hf : ∀ m y, f (m + 1) (J m y) = f m y)
    (m K : ℕ) (y : E m) : f (m + K) (Jpow J m K y) = f m y := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change f (m + K + 1) (J (m + K) (Jpow J m K y)) = f m y
    rw [hf, ih]

/-- The value of a compatible family of functionals at a point of the levels does not depend on
the level. -/
theorem apply_eq_of_ι_eq {f : ∀ m, E m →L[ℂ] ℂ} (hf : ∀ m y, f (m + 1) (J m y) = f m y)
    {m m' : ℕ} {y : E m} {y' : E m'} (h : 𝔈.ι m y = 𝔈.ι m' y') : f m y = f m' y' := by
  wlog hmm' : m ≤ m' generalizing m m'
  · exact (this h.symm (le_of_not_ge hmm')).symm
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  obtain rfl : y' = Jpow J m K y :=
    (𝔈.ι (m + K)).injective (h.symm.trans (𝔈.ι_Jpow m K y).symm)
  rw [apply_Jpow_of_compat hf]

/-- **Extension of compatible functionals.** A compatible family of functionals of norm at most
`C` extends to one continuous functional on `X`. -/
theorem exists_extendsFun [CompleteSpace X] {f : ∀ m, E m →L[ℂ] ℂ}
    (hf : ∀ m y, f (m + 1) (J m y) = f m y) {C : ℝ} (hC : ∀ m, ‖f m‖ ≤ C) :
    ∃ Φ : X →L[ℂ] ℂ, ∀ m y, Φ (𝔈.ι m y) = f m y := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set D : Set X := ⋃ m, Set.range (𝔈.ι m)
  have hrep (s : D) : ∃ m, ∃ y, 𝔈.ι m y = s := by
    obtain ⟨n, -, y, -, hy, -⟩ := 𝔈.exists_common_level 0 s.2 s.2
    exact ⟨n, y, hy⟩
  choose lv vec hvec using hrep
  let g : D → ℂ := fun s => f (lv s) (vec s)
  have hg (s : D) {m : ℕ} {y : E m} (hy : 𝔈.ι m y = s) : g s = f m y :=
    𝔈.apply_eq_of_ι_eq hf ((hvec s).trans hy.symm)
  have hgL : LipschitzWith ⟨C, hC0⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    obtain ⟨n, -, y, z, hy, hz⟩ := 𝔈.exists_common_level 0 s.2 t.2
    rw [hg s hy, hg t hz, Subtype.dist_eq, ← hy, ← hz, LinearIsometry.dist_map, dist_eq_norm,
      dist_eq_norm, ← map_sub]
    exact ((f n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hd : DenseRange ((↑) : D → X) := 𝔈.dense.denseRange_subtypeVal
  have hui : IsUniformInducing ((↑) : D → X) := isUniformInducing_val D
  set F := (hui.isDenseInducing hd).extend g
  have hF : UniformContinuous F := uniformContinuous_uniformly_extend hui hd hgL.uniformContinuous
  have hFg (s : D) : F s = g s := uniformly_extend_of_ind hui hd hgL.uniformContinuous s
  have hFι : ∀ m y, F (𝔈.ι m y) = f m y := fun m y => by
    have hy : 𝔈.ι m y ∈ D := Set.mem_iUnion.2 ⟨m, y, rfl⟩
    exact (hFg ⟨_, hy⟩).trans (hg ⟨_, hy⟩ rfl)
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    refine 𝔈.forall₂_of_forall_ι (N := 0) (isClosed_eq (hF.continuous.comp (continuous_fst.add
      continuous_snd)) ((hF.continuous.comp continuous_fst).add
        (hF.continuous.comp continuous_snd))) fun m _ y z => ?_
    rw [← map_add, hFι, hFι, hFι, map_add]
  have hsmul : ∀ (c : ℂ) a, F (c • a) = c • F a := fun c => by
    refine 𝔈.forall_of_forall_ι (N := 0) (isClosed_eq (hF.continuous.comp
      (continuous_const_smul c)) (hF.continuous.const_smul c)) fun m _ y => ?_
    rw [← map_smul, hFι, hFι, map_smul]
  exact ⟨{ toFun := F, map_add' := hadd, map_smul' := hsmul, cont := hF.continuous }, hFι⟩

end TowerEmbedding

/-- The witnesses of §8 along a tower with nilpotents `t m` (see the module docstring). -/
structure InvData (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) (t : ∀ m, E m →L[ℂ] E m) where
  /-- the vectors -/
  x : ∀ m, E m
  /-- the functionals -/
  f : ∀ m, E m →L[ℂ] ℂ
  f_x : ∀ m, f m (x m) = 1
  f_J : ∀ m y, f (m + 1) (J m y) = f m y
  norm_f_le : ∀ m, ‖f m‖ ≤ 5
  norm_x_sub_le : ∀ m, ‖x (m + 1) - J m (x m)‖ ≤ 2 * (1 / 2) ^ m
  isUnit : ∀ m, IsUnit (1 + t m)
  mom : ∀ m k, ‖f m ((Ring.inverse (1 + t m) ^ (k + 1)) (x m))‖ ≤
    2 ^ (k + 1) * 4 * (1 / 4) ^ m

namespace InvData

variable {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {t : ∀ m, E m →L[ℂ] E m} (𝔇 : InvData J t)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝔈 : TowerEmbedding J X)

/-- An operator intertwining `ι` with a unit intertwines the inverse powers. -/
theorem inverse_pow_apply_ι {m : ℕ} {A : E m →L[ℂ] E m} {B : X →L[ℂ] X} (hA : IsUnit A)
    (hB : IsUnit B) (h : ∀ y, B (𝔈.ι m y) = 𝔈.ι m (A y)) (k : ℕ) (y : E m) :
    (Ring.inverse B ^ k) (𝔈.ι m y) = 𝔈.ι m ((Ring.inverse A ^ k) y) := by
  have h1 : ∀ z, Ring.inverse B (𝔈.ι m z) = 𝔈.ι m (Ring.inverse A z) := by
    intro z
    have key : B (𝔈.ι m (Ring.inverse A z)) = 𝔈.ι m z := by
      rw [h, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA,
        one_apply_eq_self]
    rw [← key, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hB,
      one_apply_eq_self]
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, h1, ih, pow_succ, mul_apply_eq_comp]

include 𝔇 in
/-- **The inverse moments survive** (see the module docstring). -/
theorem exists_certificate [CompleteSpace X] {R : ℕ → X →L[ℂ] X}
    (hR : ∀ m y, R m (𝔈.ι m y) = 𝔈.ι m (t m y)) {T₀ : X →L[ℂ] X}
    (hT : Tendsto R atTop (𝓝 T₀)) (hu : IsUnit (1 + T₀)) :
    ∃ (x : X) (Φ : X →L[ℂ] ℂ), Φ x = 1 ∧ ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0 := by
  obtain ⟨Φ, hΦ⟩ := 𝔈.exists_extendsFun 𝔇.f_J 𝔇.norm_f_le
  -- the vectors converge
  have hcauchy : CauchySeq fun m => 𝔈.ι m (𝔇.x m) := by
    refine cauchySeq_of_le_geometric_two (C := 4) fun m => ?_
    rw [dist_comm, dist_eq_norm, ← 𝔈.ι_J m (𝔇.x m), ← map_sub, LinearIsometry.norm_map]
    refine (𝔇.norm_x_sub_le m).trans (le_of_eq ?_)
    rw [one_div, inv_pow]
    field_simp
    ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, Φ, ?_, fun k => ?_⟩
  · have h1 : Tendsto (fun m => Φ (𝔈.ι m (𝔇.x m))) atTop (𝓝 (Φ x)) :=
      (Φ.continuous.tendsto x).comp hx
    have h2 : (fun m => Φ (𝔈.ι m (𝔇.x m))) = fun _ => (1 : ℂ) := by
      funext m
      rw [hΦ, 𝔇.f_x]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- the inverse powers converge
  obtain ⟨u, hu'⟩ := hu
  have hRu : Tendsto (fun m => 1 + R m) atTop (𝓝 (1 + T₀)) := tendsto_const_nhds.add hT
  have hinv : Tendsto (fun m => Ring.inverse (1 + R m) ^ (k + 1)) atTop
      (𝓝 (Ring.inverse (1 + T₀) ^ (k + 1))) := by
    have h := (NormedRing.inverse_continuousAt u).tendsto
    rw [hu'] at h
    exact (h.comp hRu).pow (k + 1)
  have hev : ∀ᶠ m in atTop, IsUnit (1 + R m) :=
    hRu (Units.isOpen.mem_nhds ⟨u, hu'⟩)
  have happ : Tendsto (fun m => (Ring.inverse (1 + R m) ^ (k + 1)) (𝔈.ι m (𝔇.x m))) atTop
      (𝓝 ((Ring.inverse (1 + T₀) ^ (k + 1)) x)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hinv.prodMk_nhds hx)
  have h1 : Tendsto (fun m => Φ ((Ring.inverse (1 + R m) ^ (k + 1)) (𝔈.ι m (𝔇.x m)))) atTop
      (𝓝 (Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x))) := (Φ.continuous.tendsto _).comp happ
  have h2 : Tendsto (fun m => Φ ((Ring.inverse (1 + R m) ^ (k + 1)) (𝔈.ι m (𝔇.x m)))) atTop
      (𝓝 0) := by
    have hbound : Tendsto (fun m : ℕ => (2 : ℝ) ^ (k + 1) * 4 * (1 / 4) ^ m) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)
      simpa using this.const_mul ((2 : ℝ) ^ (k + 1) * 4)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hev] with m hm
    have hcomm : ∀ y, (1 + R m) (𝔈.ι m y) = 𝔈.ι m ((1 + t m) y) := fun y => by
      simp [hR, map_add]
    rw [inverse_pow_apply_ι 𝔈 (𝔇.isUnit m) hm hcomm, hΦ]
    exact 𝔇.mom m k
  exact tendsto_nhds_unique h1 h2

end InvData

end TransitiveOperators
