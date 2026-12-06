module

public import TransitiveOperators.Polynomial.Twist

/-!
# The square problem on a record (§12, Theorem `square`)

Section 12 of the manuscript ("Conclusion of Theorem square"). A record for `K = {0}` whose levels
carry an isometric involution `G m` anticommuting with `t m` (a twist by `-1` in the sense of
`Twist.lean`, with `G (m + 1) = diag (G m) (Gmid m) (G m)`) gives, on any Hilbert space containing
the tower densely, a transitive quasinilpotent `T` exchanging the two eigenspaces of the extended
involution `Ĝ`:

* `Ĝ` is an isometry with `Ĝ ^ 2 = 1` (both pass to the extension), hence a self-adjoint unitary,
  so `M = ker (Ĝ - 1)` and `Mᗮ = ker (Ĝ + 1)` (`exists_orthogonal_pair_of_anticomm`);
* `Ĝ T = -T Ĝ` (`TwistData.mul_T`), so `T` maps `M` into `Mᗮ` and back;
* `M ∋ ι v ≠ 0` and `Mᗮ ∋ ι (t v) ≠ 0`; and `T ^ 2` is not transitive
  (`TwistData.not_isTransitive_aeval_expand` with `ℓ = 2`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal InnerProductSpace

namespace TransitiveOperators

/-- An isometric involution `G` anticommuting with `T` splits a Hilbert space into its two
eigenspaces; they are orthogonal complements of each other and `T` exchanges them. -/
theorem exists_orthogonal_pair_of_anticomm {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] {G T : X →L[ℂ] X} (hG : ∀ x, ‖G x‖ = ‖x‖) (hGG : G * G = 1)
    (hGT : G * T = -(T * G)) {x y : X} (hx : G x = x) (hx0 : x ≠ 0) (hy : G y = -y)
    (hy0 : y ≠ 0) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
      (∀ x ∈ M, T x ∈ Mᗮ) ∧ ∀ x ∈ Mᗮ, T x ∈ M := by
  let Gi : X →ₗᵢ[ℂ] X := { toLinearMap := (G : X →ₗ[ℂ] X), norm_map' := hG }
  have hinner : ∀ a b, ⟪G a, G b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => Gi.inner_map_map a b
  have hGG' : ∀ a, G (G a) = a := fun a => by
    rw [← mul_apply_eq_comp, hGG, one_apply_eq_self]
  have hGT' : ∀ a, G (T a) = -T (G a) := fun a => by
    rw [← mul_apply_eq_comp, hGT, neg_apply,
      mul_apply_eq_comp]
  let M : Submodule ℂ X := LinearMap.ker ((G - 1 : X →L[ℂ] X) : X →ₗ[ℂ] X)
  have hmemM : ∀ a, a ∈ M ↔ G a = a := fun a => by
    simp [M, sub_eq_zero]
  have hmemMo : ∀ a, a ∈ Mᗮ ↔ G a = -a := by
    intro a
    constructor
    · intro ha
      have hw : a + G a ∈ M := by
        rw [hmemM, map_add, hGG', add_comm]
      have h1 : ⟪a + G a, a⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hw ha
      have h2 : ⟪a + G a, G a⟫_ℂ = 0 := by
        rw [← hinner, (hmemM _).1 hw, hGG']
        exact h1
      have h3 : ⟪a + G a, a + G a⟫_ℂ = 0 := by
        rw [inner_add_right, h1, h2, add_zero]
      have h4 : a + G a = 0 := inner_self_eq_zero.1 h3
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h4
    · intro ha
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h1 : ⟪u, a⟫_ℂ = ⟪G u, G a⟫_ℂ := (hinner u a).symm
      rw [(hmemM u).1 hu, ha, inner_neg_right] at h1
      have h2 : (2 : ℂ) * ⟪u, a⟫_ℂ = 0 := by linear_combination h1
      simpa using h2
  refine ⟨M, ContinuousLinearMap.isClosed_ker (G - 1), ?_, ?_, ?_, ?_⟩
  · exact fun h => hx0 ((Submodule.eq_bot_iff _).1 h x ((hmemM x).2 hx))
  · exact fun h => hy0 ((Submodule.eq_bot_iff _).1 h y ((hmemMo y).2 hy))
  · intro a ha
    rw [hmemMo, hGT', (hmemM a).1 ha]
  · intro a ha
    rw [hmemM, hGT', (hmemMo a).1 ha, map_neg, neg_neg]

/-- The data of the square construction on a record: a twist by `-1` that is an isometric
involution at every level from `m₀` on. -/
structure SquareData {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K) extends TwistData 𝔯 (-1) where
  norm_U_apply : ∀ m, m₀ ≤ m → ∀ x, ‖U m x‖ = ‖x‖
  U_mul_U : ∀ m, m₀ ≤ m → U m * U m = 1

namespace SquareData

variable {p : ℝ≥0∞} {K : Set ℂ} {𝔯 : SpecRecord p K} (𝔰 : SquareData 𝔯)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔯.J X}

/-- The extension of an isometric family is an isometry. -/
theorem norm_ext_apply {Û : X →L[ℂ] X} (hÛ : 𝔈.ExtendsOp 𝔰.m₀ 𝔰.U Û) (x : X) :
    ‖Û x‖ = ‖x‖ := by
  refine 𝔈.forall_of_forall_ι (N := 𝔰.m₀) (P := fun a => ‖Û a‖ = ‖a‖)
    (isClosed_eq (continuous_norm.comp Û.continuous) continuous_norm) (fun m hm y => ?_) x
  change ‖Û (𝔈.ι m y)‖ = ‖𝔈.ι m y‖
  rw [hÛ m hm, LinearIsometry.norm_map, LinearIsometry.norm_map, 𝔰.norm_U_apply m hm]

/-- The extension of an involutive family is an involution. -/
theorem ext_mul_ext {Û : X →L[ℂ] X} (hÛ : 𝔈.ExtendsOp 𝔰.m₀ 𝔰.U Û) : Û * Û = 1 :=
  TowerEmbedding.ExtendsOp.unique 𝔈 (TowerEmbedding.ExtendsOp.mul 𝔈 hÛ hÛ)
    (TowerEmbedding.ExtendsOp.congr 𝔈 (TowerEmbedding.extendsOp_one 𝔈 𝔰.m₀)
      fun m hm => 𝔰.U_mul_U m hm)

end SquareData

/-- **The square problem on a record.** A record for `K = {0}` with square data, and a dense
embedding of its tower in a Hilbert space `X`, give a transitive quasinilpotent `T` on `X`
exchanging two nonzero orthogonal complements; in particular `T ^ 2` is not transitive. -/
theorem SquareData.exists_square {p : ℝ≥0∞} {𝔯 : SpecRecord p {0}} (𝔰 : SquareData 𝔯)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (𝔈 : TowerEmbedding 𝔯.J X) :
    ∃ T : X →L[ℂ] X, spectrum ℂ T = {0} ∧ IsTransitive T ∧ ¬ IsTransitive (T ^ 2) ∧
      ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ Mᗮ ≠ ⊥ ∧
        (∀ x ∈ M, T x ∈ Mᗮ) ∧ ∀ x ∈ Mᗮ, T x ∈ M := by
  obtain ⟨R, hR⟩ := 𝔯.exists_ref 𝔈
  obtain ⟨T, hT⟩ := 𝔯.exists_tendsto_R hR
  obtain ⟨Û, hÛ⟩ := 𝔰.toTwistData.exists_extendsOp 𝔈
  have hσ : spectrum ℂ T = {0} :=
    (𝔯.spectrum_subset hR hT isCompact_singleton (Set.singleton_nonempty 0)).antisymm
      (𝔯.subset_spectrum hR hT)
  have hUT : Û * T = -(T * Û) := by
    rw [𝔰.toTwistData.mul_T hR hÛ hT, neg_one_smul]
  have hv0 : 𝔰.v ≠ 0 := fun h => 𝔰.t_v (by rw [h, map_zero])
  have htv : 𝔰.U 𝔰.m₀ (𝔯.t 𝔰.m₀ 𝔰.v) = -(𝔯.t 𝔰.m₀ 𝔰.v) := by
    rw [← mul_apply_eq_comp, 𝔰.comm 𝔰.m₀ le_rfl, smul_apply,
      mul_apply_eq_comp, 𝔰.U_v, neg_one_smul]
  have hι0 : ∀ {m : ℕ} {z : 𝔯.E m}, z ≠ 0 → 𝔈.ι m z ≠ 0 := fun hz h =>
    hz ((𝔈.ι _).injective (h.trans (map_zero _).symm))
  obtain ⟨M, hM, hM0, hMo0, hTM, hTMo⟩ := exists_orthogonal_pair_of_anticomm
    (𝔰.norm_ext_apply hÛ) (𝔰.ext_mul_ext hÛ) hUT (x := 𝔈.ι 𝔰.m₀ 𝔰.v)
    (by rw [hÛ 𝔰.m₀ le_rfl, 𝔰.U_v]) (hι0 hv0) (y := 𝔈.ι 𝔰.m₀ (𝔯.t 𝔰.m₀ 𝔰.v))
    (by rw [hÛ 𝔰.m₀ le_rfl, htv, map_neg]) (hι0 𝔰.t_v)
  have hsq : ¬ IsTransitive (T ^ 2) := by
    have h := 𝔰.toTwistData.not_isTransitive_aeval_expand hR hÛ hT (ℓ := 2) (by norm_num)
      (by norm_num) Polynomial.X
    rwa [expand_X, map_pow, aeval_X] at h
  exact ⟨T, hσ, 𝔯.isTransitive hR hT, hsq, M, hM, hM0, hMo0, hTM, hTMo⟩

end TransitiveOperators
