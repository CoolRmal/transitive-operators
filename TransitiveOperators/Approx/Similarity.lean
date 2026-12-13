module

public import TransitiveOperators.Statement

/-!
# Similarity orbits: conjugation, transport and triangular extraction

Let `X` be a complex normed space and `S(T) = {V T V⁻¹ : V invertible}` the similarity orbit of
an operator `T` (`similarityOrbit`). This file collects the elementary facts about `S(T)` and its
norm closure used in the approximation arguments of Herrero's universality theorem.

* **Conjugation.** `S(V T V⁻¹) = S(T)` for every unit `V`; conjugation by a unit is continuous,
  hence it maps `closure S(T)` into itself.
* **Transitivity of orbit closures (E2').** If `A ∈ closure S(T)`, then
  `closure S(A) ⊆ closure S(T)`.
* **Triangular extraction (E2).** If `p` is an idempotent with `(1 - p) T p = 0`, i.e. `ran p` is
  invariant under `T`, then for `s ≠ 0` the similarity `V_s = s p + (1 - p)` gives
  `V_s T V_s⁻¹ = p T p + (1 - p) T (1 - p) + s • p T (1 - p)`; letting `s → 0`,
  `p T p + (1 - p) T (1 - p) ∈ closure S(T)`. On a Hilbert space this applies to the orthogonal
  projection `P` onto a closed invariant subspace.
* **Transport.** A linear isometric equivalence `e : H ≃ₗᵢ[ℂ] H'` of Hilbert spaces induces the
  `⋆`-algebra isomorphism `e.conjStarAlgEquiv : T ↦ e ∘ T ∘ e⁻¹` (Mathlib). It preserves products,
  powers, adjoints (`map_mul`, `map_pow`, `map_star`), norms, compactness, spectra and orthogonal
  projections, and it maps `S(T)` and `closure S(T)` onto the orbit of the conjugate and its
  closure.

## Main statements

* `similarityOrbit_units_conj`, `units_conj_mem_closure_similarityOrbit_iff`.
* `closure_similarityOrbit_subset` (E2'), `mem_closure_similarityOrbit_trans`.
* `add_smul_mem_similarityOrbit_of_isIdempotentElem`,
  `mem_closure_similarityOrbit_of_isIdempotentElem`,
  `starProjection_mul_mul_add_mem_closure_similarityOrbit` (E2).
* `norm_conjStarAlgEquiv`, `image_conjStarAlgEquiv_closure`, `spectrum_conjStarAlgEquiv`,
  `isCompactOperator_conjStarAlgEquiv_iff`, `conjStarAlgEquiv_starProjection`,
  `image_conjStarAlgEquiv_similarityOrbit`, `image_conjStarAlgEquiv_closure_similarityOrbit`,
  `conjStarAlgEquiv_mem_closure_similarityOrbit_iff`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

section Orbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem mem_similarityOrbit_iff {T A : X →L[ℂ] X} :
    A ∈ similarityOrbit T ↔ ∃ V : (X →L[ℂ] X)ˣ, (V : X →L[ℂ] X) * T * (↑V⁻¹ : X →L[ℂ] X) = A :=
  Iff.rfl

theorem units_conj_mem_similarityOrbit (V : (X →L[ℂ] X)ˣ) (T : X →L[ℂ] X) :
    (V : X →L[ℂ] X) * T * (↑V⁻¹ : X →L[ℂ] X) ∈ similarityOrbit T :=
  ⟨V, rfl⟩

theorem self_mem_similarityOrbit (T : X →L[ℂ] X) : T ∈ similarityOrbit T :=
  ⟨1, by simp⟩

/-- Similar operators have the same similarity orbit. -/
theorem similarityOrbit_units_conj (V : (X →L[ℂ] X)ˣ) (T : X →L[ℂ] X) :
    similarityOrbit ((V : X →L[ℂ] X) * T * (↑V⁻¹ : X →L[ℂ] X)) = similarityOrbit T := by
  ext A
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W * V, by simp [mul_assoc]⟩
  · rintro ⟨W, rfl⟩
    exact ⟨W * V⁻¹, by simp [mul_assoc]⟩

theorem similarityOrbit_eq_of_mem {T A : X →L[ℂ] X} (hA : A ∈ similarityOrbit T) :
    similarityOrbit A = similarityOrbit T := by
  obtain ⟨V, rfl⟩ := hA
  exact similarityOrbit_units_conj V T

theorem mem_similarityOrbit_comm {T A : X →L[ℂ] X} :
    A ∈ similarityOrbit T ↔ T ∈ similarityOrbit A :=
  ⟨fun h => similarityOrbit_eq_of_mem h ▸ self_mem_similarityOrbit T,
    fun h => similarityOrbit_eq_of_mem h ▸ self_mem_similarityOrbit A⟩

theorem continuous_units_conj (V : (X →L[ℂ] X)ˣ) :
    Continuous fun B : X →L[ℂ] X => (V : X →L[ℂ] X) * B * (↑V⁻¹ : X →L[ℂ] X) :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- Conjugation by a unit maps the closure of a similarity orbit into itself. -/
theorem units_conj_mem_closure_similarityOrbit {T A : X →L[ℂ] X} (V : (X →L[ℂ] X)ˣ)
    (hA : A ∈ closure (similarityOrbit T)) :
    (V : X →L[ℂ] X) * A * (↑V⁻¹ : X →L[ℂ] X) ∈ closure (similarityOrbit T) :=
  map_mem_closure (f := fun B : X →L[ℂ] X => (V : X →L[ℂ] X) * B * (↑V⁻¹ : X →L[ℂ] X))
    (continuous_units_conj V) hA fun B hB => by
    rw [← similarityOrbit_eq_of_mem hB]
    exact units_conj_mem_similarityOrbit V B

theorem units_conj_mem_closure_similarityOrbit_iff {T A : X →L[ℂ] X} (V : (X →L[ℂ] X)ˣ) :
    (V : X →L[ℂ] X) * A * (↑V⁻¹ : X →L[ℂ] X) ∈ closure (similarityOrbit T) ↔
      A ∈ closure (similarityOrbit T) := by
  refine ⟨fun h => ?_, units_conj_mem_closure_similarityOrbit V⟩
  have h' := units_conj_mem_closure_similarityOrbit V⁻¹ h
  simpa [mul_assoc] using h'

/-- If `A` is a norm limit of operators similar to `T`, so is every operator similar to `A`. -/
theorem similarityOrbit_subset_closure_similarityOrbit {T A : X →L[ℂ] X}
    (hA : A ∈ closure (similarityOrbit T)) : similarityOrbit A ⊆ closure (similarityOrbit T) := by
  rintro _ ⟨V, rfl⟩
  exact units_conj_mem_closure_similarityOrbit V hA

/-- **E2'.** If `A` is a norm limit of operators similar to `T`, then so is every norm limit of
operators similar to `A`. -/
theorem closure_similarityOrbit_subset {T A : X →L[ℂ] X}
    (hA : A ∈ closure (similarityOrbit T)) :
    closure (similarityOrbit A) ⊆ closure (similarityOrbit T) :=
  closure_minimal (similarityOrbit_subset_closure_similarityOrbit hA) isClosed_closure

theorem mem_closure_similarityOrbit_trans {T A B : X →L[ℂ] X}
    (hA : A ∈ closure (similarityOrbit T)) (hB : B ∈ closure (similarityOrbit A)) :
    B ∈ closure (similarityOrbit T) :=
  closure_similarityOrbit_subset hA hB

theorem closure_similarityOrbit_units_conj (V : (X →L[ℂ] X)ˣ) (T : X →L[ℂ] X) :
    closure (similarityOrbit ((V : X →L[ℂ] X) * T * (↑V⁻¹ : X →L[ℂ] X))) =
      closure (similarityOrbit T) := by
  rw [similarityOrbit_units_conj]

theorem self_mem_closure_similarityOrbit (T : X →L[ℂ] X) : T ∈ closure (similarityOrbit T) :=
  subset_closure (self_mem_similarityOrbit T)

end Orbit

section Extraction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For an idempotent `p` whose range is invariant under `T` and `s ≠ 0`, conjugation by
`s p + (1 - p)` (with inverse `s⁻¹ p + (1 - p)`) turns `T` into
`p T p + (1 - p) T (1 - p) + s • p T (1 - p)`. -/
theorem add_smul_mem_similarityOrbit_of_isIdempotentElem {p T : X →L[ℂ] X}
    (hp : IsIdempotentElem p) (hT : (1 - p) * T * p = 0) {s : ℂ} (hs : s ≠ 0) :
    p * T * p + (1 - p) * T * (1 - p) + s • (p * T * (1 - p)) ∈ similarityOrbit T := by
  have hp' : p * p = p := hp
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp', sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp', sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, h1, sub_zero]
  let V : (X →L[ℂ] X)ˣ :=
    { val := s • p + (1 - p)
      inv := s⁻¹ • p + (1 - p)
      val_inv := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hp', h1, h2, h3,
          inv_mul_cancel₀ hs, one_smul, smul_zero, add_zero, zero_add, add_sub_cancel]
      inv_val := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hp', h1, h2, h3,
          mul_inv_cancel₀ hs, one_smul, smul_zero, add_zero, zero_add, add_sub_cancel] }
  refine ⟨V, ?_⟩
  change (s • p + (1 - p)) * T * (s⁻¹ • p + (1 - p)) = _
  have hT' : (1 - p) * (T * p) = 0 := by rw [← mul_assoc, hT]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hT',
    inv_mul_cancel₀ hs, one_smul, add_zero]
  abel

/-- **E2, triangular extraction.** If `p` is an idempotent whose range is invariant under `T`,
i.e. `(1 - p) T p = 0`, then the block diagonal part `p T p + (1 - p) T (1 - p)` of `T` is a norm
limit of operators similar to `T`. -/
theorem mem_closure_similarityOrbit_of_isIdempotentElem {p T : X →L[ℂ] X}
    (hp : IsIdempotentElem p) (hT : (1 - p) * T * p = 0) :
    p * T * p + (1 - p) * T * (1 - p) ∈ closure (similarityOrbit T) := by
  set D := p * T * p + (1 - p) * T * (1 - p)
  have hcont : Continuous fun s : ℂ => D + s • (p * T * (1 - p)) := by fun_prop
  have hlim : Tendsto (fun s : ℂ => D + s • (p * T * (1 - p))) (𝓝[≠] 0) (𝓝 D) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs =>
    add_smul_mem_similarityOrbit_of_isIdempotentElem hp hT hs)

/-- The version of `mem_closure_similarityOrbit_of_isIdempotentElem` for an idempotent `p` whose
kernel is invariant under `T`, i.e. `p T (1 - p) = 0`. -/
theorem mem_closure_similarityOrbit_of_isIdempotentElem' {p T : X →L[ℂ] X}
    (hp : IsIdempotentElem p) (hT : p * T * (1 - p) = 0) :
    p * T * p + (1 - p) * T * (1 - p) ∈ closure (similarityOrbit T) := by
  have h := mem_closure_similarityOrbit_of_isIdempotentElem hp.one_sub (by rwa [sub_sub_cancel])
  rwa [sub_sub_cancel, add_comm] at h

end Extraction

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A closed subspace `K` is invariant under `T` exactly when `(1 - P) T P = 0` for the
orthogonal projection `P` onto `K`. -/
theorem one_sub_starProjection_mul_mul_starProjection_eq_zero_iff (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] {T : H →L[ℂ] H} :
    (1 - K.starProjection) * T * K.starProjection = 0 ↔ ∀ x ∈ K, T x ∈ K := by
  constructor
  · intro h x hx
    have h' := congrArg (fun S : H →L[ℂ] H => S x) h
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero,
      Submodule.starProjection_eq_self_iff.mpr hx] at h'
    rw [h']
    exact K.starProjection_apply_mem _
  · intro h
    ext x
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero]
    exact (Submodule.starProjection_eq_self_iff.mpr (h _ (K.starProjection_apply_mem x))).symm

/-- **E2 on a Hilbert space.** If the closed subspace `K` is invariant under `T` and `P` is the
orthogonal projection onto `K`, then `P T P + (1 - P) T (1 - P)` is a norm limit of operators
similar to `T`. -/
theorem starProjection_mul_mul_add_mem_closure_similarityOrbit (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] {T : H →L[ℂ] H} (hT : ∀ x ∈ K, T x ∈ K) :
    K.starProjection * T * K.starProjection +
        (1 - K.starProjection) * T * (1 - K.starProjection) ∈ closure (similarityOrbit T) :=
  mem_closure_similarityOrbit_of_isIdempotentElem K.isIdempotentElem_starProjection
    ((one_sub_starProjection_mul_mul_starProjection_eq_zero_iff K).mpr hT)

end Hilbert

section Transport

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

@[simp]
theorem conjStarAlgEquiv_symm_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') (T : H' →L[ℂ] H') :
    e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv T) = T := by
  ext x
  simp

@[simp]
theorem symm_conjStarAlgEquiv_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv T) = T := by
  ext x
  simp

theorem norm_conjStarAlgEquiv_le (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    ‖e.conjStarAlgEquiv T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
    calc ‖T (e.symm x)‖ ≤ ‖T‖ * ‖e.symm x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Conjugation by a linear isometric equivalence preserves operator norms. -/
@[simp]
theorem norm_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    ‖e.conjStarAlgEquiv T‖ = ‖T‖ :=
  le_antisymm (norm_conjStarAlgEquiv_le e T) (by
    simpa using norm_conjStarAlgEquiv_le e.symm (e.conjStarAlgEquiv T))

theorem isometry_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') : Isometry e.conjStarAlgEquiv :=
  AddMonoidHomClass.isometry_of_norm _ (norm_conjStarAlgEquiv e)

theorem continuous_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') : Continuous e.conjStarAlgEquiv :=
  (isometry_conjStarAlgEquiv e).continuous

/-- Conjugation by a linear isometric equivalence maps closures to closures. -/
theorem image_conjStarAlgEquiv_closure (e : H ≃ₗᵢ[ℂ] H') (s : Set (H →L[ℂ] H)) :
    e.conjStarAlgEquiv '' closure s = closure (e.conjStarAlgEquiv '' s) :=
  let h : (H →L[ℂ] H) ≃ₜ (H' →L[ℂ] H') :=
    { toEquiv := e.conjStarAlgEquiv.toEquiv
      continuous_toFun := continuous_conjStarAlgEquiv e
      continuous_invFun := continuous_conjStarAlgEquiv e.symm }
  h.image_closure s

theorem spectrum_conjStarAlgEquiv (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    spectrum ℂ (e.conjStarAlgEquiv T) = spectrum ℂ T :=
  AlgEquiv.spectrum_eq e.conjStarAlgEquiv T

theorem isNilpotent_conjStarAlgEquiv_iff (e : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H} :
    IsNilpotent (e.conjStarAlgEquiv T) ↔ IsNilpotent T :=
  IsNilpotent.map_iff (EquivLike.injective e.conjStarAlgEquiv)

theorem isCompactOperator_conjStarAlgEquiv {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (e : H ≃ₗᵢ[ℂ] H') : IsCompactOperator (e.conjStarAlgEquiv T) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact (hT.comp_clm _).clm_comp _

theorem isCompactOperator_conjStarAlgEquiv_iff (e : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H} :
    IsCompactOperator (e.conjStarAlgEquiv T) ↔ IsCompactOperator T :=
  ⟨fun h => by simpa using isCompactOperator_conjStarAlgEquiv h e.symm,
    fun h => isCompactOperator_conjStarAlgEquiv h e⟩

theorem conjStarAlgEquiv_adjoint (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    e.conjStarAlgEquiv (ContinuousLinearMap.adjoint T) =
      ContinuousLinearMap.adjoint (e.conjStarAlgEquiv T) :=
  map_star e.conjStarAlgEquiv T

/-- Conjugation by `e` maps the orthogonal projection onto `K` to the orthogonal projection onto
the image `e K`. -/
theorem conjStarAlgEquiv_starProjection (e : H ≃ₗᵢ[ℂ] H') (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] :
    e.conjStarAlgEquiv K.starProjection =
      (K.map (e.toLinearEquiv : H →ₗ[ℂ] H')).starProjection := by
  ext x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Submodule.starProjection_map_apply]

/-- Conjugation by `e` maps the similarity orbit of `T` onto the similarity orbit of the
conjugate of `T`. -/
theorem image_conjStarAlgEquiv_similarityOrbit (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    e.conjStarAlgEquiv '' similarityOrbit T = similarityOrbit (e.conjStarAlgEquiv T) := by
  ext A
  constructor
  · rintro ⟨_, ⟨V, rfl⟩, rfl⟩
    exact ⟨Units.map (e.conjStarAlgEquiv : (H →L[ℂ] H) →* (H' →L[ℂ] H')) V, by simp⟩
  · rintro ⟨W, rfl⟩
    exact ⟨_, ⟨Units.map (e.symm.conjStarAlgEquiv : (H' →L[ℂ] H') →* (H →L[ℂ] H)) W, rfl⟩,
      by simp⟩

theorem conjStarAlgEquiv_mem_similarityOrbit_iff (e : H ≃ₗᵢ[ℂ] H') {T A : H →L[ℂ] H} :
    e.conjStarAlgEquiv A ∈ similarityOrbit (e.conjStarAlgEquiv T) ↔ A ∈ similarityOrbit T := by
  rw [← image_conjStarAlgEquiv_similarityOrbit,
    (EquivLike.injective e.conjStarAlgEquiv).mem_set_image]

/-- Conjugation by `e` maps the closure of the similarity orbit of `T` onto the closure of the
similarity orbit of the conjugate of `T`. -/
theorem image_conjStarAlgEquiv_closure_similarityOrbit (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    e.conjStarAlgEquiv '' closure (similarityOrbit T) =
      closure (similarityOrbit (e.conjStarAlgEquiv T)) := by
  rw [image_conjStarAlgEquiv_closure, image_conjStarAlgEquiv_similarityOrbit]

/-- **Transport of orbit closures.** `e A e⁻¹` is a norm limit of operators similar to `e T e⁻¹`
exactly when `A` is a norm limit of operators similar to `T`. -/
theorem conjStarAlgEquiv_mem_closure_similarityOrbit_iff (e : H ≃ₗᵢ[ℂ] H')
    {T A : H →L[ℂ] H} :
    e.conjStarAlgEquiv A ∈ closure (similarityOrbit (e.conjStarAlgEquiv T)) ↔
      A ∈ closure (similarityOrbit T) := by
  rw [← image_conjStarAlgEquiv_closure_similarityOrbit,
    (EquivLike.injective e.conjStarAlgEquiv).mem_set_image]

/-- Variant of `conjStarAlgEquiv_mem_closure_similarityOrbit_iff` for an arbitrary operator `A` on
the target space. -/
theorem mem_closure_similarityOrbit_conjStarAlgEquiv_iff (e : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H}
    {A : H' →L[ℂ] H'} :
    A ∈ closure (similarityOrbit (e.conjStarAlgEquiv T)) ↔
      e.symm.conjStarAlgEquiv A ∈ closure (similarityOrbit T) := by
  rw [← conjStarAlgEquiv_mem_closure_similarityOrbit_iff e,
    conjStarAlgEquiv_symm_conjStarAlgEquiv]

end Transport

end TransitiveOperators
