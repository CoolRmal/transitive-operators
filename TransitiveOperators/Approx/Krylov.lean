module

public import Mathlib

/-!
# Krylov subspaces and the Arnoldi pigeonhole

Let `T` be an operator on a complex inner product space `H` and `x ∈ H`. The Krylov subspaces
`𝒦ₖ = span {x, T x, …, T^(k-1) x}` (`krylovSpace T x k`) are finite-dimensional, increase with
`k`, satisfy `T 𝒦ₖ ⊆ 𝒦ₖ₊₁` and lie in every `T`-invariant subspace containing `x`.

The *almost-invariance error* of a subspace `K` with orthogonal projection `P_K` is
`‖(1 - P_K) T P_K‖`; it vanishes iff `K` is `T`-invariant. Let `Pₖ` be the projection onto `𝒦ₖ`
and `dₖ = ‖Tᵏ x - Pₖ Tᵏ x‖` the distance from `Tᵏ x` to `𝒦ₖ`, so `d₀ = ‖x‖`. The *Arnoldi step*
bounds the error `hₖ₊₁` of `𝒦ₖ₊₁` by `dₖ hₖ₊₁ ≤ dₖ₊₁`. Since `d_L ≤ ‖T^L x‖ ≤ ‖T^L‖ ‖x‖`, the
errors `h₁, …, h_L` cannot all exceed `ρ` when `‖T^L‖ ≤ ρ^L`: otherwise `dₖ ≥ ρᵏ ‖x‖ > 0` by
induction and `d_L > ρ^L ‖x‖`. Taking `ρ = ‖T^L‖^(1/L)` gives the Arnoldi pigeonhole, item E7 of
the design and leaf ARN (Q2) of the research note on quasinilpotent operators.

The Krylov space found lies in every `T`-invariant subspace containing `x`. This is how the
pigeonhole is applied to a compression `(1 - P) T (1 - P)` inside `ran (1 - P)` without passing
to subtypes (see `TransitiveOperators.Approx.Quasitriangular`).

## Main results

* `norm_sub_starProjection_mul_norm_le`: the Arnoldi step `dₖ hₖ₊₁ ≤ dₖ₊₁`.
* `exists_krylov_norm_le`: if `L ≥ 1` and `‖T^L‖ ≤ ρ^L`, some `𝒦ₖ` with `1 ≤ k ≤ L` has
  error at most `ρ`.
* `exists_krylov_err_le_of_norm_pow_le`: the same for a finite-dimensional subspace `K ∋ y`
  contained in every `T`-invariant subspace containing `y`.
* `exists_krylov_err_le` (**ARN**): a finite-dimensional `K` with `y ∈ K ⊆ span {Tⁱ y : i < L}`
  and error at most `‖T^L‖^(1/L)`.

We also record three facts on orthogonal projections onto subspaces with
`HasOrthogonalProjection`: `‖v - P v‖ ≤ ‖v‖` (`norm_sub_starProjection_apply_le`), the
projection onto `⊥` (`starProjection_eq_zero_of_eq_bot`) and the projection onto an orthogonal
sum (`starProjection_eq_add_of_isOrtho`). Completeness of `H` is not needed.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Projection

/-- The complementary projection does not increase norms: `‖v - P v‖ ≤ ‖v‖`. -/
theorem norm_sub_starProjection_apply_le (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (v : H) : ‖v - K.starProjection v‖ ≤ ‖v‖ := by
  have h : Kᗮ.starProjection v = v - K.starProjection v := by
    rw [Submodule.starProjection_orthogonal']
    rfl
  rw [← h]
  exact Kᗮ.norm_starProjection_apply_le v

/-- The orthogonal projection onto the zero subspace vanishes. -/
theorem starProjection_eq_zero_of_eq_bot {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (h : K = ⊥) : K.starProjection = 0 := by
  subst h
  exact Submodule.starProjection_bot

/-- The orthogonal projection onto an orthogonal sum `U ⊕ V` is `P_U + P_V`. -/
theorem starProjection_eq_add_of_isOrtho {U V W : Submodule ℂ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U ⟂ V) (hW : U ⊔ V = W) :
    W.starProjection = U.starProjection + V.starProjection := by
  subst hW
  ext x
  rw [add_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem_sup (U.starProjection_apply_mem x) (V.starProjection_apply_mem x)) ?_
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  have hUv : ⟪U.starProjection x, v⟫_ℂ = 0 := h.inner_eq (U.starProjection_apply_mem x) hv
  have hVu : ⟪V.starProjection x, u⟫_ℂ = 0 := h.symm.inner_eq (V.starProjection_apply_mem x) hu
  have hxu : ⟪x - U.starProjection x, u⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero x u hu
  have hxv : ⟪x - V.starProjection x, v⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero x v hv
  simp only [inner_add_right, inner_sub_left, inner_add_left]
  rw [inner_sub_left] at hxu hxv
  linear_combination hxu - hVu + hxv - hUv

end Projection

section Krylov

/-- The Krylov subspace `𝒦ₖ = span {x, T x, …, T^(k-1) x}` of `T` at `x`. -/
def krylovSpace (T : H →L[ℂ] H) (x : H) (k : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ ((fun i => (T ^ i) x) '' Set.Iio k)

variable (T : H →L[ℂ] H) (x : H)

instance instFiniteDimensionalKrylovSpace (k : ℕ) : FiniteDimensional ℂ (krylovSpace T x k) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio k).image _)

theorem krylovSpace_zero : krylovSpace T x 0 = ⊥ := by
  simp [krylovSpace]

theorem krylovSpace_succ (k : ℕ) : krylovSpace T x (k + 1) = krylovSpace T x k ⊔ ℂ ∙ (T ^ k) x := by
  have h : Set.Iio (k + 1) = insert k (Set.Iio k) := by
    ext i
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  rw [krylovSpace, krylovSpace, h, Set.image_insert_eq, Submodule.span_insert, sup_comm]

theorem pow_apply_mem_krylovSpace {i k : ℕ} (h : i < k) : (T ^ i) x ∈ krylovSpace T x k :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem mem_krylovSpace_self {k : ℕ} (hk : 1 ≤ k) : x ∈ krylovSpace T x k := by
  simpa using pow_apply_mem_krylovSpace T x (i := 0) hk

theorem krylovSpace_mono : Monotone (krylovSpace T x) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

/-- `T 𝒦ₖ ⊆ 𝒦ₖ₊₁`. -/
theorem apply_mem_krylovSpace_succ {k : ℕ} {y : H} (hy : y ∈ krylovSpace T x k) :
    T y ∈ krylovSpace T x (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    have : T ((T ^ i) x) = (T ^ (i + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
    rw [this]
    exact pow_apply_mem_krylovSpace T x (Nat.succ_lt_succ (Set.mem_Iio.mp hi))
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- A subspace containing `x` and invariant under `T` contains every Krylov space of `x`. -/
theorem krylovSpace_le_of_mem {M : Submodule ℂ H} (hx : x ∈ M) (hM : ∀ y ∈ M, T y ∈ M) (k : ℕ) :
    krylovSpace T x k ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, -, rfl⟩
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    show (T ^ (i + 1)) x ∈ M
    rw [pow_succ', mul_apply_eq_comp]
    exact hM _ ih

theorem krylovSpace_le_span_range {k L : ℕ} (hk : k ≤ L) :
    krylovSpace T x k ≤ Submodule.span ℂ (Set.range fun i : Fin L => (T ^ (i : ℕ)) x) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le (Set.mem_Iio.mp hi) hk⟩, rfl⟩

/-- **Arnoldi step.** Let `Pₖ` be the orthogonal projection onto `𝒦ₖ` and
`dₖ = ‖Tᵏ x - Pₖ Tᵏ x‖ = dist (Tᵏ x, 𝒦ₖ)`. Then `dₖ ‖(1 - Pₖ₊₁) T Pₖ₊₁‖ ≤ dₖ₊₁`.

Write `v ∈ 𝒦ₖ₊₁` as `z + c Tᵏ x` with `z ∈ 𝒦ₖ`. Since `T z ∈ 𝒦ₖ₊₁`,
`(1 - Pₖ₊₁) T v = c (1 - Pₖ₊₁) Tᵏ⁺¹ x` has norm `|c| dₖ₊₁`, while
`|c| dₖ = ‖(1 - Pₖ) v‖ ≤ ‖v‖`. -/
theorem norm_sub_starProjection_mul_norm_le (k : ℕ) :
    ‖(T ^ k) x - (krylovSpace T x k).starProjection ((T ^ k) x)‖ *
        ‖(1 - (krylovSpace T x (k + 1)).starProjection) * T *
          (krylovSpace T x (k + 1)).starProjection‖ ≤
      ‖(T ^ (k + 1)) x - (krylovSpace T x (k + 1)).starProjection ((T ^ (k + 1)) x)‖ := by
  set P := (krylovSpace T x k).starProjection with hP
  set P' := (krylovSpace T x (k + 1)).starProjection with hP'
  set d := ‖(T ^ k) x - P ((T ^ k) x)‖ with hd
  set d' := ‖(T ^ (k + 1)) x - P' ((T ^ (k + 1)) x)‖ with hd'
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ d from norm_nonneg _) with hd0 | hd0
  · rw [← hd0, zero_mul]
    exact norm_nonneg _
  rw [← le_div_iff₀' hd0]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hd0.le) fun y => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hd0]
  -- decompose `P' y = z + c • Tᵏ x` with `z ∈ 𝒦ₖ`
  have hu : P' y ∈ krylovSpace T x k ⊔ ℂ ∙ (T ^ k) x := by
    rw [← krylovSpace_succ]
    exact Submodule.starProjection_apply_mem _ y
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hTz : P' (T z) = T z :=
    Submodule.starProjection_eq_self_iff.mpr (apply_mem_krylovSpace_succ T x hz)
  have hPz : P z = z := Submodule.starProjection_eq_self_iff.mpr hz
  have hTk : T ((T ^ k) x) = (T ^ (k + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
  have hAy : ((1 - P') * T * P') y = c • ((T ^ (k + 1)) x - P' ((T ^ (k + 1)) x)) := by
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, ← hzw, map_add, map_smul, hTk,
      hTz, smul_sub]
    abel
  have hPu : P' y - P (P' y) = c • ((T ^ k) x - P ((T ^ k) x)) := by
    rw [← hzw, map_add, map_smul, hPz, smul_sub]
    abel
  have h1 : ‖c‖ * d ≤ ‖y‖ :=
    calc ‖c‖ * d = ‖P' y - P (P' y)‖ := by rw [hPu, norm_smul]
      _ ≤ ‖P' y‖ := norm_sub_starProjection_apply_le _ _
      _ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le _ y
  calc d * ‖((1 - P') * T * P') y‖ = (‖c‖ * d) * d' := by
        rw [hAy, norm_smul]
        ring
    _ ≤ ‖y‖ * d' := by gcongr
    _ = d' * ‖y‖ := mul_comm _ _

/-- **Arnoldi pigeonhole (E7), general form.** Let `L ≥ 1`, `ρ ≥ 0` and `‖T^L‖ ≤ ρ^L`. Then some
Krylov space `𝒦ₖ` of `x` with `1 ≤ k ≤ L` is almost invariant: `‖(1 - Pₖ) T Pₖ‖ ≤ ρ`.

With `dₖ` as in `norm_sub_starProjection_mul_norm_le`, `d₀ = ‖x‖` and
`d_L ≤ ‖T^L x‖ ≤ ρ^L ‖x‖`. If every error exceeded `ρ`, the Arnoldi steps would give
`d_L > ρ^L ‖x‖` for `x ≠ 0`. -/
theorem exists_krylov_norm_le {L : ℕ} (hL : 1 ≤ L) {ρ : ℝ} (hρ : 0 ≤ ρ) (hTL : ‖T ^ L‖ ≤ ρ ^ L) :
    ∃ k, 1 ≤ k ∧ k ≤ L ∧
      ‖(1 - (krylovSpace T x k).starProjection) * T * (krylovSpace T x k).starProjection‖ ≤ ρ := by
  by_cases hx : x = 0
  · refine ⟨1, le_rfl, hL, ?_⟩
    have h : krylovSpace T x 1 = ⊥ :=
      le_bot_iff.mp (krylovSpace_le_of_mem T x (by simp [hx]) (by simp) 1)
    rw [starProjection_eq_zero_of_eq_bot h, mul_zero, norm_zero]
    exact hρ
  by_contra hcon
  push Not at hcon
  set d : ℕ → ℝ := fun k => ‖(T ^ k) x - (krylovSpace T x k).starProjection ((T ^ k) x)‖ with hd
  set A : ℕ → ℝ := fun k =>
    ‖(1 - (krylovSpace T x k).starProjection) * T * (krylovSpace T x k).starProjection‖ with hA
  have hstep : ∀ k, d k * A (k + 1) ≤ d (k + 1) := norm_sub_starProjection_mul_norm_le T x
  have hd0 : d 0 = ‖x‖ := by
    simp only [hd, pow_zero, one_apply_eq_self,
      starProjection_eq_zero_of_eq_bot (krylovSpace_zero T x), zero_apply,
      sub_zero]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have key : ∀ k ≤ L, 0 < d k ∧ ρ ^ k * ‖x‖ ≤ d k := by
    intro k
    induction k with
    | zero => intro _; simp [hd0, hpos]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hA' : ρ < A (k + 1) := hcon (k + 1) (by omega) hk
      have hA0 : 0 < A (k + 1) := lt_of_le_of_lt hρ hA'
      refine ⟨lt_of_lt_of_le (mul_pos h1 hA0) (hstep k), ?_⟩
      calc ρ ^ (k + 1) * ‖x‖ = ρ * (ρ ^ k * ‖x‖) := by ring
        _ ≤ A (k + 1) * d k := mul_le_mul hA'.le h2 (by positivity) hA0.le
        _ = d k * A (k + 1) := mul_comm _ _
        _ ≤ d (k + 1) := hstep k
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  obtain ⟨h1, h2⟩ := key m (by omega)
  have hA' : ρ < A (m + 1) := hcon (m + 1) hL le_rfl
  have hlow : ρ ^ (m + 1) * ‖x‖ < d (m + 1) :=
    calc ρ ^ (m + 1) * ‖x‖ = ρ * (ρ ^ m * ‖x‖) := by ring
      _ ≤ ρ * d m := mul_le_mul_of_nonneg_left h2 hρ
      _ < A (m + 1) * d m := mul_lt_mul_of_pos_right hA' h1
      _ = d m * A (m + 1) := mul_comm _ _
      _ ≤ d (m + 1) := hstep m
  have hup : d (m + 1) ≤ ρ ^ (m + 1) * ‖x‖ :=
    calc d (m + 1) ≤ ‖(T ^ (m + 1)) x‖ := norm_sub_starProjection_apply_le _ _
      _ ≤ ‖T ^ (m + 1)‖ * ‖x‖ := (T ^ (m + 1)).le_opNorm x
      _ ≤ ρ ^ (m + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hTL (norm_nonneg x)
  linarith

/-- **Arnoldi pigeonhole, subspace form.** If `L ≥ 1`, `ρ ≥ 0` and `‖T^L‖ ≤ ρ^L`, then every
vector `y` lies in a finite-dimensional subspace `K` with `‖(1 - P_K) T P_K‖ ≤ ρ` which is contained
in every `T`-invariant subspace containing `y`. -/
theorem exists_krylov_err_le_of_norm_pow_le (y : H) {L : ℕ} (hL : 1 ≤ L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hTL : ‖T ^ L‖ ≤ ρ ^ L) :
    ∃ (K : Submodule ℂ H) (_ : FiniteDimensional ℂ K), y ∈ K ∧
      (∀ M : Submodule ℂ H, y ∈ M → (∀ z ∈ M, T z ∈ M) → K ≤ M) ∧
      ‖(1 - K.starProjection) * T * K.starProjection‖ ≤ ρ := by
  obtain ⟨k, hk1, -, hk⟩ := exists_krylov_norm_le T y hL hρ hTL
  exact ⟨krylovSpace T y k, inferInstance, mem_krylovSpace_self T y hk1,
    fun M hyM hM => krylovSpace_le_of_mem T y hyM hM k, hk⟩

/-- **ARN (E7).** For every operator `T`, every vector `y` and every `L ≥ 1` there is a
finite-dimensional subspace `K` with `y ∈ K ⊆ span {Tⁱ y : i < L}` whose almost-invariance error
`‖(1 - P_K) T P_K‖` is at most `‖T^L‖^(1/L)`; `K` is one of the Krylov spaces of `y`. As `K` lies
in the span of the `Tⁱ y`, it lies in every `T`-invariant subspace containing `y`
(`krylovSpace_le_of_mem`); this is how ARN applies to a compression of `T`. -/
theorem exists_krylov_err_le (y : H) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (K : Submodule ℂ H) (_ : FiniteDimensional ℂ K), y ∈ K ∧
      K ≤ Submodule.span ℂ (Set.range fun i : Fin L => (T ^ (i : ℕ)) y) ∧
      ‖(1 - K.starProjection) * T * K.starProjection‖ ≤ ‖T ^ L‖ ^ ((L : ℝ)⁻¹) := by
  obtain ⟨k, hk1, hkL, hk⟩ := exists_krylov_norm_le T y hL (by positivity)
    (Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)).ge
  exact ⟨krylovSpace T y k, inferInstance, mem_krylovSpace_self T y hk1,
    krylovSpace_le_span_range T y hkL, hk⟩

end Krylov

end TransitiveOperators
