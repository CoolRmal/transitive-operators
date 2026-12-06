module

public import TransitiveOperators.Approx.Krylov
public import TransitiveOperators.Approx.PowerBounds
public import TransitiveOperators.Approx.Rota

/-!
# Local quasitriangularity of quasinilpotent operators

Let `T` be an operator on a complex Hilbert space with `gelfandRadius T = 0`, that is
`‖Tʲ‖^(1/j) → 0`; for instance `σ(T) = {0}`. The *almost-invariance error* of a
finite-dimensional subspace `A` with orthogonal projection `P_A` is `‖(1 - P_A) T P_A‖`.

**LQT** (leaf Q3 of the research note on quasinilpotent operators, the local form of item E10 of
the design): every finite-dimensional subspace `X` lies in a finite-dimensional subspace `A` with
error at most `ε`. The proof is an induction over a finite spanning family of `X`, for all `ε` at
once. To add a vector `x` to `X₀`, choose in this order:

1. `L ≥ 1` with `‖T^L‖ ≤ (ε/4)^L` (Gelfand's formula);
2. a tolerance `ε₀ = min (1, ε/2, (ε/2)^L / (2 L c^(L-1)))`, where `c = ‖T‖ + 1`;
3. by the induction hypothesis, a finite-dimensional `A₀ ⊇ X₀` with error at most `ε₀`.

The compression `S = (1 - P₀) T (1 - P₀)` then has `‖S^L‖ ≤ (ε/2)^L`: the operator
`T - (1 - P₀) T P₀` leaves `A₀` invariant, has compression `S` and is `ε₀`-close to `T`, so COMP
and POW (`TransitiveOperators.Approx.PowerBounds`) apply; this is
`norm_one_sub_mul_mul_one_sub_pow_le`. The Arnoldi pigeonhole for `S` at `(1 - P₀) x`
(`exists_krylov_err_le_of_norm_pow_le`) gives a finite-dimensional `K ⊆ A₀ᗮ` containing
`(1 - P₀) x` with `S`-error at most `ε/2`, and `A = A₀ ⊕ K` has `T`-error at most
`ε₀ + ε/2 ≤ ε` because `(1 - P_A) T P_A = (1 - P_K) ((1 - P₀) T P₀) + (1 - P_K) S P_K`.

Applying LQT along a dense sequence gives E10 in sequence form: on a separable Hilbert space
there are orthogonal projections `Pₙ` of finite rank, increasing and converging strongly to `1`,
with `‖(1 - Pₙ) T Pₙ‖ → 0`, or with `‖(1 - Pₙ) T Pₙ‖ ≤ εₙ` for prescribed tolerances `εₙ > 0`.
All statements have versions for `σ(T) = {0}` and for the adjoint `T†`.

## Main results

* `norm_one_sub_mul_mul_one_sub_pow_le`: if `‖(1 - P) T P‖ ≤ δ ≤ 1`, then
  `‖((1 - P) T (1 - P))ⁿ‖ ≤ ‖Tⁿ‖ + n δ (‖T‖ + 1)ⁿ⁻¹`.
* `exists_finiteDimensional_err_le_of_forall_norm_pow_le`: LQT under the hypothesis
  `∀ ρ > 0, ∃ L ≥ 1, ‖T^L‖ ≤ ρ^L`.
* `exists_finiteDimensional_err_le` (**LQT**) and its variants
  `exists_finiteDimensional_err_le_of_spectrum_eq_zero`,
  `exists_finiteDimensional_adjoint_err_le`, `exists_finiteDimensional_coinvariant_err_le`.
* `exists_seq_starProjection_err_le` (prescribed tolerances),
  `exists_quasitriangular_of_gelfandRadius_eq_zero`, `exists_quasitriangular_of_spectrum_eq_zero`
  and `exists_quasitriangular_adjoint_of_gelfandRadius_eq_zero` (**E10**, sequence form).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Compression

/-- **Compression of an almost triangular operator.** If `P` is a star projection with
`‖(1 - P) T P‖ ≤ δ ≤ 1`, then the compression `S = (1 - P) T (1 - P)` of `T` to `ran (1 - P)`
satisfies `‖Sⁿ‖ ≤ ‖Tⁿ‖ + n δ (‖T‖ + 1)ⁿ⁻¹` for `n ≥ 1`. Indeed `T♯ = T - (1 - P) T P` leaves
`ran P` invariant, has the same compression `S` and `‖T - T♯‖ ≤ δ`, so `‖Sⁿ‖ ≤ ‖T♯ⁿ‖` (COMP) and
`‖T♯ⁿ - Tⁿ‖ ≤ n δ (‖T‖ + 1)ⁿ⁻¹` (POW). -/
theorem norm_one_sub_mul_mul_one_sub_pow_le {P T : H →L[ℂ] H} (hP : IsStarProjection P) {δ : ℝ}
    (hδ : ‖(1 - P) * T * P‖ ≤ δ) (hδ1 : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖((1 - P) * T * (1 - P)) ^ n‖ ≤ ‖T ^ n‖ + n * δ * (‖T‖ + 1) ^ (n - 1) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have h1P : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hP1 : P * (1 - P) = 0 := hP.mul_one_sub_self
  have h11 : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  set T' := T - (1 - P) * T * P with hT'
  have htri : (1 - P) * T' * P = 0 := by
    rw [hT', mul_sub, sub_mul, ← mul_assoc (1 - P) ((1 - P) * T) P, ← mul_assoc (1 - P) (1 - P) T,
      h11, mul_assoc ((1 - P) * T) P P, hPP, sub_self]
  have hcorner : (1 - P) * T' * (1 - P) = (1 - P) * T * (1 - P) :=
    calc (1 - P) * T' * (1 - P)
        = (1 - P) * T * (1 - P) - (1 - P) * (1 - P) * T * (P * (1 - P)) := by
          rw [hT']
          noncomm_ring
      _ = (1 - P) * T * (1 - P) := by rw [hP1, mul_zero, sub_zero]
  have hdist : ‖T' - T‖ ≤ δ := by rwa [hT', sub_sub_cancel_left, norm_neg]
  have hnormT' : ‖T'‖ ≤ ‖T‖ + 1 :=
    calc ‖T'‖ ≤ ‖T‖ + ‖(1 - P) * T * P‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + 1 := by linarith
  calc ‖((1 - P) * T * (1 - P)) ^ n‖ = ‖((1 - P) * T' * (1 - P)) ^ n‖ := by rw [hcorner]
    _ ≤ ‖T' ^ n‖ := (norm_corner_pow_le_of_triangular hP htri hn).2
    _ ≤ ‖T ^ n‖ + n * δ * (‖T‖ + 1) ^ (n - 1) :=
        norm_pow_le_of_norm_sub_le hdist hnormT' (by linarith) n

end Compression

section LQT

/-- Gelfand's formula in the form used below: if `gelfandRadius a = 0`, then for every `ρ > 0`
some power `L ≥ 1` has `‖a ^ L‖ ≤ ρ ^ L`. -/
theorem forall_exists_norm_pow_le_of_gelfandRadius_eq_zero {A : Type*} [SeminormedRing A] {a : A}
    (ha : gelfandRadius a = 0) : ∀ ρ > 0, ∃ L ≥ 1, ‖a ^ L‖ ≤ ρ ^ L := by
  intro ρ hρ
  obtain ⟨L, hL, hL1⟩ := ((eventually_norm_pow_le_pow_of_gelfandRadius_lt
    (by rw [ha]; exact hρ)).and (eventually_ge_atTop 1)).exists
  exact ⟨L, hL1, hL⟩

/-- **LQT, power form of the hypothesis.** If `‖T^L‖ ≤ ρ^L` for some `L ≥ 1`, for every `ρ > 0`,
then every finite-dimensional subspace `X` lies in a finite-dimensional subspace `A` with
almost-invariance error `‖(1 - P_A) T P_A‖ ≤ ε`. -/
theorem exists_finiteDimensional_err_le_of_forall_norm_pow_le {T : H →L[ℂ] H}
    (hT : ∀ ρ > 0, ∃ L ≥ 1, ‖T ^ L‖ ≤ ρ ^ L) (X : Submodule ℂ H) [FiniteDimensional ℂ X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ ε := by
  classical
  suffices h : ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), Submodule.span ℂ (s : Set H) ≤ A ∧
        ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ ε by
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional X).mpr inferInstance
    obtain ⟨A, hA, hXA, hAε⟩ := h s ε hε
    exact ⟨A, hA, hs ▸ hXA, hAε⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨⊥, inferInstance, by simp, ?_⟩
    rw [Submodule.starProjection_bot, mul_zero, norm_zero]
    exact hε.le
  | insert x s _ ih =>
    intro ε hε
    -- 1. the power `L` first: `‖T^L‖ ≤ (ε/4)^L`
    obtain ⟨L, hL, hTL⟩ := hT (ε / 4) (by positivity)
    -- 2. then the tolerance `ε₀` for the induction hypothesis
    set c : ℝ := ‖T‖ + 1 with hc
    have hc1 : 1 ≤ c := by rw [hc]; linarith [norm_nonneg T]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    set ε₀ : ℝ := min 1 (min (ε / 2) ((ε / 2) ^ L / (2 * L * c ^ (L - 1)))) with hε₀
    have hε₀pos : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
    have hε₀2 : ε₀ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε₀3 : ε₀ ≤ (ε / 2) ^ L / (2 * L * c ^ (L - 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    -- 3. then the induction hypothesis
    obtain ⟨A₀, hA₀fin, hsA₀, hA₀⟩ := ih ε₀ hε₀pos
    set P₀ := A₀.starProjection with hP₀
    set S := (1 - P₀) * T * (1 - P₀) with hS
    -- the compression `S` of `T` to `A₀ᗮ` has `‖S^L‖ ≤ (ε/2)^L`
    have hSL : ‖S ^ L‖ ≤ (ε / 2) ^ L := by
      have h1 := norm_one_sub_mul_mul_one_sub_pow_le isStarProjection_starProjection hA₀ hε₀1 hL
      have h2 : ‖T ^ L‖ ≤ (ε / 2) ^ L / 2 := by
        have h22 : (2 : ℝ) ≤ 2 ^ L := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ L := pow_le_pow_right₀ one_le_two hL
        calc ‖T ^ L‖ ≤ (ε / 4) ^ L := hTL
          _ = (ε / 2) ^ L / 2 ^ L := by rw [← div_pow]; ring_nf
          _ ≤ (ε / 2) ^ L / 2 := by gcongr
      have h3 : L * ε₀ * c ^ (L - 1) ≤ (ε / 2) ^ L / 2 :=
        calc L * ε₀ * c ^ (L - 1) ≤ L * ((ε / 2) ^ L / (2 * L * c ^ (L - 1))) * c ^ (L - 1) := by
              gcongr
          _ = (ε / 2) ^ L / 2 := by field_simp
      linarith
    -- 4. Arnoldi for `S` at `(1 - P₀) x`; the Krylov space lies in `A₀ᗮ`
    have hcompl : ∀ v : H, (1 - P₀) v ∈ A₀ᗮ := fun v => by
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.sub_starProjection_mem_orthogonal v
    obtain ⟨K, hKfin, hyK, hKmin, hK⟩ :=
      exists_krylov_err_le_of_norm_pow_le S ((1 - P₀) x) hL (by positivity) hSL
    have hKA₀ : K ≤ A₀ᗮ := hKmin A₀ᗮ (hcompl x) fun z _ => by
      rw [hS, mul_apply_eq_comp, mul_apply_eq_comp]
      exact hcompl _
    have hortho : A₀ ⟂ K := (Submodule.isOrtho_iff_le.mpr hKA₀).symm
    set Q := K.starProjection with hQ
    have hP₀Q : P₀ * Q = 0 := hortho.starProjection_comp_starProjection
    have hQP₀ : Q * P₀ = 0 := hortho.symm.starProjection_comp_starProjection
    -- 5. `A = A₀ ⊕ K`
    have hPA : (A₀ ⊔ K).starProjection = P₀ + Q := starProjection_eq_add_of_isOrtho hortho rfl
    refine ⟨A₀ ⊔ K, inferInstance, ?_, ?_⟩
    · rw [Finset.coe_insert, Submodule.span_insert]
      refine sup_le ?_ (hsA₀.trans le_sup_left)
      rw [Submodule.span_singleton_le_iff_mem]
      have hx : x = P₀ x + (1 - P₀) x := by
        rw [sub_apply, one_apply_eq_self, add_sub_cancel]
      rw [hx]
      exact Submodule.add_mem_sup (A₀.starProjection_apply_mem x) hyK
    · have h1 : (1 - Q) * (1 - P₀) = 1 - (P₀ + Q) := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hQP₀, sub_zero]
        abel
      have h2 : (1 - P₀) * Q = Q := by rw [sub_mul, one_mul, hP₀Q, sub_zero]
      have hid : (1 - (P₀ + Q)) * T * (P₀ + Q) =
          (1 - Q) * ((1 - P₀) * T * P₀) + (1 - Q) * S * Q := by
        rw [hS, show (1 - Q) * ((1 - P₀) * T * P₀) = (1 - Q) * (1 - P₀) * T * P₀ by
            simp only [mul_assoc],
          show (1 - Q) * ((1 - P₀) * T * (1 - P₀)) * Q = (1 - Q) * (1 - P₀) * T * ((1 - P₀) * Q) by
            simp only [mul_assoc], h1, h2, ← mul_add]
      have hQ1 : ‖1 - Q‖ ≤ 1 := IsStarProjection.norm_le _ isStarProjection_starProjection.one_sub
      rw [hPA, hid]
      calc ‖(1 - Q) * ((1 - P₀) * T * P₀) + (1 - Q) * S * Q‖
          ≤ ‖1 - Q‖ * ‖(1 - P₀) * T * P₀‖ + ε / 2 :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) hK)
        _ ≤ 1 * ε₀ + ε / 2 := by gcongr
        _ ≤ ε := by linarith

/-- **LQT (local quasitriangularity, Q3; local form of E10).** Let `T` be an operator with
`gelfandRadius T = 0`, i.e. `‖Tʲ‖^(1/j) → 0`. Then every finite-dimensional subspace `X` lies in a
finite-dimensional subspace `A` whose almost-invariance error `‖(1 - P_A) T P_A‖` is at most `ε`.

Induction over a finite spanning family of `X`, for all `ε` at once. To add a vector `x` to `X₀`:
choose first `L ≥ 1` with `‖T^L‖ ≤ (ε/4)^L`, then a tolerance `ε₀` so small that the compression
`S = (1 - P₀) T (1 - P₀)` to the complement of any `A₀` with error `≤ ε₀` has `‖S^L‖ ≤ (ε/2)^L`
(`norm_one_sub_mul_mul_one_sub_pow_le`), then `A₀ ⊇ X₀` from the induction hypothesis. The
Arnoldi pigeonhole for `S` at `(1 - P₀) x` gives a Krylov space `K ⊆ A₀ᗮ` with error `≤ ε/2` for
`S`, and `A = A₀ ⊕ K` has error `≤ ε₀ + ε/2 ≤ ε`, because
`(1 - P_A) T P_A = (1 - P_K) ((1 - P₀) T P₀) + (1 - P_K) S P_K`. -/
theorem exists_finiteDimensional_err_le {T : H →L[ℂ] H} (hT : gelfandRadius T = 0)
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ ε :=
  exists_finiteDimensional_err_le_of_forall_norm_pow_le
    (forall_exists_norm_pow_le_of_gelfandRadius_eq_zero hT) X hε

/-- **LQT for a quasinilpotent operator** (`σ(T) = {0}`). -/
theorem exists_finiteDimensional_err_le_of_spectrum_eq_zero {T : H →L[ℂ] H}
    (hT : spectrum ℂ T = {0}) (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖(1 - A.starProjection) * T * A.starProjection‖ ≤ ε :=
  exists_finiteDimensional_err_le (gelfandRadius_eq_zero_of_spectrum_eq hT) X hε

/-- The adjoint has the same Gelfand (spectral) radius. -/
theorem gelfandRadius_adjoint (T : H →L[ℂ] H) :
    gelfandRadius (ContinuousLinearMap.adjoint T) = gelfandRadius T := by
  rw [← ContinuousLinearMap.star_eq_adjoint, gelfandRadius_star]

/-- **LQT for the adjoint.** If `gelfandRadius T = 0`, every finite-dimensional subspace lies in
a finite-dimensional `A` that is almost invariant under `T†`. -/
theorem exists_finiteDimensional_adjoint_err_le {T : H →L[ℂ] H} (hT : gelfandRadius T = 0)
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖(1 - A.starProjection) * ContinuousLinearMap.adjoint T * A.starProjection‖ ≤ ε :=
  exists_finiteDimensional_err_le (by rw [gelfandRadius_adjoint, hT]) X hε

/-- **LQT for the adjoint, `T`-form.** An almost `T†`-invariant subspace is almost co-invariant for
`T`: `‖P_A T (1 - P_A)‖ = ‖(1 - P_A) T† P_A‖`. -/
theorem exists_finiteDimensional_coinvariant_err_le {T : H →L[ℂ] H} (hT : gelfandRadius T = 0)
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Submodule ℂ H) (_ : FiniteDimensional ℂ A), X ≤ A ∧
      ‖A.starProjection * T * (1 - A.starProjection)‖ ≤ ε := by
  obtain ⟨A, hA, hXA, hAε⟩ := exists_finiteDimensional_adjoint_err_le hT X hε
  refine ⟨A, hA, hXA, ?_⟩
  have hP : IsSelfAdjoint A.starProjection := isStarProjection_starProjection.isSelfAdjoint
  have h : star (A.starProjection * T * (1 - A.starProjection)) =
      (1 - A.starProjection) * ContinuousLinearMap.adjoint T * A.starProjection := by
    rw [star_mul, star_mul, star_sub, star_one, hP.star_eq, ContinuousLinearMap.star_eq_adjoint,
      mul_assoc]
  rw [← norm_star, h]
  exact hAε

end LQT

section Sequence

/-- **E10, sequence form, with prescribed tolerances.** On a separable Hilbert space, let
`gelfandRadius T = 0`. For every sequence of tolerances `ε n > 0` there are orthogonal projections
`P n` of finite rank, `P 0 = 0`, increasing (`P n P (n+1) = P n`) and converging strongly to `1`,
with `‖(1 - P n) T P n‖ ≤ ε n`. Take a dense sequence `(uₙ)` and apply LQT to
`ran P n + ℂ uₙ` with tolerance `ε (n + 1)`. -/
theorem exists_seq_starProjection_err_le [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H}
    (hT : gelfandRadius T = 0) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n)) ∧
      (∀ n, FiniteDimensional ℂ (P n).range) ∧ P 0 = 0 ∧ (∀ n, P n * P (n + 1) = P n) ∧
      (∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧ ∀ n, ‖(1 - P n) * T * P n‖ ≤ ε n := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq H
  have step : ∀ (s : Finset H) (n : ℕ), ∃ t : Finset H,
      Submodule.span ℂ ((insert (u n) s : Finset H) : Set H) ≤ Submodule.span ℂ (t : Set H) ∧
      ‖(1 - (Submodule.span ℂ (t : Set H)).starProjection) * T *
        (Submodule.span ℂ (t : Set H)).starProjection‖ ≤ ε (n + 1) := by
    intro s n
    obtain ⟨A, hA, hXA, hAε⟩ := exists_finiteDimensional_err_le hT
      (Submodule.span ℂ ((insert (u n) s : Finset H) : Set H)) (hε (n + 1))
    obtain ⟨t, rfl⟩ := (Submodule.fg_iff_finiteDimensional A).mpr hA
    exact ⟨t, hXA, hAε⟩
  choose next hnext_le hnext_err using step
  let s : ℕ → Finset H := fun n => Nat.rec (motive := fun _ => Finset H) ∅ (fun n t => next t n) n
  have hs0 : s 0 = ∅ := rfl
  have hs : ∀ n, s (n + 1) = next (s n) n := fun _ => rfl
  let F : ℕ → Submodule ℂ H := fun n => Submodule.span ℂ ((s n : Finset H) : Set H)
  have hF_next : ∀ n, F (n + 1) = Submodule.span ℂ ((next (s n) n : Finset H) : Set H) :=
    fun n => by
      show Submodule.span ℂ ((s (n + 1) : Finset H) : Set H) = _
      rw [hs]
  have hF_succ : ∀ n, F n ≤ F (n + 1) := fun n => by
    rw [hF_next]
    exact (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))).trans
      (hnext_le (s n) n)
  have hF_mono : Monotone F := monotone_nat_of_le_succ hF_succ
  have hu_mem : ∀ n, u n ∈ F (n + 1) := fun n => by
    rw [hF_next]
    refine (hnext_le (s n) n) (Submodule.subset_span ?_)
    simp
  have hF0 : F 0 = ⊥ := by simp [F, hs0]
  refine ⟨fun n => (F n).starProjection, fun _ => isStarProjection_starProjection, fun n => ?_,
    starProjection_eq_zero_of_eq_bot hF0, fun n => ?_, fun x => ?_, fun n => ?_⟩
  · rw [Submodule.range_starProjection]
    infer_instance
  · exact Submodule.starProjection_comp_starProjection_of_le (hF_succ n)
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := hu.exists_dist_lt x hδ
    refine ⟨m + 1, fun n hn => ?_⟩
    have hmem : u m ∈ F n := hF_mono hn (hu_mem m)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    calc ‖x - (F n).starProjection x‖
        = ‖(x - u m) - (F n).starProjection (x - u m)‖ := by
          rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem]
          abel_nf
      _ ≤ ‖x - u m‖ := norm_sub_starProjection_apply_le _ _
      _ < δ := by rwa [← dist_eq_norm]
  · rcases n with _ | n
    · show ‖(1 - (F 0).starProjection) * T * (F 0).starProjection‖ ≤ ε 0
      rw [starProjection_eq_zero_of_eq_bot hF0, mul_zero, norm_zero]
      exact (hε 0).le
    · have key : ∀ (K : Submodule ℂ H) [K.HasOrthogonalProjection],
          K = Submodule.span ℂ ((next (s n) n : Finset H) : Set H) →
            ‖(1 - K.starProjection) * T * K.starProjection‖ ≤ ε (n + 1) := by
        intro K _ hK
        subst hK
        exact hnext_err (s n) n
      exact key (F (n + 1)) (hF_next n)

/-- **E10 (quasinilpotent operators are quasitriangular).** On a separable Hilbert space, an
operator with `gelfandRadius T = 0` has orthogonal projections `P n` of finite rank, increasing
and converging strongly to `1`, with `‖(1 - P n) T P n‖ → 0`. -/
theorem exists_quasitriangular_of_gelfandRadius_eq_zero [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hT : gelfandRadius T = 0) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n)) ∧
      (∀ n, FiniteDimensional ℂ (P n).range) ∧ (∀ n, P n * P (n + 1) = P n) ∧
      (∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧
      Tendsto (fun n => ‖(1 - P n) * T * P n‖) atTop (𝓝 0) := by
  obtain ⟨P, hP, hPfin, -, hPmono, hPlim, hPT⟩ :=
    exists_seq_starProjection_err_le hT (ε := fun n => 1 / ((n : ℝ) + 1)) fun n => by positivity
  exact ⟨P, hP, hPfin, hPmono, hPlim, squeeze_zero (fun _ => norm_nonneg _) hPT
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **E10 for quasinilpotent operators** (`σ(T) = {0}`). -/
theorem exists_quasitriangular_of_spectrum_eq_zero [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hT : spectrum ℂ T = {0}) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n)) ∧
      (∀ n, FiniteDimensional ℂ (P n).range) ∧ (∀ n, P n * P (n + 1) = P n) ∧
      (∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧
      Tendsto (fun n => ‖(1 - P n) * T * P n‖) atTop (𝓝 0) :=
  exists_quasitriangular_of_gelfandRadius_eq_zero (gelfandRadius_eq_zero_of_spectrum_eq hT)

/-- **E10 for the adjoint** of an operator with `gelfandRadius T = 0`. -/
theorem exists_quasitriangular_adjoint_of_gelfandRadius_eq_zero
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H} (hT : gelfandRadius T = 0) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n)) ∧
      (∀ n, FiniteDimensional ℂ (P n).range) ∧ (∀ n, P n * P (n + 1) = P n) ∧
      (∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧
      Tendsto (fun n => ‖(1 - P n) * ContinuousLinearMap.adjoint T * P n‖) atTop (𝓝 0) :=
  exists_quasitriangular_of_gelfandRadius_eq_zero (by rw [gelfandRadius_adjoint, hT])

end Sequence

end TransitiveOperators
