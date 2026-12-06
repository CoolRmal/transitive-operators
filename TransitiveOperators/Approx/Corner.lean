module

public import TransitiveOperators.Approx.ApostolSalinas
public import TransitiveOperators.Approx.NilClosure
public import TransitiveOperators.Approx.PowerBounds
public import TransitiveOperators.Approx.Rota

/-!
# Corners with summable defects, and quasinilpotent operators from two-block models

**CORNER.** Let `W` be a closed subspace, `X = P_W X P_W` an operator supported on `W`, and `(eₖ)`
an orthonormal sequence in `W` with summable defects `∑ₖ (‖X eₖ‖ + ‖X† eₖ‖) ≤ θ`. Let `E` be the
closed span of the `eₖ` and `X'' = (1 - P_E) X (1 - P_E)`. The internal estimate of leaf E4
(`hasReducingKernel_compression_of_summable`) gives `‖X - X''‖ ≤ θ`, and `E` is an
infinite-dimensional subspace of `W` on which `X''` and `X''†` vanish. Since `E ≤ W`, `P_E`
commutes with `P_W` and `X''` is again supported on `W`. Moreover `‖X''‖ ≤ ‖X‖`, and POW gives
`‖X''ⁿ‖ ≤ ‖Xⁿ‖ + n θ ‖X‖ⁿ⁻¹`. The block form of the Apostol–Salinas lemma
(`exists_nilpotent_block_of_reducingKernel`, leaf E3'') then yields `N = P_W N P_W` with `Nⁿ = 0`
and `‖X'' - N‖ ≤ α ‖X''‖ + β + ‖X''ⁿ‖ / (α βⁿ⁻¹)`; the triangle inequality finishes.

**QN from a two-block model.** Let `Q` be quasinilpotent and suppose that for every `δ > 0` there
is a *two-block model* of `Q`: an operator `Q'` with `‖Q - Q'‖ ≤ δ`, a closed `Q'`-invariant
subspace `H₁`, and orthonormal sequences `(eₖ)` in `H₁` and `(fₖ)` in `H₁ᗮ` along which the two
diagonal corners `P Q' P` and `(1 - P) Q' (1 - P)` (`P = P_{H₁}`) have defects at most
`δ / 3 · 2⁻⁽ᵏ⁺¹⁾`. Then `Q` is a norm limit of nilpotent operators.

Quantitatively (leaf QN-quant): if `0 < ε ≤ 1`, `n ≥ 1` and `‖Qⁿ‖ ≤ εⁿ⁺¹ / 2`, put
`C = ‖Q‖ + 1`, `δ = εⁿ⁺¹ / (2 n Cⁿ⁻¹)` and take the model with parameter `δ / 2`, so that the defect
sums are at most `θ = δ / 6`. By COMP and POW both corners `Xᵢ` have `‖Xᵢ‖ ≤ ‖Q‖ + δ / 2` and
`‖Xᵢⁿ‖ ≤ ‖Q'ⁿ‖ ≤ ‖Qⁿ‖ + n (δ / 2) Cⁿ⁻¹`, so CORNER with `α = β = ε` gives nilpotents `Nᵢ` of
order `n` supported on the blocks, with
`‖Xᵢ - Nᵢ‖ ≤ θ + ε (‖Q‖ + δ / 2) + ε + (‖Qⁿ‖ + (2 / 3) n δ Cⁿ⁻¹) / εⁿ ≤ θ + ε (‖Q‖ + δ / 2) + 2 ε`.
The two-block triangular extension (`isNilpotent_norm_sub_le_of_invariant`, leaf E1b) gives
`N = N₁ + P Q' (1 - P) + N₂` with `‖Q' - N‖` at most the same bound, and `N^(2n) = 0` since `N` is
block upper triangular with diagonal blocks `N₁`, `N₂` (`pow_add_eq_zero_of_triangular`). As
`δ ≤ ε / 2`, `‖Q - N‖ ≤ (‖Q‖ + 3) ε`. Gelfand's formula provides `n` for every `ε`.

## Main results

* `pow_add_eq_zero_of_triangular`: a block upper triangular element with diagonal blocks of
  nilpotency orders `i`, `j` has nilpotency order at most `i + j`.
* `exists_nilpotent_block_of_summable_defects` (CORNER).
* `exists_nilpotent_near_of_norm_pow_le_of_model` (QN-quant, from two-block models).
* `mem_closure_isNilpotent_of_forall_twoBlock` (QN, from two-block models).

## References

* C. Apostol, N. Salinas, *Nilpotent approximations and quasinilpotent operators*,
  Pacific J. Math. 61 (1975), no. 2, 327–337.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

section Algebra

variable {R : Type*} [Ring R] {p a : R}

/-- If `a p = p a p`, then `(a p)ᵐ = aᵐ p` for `m ≥ 1`. -/
theorem mul_pow_eq_pow_mul_of_mul_eq (h : a * p = p * a * p) {m : ℕ} (hm : 1 ≤ m) :
    (a * p) ^ m = a ^ m * p := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ k ih =>
    calc (a * p) ^ (k + 1 + 1) = (a * p) ^ (k + 1) * (a * p) := pow_succ _ _
      _ = a ^ (k + 1) * (p * a * p) := by rw [ih (by omega)]; simp only [mul_assoc]
      _ = a ^ (k + 1) * (a * p) := by rw [← h]
      _ = a ^ (k + 1 + 1) * p := by rw [pow_succ a (k + 1)]; simp only [mul_assoc]

/-- If `p a = p a p`, then `(p a)ᵐ = p aᵐ` for `m ≥ 1`. -/
theorem mul_pow_eq_mul_pow_of_mul_eq (h : p * a = p * a * p) {m : ℕ} (hm : 1 ≤ m) :
    (p * a) ^ m = p * a ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ k ih =>
    calc (p * a) ^ (k + 1 + 1) = (p * a) * (p * a) ^ (k + 1) := pow_succ' _ _
      _ = p * a * p * a ^ (k + 1) := by rw [ih (by omega)]; simp only [mul_assoc]
      _ = p * a * a ^ (k + 1) := by rw [← h]
      _ = p * a ^ (k + 1 + 1) := by rw [pow_succ' a (k + 1)]; simp only [mul_assoc]

/-- **Nilpotency order of a block upper triangular element.** If `(1 - p) a p = 0`,
`(p a p)ⁱ = 0` and `((1 - p) a (1 - p))ʲ = 0` with `i, j ≥ 1`, then `a^(i + j) = 0`: indeed
`aⁱ p = (a p)ⁱ = (p a p)ⁱ = 0` and `(1 - p) aʲ = ((1 - p) a)ʲ = ((1 - p) a (1 - p))ʲ = 0`, so
`a^(i + j) = aⁱ p aʲ + aⁱ (1 - p) aʲ = 0`. -/
theorem pow_add_eq_zero_of_triangular (h : (1 - p) * a * p = 0) {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) (h₁ : (p * a * p) ^ i = 0) (h₂ : ((1 - p) * a * (1 - p)) ^ j = 0) :
    a ^ (i + j) = 0 := by
  have hap : a * p = p * a * p := by
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
    exact h
  have hqa : (1 - p) * a = (1 - p) * a * (1 - p) := by
    rw [mul_sub ((1 - p) * a), mul_one, h, sub_zero]
  have h1 : a ^ i * p = 0 := by
    rw [← mul_pow_eq_pow_mul_of_mul_eq hap hi, hap, h₁]
  have h2 : (1 - p) * a ^ j = 0 := by
    rw [← mul_pow_eq_mul_pow_of_mul_eq hqa hj, hqa, h₂]
  calc a ^ (i + j) = a ^ i * p * a ^ j + a ^ i * ((1 - p) * a ^ j) := by
        rw [pow_add]
        noncomm_ring
    _ = 0 := by rw [h1, h2, zero_mul, mul_zero, add_zero]

/-- The blocks of the triangular extension `N₁ + p T (1 - p) + N₂` of `N₁ = p N₁ p` and
`N₂ = (1 - p) N₂ (1 - p)`, for an idempotent `p`: the lower left block vanishes and the diagonal
blocks are `N₁` and `N₂`. -/
theorem blocks_add_mul_mul_add {p N₁ T N₂ : R} (hp : IsIdempotentElem p)
    (h₁ : N₁ = p * N₁ * p) (h₂ : N₂ = (1 - p) * N₂ * (1 - p)) :
    (1 - p) * (N₁ + p * T * (1 - p) + N₂) * p = 0 ∧
      p * (N₁ + p * T * (1 - p) + N₂) * p = N₁ ∧
      (1 - p) * (N₁ + p * T * (1 - p) + N₂) * (1 - p) = N₂ := by
  have hpp : p * p = p := hp.eq
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have hqq : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, hpq, sub_zero]
  have hpp' : ∀ X, p * (p * X) = p * X := fun X => by rw [← mul_assoc, hpp]
  have hpq' : ∀ X, p * ((1 - p) * X) = 0 := fun X => by rw [← mul_assoc, hpq, zero_mul]
  have hqp' : ∀ X, (1 - p) * (p * X) = 0 := fun X => by rw [← mul_assoc, hqp, zero_mul]
  have hqq' : ∀ X, (1 - p) * ((1 - p) * X) = (1 - p) * X := fun X => by rw [← mul_assoc, hqq]
  obtain ⟨A, rfl⟩ : ∃ A, N₁ = p * A * p := ⟨N₁, h₁⟩
  obtain ⟨B, rfl⟩ : ∃ B, N₂ = (1 - p) * B * (1 - p) := ⟨N₂, h₂⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mul_add, add_mul, mul_assoc, hpp', hpq', hqp', hqq', hpp, hqp, hqq, mul_zero,
      add_zero, zero_add]

end Algebra

section Series

/-- `∑ₖ c 2⁻⁽ᵏ⁺¹⁾` converges. -/
theorem summable_mul_half_pow_succ (c : ℝ) :
    Summable fun k : ℕ => c * (1 / 2 : ℝ) ^ (k + 1) :=
  (summable_geometric_two.mul_left (c / 2)).congr fun k => by ring

/-- `∑ₖ c 2⁻⁽ᵏ⁺¹⁾ = c`. -/
theorem tsum_mul_half_pow_succ (c : ℝ) : ∑' k : ℕ, c * (1 / 2 : ℝ) ^ (k + 1) = c := by
  have h : (fun k : ℕ => c * (1 / 2 : ℝ) ^ (k + 1)) = fun k => c / 2 * (1 / 2) ^ k :=
    funext fun k => by ring
  rw [h, tsum_mul_left, tsum_geometric_two]
  ring

end Series

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Corner

/-- A subspace with an orthogonal projection is closed. -/
theorem isClosed_of_hasOrthogonalProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsClosed (K : Set H) := by
  have := ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isStarProjection_starProjection (U := K)).isIdempotentElem
  rwa [Submodule.range_starProjection] at this

/-- The adjoint of a compression `P T P` by an orthogonal projection `P` is `P T† P`. -/
theorem adjoint_mul_mul_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (T : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (P * T * P) = P * ContinuousLinearMap.adjoint T * P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]

/-- A compression `P T P` by an orthogonal projection has norm at most `‖T‖`. -/
theorem norm_mul_mul_le_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (T : H →L[ℂ] H) : ‖P * T * P‖ ≤ ‖T‖ :=
  calc ‖P * T * P‖ ≤ ‖P‖ * ‖T‖ * ‖P‖ := norm_mul₃_le
    _ ≤ 1 * ‖T‖ * 1 := by gcongr <;> exact hP.norm_le
    _ = ‖T‖ := by rw [one_mul, mul_one]

variable [TopologicalSpace.SeparableSpace H]

/-- **CORNER.** Let `W` be a closed subspace of a separable Hilbert space, `X = P_W X P_W` an
operator supported on `W`, and `(eₖ)` an orthonormal sequence in `W` with summable defects
`∑ₖ (‖X eₖ‖ + ‖X† eₖ‖) ≤ θ`. Then for `α, β > 0` and `n ≥ 1` there is `N = P_W N P_W` with
`Nⁿ = 0` and `‖X - N‖ ≤ θ + α ‖X‖ + β + (‖Xⁿ‖ + n θ ‖X‖ⁿ⁻¹) / (α βⁿ⁻¹)`.

Compress away the closed span `E` of the `eₖ` (`hasReducingKernel_compression_of_summable`, at
cost `θ`), then apply the block Apostol–Salinas lemma `exists_nilpotent_block_of_reducingKernel`
to the compression, whose powers are controlled by POW. -/
theorem exists_nilpotent_block_of_summable_defects (W : Submodule ℂ H)
    [W.HasOrthogonalProjection] {X : H →L[ℂ] H}
    (hX : X = W.starProjection * X * W.starProjection) {e : ℕ → H} (he : Orthonormal ℂ e)
    (heW : ∀ k, e k ∈ W) {θ : ℝ}
    (hs : Summable fun k => ‖X (e k)‖ + ‖ContinuousLinearMap.adjoint X (e k)‖)
    (hθ : ∑' k, (‖X (e k)‖ + ‖ContinuousLinearMap.adjoint X (e k)‖) ≤ θ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : H →L[ℂ] H, N = W.starProjection * N * W.starProjection ∧ N ^ n = 0 ∧
      ‖X - N‖ ≤ θ + α * ‖X‖ + β + (‖X ^ n‖ + n * θ * ‖X‖ ^ (n - 1)) / (α * β ^ (n - 1)) := by
  set E := (Submodule.span ℂ (Set.range e)).topologicalClosure with hEdef
  have heE : ∀ k, e k ∈ E := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨hker, hnorm, -⟩ := hasReducingKernel_compression_of_summable he heE le_rfl hs
  set P := E.starProjection with hPdef
  set X'' := (1 - P) * X * (1 - P) with hX''def
  have hPproj : IsStarProjection P := isStarProjection_starProjection
  -- `E ≤ W`, so `P` commutes with `P_W`
  have hEW : E ≤ W := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_of_hasOrthogonalProjection W)
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact heW k
  have hPW : P * W.starProjection = P := Submodule.starProjection_comp_starProjection_of_le hEW
  have hWP : W.starProjection * P = P :=
    mul_eq_right_of_isStarProjection hPproj isStarProjection_starProjection hPW
  have hcomm : W.starProjection * (1 - P) = (1 - P) * W.starProjection := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hWP, hPW]
  -- `X''` is supported on `W`
  have hX''W : W.starProjection * X'' * W.starProjection = X'' := by
    calc W.starProjection * X'' * W.starProjection
        = (W.starProjection * (1 - P)) * X * ((1 - P) * W.starProjection) := by
          simp only [hX''def, mul_assoc]
      _ = ((1 - P) * W.starProjection) * X * (W.starProjection * (1 - P)) := by rw [hcomm]
      _ = (1 - P) * (W.starProjection * X * W.starProjection) * (1 - P) := by
          simp only [mul_assoc]
      _ = X'' := by rw [← hX]
  obtain ⟨N, hNW, hNn, hNnorm⟩ :=
    exists_nilpotent_block_of_reducingKernel hX''W hEW hker.2.1 hker.2.2 hn hα hβ
  refine ⟨N, hNW.symm, hNn, ?_⟩
  -- bounds for `X''`
  have hXX'' : ‖X - X''‖ ≤ θ := hnorm.trans hθ
  have hX''norm : ‖X''‖ ≤ ‖X‖ := norm_mul_mul_le_of_isStarProjection hPproj.one_sub X
  have hX''pow : ‖X'' ^ n‖ ≤ ‖X ^ n‖ + n * θ * ‖X‖ ^ (n - 1) :=
    norm_pow_le_of_norm_sub_le (by rwa [norm_sub_rev]) hX''norm le_rfl n
  calc ‖X - N‖ ≤ ‖X - X''‖ + ‖X'' - N‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ θ + (α * ‖X''‖ + β + ‖X'' ^ n‖ / (α * β ^ (n - 1))) := add_le_add hXX'' hNnorm
    _ ≤ θ + (α * ‖X‖ + β + (‖X ^ n‖ + n * θ * ‖X‖ ^ (n - 1)) / (α * β ^ (n - 1))) := by
        gcongr
    _ = θ + α * ‖X‖ + β + (‖X ^ n‖ + n * θ * ‖X‖ ^ (n - 1)) / (α * β ^ (n - 1)) := by ring

end Corner

section QN

variable [TopologicalSpace.SeparableSpace H]

/-- **QN-quant from two-block models.** Let `Q` admit, for every `δ > 0`, a two-block model: an
operator `Q'` with `‖Q - Q'‖ ≤ δ`, a closed `Q'`-invariant subspace `H₁` and orthonormal
sequences `(eₖ)` in `H₁`, `(fₖ)` in `H₁ᗮ` along which the corners `P Q' P` and
`(1 - P) Q' (1 - P)` (`P = P_{H₁}`) have defects at most `δ / 3 · 2⁻⁽ᵏ⁺¹⁾`. If `0 < ε ≤ 1`,
`n ≥ 1` and `‖Qⁿ‖ ≤ εⁿ⁺¹ / 2`, then there is `N` with `N^(2n) = 0` and `‖Q - N‖ ≤ (‖Q‖ + 3) ε`.

The model is used with parameter `δ / 2`, `δ = εⁿ⁺¹ / (2 n Cⁿ⁻¹)`, `C = ‖Q‖ + 1`; then CORNER
(with `α = β = ε`) in both corners and the two-block triangular extension E1b. -/
theorem exists_nilpotent_near_of_norm_pow_le_of_model {Q : H →L[ℂ] H}
    (hmodel : ∀ δ : ℝ, 0 < δ → ∃ (Q' : H →L[ℂ] H) (H₁ : Submodule ℂ H)
      (_ : H₁.HasOrthogonalProjection) (e f : ℕ → H),
      ‖Q - Q'‖ ≤ δ ∧ (∀ x ∈ H₁, Q' x ∈ H₁) ∧
      Orthonormal ℂ e ∧ (∀ k, e k ∈ H₁) ∧ Orthonormal ℂ f ∧ (∀ k, f k ∈ H₁ᗮ) ∧
      (∀ k, ‖Q' (e k)‖ + ‖H₁.starProjection (ContinuousLinearMap.adjoint Q' (e k))‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1)) ∧
      (∀ k, ‖H₁ᗮ.starProjection (Q' (f k))‖ + ‖ContinuousLinearMap.adjoint Q' (f k)‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hQn : ‖Q ^ n‖ ≤ ε ^ (n + 1) / 2) :
    ∃ N : H →L[ℂ] H, N ^ (2 * n) = 0 ∧ ‖Q - N‖ ≤ (‖Q‖ + 3) * ε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the constants
  set C : ℝ := ‖Q‖ + 1 with hCdef
  have hC1 : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg Q)
  have hK1 : 1 ≤ ((m : ℝ) + 1) * C ^ m :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left m.cast_nonneg) (one_le_pow₀ hC1)
  set δ : ℝ := ε ^ (m + 1 + 1) / (2 * (((m : ℝ) + 1) * C ^ m)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hKδ : ((m : ℝ) + 1) * δ * C ^ m = ε ^ (m + 1 + 1) / 2 := by
    rw [hδdef]
    field_simp
  have hδε : δ ≤ ε / 2 := by
    have h1 : ε ^ (m + 1 + 1) ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set δ₁ : ℝ := δ / 2 with hδ₁def
  set θ : ℝ := δ₁ / 3 with hθdef
  have hδ₁0 : 0 < δ₁ := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  -- the model
  obtain ⟨Q', H₁, hH₁, e, f, hQQ', hinv, he, heH, hf, hfH, hde, hdf⟩ := hmodel δ₁ hδ₁0
  set P := H₁.starProjection with hPdef
  set P₂ := H₁ᗮ.starProjection with hP₂def
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hP₂ : IsStarProjection P₂ := isStarProjection_starProjection
  have hP₂P : P₂ = 1 - P := Submodule.starProjection_orthogonal' H₁
  have hinv' : (1 - P) * Q' * P = 0 :=
    (one_sub_starProjection_mul_mul_starProjection_eq_zero_iff H₁).mpr hinv
  -- norms of `Q'` and of its powers
  have hQ' : ‖Q'‖ ≤ ‖Q‖ + δ₁ := (norm_le_norm_add_norm_sub Q Q').trans (by linarith)
  have hQ'C : ‖Q'‖ ≤ C := by linarith
  have hQ'pow : ‖Q' ^ (m + 1)‖ ≤ ‖Q ^ (m + 1)‖ + ((m : ℝ) + 1) * δ₁ * C ^ m := by
    have := norm_pow_le_of_norm_sub_le (x := Q') (y := Q) (δ := δ₁)
      (by rw [norm_sub_rev]; exact hQQ') hQ'C (by linarith) (m + 1)
    simpa using this
  -- the bound in one corner
  have hblock : ∀ Y N : H →L[ℂ] H, ‖Y‖ ≤ ‖Q'‖ → ‖Y ^ (m + 1)‖ ≤ ‖Q' ^ (m + 1)‖ →
      ‖Y - N‖ ≤ θ + ε * ‖Y‖ + ε + (‖Y ^ (m + 1)‖ + ((m + 1 : ℕ) : ℝ) * θ * ‖Y‖ ^ (m + 1 - 1)) /
        (ε * ε ^ (m + 1 - 1)) →
      ‖Y - N‖ ≤ θ + ε * (‖Q‖ + δ₁) + 2 * ε := by
    intro Y N hY hYpow hYN
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hYN
    have hYm : ‖Y‖ ^ m ≤ C ^ m := pow_le_pow_left₀ (norm_nonneg _) (hY.trans hQ'C) m
    have hnum : ‖Y ^ (m + 1)‖ + ((m : ℝ) + 1) * θ * ‖Y‖ ^ m ≤ ε ^ (m + 1 + 1) := by
      calc ‖Y ^ (m + 1)‖ + ((m : ℝ) + 1) * θ * ‖Y‖ ^ m
          ≤ (‖Q ^ (m + 1)‖ + ((m : ℝ) + 1) * δ₁ * C ^ m) + ((m : ℝ) + 1) * θ * C ^ m := by
            gcongr
            exact hYpow.trans hQ'pow
        _ = ‖Q ^ (m + 1)‖ + 2 / 3 * (((m : ℝ) + 1) * δ * C ^ m) := by
            rw [hθdef, hδ₁def]
            ring
        _ ≤ ε ^ (m + 1 + 1) / 2 + 2 / 3 * (ε ^ (m + 1 + 1) / 2) := by
            rw [hKδ]
            gcongr
        _ ≤ ε ^ (m + 1 + 1) := by nlinarith [pow_pos hε (m + 1 + 1)]
    have hfrac : (‖Y ^ (m + 1)‖ + ((m : ℝ) + 1) * θ * ‖Y‖ ^ m) / (ε * ε ^ m) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ ε ^ (m + 1 + 1) := hnum
        _ = ε * (ε * ε ^ m) := by ring
    have hεY : ε * ‖Y‖ ≤ ε * (‖Q‖ + δ₁) := by gcongr; exact hY.trans hQ'
    linarith
  -- the upper corner `X₁ = P Q' P`
  set X₁ := P * Q' * P with hX₁def
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hX₁W : X₁ = P * X₁ * P := by
    rw [hX₁def, show P * (P * Q' * P) * P = (P * P) * Q' * (P * P) by noncomm_ring, hPP]
  have hX₁e : ∀ k, ‖X₁ (e k)‖ + ‖ContinuousLinearMap.adjoint X₁ (e k)‖ ≤
      δ₁ / 3 * (1 / 2) ^ (k + 1) := by
    intro k
    have hPe : P (e k) = e k := Submodule.starProjection_eq_self_iff.mpr (heH k)
    have h1 : X₁ (e k) = P (Q' (e k)) := by
      rw [hX₁def, mul_apply_eq_comp, mul_apply_eq_comp, hPe]
    have h2 : ContinuousLinearMap.adjoint X₁ (e k) =
        H₁.starProjection (ContinuousLinearMap.adjoint Q' (e k)) := by
      rw [hX₁def, adjoint_mul_mul_of_isStarProjection hP, mul_apply_eq_comp, mul_apply_eq_comp,
        hPe]
    rw [h1, h2]
    exact (add_le_add (H₁.norm_starProjection_apply_le _) le_rfl).trans (hde k)
  have hs₁ : Summable fun k => ‖X₁ (e k)‖ + ‖ContinuousLinearMap.adjoint X₁ (e k)‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hX₁e (summable_mul_half_pow_succ _)
  have hθ₁ : ∑' k, (‖X₁ (e k)‖ + ‖ContinuousLinearMap.adjoint X₁ (e k)‖) ≤ θ :=
    (Summable.tsum_le_tsum hX₁e hs₁ (summable_mul_half_pow_succ _)).trans_eq
      (tsum_mul_half_pow_succ _)
  obtain ⟨N₁, hN₁W, hN₁n, hN₁⟩ := exists_nilpotent_block_of_summable_defects H₁ hX₁W he heH hs₁
    hθ₁ hε hε (n := m + 1) (by omega)
  have hX₁N₁ : ‖X₁ - N₁‖ ≤ θ + ε * (‖Q‖ + δ₁) + 2 * ε :=
    hblock X₁ N₁ (norm_mul_mul_le_of_isStarProjection hP Q')
      (norm_corner_pow_le_of_triangular hP hinv' (by omega)).1 hN₁
  -- the lower corner `X₂ = (1 - P) Q' (1 - P)`
  set X₂ := P₂ * Q' * P₂ with hX₂def
  have hP₂P₂ : P₂ * P₂ = P₂ := hP₂.isIdempotentElem.eq
  have hX₂W : X₂ = P₂ * X₂ * P₂ := by
    rw [hX₂def, show P₂ * (P₂ * Q' * P₂) * P₂ = (P₂ * P₂) * Q' * (P₂ * P₂) by noncomm_ring,
      hP₂P₂]
  have hX₂f : ∀ k, ‖X₂ (f k)‖ + ‖ContinuousLinearMap.adjoint X₂ (f k)‖ ≤
      δ₁ / 3 * (1 / 2) ^ (k + 1) := by
    intro k
    have hPf : P₂ (f k) = f k := Submodule.starProjection_eq_self_iff.mpr (hfH k)
    have h1 : X₂ (f k) = H₁ᗮ.starProjection (Q' (f k)) := by
      rw [hX₂def, mul_apply_eq_comp, mul_apply_eq_comp, hPf]
    have h2 : ContinuousLinearMap.adjoint X₂ (f k) = P₂ (ContinuousLinearMap.adjoint Q' (f k)) := by
      rw [hX₂def, adjoint_mul_mul_of_isStarProjection hP₂, mul_apply_eq_comp, mul_apply_eq_comp,
        hPf]
    rw [h1, h2]
    exact (add_le_add le_rfl (H₁ᗮ.norm_starProjection_apply_le _)).trans (hdf k)
  have hs₂ : Summable fun k => ‖X₂ (f k)‖ + ‖ContinuousLinearMap.adjoint X₂ (f k)‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hX₂f (summable_mul_half_pow_succ _)
  have hθ₂ : ∑' k, (‖X₂ (f k)‖ + ‖ContinuousLinearMap.adjoint X₂ (f k)‖) ≤ θ :=
    (Summable.tsum_le_tsum hX₂f hs₂ (summable_mul_half_pow_succ _)).trans_eq
      (tsum_mul_half_pow_succ _)
  obtain ⟨N₂, hN₂W, hN₂n, hN₂⟩ := exists_nilpotent_block_of_summable_defects H₁ᗮ hX₂W hf hfH
    hs₂ hθ₂ hε hε (n := m + 1) (by omega)
  have hX₂' : X₂ = (1 - P) * Q' * (1 - P) := by rw [hX₂def, hP₂P]
  have hX₂N₂ : ‖X₂ - N₂‖ ≤ θ + ε * (‖Q‖ + δ₁) + 2 * ε :=
    hblock X₂ N₂ (norm_mul_mul_le_of_isStarProjection hP₂ Q')
      (by rw [hX₂']; exact (norm_corner_pow_le_of_triangular hP hinv' (by omega)).2) hN₂
  -- the two-block triangular extension
  have hN₂W' : N₂ = (1 - P) * N₂ * (1 - P) := by rw [← hP₂P]; exact hN₂W
  obtain ⟨-, hQ'N⟩ := isNilpotent_norm_sub_le_of_invariant H₁ hinv ⟨m + 1, hN₁n⟩ hN₁W
    ⟨m + 1, hN₂n⟩ hN₂W' hX₁N₁ (by rw [← hX₂']; exact hX₂N₂)
  obtain ⟨hlow, hdiag₁, hdiag₂⟩ :=
    blocks_add_mul_mul_add (T := Q') hP.isIdempotentElem hN₁W hN₂W'
  refine ⟨N₁ + P * Q' * (1 - P) + N₂, ?_, ?_⟩
  · rw [two_mul]
    exact pow_add_eq_zero_of_triangular hlow (by omega) (by omega) (by rw [hdiag₁]; exact hN₁n)
      (by rw [hdiag₂]; exact hN₂n)
  · have hεδ₁ : ε * δ₁ ≤ δ₁ := mul_le_of_le_one_left hδ₁0.le hε1
    calc ‖Q - (N₁ + P * Q' * (1 - P) + N₂)‖
        ≤ ‖Q - Q'‖ + ‖Q' - (N₁ + P * Q' * (1 - P) + N₂)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ₁ + (θ + ε * (‖Q‖ + δ₁) + 2 * ε) := add_le_add hQQ' hQ'N
      _ ≤ (‖Q‖ + 3) * ε := by
          rw [hθdef]
          nlinarith

/-- **QN from two-block models.** A quasinilpotent operator on a separable Hilbert space that
admits a two-block model for every `δ > 0` (see `exists_nilpotent_near_of_norm_pow_le_of_model`)
is a norm limit of nilpotent operators.

Given `η > 0`, let `ε = min(1, η / (2 (‖Q‖ + 3)))`. Gelfand's formula gives `n ≥ 1` with
`‖Qⁿ‖ ≤ (ε² / 2)ⁿ ≤ εⁿ⁺¹ / 2`, and QN-quant gives a nilpotent `N` with
`‖Q - N‖ ≤ (‖Q‖ + 3) ε < η`. -/
theorem mem_closure_isNilpotent_of_forall_twoBlock {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0})
    (hmodel : ∀ δ : ℝ, 0 < δ → ∃ (Q' : H →L[ℂ] H) (H₁ : Submodule ℂ H)
      (_ : H₁.HasOrthogonalProjection) (e f : ℕ → H),
      ‖Q - Q'‖ ≤ δ ∧ (∀ x ∈ H₁, Q' x ∈ H₁) ∧
      Orthonormal ℂ e ∧ (∀ k, e k ∈ H₁) ∧ Orthonormal ℂ f ∧ (∀ k, f k ∈ H₁ᗮ) ∧
      (∀ k, ‖Q' (e k)‖ + ‖H₁.starProjection (ContinuousLinearMap.adjoint Q' (e k))‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1)) ∧
      (∀ k, ‖H₁ᗮ.starProjection (Q' (f k))‖ + ‖ContinuousLinearMap.adjoint Q' (f k)‖
          ≤ δ / 3 * (1 / 2) ^ (k + 1))) :
    Q ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  rw [Metric.mem_closure_iff]
  intro η hη
  set ε : ℝ := min 1 (η / (2 * (‖Q‖ + 3))) with hεdef
  have hQ3 : 0 < ‖Q‖ + 3 := by positivity
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : (‖Q‖ + 3) * ε < η := by
    have h1 : ε ≤ η / (2 * (‖Q‖ + 3)) := min_le_right _ _
    calc (‖Q‖ + 3) * ε ≤ (‖Q‖ + 3) * (η / (2 * (‖Q‖ + 3))) := by gcongr
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  -- Gelfand's formula
  obtain ⟨n, hn, hQn⟩ := exists_norm_pow_le_pow_of_spectrum_eq_zero hQ (ρ := ε ^ 2 / 2)
    (by positivity)
  have hQn' : ‖Q ^ n‖ ≤ ε ^ (n + 1) / 2 := by
    have h2n : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    calc ‖Q ^ n‖ ≤ (ε ^ 2 / 2) ^ n := hQn
      _ = ε ^ (2 * n) / 2 ^ n := by rw [div_pow, ← pow_mul]
      _ ≤ ε ^ (n + 1) / 2 :=
          div_le_div₀ (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by omega)) (by norm_num)
            h2n
  obtain ⟨N, hN, hQN⟩ := exists_nilpotent_near_of_norm_pow_le_of_model hmodel hε hε1 hn hQn'
  exact ⟨N, ⟨2 * n, hN⟩, by rw [dist_eq_norm]; exact hQN.trans_lt hεη⟩

end QN

end TransitiveOperators
