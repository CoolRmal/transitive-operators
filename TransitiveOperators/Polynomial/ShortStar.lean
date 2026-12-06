module

public import Mathlib

/-!
# Short stars (§12, Lemma `star`)

Lemma `star` of the manuscript ("Short stars"), for the stars `raySet ω q θ h` with rays
`ω^k e^{iθ} [0, h]` (`ω^q = 1`, `|ω| = 1`) and the normalized strata `normStratum I M`
(`exists_cover`); `Star.lean` deduces `familyOK_stratum` for `ω = e^{2πi/q}`. This file only
uses Mathlib, and `Twist.lean` imports it.

The proof follows the manuscript with explicit constants. Near a member `f₀` of the stratum, the
angle `θ` is chosen generic for `f₀` (`exists_angle`); every pair of rays is then separated up to
some length `h` for the members `ρ`-close to `f₀` (`good_of_pow_ne`, `good_of_eq`,
`good_of_first`), which gives one star near `f₀` (`exists_injOn_of_mem`); the coefficient
vectors of the stratum form a compact set (`isCompact_image_normStratum`), covered by finitely
many such neighbourhoods. Let
`f = z^k + Σ_{j ∈ I, j > k} a_j z^j` with support `I`, `k = min I`, `|a_j| ≤ M` and `j ≤ D` on
`I`, and let `z = t c α`, `w = u t c β` with `|c| = |α| = |β| = 1`, `0 < t ≤ 1`, `0 ≤ u ≤ 1`. If
`f(z) = f(w)`, the equation divided by `(t c)^k` reads (`eq_zero_of_eval_eq`)
`(α^k - u^k β^k) + Σ_{j ∈ I, j > k} a_j (t c)^{j-k} (α^j - u^j β^j) = 0`, and:

* rays with `α^k ≠ β^k` (`norm_pow_sub_pow_le`): `|α^k - β^k| ≤ 4 |I| M t`;
* the same ray (`one_sub_le_of_eval_eq`): `1 - u ≤ |I| M D t (1 - u)`;
* distinct rays with `α^k = β^k` (`abs_im_le_of_eval_eq`), `j₀` the first exponent of `I` with
  `α^{j₀} ≠ β^{j₀}` and `2 |I| M D t ≤ 1`: first `1 - u ≤ 4 |I| M t^{j₀-k}`, and then the
  imaginary part of the equation multiplied by `α^{-k}` gives
  `|Im (a_{j₀} (α^{j₀} - β^{j₀}) α^{-k} c^{j₀-k})| ≤ K t` with `K` depending on `|I|, M, D`.

Besides: two `q`-th roots of unity with the same `j`-th powers for all `j ∈ I` agree if
`gcd (q, I) = 1` (`eq_of_forall_pow_eq`); an angle `θ` avoiding the zeros of finitely many
functions `θ ↦ Im (w e^{imθ})` exists (`exists_angle`, the zeros are countable); and finitely many
conditions on two small positive parameters hold simultaneously (`exists_pos_forall_of_finite`).
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace TransitiveOperators

namespace ShortStar

/-! ### Finitely many conditions on two small parameters -/

/-- Finitely many conditions, each holding for some positive values of two parameters and
stable under decreasing them, hold simultaneously for some positive values. -/
theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ → Prop}
    (hP : ∀ i, ∃ h > 0, ∃ ρ > 0, P i h ρ)
    (hmono : ∀ i h ρ h' ρ', P i h ρ → h' ≤ h → ρ' ≤ ρ → P i h' ρ') :
    ∃ h > 0, ∃ ρ > 0, ∀ i, P i h ρ := by
  have hev : ∀ i, ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, P i x.1 x.2 := by
    intro i
    obtain ⟨h, hh, ρ, hρ, hPi⟩ := hP i
    filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hh) (Ioc_mem_nhdsGT hρ)] with x hx
    exact hmono i h ρ x.1 x.2 hPi hx.1.2 hx.2.2
  have hpos : ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < x.1 ∧ 0 < x.2 :=
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
  obtain ⟨x, hx, hx1, hx2⟩ := ((Filter.eventually_all.2 hev).and hpos).exists
  exact ⟨x.1, hx1, x.2, hx2, hx⟩

/-! ### Roots of unity separated by the exponents -/

/-- Two `q`-th roots of unity with the same `j`-th powers for all `j ∈ I` agree when
`gcd (q, I) = 1`: the order of their quotient divides `q` and every `j ∈ I`. -/
theorem eq_of_forall_pow_eq {q : ℕ} (hq : 0 < q) {I : Finset ℕ} (hI : Nat.Coprime q (I.gcd id))
    {α β : ℂ} (hα : α ^ q = 1) (hβ : β ^ q = 1) (h : ∀ j ∈ I, α ^ j = β ^ j) : α = β := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hβ
    exact zero_ne_one hβ
  have hζ : ∀ n, α ^ n = β ^ n → (α / β) ^ n = 1 := fun n hn => by
    rw [div_pow, hn, div_self (pow_ne_zero n hβ0)]
  have hord : orderOf (α / β) = 1 := Nat.eq_one_of_dvd_coprimes hI
    (orderOf_dvd_of_pow_eq_one (hζ q (hα.trans hβ.symm)))
    (Finset.dvd_gcd fun j hj => orderOf_dvd_of_pow_eq_one (hζ j (h j hj)))
  exact (div_eq_one_iff_eq hβ0).1 (orderOf_eq_one_iff.1 hord)

/-! ### A generic angle -/

/-- The zeros of `θ ↦ Im (w e^{imθ})`, `w ≠ 0`, `m > 0`, are countable: they are the solutions
of `arg w + m θ ∈ π ℤ`. -/
theorem countable_setOf_im_eq_zero {w : ℂ} (hw : w ≠ 0) {m : ℕ} (hm : 0 < m) :
    {θ : ℝ | (w * Complex.exp (θ * Complex.I) ^ m).im = 0}.Countable := by
  refine (Set.countable_range fun n : ℤ => (n * Real.pi - Complex.arg w) / m).mono ?_
  intro θ hθ
  have hrepr : w * Complex.exp (θ * Complex.I) ^ m =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w + m * θ : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h0 : ‖w‖ * Real.sin (Complex.arg w + m * θ) = 0 := by
    rw [← Complex.exp_ofReal_mul_I_im, ← Complex.im_ofReal_mul, ← hrepr]
    exact hθ
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1
    ((mul_eq_zero.1 h0).resolve_left (norm_ne_zero_iff.2 hw))
  refine ⟨n, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [div_eq_iff hm']
  linarith

/-- An angle avoiding the zeros of finitely many functions `θ ↦ Im (w e^{imθ})`, `w ≠ 0`,
`m > 0`: the reals are uncountable. -/
theorem exists_angle {ι : Type*} [Finite ι] (S : Set ι) (w : ι → ℂ) (m : ι → ℕ)
    (hw : ∀ i ∈ S, w i ≠ 0) (hm : ∀ i ∈ S, 0 < m i) :
    ∃ θ : ℝ, ∀ i ∈ S, (w i * Complex.exp (θ * Complex.I) ^ m i).im ≠ 0 := by
  have hB : (⋃ i ∈ S, {θ : ℝ | (w i * Complex.exp (θ * Complex.I) ^ m i).im = 0}).Countable :=
    (Set.toFinite S).countable.biUnion fun i hi => countable_setOf_im_eq_zero (hw i hi) (hm i hi)
  by_contra hcon
  push Not at hcon
  refine Cardinal.not_countable_real (hB.mono fun θ _ => ?_)
  obtain ⟨i, hi, h0⟩ := hcon θ
  exact Set.mem_biUnion hi h0

/-! ### The equation `f (t c α) = f (u t c β)` -/

section Estimates

variable {I : Finset ℕ} {k D j j₀ : ℕ} {M t u : ℝ} {f : ℂ[X]} {c α β : ℂ}

theorem norm_ofReal_mul_pow (hc : ‖c‖ = 1) (ht : 0 ≤ t) (n : ℕ) :
    ‖((t : ℂ) * c) ^ n‖ = t ^ n := by
  rw [norm_pow, norm_mul, hc, mul_one, Complex.norm_of_nonneg ht]

theorem norm_pow_sub_le_two (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (j : ℕ) : ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ ≤ 2 := by
  have h1 : ‖(u : ℂ) ^ j * β ^ j‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow, hβ, one_pow, mul_one, Complex.norm_of_nonneg hu0]
    exact pow_le_one₀ hu0 hu1
  have h2 : ‖α ^ j‖ = 1 := by rw [norm_pow, hα, one_pow]
  calc ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ ≤ ‖α ^ j‖ + ‖(u : ℂ) ^ j * β ^ j‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

theorem norm_pow_sub_of_pow_eq (hα : ‖α‖ = 1) (hab : α ^ j = β ^ j) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ = 1 - u ^ j := by
  have h : α ^ j - (u : ℂ) ^ j * β ^ j = ((1 - u ^ j : ℝ) : ℂ) * α ^ j := by
    rw [← hab]
    push_cast
    ring
  rw [h, norm_mul, norm_pow, hα, one_pow, mul_one,
    Complex.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ hu0 hu1))]

theorem one_sub_pow_le (hu0 : 0 ≤ u) (j : ℕ) : 1 - u ^ j ≤ j * (1 - u) := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ u - 1 by linarith) j
  rw [show (1 : ℝ) + (u - 1) = u by ring] at h
  linarith

theorem norm_term_le (hM : ‖f.coeff j‖ ≤ M) (hc : ‖c‖ = 1) (ht : 0 ≤ t) (x : ℂ) :
    ‖f.coeff j * ((t : ℂ) * c) ^ (j - k) * x‖ ≤ M * t ^ (j - k) * ‖x‖ := by
  rw [norm_mul, norm_mul, norm_ofReal_mul_pow hc ht]
  gcongr

/-- `f (t c α) = f (u t c β)` divided by `(t c)^k`, with the trailing term split off. -/
theorem eq_zero_of_eval_eq (hsupp : f.support = I) (hk : k ∈ I) (hkI : ∀ j ∈ I, k ≤ j)
    (hk1 : f.coeff k = 1) (hc : ‖c‖ = 1) (ht : 0 < t)
    (heq : f.eval ((t : ℂ) * c * α) = f.eval ((u : ℂ) * t * c * β)) :
    (α ^ k - (u : ℂ) ^ k * β ^ k) + ∑ j ∈ I.erase k,
      f.coeff j * ((t : ℂ) * c) ^ (j - k) * (α ^ j - (u : ℂ) ^ j * β ^ j) = 0 := by
  have htc : (t : ℂ) * c ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, hc, mul_one, Complex.norm_of_nonneg ht.le]
    exact ht.ne'
  have hsum : ∀ x : ℂ, f.eval x = ∑ j ∈ I, f.coeff j * x ^ j := fun x => by
    rw [eval_eq_sum, sum_def, hsupp]
  have h0 : ((t : ℂ) * c) ^ k * ∑ j ∈ I,
      f.coeff j * ((t : ℂ) * c) ^ (j - k) * (α ^ j - (u : ℂ) ^ j * β ^ j) = 0 := by
    have hd := sub_eq_zero.2 heq
    rw [hsum, hsum, ← Finset.sum_sub_distrib] at hd
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hd
    have hpow : ((t : ℂ) * c) ^ k * ((t : ℂ) * c) ^ (j - k) = ((t : ℂ) * c) ^ j := by
      rw [← pow_add, Nat.add_sub_cancel' (hkI j hj)]
    calc ((t : ℂ) * c) ^ k *
          (f.coeff j * ((t : ℂ) * c) ^ (j - k) * (α ^ j - (u : ℂ) ^ j * β ^ j))
        = f.coeff j * (((t : ℂ) * c) ^ k * ((t : ℂ) * c) ^ (j - k)) *
          (α ^ j - (u : ℂ) ^ j * β ^ j) := by ring
      _ = f.coeff j * ((t : ℂ) * c * α) ^ j - f.coeff j * ((u : ℂ) * t * c * β) ^ j := by
          rw [hpow]
          ring
  have h1 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero k htc)
  rwa [← Finset.add_sum_erase I _ hk, hk1, Nat.sub_self, pow_zero, one_mul, one_mul] at h1

/-- **Rays with different `k`-th powers.** -/
theorem norm_pow_sub_pow_le (hsupp : f.support = I) (hk : k ∈ I) (hkI : ∀ j ∈ I, k ≤ j)
    (hk1 : f.coeff k = 1) (hM : ∀ j ∈ I, ‖f.coeff j‖ ≤ M) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1)
    (hβ : ‖β‖ = 1) (ht : 0 < t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (heq : f.eval ((t : ℂ) * c * α) = f.eval ((u : ℂ) * t * c * β)) :
    ‖α ^ k - β ^ k‖ ≤ 4 * (I.card * M) * t := by
  have h := eq_neg_of_add_eq_zero_left (eq_zero_of_eval_eq hsupp hk hkI hk1 hc ht heq)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k hk)
  have hR : ‖∑ j ∈ I.erase k, f.coeff j * ((t : ℂ) * c) ^ (j - k) *
      (α ^ j - (u : ℂ) ^ j * β ^ j)‖ ≤ I.card * (2 * M * t) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * M * t) fun j hj => ?_).trans ?_)
    · have hjI := Finset.mem_of_mem_erase hj
      have hjk : k < j := lt_of_le_of_ne (hkI j hjI) (Finset.ne_of_mem_erase hj).symm
      calc _ ≤ M * t ^ (j - k) * ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ :=
            norm_term_le (hM j hjI) hc ht.le _
        _ ≤ M * t * 2 := by
          gcongr
          · exact pow_le_of_le_one ht.le ht1 (by omega)
          · exact norm_pow_sub_le_two hα hβ hu0 hu1 j
        _ = 2 * M * t := by ring
    · rw [nsmul_eq_mul]
      gcongr
      exact Finset.erase_subset _ _
  have h2 : 1 - u ^ k ≤ ‖α ^ k - (u : ℂ) ^ k * β ^ k‖ := by
    have h3 := norm_sub_norm_le (α ^ k) ((u : ℂ) ^ k * β ^ k)
    rwa [norm_pow, hα, one_pow, norm_mul, norm_pow, norm_pow, hβ, one_pow, mul_one,
      Complex.norm_of_nonneg hu0] at h3
  have h4 : ‖α ^ k - β ^ k‖ ≤ ‖α ^ k - (u : ℂ) ^ k * β ^ k‖ + (1 - u ^ k) := by
    calc ‖α ^ k - β ^ k‖
        = ‖(α ^ k - (u : ℂ) ^ k * β ^ k) - ((1 - u ^ k : ℝ) : ℂ) * β ^ k‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖α ^ k - (u : ℂ) ^ k * β ^ k‖ + ‖((1 - u ^ k : ℝ) : ℂ) * β ^ k‖ := norm_sub_le _ _
      _ = ‖α ^ k - (u : ℂ) ^ k * β ^ k‖ + (1 - u ^ k) := by
          rw [norm_mul, norm_pow, hβ, one_pow, mul_one,
            Complex.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ hu0 hu1))]
  rw [h, norm_neg] at h2 h4
  linarith

/-- **The same ray.** -/
theorem one_sub_le_of_eval_eq (hsupp : f.support = I) (hk : k ∈ I) (hkI : ∀ j ∈ I, k ≤ j)
    (hk0 : k ≠ 0) (hk1 : f.coeff k = 1) (hM : ∀ j ∈ I, ‖f.coeff j‖ ≤ M)
    (hD : ∀ j ∈ I, j ≤ D) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (heq : f.eval ((t : ℂ) * c * α) = f.eval ((u : ℂ) * t * c * α)) :
    1 - u ≤ I.card * M * D * t * (1 - u) := by
  have h := eq_neg_of_add_eq_zero_left (eq_zero_of_eval_eq hsupp hk hkI hk1 hc ht heq)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k hk)
  have hR : ‖∑ j ∈ I.erase k, f.coeff j * ((t : ℂ) * c) ^ (j - k) *
      (α ^ j - (u : ℂ) ^ j * α ^ j)‖ ≤ I.card * (M * t * (D * (1 - u))) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (M * t * (D * (1 - u))) fun j hj => ?_).trans ?_)
    · have hjI := Finset.mem_of_mem_erase hj
      have hjk : k < j := lt_of_le_of_ne (hkI j hjI) (Finset.ne_of_mem_erase hj).symm
      calc _ ≤ M * t ^ (j - k) * ‖α ^ j - (u : ℂ) ^ j * α ^ j‖ :=
            norm_term_le (hM j hjI) hc ht.le _
        _ ≤ M * t * (D * (1 - u)) := by
          rw [norm_pow_sub_of_pow_eq hα rfl hu0 hu1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht1 (by omega)) hM0)
            ((one_sub_pow_le hu0 j).trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hD j hjI) (by linarith)))
            (sub_nonneg.2 (pow_le_one₀ hu0 hu1)) (mul_nonneg hM0 ht.le)
    · rw [nsmul_eq_mul]
      have : 0 ≤ M * t * (D * (1 - u)) :=
        mul_nonneg (mul_nonneg hM0 ht.le) (mul_nonneg (Nat.cast_nonneg D) (by linarith))
      gcongr
      exact Finset.erase_subset _ _
  have hlow : 1 - u ≤ ‖α ^ k - (u : ℂ) ^ k * α ^ k‖ := by
    rw [norm_pow_sub_of_pow_eq hα rfl hu0 hu1]
    linarith [pow_le_of_le_one hu0 hu1 hk0]
  rw [h, norm_neg] at hlow
  linarith

/-- **Distinct rays with the same `k`-th powers**, `j₀` the first exponent of `I` where the
powers differ: the imaginary part of the leading coefficient of the remainder is `O(t)`. -/
theorem abs_im_le_of_eval_eq (hsupp : f.support = I) (hk : k ∈ I) (hkI : ∀ j ∈ I, k ≤ j)
    (hk0 : k ≠ 0) (hk1 : f.coeff k = 1) (hM : ∀ j ∈ I, ‖f.coeff j‖ ≤ M)
    (hD : ∀ j ∈ I, j ≤ D) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (ht : 0 < t)
    (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hαβ : α ^ k = β ^ k) (hj₀ : j₀ ∈ I)
    (hkj₀ : k < j₀) (hlt : ∀ j ∈ I, j < j₀ → α ^ j = β ^ j)
    (hsmall : 2 * (I.card * M * D * t) ≤ 1)
    (heq : f.eval ((t : ℂ) * c * α) = f.eval ((u : ℂ) * t * c * β)) :
    |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im| ≤
      (4 * (I.card * M) ^ 2 * D + 2 * (I.card * M) + 4 * (I.card * M) * M * D) * t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k hk)
  have hτ0 : 0 < t ^ (j₀ - k) := pow_pos ht _
  have hτt : t ^ (j₀ - k) ≤ t := pow_le_of_le_one ht.le ht1 (by omega)
  have hα0 : α ^ k ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at hα)
  have h1u : 0 ≤ 1 - u := by linarith
  have hT0 : 0 ≤ M * t * (D * (1 - u)) :=
    mul_nonneg (mul_nonneg hM0 ht.le) (mul_nonneg (Nat.cast_nonneg D) h1u)
  -- the terms of the remainder
  set T : ℕ → ℂ := fun j => f.coeff j * ((t : ℂ) * c) ^ (j - k) *
    (α ^ j - (u : ℂ) ^ j * β ^ j) with hT
  have h := eq_zero_of_eval_eq hsupp hk hkI hk1 hc ht heq
  have hlead : α ^ k - (u : ℂ) ^ k * β ^ k = ((1 - u ^ k : ℝ) : ℂ) * α ^ k := by
    rw [← hαβ]
    push_cast
    ring
  -- the terms before `j₀` are `O(t (1 - u))`, the others `O(t^{j - k})`
  have hT1 : ∀ j ∈ I, k < j → j < j₀ → ‖T j‖ ≤ M * t * (D * (1 - u)) := by
    intro j hjI hjk hjj
    calc ‖T j‖ ≤ M * t ^ (j - k) * ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ :=
          norm_term_le (hM j hjI) hc ht.le _
      _ ≤ M * t * (D * (1 - u)) := by
        rw [norm_pow_sub_of_pow_eq hα (hlt j hjI hjj) hu0 hu1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht1 (by omega)) hM0)
          ((one_sub_pow_le hu0 j).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hD j hjI) h1u))
          (sub_nonneg.2 (pow_le_one₀ hu0 hu1)) (mul_nonneg hM0 ht.le)
  have hT2 : ∀ j ∈ I, ‖T j‖ ≤ 2 * M * t ^ (j - k) := by
    intro j hjI
    calc ‖T j‖ ≤ M * t ^ (j - k) * ‖α ^ j - (u : ℂ) ^ j * β ^ j‖ :=
          norm_term_le (hM j hjI) hc ht.le _
      _ ≤ M * t ^ (j - k) * 2 := by
          gcongr
          exact norm_pow_sub_le_two hα hβ hu0 hu1 j
      _ = 2 * M * t ^ (j - k) := by ring
  -- step 1: `1 - u = O(t^{j₀ - k})`
  have hR : ‖∑ j ∈ I.erase k, T j‖ ≤
      I.card * (M * t * (D * (1 - u)) + 2 * M * t ^ (j₀ - k)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (M * t * (D * (1 - u)) + 2 * M * t ^ (j₀ - k)) fun j hj => ?_).trans ?_)
    · have hjI := Finset.mem_of_mem_erase hj
      have hjk : k < j := lt_of_le_of_ne (hkI j hjI) (Finset.ne_of_mem_erase hj).symm
      rcases lt_or_ge j j₀ with hjj | hjj
      · have h1 := hT1 j hjI hjk hjj
        have h2 : 0 ≤ 2 * M * t ^ (j₀ - k) := by positivity
        linarith
      · have h2 := hT2 j hjI
        have h3 : 2 * M * t ^ (j - k) ≤ 2 * M * t ^ (j₀ - k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) (by linarith)
        linarith
    · rw [nsmul_eq_mul]
      have : 0 ≤ M * t * (D * (1 - u)) + 2 * M * t ^ (j₀ - k) := by positivity
      gcongr
      exact Finset.erase_subset _ _
  have hu' : 1 - u ≤ 4 * (I.card * M) * t ^ (j₀ - k) := by
    have h1 : ‖α ^ k - (u : ℂ) ^ k * β ^ k‖ = 1 - u ^ k := by
      rw [hlead, norm_mul, norm_pow, hα, one_pow, mul_one,
        Complex.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ hu0 hu1))]
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
    have h2 : u ^ k ≤ u := pow_le_of_le_one hu0 hu1 hk0
    nlinarith [mul_nonneg (sub_nonneg.2 hsmall) h1u]
  -- step 2: the remainder without `j₀` is `O(t^{j₀ - k} t)`
  have hsplit : ∑ j ∈ I.erase k, T j = T j₀ + ∑ j ∈ (I.erase k).erase j₀, T j :=
    (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hkj₀.ne', hj₀⟩)).symm
  have hR' : ‖∑ j ∈ (I.erase k).erase j₀, T j‖ ≤
      I.card * (M * t * (D * (1 - u)) + 2 * M * (t ^ (j₀ - k) * t)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (M * t * (D * (1 - u)) + 2 * M * (t ^ (j₀ - k) * t)) fun j hj => ?_).trans ?_)
    · have hjj₀ := Finset.ne_of_mem_erase hj
      have hj' := Finset.mem_of_mem_erase hj
      have hjI := Finset.mem_of_mem_erase hj'
      have hjk : k < j := lt_of_le_of_ne (hkI j hjI) (Finset.ne_of_mem_erase hj').symm
      rcases lt_or_gt_of_ne hjj₀ with hjj | hjj
      · have h1 := hT1 j hjI hjk hjj
        have h2 : 0 ≤ 2 * M * (t ^ (j₀ - k) * t) := by positivity
        linarith
      · have h2 := hT2 j hjI
        have h3 : 2 * M * t ^ (j - k) ≤ 2 * M * (t ^ (j₀ - k) * t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one ht.le ht1 (by omega)
        linarith
    · rw [nsmul_eq_mul]
      have : 0 ≤ M * t * (D * (1 - u)) + 2 * M * (t ^ (j₀ - k) * t) := by positivity
      gcongr
      exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  -- step 3: the imaginary part of the equation multiplied by `α^{-k}`
  have hmain : ((1 - u ^ k : ℝ) : ℂ) + (α ^ k)⁻¹ * T j₀ +
      (α ^ k)⁻¹ * ∑ j ∈ (I.erase k).erase j₀, T j = 0 := by
    have hinv : (α ^ k)⁻¹ * α ^ k = 1 := inv_mul_cancel₀ hα0
    have h' : ((1 - u ^ k : ℝ) : ℂ) * α ^ k + (T j₀ + ∑ j ∈ (I.erase k).erase j₀, T j) = 0 := by
      rw [← hlead, ← hsplit]
      exact h
    linear_combination (α ^ k)⁻¹ * h' - ((1 - u ^ k : ℝ) : ℂ) * hinv
  have him := congrArg Complex.im hmain
  rw [Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him
  have hTj₀ : (α ^ k)⁻¹ * T j₀ = ((t ^ (j₀ - k) : ℝ) : ℂ) *
      (f.coeff j₀ * (α ^ j₀ - (u : ℂ) ^ j₀ * β ^ j₀) / α ^ k * c ^ (j₀ - k)) := by
    rw [hT]
    push_cast
    ring
  rw [hTj₀, Complex.im_ofReal_mul] at him
  have hnorm : ‖(α ^ k)⁻¹ * ∑ j ∈ (I.erase k).erase j₀, T j‖ =
      ‖∑ j ∈ (I.erase k).erase j₀, T j‖ := by
    rw [norm_mul, norm_inv, norm_pow, hα, one_pow, inv_one, one_mul]
  set Y := f.coeff j₀ * (α ^ j₀ - (u : ℂ) ^ j₀ * β ^ j₀) / α ^ k * c ^ (j₀ - k) with hY
  have hYim : t ^ (j₀ - k) * |Y.im| ≤
      t ^ (j₀ - k) * (t * (4 * (I.card * M) ^ 2 * D + 2 * (I.card * M))) := by
    have h1 : t ^ (j₀ - k) * |Y.im| ≤ ‖∑ j ∈ (I.erase k).erase j₀, T j‖ := by
      rw [← hnorm, ← abs_of_pos hτ0, ← abs_mul, eq_neg_of_add_eq_zero_left him, abs_neg]
      exact Complex.abs_im_le_norm _
    have h2 : M * t * (D * (1 - u)) ≤ M * t * (D * (4 * (I.card * M) * t ^ (j₀ - k))) := by
      gcongr
    nlinarith
  have hYim' : |Y.im| ≤ t * (4 * (I.card * M) ^ 2 * D + 2 * (I.card * M)) :=
    le_of_mul_le_mul_left hYim hτ0
  -- step 4: replace `u^{j₀} β^{j₀}` by `β^{j₀}`
  have hdiff : f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k) - Y =
      f.coeff j₀ * (((u : ℂ) ^ j₀ - 1) * β ^ j₀) / α ^ k * c ^ (j₀ - k) := by
    rw [hY]
    ring
  have hdiffn : ‖f.coeff j₀ * (((u : ℂ) ^ j₀ - 1) * β ^ j₀) / α ^ k * c ^ (j₀ - k)‖ ≤
      4 * (I.card * M) * M * D * t := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hα, hβ, hc,
      one_pow, one_pow, one_pow, mul_one, div_one, mul_one]
    have h1 : ‖(u : ℂ) ^ j₀ - 1‖ = 1 - u ^ j₀ := by
      rw [norm_sub_rev, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ hu0 hu1))]
    rw [h1]
    have h2 : 1 - u ^ j₀ ≤ D * (1 - u) :=
      (one_sub_pow_le hu0 j₀).trans (by gcongr; exact_mod_cast hD j₀ hj₀)
    have h3 : (D : ℝ) * (1 - u) ≤ D * (4 * (I.card * M) * t) := by
      gcongr
      exact hu'.trans (by gcongr)
    calc ‖f.coeff j₀‖ * (1 - u ^ j₀) ≤ M * (D * (4 * (I.card * M) * t)) :=
          mul_le_mul (hM j₀ hj₀) (h2.trans h3) (sub_nonneg.2 (pow_le_one₀ hu0 hu1)) hM0
      _ = 4 * (I.card * M) * M * D * t := by ring
  have hre : |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im| ≤
      |Y.im| + ‖f.coeff j₀ * (((u : ℂ) ^ j₀ - 1) * β ^ j₀) / α ^ k * c ^ (j₀ - k)‖ := by
    rw [← hdiff]
    calc |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im|
        = |Y.im + (f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k) - Y).im| := by
          rw [← Complex.add_im, add_sub_cancel]
      _ ≤ |Y.im| + |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k) - Y).im| :=
          abs_add_le _ _
      _ ≤ _ := by gcongr; exact Complex.abs_im_le_norm _
  nlinarith

end Estimates

/-! ### The stratum and the star -/

/-- The star `⋃_{k < q} ω^k e^{iθ} [0, h]` (`star` of `Star.lean` for `ω = e^{2πi/q}`). -/
def raySet (ω : ℂ) (q : ℕ) (θ h : ℝ) : Set ℂ :=
  {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h, z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k}

/-- The normalized stratum (`stratum` of `Star.lean`): support exactly `I`, trailing
coefficient `1`, all coefficients of modulus in `[1/M, M]`. -/
def normStratum (I : Finset ℕ) (M : ℕ) : Set ℂ[X] :=
  {f | f.support = I ∧ f.trailingCoeff = 1 ∧
    ∀ i ∈ I, (M : ℝ)⁻¹ ≤ ‖f.coeff i‖ ∧ ‖f.coeff i‖ ≤ M}

theorem trailingCoeff_eq_coeff_min' {p : ℂ[X]} {I : Finset ℕ} (hp : p.support = I)
    (hne : I.Nonempty) : p.trailingCoeff = p.coeff (I.min' hne) := by
  subst hp
  rw [trailingCoeff, natTrailingDegree_eq_support_min' (nonempty_support_iff.1 hne)]

section Stratum

variable {I : Finset ℕ} {M : ℕ} {f₀ : ℂ[X]}

theorem ne_zero_of_mem_normStratum {f : ℂ[X]} (hf : f ∈ normStratum I M) : f ≠ 0 := by
  rintro rfl
  have h := hf.2.1
  simp at h

theorem nonempty_of_mem_normStratum {f : ℂ[X]} (hf : f ∈ normStratum I M) : I.Nonempty := by
  rw [← hf.1]
  exact nonempty_support_iff.2 (ne_zero_of_mem_normStratum hf)

theorem coeff_min'_of_mem_normStratum {f : ℂ[X]} (hf : f ∈ normStratum I M)
    (hne : I.Nonempty) : f.coeff (I.min' hne) = 1 :=
  (trailingCoeff_eq_coeff_min' hf.1 hne).symm.trans hf.2.1

/-- The rays `α` and `β` are separated up to length `h` for the members of the stratum whose
coefficients are `ρ`-close to those of `f₀`: equal values at `t c α` and `u t c β`
(`0 < t ≤ h`, `0 ≤ u ≤ 1`) force `α = β` and `u = 1`. -/
def Good (I : Finset ℕ) (M : ℕ) (f₀ : ℂ[X]) (c α β : ℂ) (h ρ : ℝ) : Prop :=
  ∀ f ∈ normStratum I M, (∀ j ∈ I, ‖f.coeff j - f₀.coeff j‖ < ρ) → ∀ t ∈ Set.Ioc 0 h,
    ∀ u ∈ Set.Icc (0 : ℝ) 1, f.eval ((t : ℂ) * c * α) = f.eval ((u : ℂ) * t * c * β) →
      α = β ∧ u = 1

theorem Good.mono {c α β : ℂ} {h ρ h' ρ' : ℝ} (hg : Good I M f₀ c α β h ρ) (hh : h' ≤ h)
    (hρ : ρ' ≤ ρ) : Good I M f₀ c α β h' ρ' :=
  fun f hf hfρ t ht u hu heq =>
    hg f hf (fun j hj => (hfρ j hj).trans_le hρ) t ⟨ht.1, ht.2.trans hh⟩ u hu heq

variable {c α β : ℂ}

/-- Rays with different `k`-th powers are separated. -/
theorem good_of_pow_ne (hne : I.Nonempty) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hαβ : α ^ I.min' hne ≠ β ^ I.min' hne) : ∃ h > 0, ∃ ρ > 0, Good I M f₀ c α β h ρ := by
  have hδ : 0 < ‖α ^ I.min' hne - β ^ I.min' hne‖ := norm_pos_iff.2 (sub_ne_zero.2 hαβ)
  refine ⟨min 1 (‖α ^ I.min' hne - β ^ I.min' hne‖ / (4 * (I.card * M) + 1)), by positivity, 1,
    one_pos, fun f hf _ t ht u hu heq => ?_⟩
  exfalso
  have hb := norm_pow_sub_pow_le hf.1 (I.min'_mem hne) (fun j hj => I.min'_le j hj)
    (coeff_min'_of_mem_normStratum hf hne) (fun j hj => (hf.2.2 j hj).2) hc hα hβ ht.1
    (ht.2.trans (min_le_left _ _)) hu.1 hu.2 heq
  have ht' := ht.2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ht'
  linarith [ht.1]

/-- The same ray: the two points agree. -/
theorem good_of_eq (hne : I.Nonempty) (hI0 : 0 ∉ I) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1) :
    ∃ h > 0, ∃ ρ > 0, Good I M f₀ c α α h ρ := by
  refine ⟨min 1 (1 / (2 * (I.card * M * (I.sup id : ℕ)) + 1)), by positivity, 1, one_pos,
    fun f hf _ t ht u hu heq => ⟨rfl, ?_⟩⟩
  have hk := I.min'_mem hne
  have hb := one_sub_le_of_eval_eq (D := I.sup id) hf.1 hk (fun j hj => I.min'_le j hj)
    (fun h0 => hI0 (h0 ▸ hk)) (coeff_min'_of_mem_normStratum hf hne)
    (fun j hj => (hf.2.2 j hj).2) (fun j hj => Finset.le_sup (f := id) hj) hc hα ht.1
    (ht.2.trans (min_le_left _ _)) hu.1 hu.2 heq
  have ht' := ht.2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ht'
  nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 hu.2),
    mul_nonneg ht.1.le (sub_nonneg.2 hu.2), hu.2]

/-- Distinct rays with the same `k`-th powers are separated near `f₀` when the angle is
generic for `f₀`. -/
theorem good_of_first (hne : I.Nonempty) (hI0 : 0 ∉ I) (hc : ‖c‖ = 1) (hα : ‖α‖ = 1)
    (hβ : ‖β‖ = 1) (hαβ : α ^ I.min' hne = β ^ I.min' hne) {j₀ : ℕ} (hj₀ : j₀ ∈ I)
    (hkj₀ : I.min' hne < j₀) (hlt : ∀ j ∈ I, j < j₀ → α ^ j = β ^ j)
    (hθ : (f₀.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ I.min' hne * c ^ (j₀ - I.min' hne)).im ≠ 0) :
    ∃ h > 0, ∃ ρ > 0, Good I M f₀ c α β h ρ := by
  set k := I.min' hne with hk_def
  set D := I.sup id with hD_def
  set κ := |(f₀.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im| with hκ_def
  have hκ : 0 < κ := abs_pos.2 hθ
  set K : ℝ := 4 * (I.card * M) ^ 2 * D + 2 * (I.card * M) + 4 * (I.card * M) * M * D
    with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨min 1 (min (1 / (2 * (I.card * M * D) + 1)) (κ / (4 * K + 1))), by positivity, κ / 4,
    by positivity, fun f hf hfρ t ht u hu heq => ?_⟩
  exfalso
  have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / (2 * (I.card * M * D) + 1) :=
    ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ κ / (4 * K + 1) := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : 2 * (I.card * M * D * t) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht2
    nlinarith [ht.1]
  have hk := I.min'_mem hne
  have hb : |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im| ≤ K * t :=
    abs_im_le_of_eval_eq (D := D) hf.1 hk (fun j hj => I.min'_le j hj)
      (fun h0 => hI0 (h0 ▸ hk)) (coeff_min'_of_mem_normStratum hf hne)
      (fun j hj => (hf.2.2 j hj).2) (fun j hj => Finset.le_sup (f := id) hj) hc hα hβ ht.1 ht1
      hu.1 hu.2 hαβ hj₀ hkj₀ hlt hsmall heq
  have hKt : K * t ≤ κ / 4 := by
    rw [le_div_iff₀ (by positivity)] at ht3
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [ht.1]
  -- compare with `f₀`
  have hX : ‖(α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)‖ ≤ 2 := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, hα, hc, one_pow, one_pow, div_one, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, hα, hβ, one_pow]
    norm_num
  have hdiff : |(f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im -
      (f₀.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im| ≤
      2 * ‖f.coeff j₀ - f₀.coeff j₀‖ := by
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [show f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k) -
        f₀.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k) =
        (f.coeff j₀ - f₀.coeff j₀) * ((α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)) by ring,
      norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  have hρ' := hfρ j₀ hj₀
  have h3 := abs_sub_abs_le_abs_sub (f₀.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im
    (f.coeff j₀ * (α ^ j₀ - β ^ j₀) / α ^ k * c ^ (j₀ - k)).im
  rw [abs_sub_comm] at h3
  linarith

/-- **The local step of Lemma `star`**: near every member `f₀` of the stratum, the members are
injective on one star (`θ` generic for `f₀`). -/
theorem exists_injOn_of_mem {q : ℕ} (hq : 0 < q) (hI0 : 0 ∉ I) (hI : Nat.Coprime q (I.gcd id))
    {ω : ℂ} (hω : ‖ω‖ = 1) (hωq : ω ^ q = 1) (hf₀ : f₀ ∈ normStratum I M) :
    ∃ θ h ρ : ℝ, 0 < h ∧ 0 < ρ ∧ ∀ f ∈ normStratum I M,
      (∀ j ∈ I, ‖f.coeff j - f₀.coeff j‖ < ρ) →
        Set.InjOn (fun z => f.eval z) (raySet ω q θ h) := by
  classical
  have hne := nonempty_of_mem_normStratum hf₀
  set k := I.min' hne with hk_def
  have hkI : ∀ j ∈ I, k ≤ j := fun j hj => I.min'_le j hj
  -- the rays
  set α : Fin q → ℂ := fun a => ω ^ (a : ℕ) with hα_def
  have hα : ∀ a, ‖α a‖ = 1 := fun a => by rw [hα_def, norm_pow, hω, one_pow]
  have hαq : ∀ a, α a ^ q = 1 := fun a => by
    rw [hα_def, ← pow_mul, mul_comm, pow_mul, hωq, one_pow]
  -- distinct rays with equal `k`-th powers, and their first separating exponent
  set C : Set (Fin q × Fin q) := {p | α p.1 ^ k = α p.2 ^ k ∧ α p.1 ≠ α p.2} with hC
  set J : Fin q × Fin q → Finset ℕ := fun p => I.filter fun j => α p.1 ^ j ≠ α p.2 ^ j
    with hJ_def
  have hJ : ∀ p ∈ C, (J p).Nonempty := by
    intro p hp
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, hJ_def, Finset.filter_eq_empty_iff] at hcon
    exact hp.2 (eq_of_forall_pow_eq hq hI (hαq _) (hαq _) fun j hj => not_not.1 (hcon hj))
  set j₀ : Fin q × Fin q → ℕ := fun p => if h : (J p).Nonempty then (J p).min' h else 0
    with hj₀_def
  have hj₀ : ∀ p ∈ C, j₀ p ∈ I ∧ α p.1 ^ j₀ p ≠ α p.2 ^ j₀ p ∧
      ∀ j ∈ I, j < j₀ p → α p.1 ^ j = α p.2 ^ j := by
    intro p hp
    have hmem := Finset.mem_filter.1 (Finset.min'_mem _ (hJ p hp))
    have he : j₀ p = (J p).min' (hJ p hp) := dite_eq_left (hJ p hp)
    rw [he]
    refine ⟨hmem.1, hmem.2, fun j hj hlt => ?_⟩
    by_contra hne'
    exact absurd ((J p).min'_le j (Finset.mem_filter.2 ⟨hj, hne'⟩)) (not_le.2 hlt)
  have hkj₀ : ∀ p ∈ C, k < j₀ p := by
    intro p hp
    obtain ⟨hmem, hne', -⟩ := hj₀ p hp
    refine lt_of_le_of_ne (hkI _ hmem) fun h => hne' ?_
    rw [← h]
    exact hp.1
  -- the generic angle
  obtain ⟨θ, hθ⟩ := exists_angle C
    (fun p => f₀.coeff (j₀ p) * (α p.1 ^ j₀ p - α p.2 ^ j₀ p) / α p.1 ^ k) (fun p => j₀ p - k)
    (fun p hp => by
      obtain ⟨hmem, hne', -⟩ := hj₀ p hp
      have h1 : f₀.coeff (j₀ p) ≠ 0 := mem_support_iff.1 (hf₀.1 ▸ hmem)
      have h2 : α p.1 ^ k ≠ 0 := pow_ne_zero _ fun h => by simpa [h] using hα p.1
      exact div_ne_zero (mul_ne_zero h1 (sub_ne_zero.2 hne')) h2)
    (fun p hp => Nat.sub_pos_of_lt (hkj₀ p hp))
  have hc : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  -- small `h` and `ρ` for all pairs of rays
  obtain ⟨h, hh, ρ, hρ, hgood⟩ : ∃ h > 0, ∃ ρ > 0, ∀ p : Fin q × Fin q,
      Good I M f₀ (Complex.exp (θ * Complex.I)) (α p.1) (α p.2) h ρ := by
    refine exists_pos_forall_of_finite (fun p => ?_) fun p h ρ h' ρ' hg hh hρ => hg.mono hh hρ
    by_cases hAk : α p.1 ^ k = α p.2 ^ k
    · by_cases hab : α p.1 = α p.2
      · rw [← hab]
        exact good_of_eq hne hI0 hc (hα p.1)
      · obtain ⟨hmem, -, hlt⟩ := hj₀ p ⟨hAk, hab⟩
        exact good_of_first hne hI0 hc (hα _) (hα _) hAk hmem (hkj₀ p ⟨hAk, hab⟩) hlt
          (hθ p ⟨hAk, hab⟩)
    · exact good_of_pow_ne hne hc (hα _) (hα _) hAk
  refine ⟨θ, h, ρ, hh, hρ, fun f hf hfρ => ?_⟩
  -- injectivity on the star, for `s' ≤ s` first
  have key : ∀ a b : Fin q, ∀ s ∈ Set.Icc 0 h, ∀ s' ∈ Set.Icc 0 h, s' ≤ s →
      f.eval ((s : ℂ) * Complex.exp (θ * Complex.I) * α a) =
        f.eval ((s' : ℂ) * Complex.exp (θ * Complex.I) * α b) →
      (s : ℂ) * Complex.exp (θ * Complex.I) * α a =
        (s' : ℂ) * Complex.exp (θ * Complex.I) * α b := by
    intro a b s hs s' hs' hss heq
    rcases hs.1.eq_or_lt with h0 | hpos
    · have h0' : s' = 0 := le_antisymm (hss.trans h0.ge) hs'.1
      rw [← h0, h0']
      simp
    · have hu : s' / s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs'.1 hpos.le, (div_le_one hpos).2 hss⟩
      have hs's : ((s' / s : ℝ) : ℂ) * s = s' := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
      obtain ⟨hab, hu1⟩ := hgood (a, b) f hf hfρ s ⟨hpos, hs.2⟩ (s' / s) hu (by
        rw [hs's]
        exact heq)
      have hab' : α a = α b := hab
      have hss' : s' = s := (div_eq_one_iff_eq hpos.ne').1 hu1
      rw [hss', hab']
  rintro z ⟨a, ha, s, hs, rfl⟩ w ⟨b, hb, s', hs', rfl⟩ heq
  rcases le_total s' s with hss | hss
  · exact key ⟨a, ha⟩ ⟨b, hb⟩ s hs s' hs' hss heq
  · exact (key ⟨b, hb⟩ ⟨a, ha⟩ s' hs' s hs hss heq.symm).symm

/-! ### The coefficient vectors of the stratum form a compact set -/

/-- The polynomial with coefficient vector `v`. -/
def ofVec (D : ℕ) (v : Fin (D + 1) → ℂ) : ℂ[X] := ∑ j : Fin (D + 1), monomial (j : ℕ) (v j)

theorem coeff_ofVec_val {D : ℕ} (v : Fin (D + 1) → ℂ) (j : Fin (D + 1)) :
    (ofVec D v).coeff j = v j := by
  rw [ofVec, finsetSum_coeff,
    Fintype.sum_eq_single j fun i hi => coeff_monomial_of_ne _ fun h => hi (Fin.ext h.symm)]
  exact coeff_monomial_same _ _

theorem coeff_ofVec_of_lt {D : ℕ} (v : Fin (D + 1) → ℂ) {n : ℕ} (hn : D < n) :
    (ofVec D v).coeff n = 0 := by
  rw [ofVec, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => coeff_monomial_of_ne _ (by have := i.isLt; omega)

theorem isCompact_image_normStratum {D : ℕ} (hD : ∀ j ∈ I, j ≤ D) (hne : I.Nonempty) :
    IsCompact ((fun f : ℂ[X] => fun j : Fin (D + 1) => f.coeff j) '' normStratum I M) := by
  have hk : I.min' hne ∈ I := I.min'_mem hne
  have hkD : I.min' hne < D + 1 := Nat.lt_succ_of_le (hD _ hk)
  set T : Set (Fin (D + 1) → ℂ) := {v | v ⟨I.min' hne, hkD⟩ = 1} ∩ ⋂ j : Fin (D + 1),
    ({v | (j : ℕ) ∈ I → (M : ℝ)⁻¹ ≤ ‖v j‖ ∧ ‖v j‖ ≤ M} ∩ {v | (j : ℕ) ∉ I → v j = 0}) with hT
  have himage : (fun f : ℂ[X] => fun j : Fin (D + 1) => f.coeff j) '' normStratum I M = T := by
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨coeff_min'_of_mem_normStratum hf hne, Set.mem_iInter.2 fun j =>
        ⟨fun hj => hf.2.2 j hj, fun hj => notMem_support_iff.1 (hf.1 ▸ hj)⟩⟩
    · rintro ⟨hvk, hv⟩
      have hvk' : v ⟨I.min' hne, hkD⟩ = 1 := hvk
      have hv' : ∀ j : Fin (D + 1), ((j : ℕ) ∈ I → (M : ℝ)⁻¹ ≤ ‖v j‖ ∧ ‖v j‖ ≤ M) ∧
          ((j : ℕ) ∉ I → v j = 0) := fun j => Set.mem_iInter.1 hv j
      have hM1 : (1 : ℝ) ≤ M := by
        have h1 := ((hv' ⟨I.min' hne, hkD⟩).1 hk).2
        rwa [hvk', norm_one] at h1
      have hsupp : (ofVec D v).support = I := by
        ext n
        rw [mem_support_iff]
        by_cases hn : n < D + 1
        · rw [show (ofVec D v).coeff n = v ⟨n, hn⟩ from coeff_ofVec_val v ⟨n, hn⟩]
          by_cases hnI : n ∈ I
          · simp only [hnI, iff_true]
            exact norm_pos_iff.1 ((inv_pos.2 (by linarith)).trans_le ((hv' ⟨n, hn⟩).1 hnI).1)
          · simp only [hnI, iff_false, not_not]
            exact (hv' ⟨n, hn⟩).2 hnI
        · rw [coeff_ofVec_of_lt v (by omega)]
          simp only [ne_eq, not_true_eq_false, false_iff]
          exact fun hnI => hn (Nat.lt_succ_of_le (hD n hnI))
      refine ⟨ofVec D v, ⟨hsupp, ?_, fun i hi => ?_⟩, ?_⟩
      · rw [trailingCoeff_eq_coeff_min' hsupp hne]
        exact (show (ofVec D v).coeff (I.min' hne) = v ⟨I.min' hne, hkD⟩ from
          coeff_ofVec_val v ⟨I.min' hne, hkD⟩).trans hvk'
      · have hiD : i < D + 1 := Nat.lt_succ_of_le (hD i hi)
        rw [show (ofVec D v).coeff i = v ⟨i, hiD⟩ from coeff_ofVec_val v ⟨i, hiD⟩]
        exact (hv' ⟨i, hiD⟩).1 hi
      · funext j
        exact coeff_ofVec_val v j
  have hTc : IsClosed T := by
    refine (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun j => ?_)
    refine (isClosed_imp isOpen_const ?_).inter (isClosed_imp isOpen_const ?_)
    · exact (isClosed_le continuous_const (continuous_apply j).norm).inter
        (isClosed_le (continuous_apply j).norm continuous_const)
    · exact isClosed_eq (continuous_apply j) continuous_const
  have hTb : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin (D + 1) → ℂ)) (r := M)).subset
      fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)]
    intro j
    by_cases hj : (j : ℕ) ∈ I
    · exact ((Set.mem_iInter.1 hv.2 j).1 hj).2
    · rw [(Set.mem_iInter.1 hv.2 j).2 hj, norm_zero]
      exact Nat.cast_nonneg M
  rw [himage]
  exact Metric.isCompact_of_isClosed_isBounded hTc hTb

end Stratum

/-- **Lemma `star`** (short stars) for the stars with rays `ω^k e^{iθ} [0, h]`, `ω^q = 1`,
`|ω| = 1`: if `0 ∉ I` and `gcd (q, I) = 1`, the stratum is covered by finitely many pieces,
compact in the coefficient topology, each injective on a common star. Pieces: the members
`ρ/2`-close in coefficients to finitely many `f₀` (`exists_injOn_of_mem`, finite subcover of the
compact set of coefficient vectors). -/
theorem exists_cover {q : ℕ} (hq : 0 < q) {I : Finset ℕ} (hI0 : 0 ∉ I)
    (hI : Nat.Coprime q (I.gcd id)) (M : ℕ) {ω : ℂ} (hω : ‖ω‖ = 1) (hωq : ω ^ q = 1) :
    ∃ (n D : ℕ) (piece : Fin n → Set ℂ[X]) (θ h : Fin n → ℝ), normStratum I M ⊆ ⋃ i, piece i ∧
      ∀ i, 0 < h i ∧ IsCompact ((fun f : ℂ[X] => fun j : Fin (D + 1) => f.coeff j) '' piece i) ∧
        ∀ f ∈ piece i, f.coeff 0 = 0 ∧ f.natDegree ≤ D ∧
          Set.InjOn (fun z => f.eval z) (raySet ω q (θ i) (h i)) := by
  rcases (normStratum I M).eq_empty_or_nonempty with hS | ⟨f₁, hf₁⟩
  · refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun i => i.elim0⟩
    rw [hS]
    exact Set.empty_subset _
  have hne := nonempty_of_mem_normStratum hf₁
  set D := I.sup id with hD_def
  have hD : ∀ j ∈ I, j ≤ D := fun j hj => Finset.le_sup (f := id) hj
  set cv : ℂ[X] → Fin (D + 1) → ℂ := fun f j => f.coeff j with hcv
  have hloc : ∀ f₀ : normStratum I M, ∃ θ h ρ : ℝ, 0 < h ∧ 0 < ρ ∧ ∀ f ∈ normStratum I M,
      (∀ j ∈ I, ‖f.coeff j - f₀.1.coeff j‖ < ρ) →
        Set.InjOn (fun z => f.eval z) (raySet ω q θ h) :=
    fun f₀ => exists_injOn_of_mem hq hI0 hI hω hωq f₀.2
  choose θf hfun ρf hhf hρf hinj using hloc
  have hcpt : IsCompact (cv '' normStratum I M) := isCompact_image_normStratum hD hne
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover
    (fun f₀ : normStratum I M => Metric.ball (cv f₀.1) (ρf f₀ / 2))
    (fun _ => Metric.isOpen_ball) (by
      rintro _ ⟨f, hf, rfl⟩
      exact Set.mem_iUnion.2 ⟨⟨f, hf⟩, Metric.mem_ball_self (half_pos (hρf _))⟩)
  set g : Fin t.card → normStratum I M := fun i => (t.equivFin.symm i).1 with hg_def
  refine ⟨t.card, D, fun i => {f | f ∈ normStratum I M ∧
    cv f ∈ Metric.closedBall (cv (g i).1) (ρf (g i) / 2)}, fun i => θf (g i),
    fun i => hfun (g i), ?_, fun i => ?_⟩
  · intro f hfS
    obtain ⟨f₀, hf₀t, hfb⟩ := Set.mem_iUnion₂.1 (ht ⟨f, hfS, rfl⟩)
    refine Set.mem_iUnion.2 ⟨t.equivFin ⟨f₀, hf₀t⟩, hfS, ?_⟩
    have hg : g (t.equivFin ⟨f₀, hf₀t⟩) = f₀ := by
      rw [hg_def]
      simp only [Equiv.symm_apply_apply]
    rw [hg]
    exact Metric.ball_subset_closedBall hfb
  · refine ⟨hhf _, ?_, fun f hf => ⟨?_, ?_, hinj _ f hf.1 fun j hj => ?_⟩⟩
    · have himg : cv '' {f | f ∈ normStratum I M ∧
          cv f ∈ Metric.closedBall (cv (g i).1) (ρf (g i) / 2)} =
          cv '' normStratum I M ∩ Metric.closedBall (cv (g i).1) (ρf (g i) / 2) := by
        ext v
        constructor
        · rintro ⟨f, ⟨hfS, hfb⟩, rfl⟩
          exact ⟨⟨f, hfS, rfl⟩, hfb⟩
        · rintro ⟨⟨f, hfS, rfl⟩, hfb⟩
          exact ⟨f, ⟨hfS, hfb⟩, rfl⟩
      show IsCompact (cv '' _)
      rw [himg]
      exact hcpt.inter_right Metric.isClosed_closedBall
    · exact notMem_support_iff.1 (hf.1.1 ▸ hI0)
    · rcases eq_or_ne f 0 with h0 | h0
      · rw [h0, natDegree_zero]
        exact Nat.zero_le _
      · exact hD _ (hf.1.1 ▸ natDegree_mem_support_of_ne_zero h0)
    · have hjD := Nat.lt_succ_of_le (hD j hj)
      have h1 := (dist_le_pi_dist (cv f) (cv (g i).1) ⟨j, hjD⟩).trans
        (Metric.mem_closedBall.1 hf.2)
      rw [dist_eq_norm] at h1
      exact h1.trans_lt (half_lt_self (hρf _))

end ShortStar

end TransitiveOperators
