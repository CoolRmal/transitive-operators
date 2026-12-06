module

public import TransitiveOperators.Inversion.PowBound
public import TransitiveOperators.Path.BlockForm

/-!
# Operator facts for the finite correction of inverse moments

Auxiliary facts for `exists_correction`:

* `isUnit_of_mul_norm_le`, `norm_ringInverse_le_of_mul_norm_le`: on a finite-dimensional space an
  operator with `‖T x‖ ≥ c ‖x‖` (`c > 0`) is invertible with `‖T⁻¹‖ ≤ c⁻¹`;
* `monoid_conj_pow`, `ringInverse_conj`: conjugation by `a` with two-sided inverse `b` commutes with
  powers and with `Ring.inverse`;
* `sum_moment_perturb_le`: the moment sum `∑ s^(k+1) ‖(X + E)^(k+1) - X^(k+1)‖` is linear in
  `‖E‖`, uniformly in the ring (a form of `exists_inverse_moment_perturb` whose closeness does not
  depend on the ring);
* monomial matrices (`X i j = w i` if `j = σ i`, else `0`) are bounded above and below by the
  extreme moduli of the weights;
* lower bounds for block sums `fromBlocks X 0 0 Y`;
* `1 + D` for a block model `D` in the circle `|z + 1| = 1` of width `ε` satisfies
  `(1 - ε) ‖y‖ ≤ ‖(1 + D) y‖` and `‖1 + D‖ ≤ 1 + ε`.
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

/-! ### Invertibility from a lower bound -/

section Lower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- On a finite-dimensional space an operator bounded below is invertible. -/
theorem isUnit_of_mul_norm_le {T : E →L[ℂ] E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖T x‖) : IsUnit T := by
  have := FiniteDimensional.completeSpace ℂ E
  have hinj : Function.Injective T := by
    intro x y hxy
    have hle := h (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hle
    have : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (T : E →ₗ[ℂ] E))).1 hinj⟩

/-- On a finite-dimensional space, `‖T x‖ ≥ c ‖x‖` gives `‖T⁻¹‖ ≤ c⁻¹`. -/
theorem norm_ringInverse_le_of_mul_norm_le {T : E →L[ℂ] E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖T x‖) : ‖Ring.inverse T‖ ≤ c⁻¹ := by
  obtain ⟨u, rfl⟩ := isUnit_of_mul_norm_le hc h
  rw [Ring.inverse_unit]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun x => ?_
  have hx := h ((↑u⁻¹ : E →L[ℂ] E) x)
  rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at hx
  rwa [le_inv_mul_iff₀ hc]

omit [FiniteDimensional ℂ E] in
/-- `‖T^i‖ ≤ ‖T‖^i`, also for `i = 0`. -/
theorem norm_clm_pow_le (T : E →L[ℂ] E) (i : ℕ) : ‖T ^ i‖ ≤ ‖T‖ ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T hi

end Lower

/-! ### Conjugation -/

section Conj

/-- Conjugation commutes with powers. -/
theorem monoid_conj_pow {R : Type*} [Monoid R] {a b : R} (hab : a * b = 1) (hba : b * a = 1) (x : R)
    (n : ℕ) : (a * x * b) ^ n = a * x ^ n * b := by
  induction n with
  | zero => simp [hab]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc b a, hba, one_mul]

/-- Conjugation commutes with `Ring.inverse`. -/
theorem ringInverse_conj {R : Type*} [MonoidWithZero R] {a b x : R} (hab : a * b = 1)
    (hba : b * a = 1) (hx : IsUnit x) : Ring.inverse (a * x * b) = a * Ring.inverse x * b := by
  obtain ⟨v, rfl⟩ := hx
  let ua : Rˣ := ⟨a, b, hab, hba⟩
  have h : a * (v : R) * b = ((ua * v * ua⁻¹ : Rˣ) : R) := rfl
  rw [h, Ring.inverse_unit, Ring.inverse_unit]
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  rfl

/-- Conjugates of nilpotents are nilpotent. -/
theorem IsNilpotent.conj {R : Type*} [MonoidWithZero R] {a b x : R} (hab : a * b = 1)
    (hba : b * a = 1) (hx : IsNilpotent x) : IsNilpotent (a * x * b) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [monoid_conj_pow hab hba, hn, mul_zero, zero_mul]⟩

end Conj

/-! ### Moments of perturbed inverses -/

/-- **Moments of a perturbation, uniformly in the ring.** If `‖X^i‖ ≤ K ρ^i` and
`ρ + K ‖E‖ ≤ ρ'` with `s ρ' < 1`, then the moment sum of `(X + E)^(k+1) - X^(k+1)` is at most
`K² ‖E‖ s ∑ (k + 1) (s ρ')^k`. -/
theorem sum_moment_perturb_le {R : Type*} [NormedRing R] {X E : R} {K ρ ρ' s : ℝ} (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsρ' : s * ρ' < 1) (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i)
    (hE : ρ + K * ‖E‖ ≤ ρ') (n : ℕ) :
    ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖(X + E) ^ (k + 1) - X ^ (k + 1)‖ ≤
      K ^ 2 * ‖E‖ * s * ∑' k : ℕ, ((k : ℝ) + 1) * (s * ρ') ^ k := by
  have hρ'0 : 0 ≤ ρ + K * ‖E‖ := by positivity
  have hsρ'0 : 0 ≤ s * ρ' := mul_nonneg hs (hρ'0.trans hE)
  have hsum : Summable fun k : ℕ => ((k : ℝ) + 1) * (s * ρ') ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := s * ρ') (by rw [Real.norm_of_nonneg hsρ'0]; exact hsρ')
    have h2 := summable_geometric_of_lt_one hsρ'0 hsρ'
    simp only [pow_one] at h1
    exact (h1.add h2).congr fun k => by ring
  calc ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖(X + E) ^ (k + 1) - X ^ (k + 1)‖
      ≤ ∑ k ∈ Finset.range n, K ^ 2 * ‖E‖ * s * (((k : ℝ) + 1) * (s * ρ') ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := norm_pow_add_sub_pow_le (E := E) hK hρ hX (k + 1)
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
        calc s ^ (k + 1) * ‖(X + E) ^ (k + 1) - X ^ (k + 1)‖
            ≤ s ^ (k + 1) * (((k : ℝ) + 1) * K ^ 2 * ‖E‖ * (ρ + K * ‖E‖) ^ k) := by gcongr
          _ ≤ s ^ (k + 1) * (((k : ℝ) + 1) * K ^ 2 * ‖E‖ * ρ' ^ k) := by gcongr
          _ = K ^ 2 * ‖E‖ * s * (((k : ℝ) + 1) * (s * ρ') ^ k) := by ring
    _ ≤ ∑' k : ℕ, K ^ 2 * ‖E‖ * s * (((k : ℝ) + 1) * (s * ρ') ^ k) :=
        Summable.sum_le_tsum _ (fun k _ => by positivity) (hsum.mul_left _)
    _ = _ := tsum_mul_left

/-! ### Monomial matrices -/

section Monomial

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lpOp_monomial_apply {X : Matrix ι ι ℂ} {σ : ι ≃ ι} {w : ι → ℂ}
    (hX : ∀ i j, X i j = if j = σ i then w i else 0) (x : FinLp p ι) (i : ι) :
    lpOp p X x i = w i * x (σ i) := by
  rw [lpOp_apply_apply]
  simp only [hX, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A monomial matrix with weights of modulus at most `m` has norm at most `m`. -/
theorem norm_lpOp_monomial_apply_le {X : Matrix ι ι ℂ} {σ : ι ≃ ι} {w : ι → ℂ}
    (hX : ∀ i j, X i j = if j = σ i then w i else 0) {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ i, ‖w i‖ ≤ m) (x : FinLp p ι) : ‖lpOp p X x‖ ≤ m * ‖x‖ := by
  have hz := norm_toLp_comp_equiv σ x
  calc ‖lpOp p X x‖ ≤ ‖(m : ℂ) • (toLp p (ofLp x ∘ σ) : FinLp p ι)‖ := by
        refine norm_le_norm_of_norm_apply_le fun i => ?_
        rw [lpOp_monomial_apply hX, PiLp.smul_apply, norm_mul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hm]
        exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    _ = m * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm, hz]

/-- A monomial matrix with weights of modulus at least `m ≥ 0` is bounded below by `m`. -/
theorem mul_norm_le_lpOp_monomial_apply {X : Matrix ι ι ℂ} {σ : ι ≃ ι} {w : ι → ℂ}
    (hX : ∀ i j, X i j = if j = σ i then w i else 0) {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ i, m ≤ ‖w i‖) (x : FinLp p ι) : m * ‖x‖ ≤ ‖lpOp p X x‖ := by
  have hz := norm_toLp_comp_equiv σ x
  calc m * ‖x‖ = ‖(m : ℂ) • (toLp p (ofLp x ∘ σ) : FinLp p ι)‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm, hz]
    _ ≤ ‖lpOp p X x‖ := by
        refine norm_le_norm_of_norm_apply_le fun i => ?_
        rw [lpOp_monomial_apply hX, PiLp.smul_apply, norm_mul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hm]
        exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

omit [Fintype ι] in
theorem diagonal_eq_monomial (d : ι → ℂ) (i j : ι) :
    diagonal d i j = if j = (Equiv.refl ι) i then d i else 0 := by
  rw [diagonal_apply, Equiv.refl_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h,
      ite_eq_right_iff.2 fun h' => absurd h'.symm h]

/-- The norm of a diagonal matrix. -/
theorem norm_lpOp_diagonal_le {d : ι → ℂ} {m : ℝ} (hm : 0 ≤ m) (hd : ∀ i, ‖d i‖ ≤ m) :
    ‖lpOp p (diagonal d)‖ ≤ m :=
  ContinuousLinearMap.opNorm_le_bound _ hm
    (norm_lpOp_monomial_apply_le (diagonal_eq_monomial d) hm hd)

end Monomial

/-! ### Block sums -/

section Sum

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- A lower bound for both blocks of a block sum holds for the sum. -/
theorem mul_norm_le_lpOp_fromBlocks (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) {c : ℝ} (hc : 0 < c)
    (hX : ∀ u, c * ‖u‖ ≤ ‖lpOp p X u‖) (hY : ∀ v, c * ‖v‖ ≤ ‖lpOp p Y v‖)
    (z : FinLp p (ι ⊕ κ)) : c * ‖z‖ ≤ ‖lpOp p (fromBlocks X 0 0 Y) z‖ :=
  mul_norm_le_of_blocks Sum.isLeft hc fun b => by
    cases b
    · rw [norm_coordProj_isLeft_false, norm_coordProj_isLeft_false, rightPart_lpOp_fromBlocks]
      exact hY _
    · rw [norm_coordProj_isLeft_true, norm_coordProj_isLeft_true, leftPart_lpOp_fromBlocks]
      exact hX _

theorem norm_lpOp_one_le : ‖lpOp p (1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

end Sum

/-! ### Block models on the circle through `0` -/

section Circle

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} {ι β : Type*} [Fintype ι] [DecidableEq ι]
  {D : Matrix ι ι ℂ} {π : ι → β} {lam : β → ℂ}

theorem lpOp_one_add_apply (D : Matrix ι ι ℂ) (c : ℂ) (y : FinLp p ι) :
    lpOp p (1 + D) y = (1 + c) • y + lpOp p (D - algebraMap ℂ (Matrix ι ι ℂ) c) y := by
  rw [lpOp_sub_algebraMap_apply, map_add, map_one, add_apply, one_apply_eq_self, add_smul,
    one_smul]
  abel

theorem norm_one_add_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (-1 : ℂ) 1) :
    ‖1 + z‖ = 1 := by
  rw [mem_sphere_iff_norm, sub_neg_eq_add, add_comm] at hz
  exact hz

theorem isBlockDiag_one_add (h : IsBlockModel p (Metric.sphere (-1) 1) ε D π lam) :
    IsBlockDiag π (1 + D) := by
  have h1 := isBlockDiag_algebraMap π (1 : ℂ)
  rw [map_one] at h1
  exact h1.add h.diag

/-- `1 + D` is bounded above by `1 + ε`. -/
theorem IsBlockModel.norm_one_add_le (h : IsBlockModel p (Metric.sphere (-1) 1) ε D π lam)
    (hε : 0 ≤ ε) : ‖lpOp p ((1 : Matrix ι ι ℂ) + D)‖ ≤ 1 + ε := by
  refine norm_lpOp_le_of_blocks (isBlockDiag_one_add h) (by linarith) fun b y hy => ?_
  rw [lpOp_one_add_apply D (lam b)]
  calc ‖(1 + lam b) • y + lpOp p (D - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖
      ≤ ‖(1 + lam b) • y‖ + ‖lpOp p (D - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖ :=
        norm_add_le _ _
    _ ≤ 1 * ‖y‖ + ε * ‖y‖ := by
        rw [norm_smul, norm_one_add_of_mem_sphere (h.mem b)]
        gcongr
        exact h.near b y hy
    _ = (1 + ε) * ‖y‖ := by ring

/-- `1 + D` is bounded below by `1 - ε`. -/
theorem IsBlockModel.mul_norm_le_one_add (h : IsBlockModel p (Metric.sphere (-1) 1) ε D π lam)
    (hε : ε < 1) (y : FinLp p ι) : (1 - ε) * ‖y‖ ≤ ‖lpOp p (1 + D) y‖ := by
  refine mul_norm_le_lpOp_of_blocks (isBlockDiag_one_add h) (by linarith) (fun b y hy => ?_) y
  rw [lpOp_one_add_apply D (lam b)]
  have h1 := norm_sub_norm_le ((1 + lam b) • y)
    (-lpOp p (D - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y)
  rw [sub_neg_eq_add, norm_neg, norm_smul, norm_one_add_of_mem_sphere (h.mem b)] at h1
  have h2 := h.near b y hy
  linarith

end Circle

/-! ### Perturbations of operators -/

section Perturb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B B₀ : E →L[ℂ] E} {η : ℝ}

theorem norm_le_of_norm_sub_le (hη : ‖B - B₀‖ ≤ η) : ‖B‖ ≤ ‖B₀‖ + η :=
  calc ‖B‖ = ‖B₀ + (B - B₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B₀‖ + ‖B - B₀‖ := norm_add_le _ _
    _ ≤ ‖B₀‖ + η := by linarith

theorem mul_norm_le_of_norm_sub_le (hη : ‖B - B₀‖ ≤ η) {c : ℝ}
    (hB₀ : ∀ y, c * ‖y‖ ≤ ‖B₀ y‖) (y : E) : (c - η) * ‖y‖ ≤ ‖B y‖ := by
  have h1 := hB₀ y
  have h2 : ‖(B - B₀) y‖ ≤ η * ‖y‖ :=
    ((B - B₀).le_opNorm y).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  have h3 : B y = B₀ y + (B - B₀) y := by
    rw [sub_apply]
    abel
  have h5 := norm_sub_le (B₀ y + (B - B₀) y) ((B - B₀) y)
  rw [add_sub_cancel_right] at h5
  rw [h3]
  nlinarith

/-- An exact eigenvector of `B₀` is an approximate eigenvector of a nearby `B`. -/
theorem exists_approx_eigvec_of_norm_sub_le (hη : ‖B - B₀‖ ≤ η) {c₀ : E} (hc₀ : c₀ ≠ 0)
    {ζ : ℂ} (hζ : B₀ c₀ = ζ • c₀) (ν : ℂ) :
    ∃ c : E, ‖c‖ = 1 ∧ ‖B c - ν • c‖ ≤ η + ‖ζ - ν‖ := by
  set c := ((‖c₀‖⁻¹ : ℝ) : ℂ) • c₀ with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hc₀)]
  have hBc : B₀ c = ζ • c := by rw [hc, map_smul, hζ, smul_comm]
  refine ⟨c, hc1, ?_⟩
  have h1 : B c - ν • c = (B - B₀) c + (ζ - ν) • c := by
    rw [sub_apply, hBc, sub_smul]
    abel
  rw [h1]
  calc _ ≤ ‖(B - B₀) c‖ + ‖(ζ - ν) • c‖ := norm_add_le _ _
    _ ≤ η * 1 + ‖ζ - ν‖ * 1 := by
        gcongr
        · exact ((B - B₀).le_opNorm c).trans (by rw [hc1, mul_one, mul_one]; exact hη)
        · rw [norm_smul, hc1]
    _ = η + ‖ζ - ν‖ := by ring

theorem norm_ringInverse_sub_le (hB : IsUnit B) (hB₀ : IsUnit B₀) :
    ‖Ring.inverse B - Ring.inverse B₀‖ ≤
      ‖Ring.inverse B‖ * ‖B - B₀‖ * ‖Ring.inverse B₀‖ := by
  have h : Ring.inverse B - Ring.inverse B₀ = Ring.inverse B * (B₀ - B) * Ring.inverse B₀ := by
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hB₀, mul_one,
      Ring.inverse_mul_cancel _ hB, one_mul]
  rw [h, norm_sub_rev B B₀]
  exact norm_mul₃_le

/-- **Moments of a perturbation applied to a vector.** -/
theorem sum_moment_le_of_model {g : E →L[ℂ] ℂ} {e₀ : E} {a : ℕ → ℂ}
    {s G K ρ ρ' ε₁ ε₂ : ℝ} (he₀ : ‖e₀‖ = 1) (hg : ‖g‖ ≤ G) (hK0 : 0 ≤ K) (hρ0 : 0 ≤ ρ)
    (hs0 : 0 ≤ s) (hsρ' : s * ρ' < 1) (hB₀pow : ∀ i : ℕ, ‖Ring.inverse B₀ ^ i‖ ≤ K * ρ ^ i)
    (hE : ρ + K * ‖Ring.inverse B - Ring.inverse B₀‖ ≤ ρ')
    (hmodel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      s ^ (k + 1) * ‖a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)‖ ≤ ε₁)
    (hpert : G * (K ^ 2 * ‖Ring.inverse B - Ring.inverse B₀‖ * s *
      ∑' k : ℕ, ((k : ℝ) + 1) * (s * ρ') ^ k) ≤ ε₂) (n : ℕ) :
    ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖a k + g ((Ring.inverse B ^ (k + 1)) e₀)‖ ≤
      ε₁ + ε₂ := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hg
  have hp := sum_moment_perturb_le hK0 hρ0 hs0 hsρ' hB₀pow hE n
  rw [add_sub_cancel] at hp
  have hterm : ∀ k, s ^ (k + 1) * ‖a k + g ((Ring.inverse B ^ (k + 1)) e₀)‖ ≤
      s ^ (k + 1) * ‖a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)‖ +
        G * (s ^ (k + 1) * ‖Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖) := by
    intro k
    have h1 : a k + g ((Ring.inverse B ^ (k + 1)) e₀) =
        (a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)) +
          g ((Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)) e₀) := by
      rw [sub_apply, map_sub]
      ring
    have h2 : ‖g ((Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)) e₀)‖ ≤
        G * ‖Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖ := by
      refine (g.le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans ?_
      rw [he₀, mul_one]
      exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    rw [h1]
    calc _ ≤ s ^ (k + 1) * (‖a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)‖ +
          G * ‖Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖) := by
          gcongr
          exact (norm_add_le _ _).trans (by gcongr)
      _ = _ := by ring
  calc _ ≤ ∑ k ∈ Finset.range n,
        (s ^ (k + 1) * ‖a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)‖ +
          G * (s ^ (k + 1) * ‖Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖a k + g ((Ring.inverse B₀ ^ (k + 1)) e₀)‖ +
          G * ∑ k ∈ Finset.range n,
            s ^ (k + 1) * ‖Ring.inverse B ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε₁ + ε₂ := add_le_add (hmodel n) ((mul_le_mul_of_nonneg_left hp hG0).trans hpert)

end Perturb

end TransitiveOperators
