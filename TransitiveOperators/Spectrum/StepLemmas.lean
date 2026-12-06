module

public import TransitiveOperators.Tower.Step
public import TransitiveOperators.Basic.PolyLip
public import TransitiveOperators.Matrix.Lemma2AOp
public import TransitiveOperators.Spectrum.Lemma7A

/-!
# Lemmas for one step of the construction of §7

* `OrdStep.exists_intro_family`, `OrdStep.exists_intro_bound`: when a new target family is
  introduced (§3, "Introducing a target"), pointwise reachability of the last slot (Lemma 2A) and
  compactness of the unit spheres give finitely many polynomials approximating the targets
  `target b`, `‖b‖ = 1`, hence one norm bound.
* `exists_modFamily`: Lemma 7A applied to the monomials, together with the linear independence
  of the powers of a cyclic nilpotent, replaces any polynomial in a cyclic nilpotent `T` by a
  combination of finitely many fixed polynomials that are small near `K`, with coefficients
  bounded by the operator norm (the "modified representatives" of §7).
* `lipConst_sum_smul_le`: the Lipschitz constant of such combinations.
* `isUnit_sub_of_pow_eq_zero`: resolvents of nilpotents, by the finite Neumann series.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal Matrix

namespace TransitiveOperators

section intro

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] in
theorem OrdStep.continuous_fst : Continuous S.fst :=
  _root_.continuous_fst.comp (LinearMap.continuous_of_finiteDimensional S.equiv.toLinearMap)

/-- The targets depend continuously on the pair `(b, z)`. -/
theorem OrdStep.continuous_target : Continuous fun q : E × E' => S.target q.1 q.2 := by
  have htri : Continuous fun v : E => S.tri 0 0 v :=
    (LinearMap.continuous_of_finiteDimensional S.equiv.symm.toLinearMap).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact htri.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (S.continuous_fst.comp continuous_snd).norm)).smul
      _root_.continuous_fst)

theorem OrdStep.norm_target {b : E} (hb : ‖b‖ = 1) (z : E') :
    ‖S.target b z‖ = 2 * ‖S.fst z‖ := by
  rw [OrdStep.target, S.norm_tri_zero_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), hb, mul_one]

/-- **New target families with finitely many witnesses.** If, from every vector with nonzero
first slot, every vector of the last slot is reached by a polynomial in `t` without constant
term, then finitely many polynomials without constant term approximate the targets `target b`
with `‖b‖ = 1` with relative error `ε` (compactness of the unit spheres). Unlike a bound on
`‖f(t)‖`, a finite family survives small perturbations of `t`. -/
theorem OrdStep.exists_intro_family (t : E' →L[ℂ] E')
    (hreach : ∀ z : E', S.fst z ≠ 0 → ∀ w : E, ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval t f z = S.tri 0 0 w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℂ[X], (∀ f ∈ F, f.coeff 0 = 0) ∧
      ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f ∈ F, ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖ := by
  classical
  -- the compact set of unit pairs `(b, z)` with a first slot of size at least `ε / 2`
  let Kset : Set (E × E') := (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩
    {q | ε / 2 ≤ ‖S.fst q.2‖}
  have hKc : IsCompact Kset := ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).inter_right
    (isClosed_le continuous_const (S.continuous_fst.comp continuous_snd).norm)
  -- every pair of `Kset` is reached exactly, hence a neighbourhood with error `< ε`
  let U : {f : ℂ[X] // f.coeff 0 = 0} → Set (E × E') := fun f =>
    {q | ‖aeval t f.1 q.2 - S.target q.1 q.2‖ < ε}
  have hU : ∀ f, IsOpen (U f) := fun f => isOpen_lt
    (((aeval t f.1).continuous.comp continuous_snd).sub S.continuous_target).norm continuous_const
  have hcover : Kset ⊆ ⋃ f, U f := by
    rintro ⟨b, z⟩ ⟨-, hz⟩
    have hz0 : S.fst z ≠ 0 := fun h => by
      rw [Set.mem_ofPred_eq, h, norm_zero] at hz
      linarith
    obtain ⟨f, hf0, hf⟩ := hreach z hz0 (((2 * ‖S.fst z‖ : ℝ) : ℂ) • b)
    refine Set.mem_iUnion.mpr ⟨⟨f, hf0⟩, ?_⟩
    change ‖aeval t f z - S.target b z‖ < ε
    rw [hf, OrdStep.target, sub_self, norm_zero]
    exact hε
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover U hU hcover
  refine ⟨insert 0 (T.image Subtype.val), fun f hf => ?_, fun b hb z => ?_⟩
  · rcases Finset.mem_insert.1 hf with rfl | hf
    · exact coeff_zero 0
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
      exact g.2
  by_cases hz : ‖S.fst z‖ ≤ ε / 2 * ‖z‖
  · -- a small first slot: the target itself is small
    refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    rw [map_zero, zero_apply, zero_sub, norm_neg, S.norm_target hb]
    linarith
  -- otherwise normalize `z` and use positive homogeneity
  push Not at hz
  have hzpos : 0 < ‖z‖ := by
    refine (norm_nonneg z).lt_of_ne fun h => ?_
    have := S.norm_fst_le z
    rw [← h] at this hz
    linarith
  set z₀ := ((‖z‖⁻¹ : ℝ) : ℂ) • z with hz₀
  have hz₀K : (b, z₀) ∈ Kset := by
    refine ⟨⟨by simpa using hb, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, hz₀, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hzpos), inv_mul_cancel₀ hzpos.ne']
    · change ε / 2 ≤ ‖S.fst z₀‖
      rw [hz₀, OrdStep.fst_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hzpos), inv_mul_eq_div, le_div_iff₀ hzpos]
      exact hz.le
  obtain ⟨f, hfT, hf⟩ := Set.mem_iUnion₂.mp (hT hz₀K)
  refine ⟨f.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hfT), ?_⟩
  have hzz : z = ((‖z‖ : ℝ) : ℂ) • z₀ := by
    rw [hz₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hzpos.ne', Complex.ofReal_one,
      one_smul]
  have hdiff : aeval t f.1 z - S.target b z =
      ((‖z‖ : ℝ) : ℂ) • (aeval t f.1 z₀ - S.target b z₀) := by
    conv_lhs => rw [hzz]
    rw [map_smul, S.posHom_target b _ (norm_nonneg z), smul_sub]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (le_of_lt hf) hzpos.le

/-- **New target families are reached with one bound.** If, from every vector with nonzero first
slot, every vector of the last slot is reached by a polynomial in `t` without constant term, then
the targets `target b` with `‖b‖ = 1` are approximated with relative error `ε` by polynomials in
`t` of norm at most one bound `Mbd`. -/
theorem OrdStep.exists_intro_bound (t : E' →L[ℂ] E')
    (hreach : ∀ z : E', S.fst z ≠ 0 → ∀ w : E, ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval t f z = S.tri 0 0 w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Mbd : ℝ, 0 ≤ Mbd ∧ ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      ‖aeval t f‖ ≤ Mbd ∧ ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖ := by
  obtain ⟨F, hF0, hF⟩ := S.exists_intro_family t hreach hε
  refine ⟨∑ f ∈ F, ‖aeval t f‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun b hb z => ?_⟩
  obtain ⟨f, hfF, hf⟩ := hF b hb z
  exact ⟨f, hF0 f hfF, Finset.single_le_sum (f := fun f => ‖aeval t f‖)
    (fun _ _ => norm_nonneg _) hfF, hf⟩

end intro

/-- **Modified representatives.** For a cyclic nilpotent `T` there are finitely many polynomials
`q i` without constant term, of modulus at most `δ` on a neighbourhood of `K`, and a constant
`C`, such that every polynomial without constant term acts on `T` as a combination of the `q i`
with coefficients of total size at most `C ‖f(T)‖`. -/
theorem exists_modFamily {K : Set ℂ} (hK : IsCompact K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) ℂ) (hT : IsCyclicNilpotent T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C ρ : ℝ) (q : Fin d → ℂ[X]), 0 < ρ ∧ (∀ i, (q i).coeff 0 = 0) ∧
      (∀ i z, Metric.infDist z K ≤ ρ → ‖(q i).eval z‖ ≤ δ) ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin d → ℂ, (∑ i, ‖a i‖) ≤ C * ‖matOp p (aeval T f)‖ ∧
        aeval T (∑ i, a i • q i) = aeval T f := by
  obtain ⟨hTnil, e, he⟩ := hT
  -- `T ^ d = 0`, so polynomials act on `T` through their first `d` coefficients
  have hTd : T ^ d = 0 := by
    have h1 := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hTnil).eq_zero
    rw [sub_eq_zero, Fintype.card_fin] at h1
    simpa [h1] using Matrix.aeval_self_charpoly T
  have hTpow : ∀ k, d ≤ k → T ^ k = 0 := fun k hk => by
    rw [← Nat.add_sub_cancel' hk, pow_add, hTd, zero_mul]
  have hsum : ∀ f : ℂ[X], aeval T f = ∑ i : Fin d, f.coeff i • T ^ (i : ℕ) := by
    intro f
    rw [aeval_eq_sum_range' (n := d + (f.natDegree + 1)) (by omega), Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i • T ^ i)]
    simp [hTpow _ (Nat.le_add_right d _)]
  -- the vectors `T ^ i e`, `i < d`, span, hence are linearly independent
  have hli : LinearIndependent ℂ fun i : Fin d => (T ^ (i : ℕ)) *ᵥ e := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← he, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k < d
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · rw [hTpow k (not_lt.mp hk), Matrix.zero_mulVec]
      exact Submodule.zero_mem _
  -- so the coefficients `a ↦ ∑ a i T ^ i` are bounded by the operator norm
  let Φ : (Fin d → ℂ) →ₗ[ℂ] (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) :=
    { toFun := fun a => matOp p (∑ i, a i • T ^ (i : ℕ))
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, matOp_add]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, matOp_smul,
          RingHom.id_apply] }
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have h1 : ∑ i, a i • T ^ (i : ℕ) = 0 :=
      (matOp_bijective p).injective (ha.trans (map_zero (matOpAlgEquiv p)).symm)
    have h2 : ∑ i, a i • ((T ^ (i : ℕ)) *ᵥ e) = 0 := by
      simpa [Matrix.sum_mulVec, Matrix.smul_mulVec] using congrArg (· *ᵥ e) h1
    funext i
    exact Fintype.linearIndependent_iff.mp hli a h2 i
  obtain ⟨Kc, -, hKc⟩ := Φ.exists_antilipschitzWith hΦ
  -- the polynomials `q i`: Lemma 7A applied to `X ^ i`, and `q 0 = 0`
  have hq : ∀ i : Fin d, ∃ q : ℂ[X], q.coeff 0 = 0 ∧ (∀ z ∈ K, ‖q.eval z‖ < δ) ∧
      ((i : ℕ) ≠ 0 → aeval T q = T ^ (i : ℕ)) := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · exact ⟨0, coeff_zero 0, fun z _ => by simpa using hδ, fun h => absurd hi h⟩
    · obtain ⟨q, hdvd, hq0, hqK⟩ := exists_X_pow_dvd_sub_forall_norm_eval_lt hK hK1
        (X ^ (i : ℕ)) (by simp [coeff_X_pow, Ne.symm hi]) d hδ
      refine ⟨q, hq0, hqK, fun _ => ?_⟩
      obtain ⟨g, hg⟩ := hdvd
      have h1 := congrArg (aeval T) hg
      rwa [map_sub, map_mul, map_pow, map_pow, aeval_X, hTd, zero_mul, sub_eq_zero] at h1
  choose q hq0 hqK hqT using hq
  -- the bound `δ` holds near `K`, by compactness
  have hU : IsOpen {z : ℂ | ∀ i, ‖(q i).eval z‖ < δ} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (q i).continuous.norm continuous_const
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := hK.exists_thickening_subset_open hU fun z hz i => hqK i z hz
  refine ⟨d * Kc, ρ₀ / 2, q, half_pos hρ₀, hq0, fun i z hz => ?_, fun f hf => ?_⟩
  · have hz' : z ∈ Metric.thickening ρ₀ K :=
      (Metric.mem_thickening_iff_infDist_lt ⟨0, h0⟩).mpr (by linarith)
    exact (hρ₀U hz' i).le
  refine ⟨fun i => f.coeff i, ?_, ?_⟩
  · have hΦf : Φ (fun i => f.coeff i) = matOp p (aeval T f) := by
      change matOp p _ = _
      rw [hsum f]
    calc ∑ i : Fin d, ‖f.coeff (i : ℕ)‖ ≤ ∑ _i : Fin d, ‖fun i : Fin d => f.coeff (i : ℕ)‖ :=
          Finset.sum_le_sum fun i _ => norm_le_pi_norm (fun i : Fin d => f.coeff (i : ℕ)) i
      _ = d * ‖fun i : Fin d => f.coeff (i : ℕ)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ d * (Kc * ‖matOp p (aeval T f)‖) := by
          gcongr
          rw [← hΦf]
          exact hKc.le_mul_norm (map_zero Φ) _
      _ = d * Kc * ‖matOp p (aeval T f)‖ := by ring
  · rw [map_sum, hsum f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    dsimp only
    by_cases hi : (i : ℕ) = 0
    · have hfi : f.coeff (i : ℕ) = 0 := by rw [hi, hf]
      rw [hfi, zero_smul, zero_smul]
    · rw [hqT i hi]

theorem lipConst_sum_smul_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) (q : ι → ℂ[X]) {C : ℝ}
    (hC : 0 ≤ C) : lipConst (∑ i ∈ s, a i • q i) C ≤ ∑ i ∈ s, ‖a i‖ * lipConst (q i) C := by
  -- all supports lie in a common range
  set N := s.sup (fun i => (q i).natDegree) + 1
  have hrange : ∀ f : ℂ[X], (∀ j, N ≤ j → f.coeff j = 0) →
      lipConst f C = ∑ j ∈ Finset.range N, (j : ℝ) * ‖f.coeff j‖ * C ^ (j - 1) := by
    intro f hf
    refine Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_
    · rw [Finset.mem_range]
      by_contra h
      exact (mem_support_iff.mp hj) (hf j (not_lt.mp h))
    · rw [notMem_support_iff.mp hj, norm_zero, mul_zero, zero_mul]
  have hq : ∀ i ∈ s, ∀ j, N ≤ j → (q i).coeff j = 0 := fun i hi j hj =>
    coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (q i).natDegree) hi)) hj)
  rw [hrange _ fun j hj => by
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i hi => by
      rw [AddMonoidAlgebra.coeff_smul_apply, hq i hi j hj, smul_zero]]
  calc ∑ j ∈ Finset.range N, (j : ℝ) * ‖(∑ i ∈ s, a i • q i).coeff j‖ * C ^ (j - 1)
      ≤ ∑ j ∈ Finset.range N, ∑ i ∈ s, ‖a i‖ * ((j : ℝ) * ‖(q i).coeff j‖ * C ^ (j - 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [finsetSum_coeff]
        calc (j : ℝ) * ‖∑ i ∈ s, (a i • q i).coeff j‖ * C ^ (j - 1)
            ≤ (j : ℝ) * (∑ i ∈ s, ‖a i‖ * ‖(q i).coeff j‖) * C ^ (j - 1) := by
              gcongr
              refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
              rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
          _ = ∑ i ∈ s, ‖a i‖ * ((j : ℝ) * ‖(q i).coeff j‖ * C ^ (j - 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ s, ‖a i‖ * lipConst (q i) C := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hrange _ (hq i hi), Finset.mul_sum]

/-- Resolvents of a nilpotent operator: `(w - t)⁻¹ = ∑_{j < d} t^j / w^{j+1}`. -/
theorem isUnit_sub_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E →L[ℂ] E} {d : ℕ} (ht : t ^ d = 0) {w : ℂ} (hw : w ≠ 0) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) w - t) ∧
      ‖Ring.inverse (algebraMap ℂ (E →L[ℂ] E) w - t)‖ ≤
        ∑ j ∈ Finset.range d, ‖t‖ ^ j / ‖w‖ ^ (j + 1) := by
  set R := ∑ j ∈ Finset.range d, w⁻¹ ^ (j + 1) • t ^ j with hR
  have hw1 : ∀ j : ℕ, w * w⁻¹ ^ (j + 1) = w⁻¹ ^ j := fun j => by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  -- the finite Neumann series telescopes
  have htele : ∑ j ∈ Finset.range d, (w⁻¹ ^ j • t ^ j - w⁻¹ ^ (j + 1) • t ^ (j + 1)) = 1 := by
    rw [Finset.sum_range_sub' (fun j => w⁻¹ ^ j • t ^ j), ht, smul_zero, sub_zero, pow_zero,
      pow_zero, one_smul]
  have hR1 : (algebraMap ℂ (E →L[ℂ] E) w - t) * R = 1 := by
    rw [hR, Finset.mul_sum, ← htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, hw1,
      mul_smul_comm, ← pow_succ']
  have hR2 : R * (algebraMap ℂ (E →L[ℂ] E) w - t) = 1 := by
    rw [hR, Finset.sum_mul, ← htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, hw1,
      smul_mul_assoc, ← pow_succ]
  let u : (E →L[ℂ] E)ˣ := ⟨_, R, hR1, hR2⟩
  refine ⟨u.isUnit, ?_⟩
  rw [show algebraMap ℂ (E →L[ℂ] E) w - t = u from rfl, Ring.inverse_unit]
  change ‖R‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_pow, norm_inv, inv_pow, div_eq_inv_mul]
  gcongr
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' t hj

end TransitiveOperators
