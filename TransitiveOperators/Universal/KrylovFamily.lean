module

public import TransitiveOperators.Approx.Splitting
public import TransitiveOperators.Approx.Rota
public import TransitiveOperators.Universal.BasisExtension
public import TransitiveOperators.Universal.ChainWeights

/-!
# Orthogonal Krylov subspaces from a noncompact power

A noncompact power of `Q` is uniformly large on some unit vector orthogonal to any prescribed
finite-dimensional subspace. Choosing the subspace to contain suitable adjoint iterates produces
an infinite family of pairwise orthogonal, uniformly nondegenerate Krylov chains for a
quasinilpotent operator.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open Filter Topology Polynomial
open scoped InnerProductSpace

private def chainPolynomial {n : ℕ} (a : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (n + 1), monomial (j : ℕ) (a j)

private theorem coeff_chainPolynomial {n : ℕ} (a : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    (chainPolynomial a).coeff j = a j := by
  classical
  rw [chainPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [coeff_monomial, show (k : ℕ) ≠ (j : ℕ) from fun h => hk (Fin.ext h)]
  · simp

/-- A polynomial whose first nonzero coefficient has degree at most `n` can recover `Q ^ n`
by left multiplication by a bounded operator, when `Q` is quasinilpotent. -/
theorem exists_mul_aeval_eq_pow_of_coeff_ne_zero {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {Q : A} (hQ : spectrum ℂ Q = {0}) {p : ℂ[X]} {n : ℕ} (hn : p.coeff n ≠ 0) :
    ∃ B : A, B * aeval Q p = Q ^ n := by
  set k := p.natTrailingDegree
  have hkn : k ≤ n := natTrailingDegree_le_of_ne_zero hn
  have hdvd : X ^ k ∣ p := X_pow_dvd_iff.mpr fun _ hh => coeff_eq_zero_of_lt_natTrailingDegree hh
  obtain ⟨r, hr⟩ := hdvd
  have hr₀ : r.coeff 0 ≠ 0 := by
    have h0 : p.coeff k = r.coeff 0 := by
      rw [hr]
      simpa only [zero_add] using coeff_X_pow_mul r k 0
    rw [← h0]
    exact coeff_natTrailingDegree_ne_zero.mpr (fun h => hn (by simp [h]))
  have hu : IsUnit (aeval Q r) := by
    rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval, hQ]
    simpa [← coeff_zero_eq_eval_zero] using hr₀.symm
  obtain ⟨u, hu⟩ := hu
  refine ⟨Q ^ (n - k) * (↑u⁻¹ : A), ?_⟩
  have hcomm : Commute (Q ^ k) (aeval Q r) :=
    by simpa using (Commute.all (X ^ k) r).map (aeval Q)
  rw [hr, map_mul, map_pow, aeval_X, hcomm.eq, ← hu]
  calc
    Q ^ (n - k) * (↑u⁻¹ : A) * ((u : A) * Q ^ k)
        = Q ^ (n - k) * Q ^ k := by simp [mul_assoc]
    _ = Q ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem aeval_chainPolynomial_eq {n : ℕ} (Q : X →L[ℂ] X) (a : Fin (n + 1) → ℂ) :
    aeval Q (chainPolynomial a) = ∑ j, a j • Q ^ (j : ℕ) := by
  simp [chainPolynomial, aeval_monomial, Algebra.smul_def]

omit [CompleteSpace X] in
private theorem continuous_aeval_chainPolynomial {n : ℕ} (Q : X →L[ℂ] X) :
    Continuous fun a : Fin (n + 1) → ℂ => aeval Q (chainPolynomial a) := by
  simp only [aeval_chainPolynomial_eq]
  fun_prop

/-- On unit vectors where `Q ^ n` has norm at least `c > 0`, all Krylov chains have a common
lower bound on the norm of combinations with unit coefficient vectors. -/
theorem exists_pos_krylovCombination_lower_bound {Q : X →L[ℂ] X}
    (hQ : spectrum ℂ Q = {0}) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ x : X, ‖x‖ = 1 → c ≤ ‖(Q ^ n) x‖ → ∀ a : Fin (n + 1) → ℂ,
      ‖a‖ = 1 → δ ≤ ‖∑ j, a j • (Q ^ (j : ℕ)) x‖ := by
  by_contra! h
  choose x hx hxlarge a ha hadd using
    fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨b, hb, φ, hφ, hab⟩ := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).tendsto_subseq
    (x := a) fun k => by simpa [Metric.mem_sphere, dist_zero_right] using ha k
  have hb₁ : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb
  have hbi : ∃ i, b i ≠ 0 := by
    by_contra! hbi
    have heq : b = 0 := funext hbi
    simp [heq] at hb₁
  obtain ⟨i, hi⟩ := hbi
  have hi' : (chainPolynomial b).coeff i ≠ 0 := by rwa [coeff_chainPolynomial]
  obtain ⟨B, hB⟩ := exists_mul_aeval_eq_pow_of_coeff_ne_zero (A := X →L[ℂ] X) hQ
    (n := (i : ℕ)) hi'
  have hBn : (Q ^ (n - (i : ℕ)) * B) * aeval Q (chainPolynomial b) = Q ^ n := by
    rw [mul_assoc, hB, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hpAB : Tendsto (fun k => ‖aeval Q (chainPolynomial b) -
      aeval Q (chainPolynomial (a (φ k)))‖) atTop (𝓝 0) := by
    have hcst : Tendsto (fun _ : ℕ => aeval Q (chainPolynomial b)) atTop
        (𝓝 (aeval Q (chainPolynomial b))) := tendsto_const_nhds
    have hs := hcst.sub ((continuous_aeval_chainPolynomial Q).continuousAt.tendsto.comp hab)
    simpa [Function.comp_def] using hs.norm
  have hs₀ : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hu : Tendsto (fun k => ‖(aeval Q (chainPolynomial b)) (x (φ k))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (by simpa using hpAB.add hs₀)
    let C := aeval Q (chainPolynomial b)
    let D := aeval Q (chainPolynomial (a (φ k)))
    change ‖C (x (φ k))‖ ≤ ‖C - D‖ + ((φ k : ℝ) + 1)⁻¹
    rw [← one_div]
    calc
      ‖C (x (φ k))‖ ≤ ‖(C - D) (x (φ k))‖ + ‖D (x (φ k))‖ := by
        rw [sub_apply, norm_sub_rev, add_comm]
        exact norm_le_insert (D (x (φ k))) (C (x (φ k)))
      _ ≤ ‖C - D‖ + 1 / ((φ k : ℝ) + 1) := by
        refine add_le_add ((C - D).le_opNorm _ |>.trans (by rw [hx, mul_one])) ?_
        apply le_of_lt
        simpa [D, aeval_chainPolynomial_eq] using hadd (φ k)
  have hbound : ∀ k, c ≤ ‖Q ^ (n - (i : ℕ)) * B‖ *
      ‖(aeval Q (chainPolynomial b)) (x (φ k))‖ := by
    intro k
    refine (hxlarge (φ k)).trans ?_
    rw [← hBn]
    exact (Q ^ (n - (i : ℕ)) * B).le_opNorm _
  have hzero : Tendsto (fun k => ‖Q ^ (n - (i : ℕ)) * B‖ *
      ‖(aeval Q (chainPolynomial b)) (x (φ k))‖) atTop (𝓝 0) := by
    simpa using hu.const_mul ‖Q ^ (n - (i : ℕ)) * B‖
  exact hc.not_ge (ge_of_tendsto hzero (Eventually.of_forall hbound))

end Banach

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A noncompact operator is bounded away from zero on some unit vector orthogonal to any
prescribed finite-dimensional subspace, with a bound independent of the subspace. -/
theorem exists_pos_forall_exists_unit_mem_orthogonal_of_not_isCompactOperator
    {T : H →L[ℂ] H} (hT : ¬ IsCompactOperator T) :
    ∃ c > 0, ∀ E : Submodule ℂ H, FiniteDimensional ℂ E →
      ∃ x ∈ Eᗮ, ‖x‖ = 1 ∧ c ≤ ‖T x‖ := by
  let S : Set (H →L[ℂ] H) := {A | IsCompactOperator A}
  have hS : IsClosed S := isClosed_setOfPred_isCompactOperator
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl T hT
  refine ⟨ε / 2, by positivity, fun E hE => ?_⟩
  let : FiniteDimensional ℂ E := hE
  by_contra! h
  have hbound : ‖T * Eᗮ.starProjection‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    set y := Eᗮ.starProjection x with hy
    have hyE : y ∈ Eᗮ := Submodule.starProjection_apply_mem _ _
    have hyx : ‖y‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ _
    change ‖T y‖ ≤ ε / 2 * ‖x‖
    by_cases hy₀ : y = 0
    · rw [hy₀, map_zero, norm_zero]
      positivity
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
    let z : H := ((↑‖y‖ : ℂ)⁻¹) • y
    have hzE : z ∈ Eᗮ := Eᗮ.smul_mem _ hyE
    have hz₁ : ‖z‖ = 1 := by simp [z, norm_smul, hy_pos.ne']
    have hz := (h z hzE hz₁).le
    rw [show ‖T z‖ = ‖y‖⁻¹ * ‖T y‖ by simp [z, norm_smul]] at hz
    have hyT : ‖T y‖ ≤ ε / 2 * ‖y‖ := by
      have hmul := mul_le_mul_of_nonneg_right hz hy_pos.le
      simpa [mul_right_comm, inv_mul_cancel₀ hy_pos.ne'] using hmul
    exact hyT.trans (mul_le_mul_of_nonneg_left hyx (by positivity))
  have hcomp : T * E.starProjection ∈ S := (isCompactOperator_starProjection E).clm_comp T
  have hd : dist (T * E.starProjection) T < ε := by
    rw [dist_eq_norm, norm_sub_rev, ← mul_one_sub]
    change ‖T * (ContinuousLinearMap.id ℂ H - E.starProjection)‖ < ε
    rw [← Submodule.starProjection_orthogonal]
    exact hbound.trans_lt (by linarith)
  exact (hball hd) hcomp

/-- There is a sequence of unit vectors for which the first `n + 1` iterates under `Q`
form orthogonal chains and the last iterate is uniformly bounded away from zero. -/
theorem exists_orthogonal_krylovChains {Q : H →L[ℂ] H} (n : ℕ)
    (hQ : ¬ IsCompactOperator (Q ^ n)) :
    ∃ c > 0, ∃ x : ℕ → H,
      (∀ i, ‖x i‖ = 1 ∧ c ≤ ‖(Q ^ n) (x i)‖) ∧
      ∀ i k, i ≠ k → ∀ j l : Fin (n + 1),
        ⟪(Q ^ (j : ℕ)) (x i), (Q ^ (l : ℕ)) (x k)⟫_ℂ = 0 := by
  classical
  obtain ⟨c, hc, Hc⟩ := exists_pos_forall_exists_unit_mem_orthogonal_of_not_isCompactOperator hQ
  let G (s : List H) : Finset H := (s.toFinset ×ˢ (Finset.univ : Finset (Fin (n + 1) ×
    Fin (n + 1)))).image fun p => (ContinuousLinearMap.adjoint (Q ^ (p.2.1 : ℕ)))
      ((Q ^ (p.2.2 : ℕ)) p.1)
  let E (s : List H) : Submodule ℂ H := Submodule.span ℂ (G s : Set H)
  have hE (s : List H) : FiniteDimensional ℂ (E s) := FiniteDimensional.span_of_finite ℂ (G s).finite_toSet
  choose f hfE hfn hfb using fun s => Hc (E s) (hE s)
  let s : ℕ → List H := Nat.rec [] fun _ l => f l :: l
  let x : ℕ → H := fun i => f (s i)
  have hs (i : ℕ) : s (i + 1) = x i :: s i := rfl
  have hx_mem (i k : ℕ) (hik : i < k) : x i ∈ s k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hs]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hik) with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih h)
  have hinner (i k : ℕ) (hik : i < k) (j l : Fin (n + 1)) :
      ⟪(Q ^ (j : ℕ)) (x i), (Q ^ (l : ℕ)) (x k)⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have hmem := hfE (s k)
    rw [Submodule.mem_orthogonal] at hmem
    exact hmem _ (Submodule.subset_span
      (Finset.mem_image.mpr ⟨(x i, l, j), by simp [hx_mem i k hik], rfl⟩))
  refine ⟨c, hc, x, fun i => ⟨hfn (s i), hfb (s i)⟩, fun i k hik j l => ?_⟩
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · exact hinner i k hlt j l
  · rw [← inner_conj_symm, hinner k i hgt l j, map_zero]

open InnerProductSpace in
/-- A uniformly nondegenerate Krylov chain gives an orthonormal basis of its span. Each
application of `Q` advances one level with a coefficient bounded away from zero, up to a
linear combination of the vectors from the earlier levels. -/
theorem exists_orthonormal_krylovChain (Q : H →L[ℂ] H) (n : ℕ) (x : H) (hx : ‖x‖ = 1)
    {d : ℝ} (hd : 0 < d)
    (hlower : ∀ a : Fin (n + 1) → ℂ, ‖a‖ = 1 → d ≤ ‖∑ i, a i • (Q ^ (i : ℕ)) x‖) :
    ∃ e : Fin (n + 1) → H, Orthonormal ℂ e ∧
      Submodule.span ℂ (Set.range e) =
        Submodule.span ℂ (Set.range (fun i : Fin (n + 1) => (Q ^ (i : ℕ)) x)) ∧
      ∀ j k : Fin (n + 1), (j : ℕ) + 1 = (k : ℕ) →
        ∃ a : ℝ, d / (max 1 ‖Q‖) ^ n ≤ a ∧ a ≤ ‖Q‖ ∧
          Q (e j) - (a : ℂ) • e k ∈ Submodule.span ℂ (e '' Set.Iic j) := by
  classical
  let v (i : Fin (n + 1)) : H := (Q ^ (i : ℕ)) x
  let g := gramSchmidt ℂ v
  let E (j : Fin (n + 1)) := Submodule.span ℂ (v '' Set.Iio j)
  have hE (j : Fin (n + 1)) : FiniteDimensional ℂ (E j) :=
    FiniteDimensional.span_of_finite _ ((Set.toFinite _).image _)
  have hcomb (a : Fin (n + 1) → ℂ) :
      d * ‖a‖ ≤ ‖∑ i, a i • v i‖ := by
    by_cases h : a = 0
    · simp [h]
    have ha : 0 < ‖a‖ := norm_pos_iff.mpr h
    have h₁ : ‖(((‖a‖ : ℂ)⁻¹) • a : Fin (n + 1) → ℂ)‖ = 1 := by
      simp [norm_smul, ha.ne']
    have h₂ := hlower _ h₁
    change d ≤ ‖∑ i, ((((‖a‖ : ℂ)⁻¹) • a) i) • v i‖ at h₂
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le] at h₂
    have he := mul_le_mul_of_nonneg_left h₂ ha.le
    rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_comm ‖a‖ d] at he
  have hv_g (j : Fin (n + 1)) : v j - g j ∈ E j := by
    rw [show E j = Submodule.span ℂ (g '' Set.Iio j) from (span_gramSchmidt_Iio ℂ v j).symm]
    change v j - gramSchmidt ℂ v j ∈ _
    nth_rw 1 [gramSchmidt_def'' ℂ v j]
    rw [add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ <|
      Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hi))
  have hgperp (j : Fin (n + 1)) : g j ∈ (E j)ᗮ := by
    have hEq : E j = Submodule.span ℂ (g '' Set.Iio j) := (span_gramSchmidt_Iio ℂ v j).symm
    rw [hEq, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact gramSchmidt_orthogonal ℂ v (ne_of_lt hk)
    | zero => simp
    | add u z hu hz hi hj => rw [inner_add_left, hi, hj, add_zero]
    | smul c u hu hi => rw [inner_smul_left, hi, mul_zero]
  have hg_lower (j : Fin (n + 1)) : d ≤ ‖g j‖ := by
    obtain ⟨l, hl, hlEq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hv_g j)
    have hl0 : l j = 0 := (Finsupp.mem_supported' ℂ _).mp hl j (by simp)
    let a (i : Fin (n + 1)) := (Finsupp.single j (1 : ℂ) - l) i
    have haj : a j = 1 := by simp [a, hl0]
    have ha : 1 ≤ ‖a‖ := by simpa [haj] using (norm_le_pi_norm a j)
    have haEq : (∑ i, a i • v i) = g j := by
      trans Finsupp.linearCombination ℂ v (Finsupp.single j 1 - l)
      · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        intro
        exact zero_smul _ _
      · simp [hlEq]
    calc
      d = d * 1 := (mul_one _).symm
      _ ≤ d * ‖a‖ := mul_le_mul_of_nonneg_left ha hd.le
      _ ≤ ‖g j‖ := haEq ▸ hcomb a
  have hgne (j : Fin (n + 1)) : g j ≠ 0 := norm_pos_iff.mp (hd.trans_le (hg_lower j))
  have hproj (j : Fin (n + 1)) (u : H) (hu : u - g j ∈ E j) :
      (E j)ᗮ.starProjection u = g j := by
    let : FiniteDimensional ℂ (E j) := hE j
    have h₁ : (E j)ᗮ.starProjection (g j) = g j :=
      Submodule.starProjection_eq_self_iff.mpr (hgperp j)
    have h₂ : (E j)ᗮ.starProjection (u - g j) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff,
        Submodule.orthogonal_orthogonal_eq_closure, (E j).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
      exact hu
    rwa [map_sub, h₁, sub_eq_zero] at h₂
  have hg_upper (j : Fin (n + 1)) : ‖g j‖ ≤ (max 1 ‖Q‖) ^ n := by
    let : FiniteDimensional ℂ (E j) := hE j
    rw [← hproj j (v j) (hv_g j)]
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    have hc := norm_pow_apply_le_pow_mul Q (j : ℕ) x
    rw [hx, mul_one] at hc
    exact hc.trans ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖Q‖) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)))
  let e := gramSchmidtNormed ℂ v
  have he_norm (j : Fin (n + 1)) : ‖e j‖ = 1 := by
    unfold e gramSchmidtNormed
    simp [norm_smul, g, hgne j]
  have he_ortho : Orthonormal ℂ e := by
    refine ⟨he_norm, fun i j hij => ?_⟩
    dsimp [e, gramSchmidtNormed]
    simp [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℂ v hij]
  refine ⟨e, he_ortho, (span_gramSchmidtNormed_range (𝕜 := ℂ) v).trans (span_gramSchmidt ℂ v),
    fun j k hjk => ?_⟩
  have hIdx : Set.Iio k = Set.Iic j := by
    ext i
    simp only [Set.mem_Iio, Set.mem_Iic]
    omega
  have hstep : Q (g j) - g k ∈ E k := by
    have hshift : Q (v j) = v k := by
      dsimp [v]
      rw [← hjk, pow_succ', mul_apply_eq_comp]
    have hmaps : ∀ u ∈ E j, Q u ∈ E k := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hjlt : (i : ℕ) + 1 < (k : ℕ) := by
          simp only [Set.mem_Iio] at hi
          omega
        let i' : Fin (n + 1) := ⟨(i : ℕ) + 1, by omega⟩
        have hie : Q (v i) = v i' := by
          dsimp [v, i']
          rw [pow_succ', mul_apply_eq_comp]
        rw [hie]
        exact Submodule.subset_span (Set.mem_image_of_mem _ hjlt)
      | zero => simp
      | add y z hy hz hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
      | smul a y hy hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
    have heq : Q (g j) - g k = (v k - g k) - Q (v j - g j) := by
      rw [map_sub, hshift]
      abel
    rw [heq]
    exact Submodule.sub_mem _ (hv_g k) (hmaps _ (hv_g j))
  set a := ‖g k‖ / ‖g j‖ with ha_def
  have hgj : 0 < ‖g j‖ := hd.trans_le (hg_lower j)
  have hBn : 0 < (max 1 ‖Q‖) ^ n := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have haL : d / (max 1 ‖Q‖) ^ n ≤ a :=
    (div_le_div_of_nonneg_left hd.le hgj (hg_upper j)).trans
      (div_le_div_of_nonneg_right (hg_lower k) hgj.le)
  have haR : a ≤ ‖Q‖ := by
    let : FiniteDimensional ℂ (E k) := hE k
    apply (div_le_iff₀ hgj).mpr
    rw [← hproj k (Q (g j)) hstep]
    exact (Submodule.norm_starProjection_apply_le _ _).trans (Q.le_opNorm _)
  refine ⟨a, haL, haR, ?_⟩
  have hnorm : Q (e j) - (a : ℂ) • e k =
      ((‖g j‖ : ℂ)⁻¹) • (Q (g j) - g k) := by
    have hgne' : (‖g k‖ : ℂ) ≠ 0 := by exact_mod_cast (hd.trans_le (hg_lower k)).ne'
    have he_def (i : Fin (n + 1)) : e i = ((‖g i‖ : ℂ)⁻¹) • g i := rfl
    rw [he_def j, he_def k, map_smul, smul_sub, smul_smul, ha_def, Complex.ofReal_div]
    rw [div_eq_mul_inv, mul_comm (‖g k‖ : ℂ), mul_assoc, mul_inv_cancel₀ hgne', mul_one]
  have hE_eq : Submodule.span ℂ (e '' Set.Iic j) = E k := by
    rw [← hIdx]
    unfold e E
    rw [span_gramSchmidtNormed, span_gramSchmidt_Iio]
  rw [hE_eq, hnorm]
  exact Submodule.smul_mem _ _ hstep

/-- A quasinilpotent operator with noncompact `n`th power has infinitely many orthogonal
Krylov chains with a uniform positive lower bound on their advancing coefficients. -/
theorem exists_orthonormal_krylovFamily {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) (n : ℕ) (hn : ¬ IsCompactOperator (Q ^ n)) :
    ∃ δ > 0, ∃ v : Fin (n + 1) × ℕ → H, ∃ a : ℕ → Fin n → ℝ, Orthonormal ℂ v ∧
      (∀ m j, δ ≤ a m j ∧ a m j ≤ ‖Q‖) ∧
      ∀ m (j : Fin n), Q (v (j.castSucc, m)) - (a m j : ℂ) • v (j.succ, m) ∈
        Submodule.span ℂ ((fun k : Fin (n + 1) => v (k, m)) '' Set.Iic j.castSucc) := by
  classical
  obtain ⟨c, hc, x, hx, horth⟩ := exists_orthogonal_krylovChains n hn
  obtain ⟨d, hd, hcomb⟩ := exists_pos_krylovCombination_lower_bound hQ n hc
  choose e he hspan hstep using fun m =>
    exists_orthonormal_krylovChain Q n (x m) (hx m).1 hd (hcomb (x m) (hx m).1 (hx m).2)
  choose a ha ha' ha_mem using fun (m : ℕ) (j : Fin n) =>
    hstep m j.castSucc j.succ (by simp)
  let v : Fin (n + 1) × ℕ → H := fun p => e p.2 p.1
  refine ⟨d / (max 1 ‖Q‖) ^ n, by positivity, v, a, ⟨?_, ?_⟩,
    fun m j => ⟨ha m j, ha' m j⟩, ha_mem⟩
  · rintro ⟨j, m⟩
    exact (he m).1 j
  · rintro ⟨j, m⟩ ⟨k, l⟩ hne
    by_cases hml : m = l
    · subst l
      exact (he m).2 (fun hjk => hne (Prod.ext hjk rfl))
    · have hs : Submodule.span ℂ (Set.range (e m)) ⟂ Submodule.span ℂ (Set.range (e l)) := by
        rw [hspan m, hspan l, Submodule.isOrtho_span]
        rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩
        exact horth m l hml i i'
      exact hs.inner_eq
        (Submodule.subset_span (Set.mem_range_self j))
        (Submodule.subset_span (Set.mem_range_self k))

/-- Choose infinitely many orthogonal, uniformly controlled chains and include them in a
Hilbert basis. The odd-numbered original chains guarantee an infinite orthogonal complement
even after taking a subsequence of the even-numbered chains. -/
theorem exists_hilbertBasis_krylovChains [TopologicalSpace.SeparableSpace H] {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) (n : ℕ) (hn : ¬ IsCompactOperator (Q ^ n))
    (hQnorm : ‖Q‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : HilbertBasis ((Fin (n + 1) × ℕ) ⊕ ℕ) ℂ H, ∃ a : Fin n → ℝ, ∃ c : ℕ → Fin n → ℝ,
      (∀ j, 0 < a j ∧ a j ≤ 1) ∧ (∀ m j, ‖(a j)⁻¹ * c m j - 1‖ ≤ ε) ∧
      ∀ m (j : Fin n), Q (b (.inl (j.castSucc, m))) - (c m j : ℂ) • b (.inl (j.succ, m)) ∈
        Submodule.span ℂ ((fun k : Fin (n + 1) => b (.inl (k, m))) '' Set.Iic j.castSucc) := by
  obtain ⟨δ, hδ, v, c, hv, hc, hstep⟩ := exists_orthonormal_krylovFamily hQ n hn
  obtain ⟨a, ha, f, hf, hclose⟩ := exists_subseq_chainWeights hδ hε (fun m => c (2 * m))
    (fun m j => ⟨(hc (2 * m) j).1, (hc (2 * m) j).2.trans hQnorm⟩)
  let g : Fin (n + 1) × ℕ → Fin (n + 1) × ℕ := fun p => (p.1, 2 * f p.2)
  let w : Fin (n + 1) × ℕ → H := v ∘ g
  have hg : Function.Injective g := by
    rintro ⟨i, m⟩ ⟨j, l⟩ h
    change (i, 2 * f m) = (j, 2 * f l) at h
    have hij : i = j := congrArg Prod.fst h
    have hml : 2 * f m = 2 * f l := congrArg Prod.snd h
    have hfml : f m = f l := by omega
    exact Prod.ext hij (hf.injective hfml)
  have hw : Orthonormal ℂ w := hv.comp g hg
  have hInf : ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range w))ᗮ := by
    let z (m : ℕ) : H := v (0, 2 * m + 1)
    have hz : Orthonormal ℂ z := hv.comp (fun m => (0, 2 * m + 1)) (fun m l h => by
      have h' : 2 * m + 1 = 2 * l + 1 := congrArg Prod.snd h
      omega)
    apply not_finiteDimensional_of_orthonormal hz
    intro m
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, l⟩, rfl⟩ := hx
      apply hv.2
      intro h
      have h' : 2 * f l = 2 * m + 1 := congrArg Prod.snd h
      omega
    | zero => simp
    | add x y hx hy hi hj => rw [inner_add_left, hi, hj, add_zero]
    | smul r x hx hi => rw [inner_smul_left, hi, mul_zero]
  obtain ⟨b, hb⟩ := exists_hilbertBasis_sum_of_orthonormal hw hInf
  refine ⟨b, a, fun m => c (2 * f m), ha, hclose, fun m j => ?_⟩
  simpa only [hb, w, Function.comp_apply, g] using hstep (2 * f m) j

end Hilbert

end TransitiveOperators
