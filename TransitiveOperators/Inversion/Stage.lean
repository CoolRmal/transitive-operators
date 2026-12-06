module

public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Inversion.Circle
public import TransitiveOperators.Inversion.Jet
public import TransitiveOperators.Inversion.PowBound

/-!
# The stages of the §8 recursion on `L^p` towers

The recursion of §8 is the recursion of §7 (`Spectrum/ConstructionStep.lean`) for
`K = circK = {w : |w + 1| = 1}` with three changes:

* the *requests* of the earlier steps on all later middle blocks are one number `θreq`: every
  later middle `U` has `‖1 + U‖ ≤ 1 + θreq`; the modified representatives are combinations of
  polynomials `q` with `JetSmall θreq ε q` (Lemma `inverse-jet`), so that `‖q(V)‖ ≤ ε` at every
  later middle `V`, instead of Lemma 7A;
* the stage carries the witnesses `x`, `f` of the inverse moments, with `f x = 1`,
  `‖f‖ ≤ 5 - 4 (1/2)^m` and the moment estimate
  `∑_{k<n} ρ_m^(k+1) |f((1 + t)^{-(k+1)} x)| ≤ b_m` with `ρ_m = invRad m = 1 - 1/(4(m+1))` and
  `b_m = invBud m = 4 (1/4)^m` (the draft's (inv-propagate), with the radii and budgets
  re-chosen so that the zones of §7 for `circK` are covered: see `Inversion/Circle.lean`);
* the middle is the correction block of `Inversion/Correction.lean`.

`exists_invStepNumbers` is part 1 of a step (the resolvent bound of the stage, the radius `r`,
the new request and the modified representatives).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- The moment radius `ρ_m = 1 - 1/(4(m+1))` of stage `m`. -/
def invRad (m : ℕ) : ℝ := 1 - 1 / (4 * ((m : ℝ) + 1))

/-- The moment budget `b_m = 4 (1/4)^m` of stage `m`. -/
def invBud (m : ℕ) : ℝ := 4 * (1 / 4) ^ m

theorem invRad_pos (m : ℕ) : 0 < invRad m := by
  have h : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  unfold invRad; linarith

theorem invRad_lt_one (m : ℕ) : invRad m < 1 := by
  unfold invRad; have : 0 < 1 / (4 * ((m : ℝ) + 1)) := by positivity
  linarith

theorem invRad_lt_succ (m : ℕ) : invRad m < invRad (m + 1) := by
  unfold invRad
  have h : 1 / (4 * (((m + 1 : ℕ) : ℝ) + 1)) < 1 / (4 * ((m : ℝ) + 1)) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  linarith

theorem three_quarters_le_invRad (m : ℕ) : 3 / 4 ≤ invRad m := by
  have h : 1 / (4 * ((m : ℝ) + 1)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  unfold invRad; linarith

theorem invBud_pos (m : ℕ) : 0 < invBud m := by unfold invBud; positivity

/-- `JetSmall θ ε g`: `‖g(U)‖ ≤ ε` for every `U` with `‖1 + U‖ ≤ 1 + θ` in a normed algebra. -/
def JetSmall (θ ε : ℝ) (g : ℂ[X]) : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A], ‖(1 : A)‖ ≤ 1 → ∀ U : A,
    ‖1 + U‖ ≤ 1 + θ → ‖aeval U g‖ ≤ ε

theorem JetSmall.mono {θ θ' ε : ℝ} {g : ℂ[X]} (h : JetSmall θ ε g) (hθ : θ' ≤ θ) :
    JetSmall θ' ε g :=
  fun A _ _ h1 U hU => h A h1 U (hU.trans (by linarith))

/-- The state of the recursion of §8 at level `m`. -/
structure InvStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) where
  /-- the number of coordinates of level `m` -/
  d : ℕ
  /-- the nilpotent matrix of level `m` -/
  T : Matrix (Fin d) (Fin d) ℂ
  isNilpotent_T : IsNilpotent T
  norm_T_le : ‖matOp p T‖ ≤ 5 - (1 / 2) ^ m
  /-- `min (1, r i : i < m)` -/
  rmin : ℝ
  rmin_pos : 0 < rmin
  rmin_le_one : rmin ≤ 1
  /-- `min (1, ε n / (6 Mbd n + 1) : n < m)` -/
  etaFac : ℝ
  etaFac_pos : 0 < etaFac
  etaFac_le_one : etaFac ≤ 1
  /-- `max (0, Mbd n : n < m)` -/
  Mmax : ℝ
  Mmax_nonneg : 0 ≤ Mmax
  /-- the request of the earlier steps on all later middle blocks -/
  θreq : ℝ
  θreq_pos : 0 < θreq
  /-- the witnesses -/
  x : FinLp p (Fin d)
  f : FinLp p (Fin d) →L[ℂ] ℂ
  f_x : f x = 1
  norm_f_le : ‖f‖ ≤ 5 - 4 * (1 / 2) ^ m
  mom : ∀ n : ℕ, ∑ k ∈ Finset.range n,
    invRad m ^ (k + 1) * ‖f ((Ring.inverse (1 + matOp p T) ^ (k + 1)) x)‖ ≤ invBud m

/-- Level `0`: one coordinate, `T = 0`, `x = 1`, `f = id`. -/
def InvStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : InvStage p 0 where
  d := 1
  T := 0
  isNilpotent_T := IsNilpotent.zero
  norm_T_le := by rw [matOp_zero, norm_zero]; norm_num
  rmin := 1
  rmin_pos := one_pos
  rmin_le_one := le_rfl
  etaFac := 1
  etaFac_pos := one_pos
  etaFac_le_one := le_rfl
  Mmax := 0
  Mmax_nonneg := le_rfl
  θreq := 1
  θreq_pos := one_pos
  x := WithLp.toLp p (fun _ => 1)
  f := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 ∘L
    (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 1 => ℂ) : FinLp p (Fin 1) →L[ℂ] Fin 1 → ℂ)
  f_x := rfl
  norm_f_le := by
    norm_num
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    exact PiLp.norm_apply_le y 0
  mom n := by
    have hA : Ring.inverse (1 + matOp p (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
      rw [matOp_zero, add_zero, Ring.inverse_one]
    simp only [hA, one_pow, one_apply_eq_self]
    change ∑ k ∈ Finset.range n, invRad 0 ^ (k + 1) * ‖(1 : ℂ)‖ ≤ invBud 0
    simp only [norm_one, mul_one]
    have h0 : invRad 0 = 3 / 4 := by unfold invRad; norm_num
    rw [h0, show invBud 0 = 4 by unfold invBud; norm_num]
    have hgeom := geom_sum_eq (show (3 / 4 : ℝ) ≠ 1 by norm_num) n
    have : ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ (k + 1) =
        3 / 4 * ∑ k ∈ Finset.range n, (3 / 4 : ℝ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hgeom]
    have h34 : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
    have e : (3 / 4 : ℝ) * (((3 / 4) ^ n - 1) / (3 / 4 - 1)) = 3 - 3 * (3 / 4) ^ n := by
      norm_num; ring
    rw [e]; linarith

/-- What step `m` produces from the stage `st`. -/
structure InvStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : InvStage p m) where
  /-- the stage at level `m + 1` -/
  nx : InvStage p (m + 1)
  /-- the children of the coordinates of level `m` -/
  ch : Fin st.d × Fin 2 ↪ Fin nx.d
  /-- the middle action `V m` -/
  V : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)
  θ : ℝ
  ηl : ℝ
  r : ℝ
  B : ℝ
  Mbd : ℝ
  roots : ∃ i, i ∉ Set.range ch
  norm_V_le : ‖V‖ ≤ 5
  inc : ‖matOp p nx.T - (coordStep p hp ch).diag (matOp p st.T) V (matOp p st.T)‖ ≤ θ
  θ_le : θ ≤ (1 / 2) ^ (m + 2) * min st.rmin r
  r_pos : 0 < r
  rmin_eq : nx.rmin = min st.rmin r
  res_t : ∀ w ∈ resolventZone circK m,
    IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
        matOp p st.T)‖ ≤ B
  two_mul_le_B : 2 * ((m : ℝ) + 1) ≤ B
  r_mul_B_lt : r * B < 1
  res_V : ∀ j ≤ m, ∀ w ∈ resolventZone circK j,
    IsUnit (algebraMap ℂ (FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)) w - V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)) w - V)‖ ≤
        2 * ((j : ℝ) + 1)
  eig : ∀ μ ∈ circK, ∃ c : FinLp p (Roots ch), ‖c‖ = 1 ∧ ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
  ηl_nonneg : 0 ≤ ηl
  ηl_le : ηl ≤ (1 / 2) ^ (m + 2) * st.etaFac
  etaFac_le : nx.etaFac ≤ st.etaFac
  etaFac_le_Mbd : nx.etaFac ≤ (1 / 2) ^ m / (6 * Mbd + 1)
  lift : ∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ h : ℂ[X], h.coeff 0 = 0 ∧
    ‖aeval (matOp p nx.T) h -
        (coordStep p hp ch).diag (aeval (matOp p st.T) f) 0 (aeval (matOp p st.T) g)‖ ≤
      ηl * (‖aeval (matOp p st.T) f‖ + ‖aeval (matOp p st.T) g‖)
  Mbd_nonneg : 0 ≤ Mbd
  intro : ∀ b : FinLp p (Fin st.d), ‖b‖ = 1 → ∀ z : FinLp p (Fin nx.d), ∃ f : ℂ[X],
    f.coeff 0 = 0 ∧ ‖aeval (matOp p nx.T) f‖ ≤ Mbd ∧
      ‖aeval (matOp p nx.T) f z - (coordStep p hp ch).target b z‖ ≤ (1 / 2) ^ m / 4 * ‖z‖
  Mmax_le : st.Mmax ≤ nx.Mmax
  Mbd_le_Mmax : Mbd ≤ nx.Mmax
  θreq_le : nx.θreq ≤ st.θreq
  /-- the requests are met by this middle block -/
  poly : ∀ g : ℂ[X], g.coeff 0 = 0 → ∀ ε : ℝ, JetSmall nx.θreq ε g → ‖aeval V g‖ ≤ ε
  /-- modified representatives: they meet the requests of the next stage -/
  mod : ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval (matOp p st.T) f‖ ≤ 3 * st.Mmax →
    ∃ (N : ℕ) (a : Fin N → ℂ) (q : Fin N → ℂ[X]) (ε : ℝ),
      aeval (matOp p st.T) (∑ i, a i • q i) = aeval (matOp p st.T) f ∧
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
      (∑ i, ‖a i‖) * ε ≤ 1 ∧ ∀ i, (q i).coeff 0 = 0 ∧ JetSmall nx.θreq ε (q i)
  /-- the functionals are compatible -/
  f_J : ∀ y, nx.f ((coordStep p hp ch).J y) = st.f y
  /-- the vectors change little -/
  x_sub : ‖nx.x - (coordStep p hp ch).J st.x‖ ≤ 2 * (1 / 2) ^ m

/-- **Part 1 of a step of §8**: the resolvent bound `B m` of the stage, a radius `r` with
`r B < 1`, the new request `θreq'`, and modified representatives (combinations of a jet family)
that meet it and whose Lipschitz constants are small against `r`. -/
theorem exists_invStepNumbers (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (st : InvStage p m) :
    ∃ (B r θreq' : ℝ),
      (∀ w ∈ resolventZone circK m,
        IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
          ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
            matOp p st.T)‖ ≤ B) ∧
      2 * ((m : ℝ) + 1) ≤ B ∧ 0 < r ∧ r * B < 1 ∧ 0 < θreq' ∧ θreq' ≤ st.θreq ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval (matOp p st.T) f‖ ≤ 3 * st.Mmax →
        ∃ (N' : ℕ) (a : Fin N' → ℂ) (q' : Fin N' → ℂ[X]) (ε' : ℝ),
          aeval (matOp p st.T) (∑ i, a i • q' i) = aeval (matOp p st.T) f ∧
          lipConst (∑ i, a i • q' i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
          (∑ i, ‖a i‖) * ε' ≤ 1 ∧ ∀ i, (q' i).coeff 0 = 0 ∧ JetSmall θreq' ε' (q' i) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨n₀, hn₀⟩ := (isNilpotent_matOp_iff p st.T).2 st.isNilpotent_T
  have hhalf : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  have htle : ‖matOp p st.T‖ ≤ 5 := st.norm_T_le.trans (by linarith)
  /- The resolvent bound `B m`. -/
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max (∑ j ∈ Finset.range n₀,
      (5 : ℝ) ^ j * ((m : ℝ) + 1) ^ (j + 1)) (2 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hB2 : 2 * ((m : ℝ) + 1) ≤ B := hBdef ▸ le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB2
  have hres_t : ∀ w ∈ resolventZone circK m,
      IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
        ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
          matOp p st.T)‖ ≤ B := by
    intro w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone zero_mem_circK hw
    obtain ⟨hu, hinv⟩ := isUnit_sub_of_pow_eq_zero hn₀ hw0
    refine ⟨hu, hinv.trans ?_⟩
    rw [hBdef]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_max_left _ _)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htle j)
      (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hwinv _) (by positivity) (by positivity)
  /- The coefficient bound, the jet family and the radius. -/
  obtain ⟨C, hC, hcoef⟩ := exists_coeff_bound (matOp p st.T) hn₀
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = C * (3 * st.Mmax) := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ mul_nonneg hC (by linarith [st.Mmax_nonneg])
  obtain ⟨θj, hθj, q, hqdvd, hq0, hqsmall⟩ := exists_jetFamily n₀ (ε := 1 / (A + 1))
    (by positivity)
  have hqt : ∀ j : Fin n₀, aeval (matOp p st.T) (q j) = matOp p st.T ^ ((j : ℕ) + 1) := by
    intro j
    obtain ⟨g, hg⟩ := hqdvd j
    rw [← sub_eq_zero, ← aeval_X_pow (R := ℂ), ← map_sub, hg, map_mul, map_pow, aeval_X, hn₀,
      zero_mul]
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = ∑ i, lipConst (q i) (5 + 1) := ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := hΛdef ▸ Finset.sum_nonneg fun i _ => lipConst_nonneg _ (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min ((1 / 2) ^ m / 2 / (A * Λ + 1)) (1 / (2 * B)) :=
    ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min (by positivity) (by positivity)
  have hrB : r * B < 1 := by
    have h1 : r ≤ 1 / (2 * B) := hrdef ▸ min_le_right _ _
    calc r * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right h1 hBpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hrlip : ∀ a : Fin n₀ → ℂ, (∑ i, ‖a i‖) ≤ A →
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 := by
    intro a ha
    have h1 : lipConst (∑ i, a i • q i) (5 + 1) ≤ A * Λ := by
      refine (lipConst_sum_smul_le Finset.univ a q (by norm_num)).trans ?_
      calc ∑ i, ‖a i‖ * lipConst (q i) (5 + 1) ≤ ∑ i, ‖a i‖ * Λ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [hΛdef]
            exact Finset.single_le_sum (f := fun j => lipConst (q j) (5 + 1))
              (fun j _ => lipConst_nonneg _ (by norm_num)) (Finset.mem_univ i)
        _ = (∑ i, ‖a i‖) * Λ := by rw [Finset.sum_mul]
        _ ≤ A * Λ := mul_le_mul_of_nonneg_right ha hΛ
    have h2 : r ≤ (1 / 2) ^ m / 2 / (A * Λ + 1) := hrdef ▸ min_le_left _ _
    have hAΛ : 0 ≤ A * Λ := mul_nonneg hA hΛ
    calc lipConst (∑ i, a i • q i) (5 + 1) * r
        ≤ A * Λ * ((1 / 2) ^ m / 2 / (A * Λ + 1)) := mul_le_mul h1 h2 hr.le hAΛ
      _ ≤ (1 / 2) ^ m / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  /- The new request. -/
  refine ⟨B, r, min st.θreq θj, hres_t, hB2, hr, hrB, lt_min st.θreq_pos hθj, min_le_left _ _,
    fun f hf0 hfM => ?_⟩
  obtain ⟨a, ha, haeval⟩ := hcoef f hf0
  have haA : (∑ i, ‖a i‖) ≤ A := ha.trans (hAdef ▸ mul_le_mul_of_nonneg_left hfM hC)
  refine ⟨n₀, a, q, 1 / (A + 1), ?_, hrlip a haA, ?_, fun i => ⟨hq0 i, ?_⟩⟩
  · rw [← haeval, map_sum]
    simp only [map_smul, hqt]
  · calc (∑ i, ‖a i‖) * (1 / (A + 1)) ≤ A * (1 / (A + 1)) :=
          mul_le_mul_of_nonneg_right haA (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · exact fun A' _ _ h1 U hU => hqsmall h1 U (hU.trans (by linarith [min_le_right st.θreq θj])) i

end TransitiveOperators
