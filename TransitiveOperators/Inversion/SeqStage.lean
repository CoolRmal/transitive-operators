module

public import TransitiveOperators.SeqSpace.ConstructionStep
public import TransitiveOperators.Inversion.Stage
public import TransitiveOperators.Inversion.SeqAux

/-!
# The stages of the §8 recursion on sequence-space towers

As on `L^p` towers (`Inversion/Stage.lean`), the stages of §8 are the stages of the
sequence-space recursion of §7 (`SeqStage`) for `K = circK` with one request `θreq` on all later
middles instead of `ρreq`, `ηreq`, `Dreq`, `Areq` (these fields of `SeqStage` are carried along
unused), and the witnesses `x`, `f` with the moment estimate at radius `invRad m` and budget
`invBud m`. `exists_jetReps` provides the modified representatives from the jet families.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The state of the §8 recursion on sequence-space towers at level `m`. -/
structure InvSeqStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) extends SeqStage p m where
  /-- the request of the earlier steps on all later middle blocks -/
  θreq : ℝ
  θreq_pos : 0 < θreq
  /-- the witnesses -/
  x : FinLp p (Fin d)
  f : FinLp p (Fin d) →L[ℂ] ℂ
  f_x : f x = 1
  norm_f_le : ‖f‖ ≤ 5 - 4 * (1 / 2) ^ m
  mom : ∀ n : ℕ, ∑ k ∈ Finset.range n,
    invRad m ^ (k + 1) * ‖f ((Ring.inverse (1 + T) ^ (k + 1)) x)‖ ≤ invBud m

/-- One term of the moment sum of a stage. -/
theorem norm_mom_le_of_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (T : E →L[ℂ] E) (x : E) (f : E →L[ℂ] ℂ)
    (hmom : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      invRad m ^ (k + 1) * ‖f ((Ring.inverse (1 + T) ^ (k + 1)) x)‖ ≤ invBud m) (k : ℕ) :
    ‖f ((Ring.inverse (1 + T) ^ (k + 1)) x)‖ ≤ 2 ^ (k + 1) * 4 * (1 / 4) ^ m := by
  set y := ‖f ((Ring.inverse (1 + T) ^ (k + 1)) x)‖
  have hy : 0 ≤ y := norm_nonneg _
  have h1 : invRad m ^ (k + 1) * y ≤ invBud m := by
    refine le_trans ?_ (hmom (k + 1))
    exact Finset.single_le_sum (f := fun j => invRad m ^ (j + 1) *
      ‖f ((Ring.inverse (1 + T) ^ (j + 1)) x)‖)
      (fun j _ => mul_nonneg (pow_nonneg (invRad_pos m).le _) (norm_nonneg _))
      (Finset.self_mem_range_succ k)
  have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ invRad m ^ (k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [three_quarters_le_invRad m]) _
  have h3 : (1 / 2 : ℝ) ^ (k + 1) * y ≤ invBud m :=
    (mul_le_mul_of_nonneg_right h2 hy).trans h1
  have h4 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  unfold invBud at h3
  calc y = 2 ^ (k + 1) * ((1 / 2) ^ (k + 1) * y) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ 2 ^ (k + 1) * (4 * (1 / 4) ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The moment sum of a one-dimensional stage with `T = 0`, `f x = 1`. -/
theorem mom_zero_of_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E)
    (f : E →L[ℂ] ℂ) (hfx : f x = 1) (n : ℕ) :
    ∑ k ∈ Finset.range n,
      invRad 0 ^ (k + 1) * ‖f ((Ring.inverse (1 + (0 : E →L[ℂ] E)) ^ (k + 1)) x)‖ ≤
        invBud 0 := by
  simp only [add_zero, Ring.inverse_one, one_pow, one_apply_eq_self, hfx, norm_one, mul_one]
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

/-- Level `0`. -/
def InvSeqStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : InvSeqStage p 0 where
  toSeqStage := SeqStage.zero p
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
    exact PiLp.norm_apply_le y ⟨0, Nat.one_pos⟩
  mom := mom_zero_of_one _ _ rfl

/-- What step `m` of §8 produces on sequence-space towers. -/
structure InvSeqStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) {m : ℕ}
    (st : InvSeqStage p m) where
  nx : InvSeqStage p (m + 1)
  k : ℕ
  S : SeqStep p (α m) (ω m) (FinLp p (Fin st.d)) (FinLp p (Fin k)) (FinLp p (Fin nx.d))
    (fun z => ‖st.G z‖) (fun z => ‖nx.G z‖)
  S_J : ∀ x, S.Jlin x = zeroExt p x
  d_lt : st.d < nx.d
  V : FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)
  θ : ℝ
  r : ℝ
  B : ℝ
  norm_V_le : ‖V‖ ≤ 5
  inc : ‖nx.T - S.diag st.T V st.T‖ ≤ θ
  inc_ny : ∀ z, ‖nx.G ((nx.T - S.diag st.T V st.T) z)‖ ≤ θ * ‖nx.G z‖
  θ_le : θ ≤ (1 / 2) ^ (m + 2) * min st.rmin r
  r_pos : 0 < r
  rmin_eq : nx.rmin = min st.rmin r
  res_t : ∀ w ∈ resolventZone circK m,
    IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T)‖ ≤ B ∧
      ∀ z, ‖st.G (Ring.inverse
        (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - st.T) z)‖ ≤
        B * ‖st.G z‖
  two_mul_le_B : 2 * ((m : ℝ) + 1) ≤ B
  r_mul_B_lt : r * B < 1
  res_V : ∀ j ≤ m, ∀ w ∈ resolventZone circK j,
    IsUnit (algebraMap ℂ (FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)) w - V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin k) →L[ℂ] FinLp p (Fin k)) w - V)‖ ≤
        2 * ((j : ℝ) + 1)
  eig : ∀ μ ∈ circK, ∃ c : FinLp p (Fin k), ‖c‖ = 1 ∧ ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
  dense_succ : ∀ n i, nx.dense n.castSucc i = S.Jlin (st.dense n i)
  tgt_succ : ∀ N, nx.tgt N.castSucc = S.Jlin (st.tgt N)
  rd_succ : ∀ N z, nx.rd N.castSucc z = st.rd N (S.lst z)
  approx : ∀ N (z : FinLp p (Fin nx.d)), ‖z‖ ≤ (m : ℝ) + 2 →
    ‖nx.P N.castSucc z z - S.dmap (fun y => st.P N y y) z -
        stepH α st.toSeqStage S N z‖ ≤ (1 / 2) ^ (m + 1)
  diff : ∀ N (z z' : FinLp p (Fin nx.d)),
    ‖nx.G (nx.P N.castSucc z z - nx.P N.castSucc z' z')‖ ≤
      ‖nx.G (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
        ‖nx.G (stepH α st.toSeqStage S N z - stepH α st.toSeqStage S N z')‖ +
          (1 / 2) ^ (m + 1) * ‖nx.G (z - z')‖
  Pbd_le : ∀ N : Fin (m + 1), 2 * (N : ℕ) < m → nx.Pbd N.castSucc ≤ st.Pbd N + (1 / 2) ^ (m + 1)
  θreq_le : nx.θreq ≤ st.θreq
  /-- the requests are met by this middle block -/
  poly : ∀ g : ℂ[X], g.coeff 0 = 0 → ∀ ε : ℝ, JetSmall nx.θreq ε g → ‖aeval V g‖ ≤ ε
  /-- modified representatives of the multipliers on the test ball of level `m` -/
  mod : ∀ N (z : FinLp p (Fin st.d)), ‖z‖ ≤ (m : ℝ) + 1 →
    ∃ (n : ℕ) (a : Fin n → ℂ) (q : Fin n → ℂ[X]) (ε : ℝ),
      aeval st.T (∑ i, a i • q i) = st.P N z ∧
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
      (∑ i, ‖a i‖) * ε ≤ 1 ∧ ∀ i, (q i).coeff 0 = 0 ∧ JetSmall nx.θreq ε (q i)
  /-- the functionals are compatible -/
  f_J : ∀ y, nx.f (S.Jlin y) = st.f y
  /-- the vectors change little -/
  x_sub : ‖nx.x - S.Jlin st.x‖ ≤ 2 * (1 / 2) ^ m

/-- **Modified representatives from the jet families** (for a nilpotent operator on a
finite-dimensional space): below every request `θ₀` there is a request `θreq'`, and below every
cap a radius `r`, such that every `f(T)` with `f(0) = 0` and `‖f(T)‖ ≤ P` is a combination
`∑ a_i q_i(T)` of polynomials with `JetSmall θreq' ε q_i`, `∑ |a_i| ε ≤ 1`, and Lipschitz
constant small against `r`. -/
theorem exists_jetReps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (hT : IsNilpotent T) {P : ℝ} (hP : 0 ≤ P)
    {θ₀ γ rcap : ℝ} (hθ₀ : 0 < θ₀) (hγ : 0 < γ) (hrcap : 0 < rcap) :
    ∃ r θreq' : ℝ, 0 < r ∧ r ≤ rcap ∧ 0 < θreq' ∧ θreq' ≤ θ₀ ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval T f‖ ≤ P →
        ∃ (N : ℕ) (a : Fin N → ℂ) (q : Fin N → ℂ[X]) (ε : ℝ),
          aeval T (∑ i, a i • q i) = aeval T f ∧
          lipConst (∑ i, a i • q i) (5 + 1) * r ≤ γ ∧
          (∑ i, ‖a i‖) * ε ≤ 1 ∧ ∀ i, (q i).coeff 0 = 0 ∧ JetSmall θreq' ε (q i) := by
  obtain ⟨n₀, hn₀⟩ := hT
  obtain ⟨C, hC, hcoef⟩ := exists_coeff_bound T hn₀
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = C * P := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ mul_nonneg hC hP
  obtain ⟨θj, hθj, q, hqdvd, hq0, hqsmall⟩ := exists_jetFamily n₀ (ε := 1 / (A + 1))
    (by positivity)
  have hqt : ∀ j : Fin n₀, aeval T (q j) = T ^ ((j : ℕ) + 1) := by
    intro j
    obtain ⟨g, hg⟩ := hqdvd j
    rw [← sub_eq_zero, ← aeval_X_pow (R := ℂ), ← map_sub, hg, map_mul, map_pow, aeval_X, hn₀,
      zero_mul]
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = ∑ i, lipConst (q i) (5 + 1) := ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := hΛdef ▸ Finset.sum_nonneg fun i _ => lipConst_nonneg _ (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (γ / (A * Λ + 1)) rcap := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min (by positivity) hrcap
  have hrlip : ∀ a : Fin n₀ → ℂ, (∑ i, ‖a i‖) ≤ A →
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ γ := by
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
    have h2 : r ≤ γ / (A * Λ + 1) := hrdef ▸ min_le_left _ _
    have hAΛ : 0 ≤ A * Λ := mul_nonneg hA hΛ
    calc lipConst (∑ i, a i • q i) (5 + 1) * r
        ≤ A * Λ * (γ / (A * Λ + 1)) := mul_le_mul h1 h2 hr.le hAΛ
      _ ≤ γ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  refine ⟨r, min θ₀ θj, hr, hrdef ▸ min_le_right _ _, lt_min hθ₀ hθj, min_le_left _ _,
    fun f hf0 hfP => ?_⟩
  obtain ⟨a, ha, haeval⟩ := hcoef f hf0
  have haA : (∑ i, ‖a i‖) ≤ A := ha.trans (hAdef ▸ mul_le_mul_of_nonneg_left hfP hC)
  refine ⟨n₀, a, q, 1 / (A + 1), ?_, hrlip a haA, ?_, fun i => ⟨hq0 i, ?_⟩⟩
  · rw [← haeval, map_sum]
    simp only [map_smul, hqt]
  · calc (∑ i, ‖a i‖) * (1 / (A + 1)) ≤ A * (1 / (A + 1)) :=
          mul_le_mul_of_nonneg_right haA (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · exact fun A' _ _ h1 U hU => hqsmall h1 U (hU.trans (by linarith [min_le_right θ₀ θj])) i

end TransitiveOperators
