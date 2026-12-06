module

public import TransitiveOperators.Spectrum.Middle
public import TransitiveOperators.Spectrum.ModFamily
public import TransitiveOperators.Spectrum.StepLemmas
public import TransitiveOperators.Spectrum.RecordDef
public import TransitiveOperators.Path.PathLemma

/-!
# One step of the recursion of §7

The state of the recursion at level `m` (`Stage p m`) is a nilpotent matrix `T` on `d`
coordinates with `‖T‖ ≤ 5 - (1/2)^m` on `ℓ^p`, together with finitely many numbers summarizing
what the earlier steps require of the later ones:

* `rmin = min (1, r i : i < m)` and `etaFac = min (1, ε n / (6 Mbd n + 1) : n < m)`, which bound
  the increments `θ` and the lift tolerances `η` of the record;
* `Mmax = max (0, Mbd n : n < m)`, which bounds the witnesses that the modified representatives
  of the step must replace;
* the *requests* on all later middle blocks: a radius `ρreq`, an error `ηreq`, and degree and
  coefficient bounds `Dreq`, `Areq` for the polynomial families of the earlier steps. Every later
  path lemma is applied with these parameters, so every member `q` of an earlier family satisfies
  `‖q(V k)‖ ≤ 2 δ + ηreq` at every later middle `V k`.

`exists_stepOut` performs step `m` in the order of the module docstring of `Construction.lean`
and records, in `StepOut`, everything the fields of `SpecRecord` need from this step: the next
stage, the children map `slotCh`, the middle action `V = midStep.diag U 0 U`, and the numbers
`θ (m+1)`, `η (m+1)`, `r m`, `B m`, `Mbd m` with their properties.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- The sum of the moduli of the coefficients of a polynomial. -/
def coeffSum (f : ℂ[X]) : ℝ := ∑ i ∈ f.support, ‖f.coeff i‖

theorem coeffSum_nonneg (f : ℂ[X]) : 0 ≤ coeffSum f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The state of the recursion of §7 at level `m`. -/
structure Stage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) where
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
  /-- the radius requested by the earlier steps for all later middle blocks -/
  ρreq : ℝ
  ρreq_pos : 0 < ρreq
  /-- the error requested by the earlier steps for all later middle blocks -/
  ηreq : ℝ
  ηreq_pos : 0 < ηreq
  /-- a bound for the degrees of the polynomial families of the earlier steps -/
  Dreq : ℕ
  /-- a bound for the coefficient sums of the polynomial families of the earlier steps -/
  Areq : ℝ

/-- Level `0`: one coordinate, `T = 0`, no requests. -/
def Stage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : Stage p 0 where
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
  ρreq := 1
  ρreq_pos := one_pos
  ηreq := 1
  ηreq_pos := one_pos
  Dreq := 0
  Areq := 0

/-- What step `m` produces from the stage `st` at level `m`: the next stage, the children map,
the middle action and the numbers of the record, with their properties. -/
structure StepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (K : Set ℂ) {m : ℕ}
    (st : Stage p m) where
  /-- the stage at level `m + 1` -/
  nx : Stage p (m + 1)
  /-- the children of the coordinates of level `m` -/
  ch : Fin st.d × Fin 2 ↪ Fin nx.d
  /-- the middle action `V m` -/
  V : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)
  /-- the increment `θ (m + 1)` -/
  θ : ℝ
  /-- the lift tolerance `η (m + 1)` -/
  ηl : ℝ
  /-- the radius `r m` -/
  r : ℝ
  /-- the resolvent bound `B m` -/
  B : ℝ
  /-- the witness bound `Mbd m` of the target family introduced at this step -/
  Mbd : ℝ
  roots : ∃ i, i ∉ Set.range ch
  norm_V_le : ‖V‖ ≤ 5
  inc : ‖matOp p nx.T - (coordStep p hp ch).diag (matOp p st.T) V (matOp p st.T)‖ ≤ θ
  θ_le : θ ≤ (1 / 2) ^ (m + 2) * min st.rmin r
  r_pos : 0 < r
  rmin_eq : nx.rmin = min st.rmin r
  res_t : ∀ w ∈ resolventZone K m,
    IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
        matOp p st.T)‖ ≤ B
  two_mul_le_B : 2 * ((m : ℝ) + 1) ≤ B
  r_mul_B_lt : r * B < 1
  res_V : ∀ j ≤ m, ∀ w ∈ resolventZone K j,
    IsUnit (algebraMap ℂ (FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)) w - V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)) w - V)‖ ≤
        2 * ((j : ℝ) + 1)
  eig : ∀ μ ∈ K, ∃ c : FinLp p (Roots ch), ‖c‖ = 1 ∧ ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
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
  ρreq_le : nx.ρreq ≤ st.ρreq
  ηreq_le : nx.ηreq ≤ st.ηreq
  Dreq_le : st.Dreq ≤ nx.Dreq
  Areq_le : st.Areq ≤ nx.Areq
  /-- the requests are met by this middle block -/
  poly : ∀ q : ℂ[X], q.coeff 0 = 0 → q.natDegree < nx.Dreq → coeffSum q ≤ nx.Areq →
    ∀ s : ℝ, (∀ z, Metric.infDist z K ≤ nx.ρreq → ‖q.eval z‖ ≤ s) →
      ‖aeval V q‖ ≤ 2 * s + nx.ηreq
  /-- modified representatives: they meet the requests of the next stage -/
  mod : ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval (matOp p st.T) f‖ ≤ 3 * st.Mmax →
    ∃ (N : ℕ) (a : Fin N → ℂ) (q : Fin N → ℂ[X]) (δ : ℝ),
      aeval (matOp p st.T) (∑ i, a i • q i) = aeval (matOp p st.T) f ∧
      lipConst (∑ i, a i • q i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
      (∑ i, ‖a i‖) * (2 * δ + nx.ηreq) ≤ 1 ∧
      ∀ i, (q i).coeff 0 = 0 ∧ (q i).natDegree < nx.Dreq ∧ coeffSum (q i) ≤ nx.Areq ∧
        ∀ z, Metric.infDist z K ≤ nx.ρreq → ‖(q i).eval z‖ ≤ δ

/-- Points of the zones are away from `0`, since `0 ∈ K`. -/
theorem ne_zero_and_norm_inv_le_of_mem_resolventZone {K : Set ℂ} (h0 : (0 : ℂ) ∈ K) {j : ℕ}
    {w : ℂ} (hw : w ∈ resolventZone K j) : w ≠ 0 ∧ ‖w‖⁻¹ ≤ (j : ℝ) + 1 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle : 1 / ((j : ℝ) + 1) ≤ ‖w‖ := by
    refine hw.2.trans ?_
    have := Metric.infDist_le_dist_of_mem (x := w) h0
    rwa [dist_zero_right] at this
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hle
  refine ⟨norm_pos_iff.1 hpos, ?_⟩
  calc ‖w‖⁻¹ ≤ (1 / ((j : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) hle
    _ = (j : ℝ) + 1 := by rw [one_div, inv_inv]

theorem norm_le_two_of_mem {K : Set ℂ} (hK1 : K ⊆ Metric.closedBall (-1) 1) {z : ℂ}
    (hz : z ∈ K) : ‖z‖ ≤ 2 := by
  have h := hK1 hz
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at h
  calc ‖z‖ = ‖(z + 1) - 1‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

/-- **Part 1 of a step of §7**: the resolvent bound `B m` of the stage, a radius `r ≤ rcap` with
`r B < 1`, the requests of the next stage, and modified representatives that meet them and whose
Lipschitz constants are small against `r`. Shared by `exists_stepOut` and the power steps of
§10 (`Hypercyclic/Step.lean`), which cap the radius by a request of the previous step. -/
theorem exists_stepNumbers (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : Set ℂ} (hK : IsCompact K)
    (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) {m : ℕ} (st : Stage p m) {rcap : ℝ}
    (hrcap : 0 < rcap) :
    ∃ (B r ρreq' ηreq' : ℝ) (Dreq' : ℕ) (Areq' : ℝ),
      (∀ w ∈ resolventZone K m,
        IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
          ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
            matOp p st.T)‖ ≤ B) ∧
      2 * ((m : ℝ) + 1) ≤ B ∧ 0 < r ∧ r ≤ rcap ∧ r * B < 1 ∧
      0 < ρreq' ∧ ρreq' ≤ st.ρreq ∧ 0 < ηreq' ∧ ηreq' ≤ st.ηreq ∧
      st.Dreq ≤ Dreq' ∧ st.Areq ≤ Areq' ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval (matOp p st.T) f‖ ≤ 3 * st.Mmax →
        ∃ (N' : ℕ) (a : Fin N' → ℂ) (q' : Fin N' → ℂ[X]) (δ' : ℝ),
          aeval (matOp p st.T) (∑ i, a i • q' i) = aeval (matOp p st.T) f ∧
          lipConst (∑ i, a i • q' i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
          (∑ i, ‖a i‖) * (2 * δ' + ηreq') ≤ 1 ∧
          ∀ i, (q' i).coeff 0 = 0 ∧ (q' i).natDegree < Dreq' ∧ coeffSum (q' i) ≤ Areq' ∧
            ∀ z, Metric.infDist z K ≤ ρreq' → ‖(q' i).eval z‖ ≤ δ' := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  -- the operator of level `m`
  obtain ⟨n₀, hn₀⟩ := (isNilpotent_matOp_iff p st.T).2 st.isNilpotent_T
  have htle : ‖matOp p st.T‖ ≤ 5 := st.norm_T_le.trans (by linarith)
  /- 1. The resolvent bound `B m`, the modified representatives and the radius `r m`. -/
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max (∑ j ∈ Finset.range n₀,
      (5 : ℝ) ^ j * ((m : ℝ) + 1) ^ (j + 1)) (2 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hB2 : 2 * ((m : ℝ) + 1) ≤ B := hBdef ▸ le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB2
  have hres_t : ∀ w ∈ resolventZone K m,
      IsUnit (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w - matOp p st.T) ∧
        ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin st.d) →L[ℂ] FinLp p (Fin st.d)) w -
          matOp p st.T)‖ ≤ B := by
    intro w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone h0 hw
    obtain ⟨hu, hinv⟩ := isUnit_sub_of_pow_eq_zero hn₀ hw0
    refine ⟨hu, hinv.trans ?_⟩
    rw [hBdef]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_max_left _ _)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htle j)
      (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hwinv _) (by positivity) (by positivity)
  obtain ⟨N, C, hC, hfam⟩ := exists_modFamily_uniform hK h0 hK1 (matOp p st.T) ⟨n₀, hn₀⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = C * (3 * st.Mmax) := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ mul_nonneg hC (by linarith [st.Mmax_nonneg])
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (4 * (A + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ by positivity
  obtain ⟨ρ', q, hρ', hq0, hqK, hrep⟩ := hfam δ hδ
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = ∑ i, lipConst (q i) (5 + 1) := ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := hΛdef ▸ Finset.sum_nonneg fun i _ => lipConst_nonneg _ (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ,
      r = min (min ((1 / 2) ^ m / 2 / (A * Λ + 1)) (1 / (2 * B))) rcap := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min (lt_min (by positivity) (by positivity)) hrcap
  have hrcap' : r ≤ rcap := hrdef ▸ min_le_right _ _
  have hrB : r * B < 1 := by
    have h1 : r ≤ 1 / (2 * B) := hrdef ▸ (min_le_left _ _).trans (min_le_right _ _)
    calc r * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right h1 hBpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hrlip : ∀ a : Fin N → ℂ, (∑ i, ‖a i‖) ≤ A →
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
    have h2 : r ≤ (1 / 2) ^ m / 2 / (A * Λ + 1) :=
      hrdef ▸ (min_le_left _ _).trans (min_le_left _ _)
    have hAΛ : 0 ≤ A * Λ := mul_nonneg hA hΛ
    calc lipConst (∑ i, a i • q i) (5 + 1) * r
        ≤ A * Λ * ((1 / 2) ^ m / 2 / (A * Λ + 1)) := mul_le_mul h1 h2 hr.le hAΛ
      _ ≤ (1 / 2) ^ m / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  /- 2. The requests including the new family. -/
  obtain ⟨ρreq', hρreq'def⟩ : ∃ x : ℝ, x = min st.ρreq ρ' := ⟨_, rfl⟩
  obtain ⟨ηreq', hηreq'def⟩ : ∃ x : ℝ, x = min st.ηreq (1 / (2 * (A + 1))) := ⟨_, rfl⟩
  obtain ⟨Dreq', hDreq'def⟩ : ∃ x : ℕ, x = max st.Dreq (∑ i, ((q i).natDegree + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨Areq', hAreq'def⟩ : ∃ x : ℝ, x = max st.Areq (∑ i, coeffSum (q i)) := ⟨_, rfl⟩
  have hρreq' : 0 < ρreq' := hρreq'def ▸ lt_min st.ρreq_pos hρ'
  have hηreq' : 0 < ηreq' := hηreq'def ▸ lt_min st.ηreq_pos (by positivity)
  have hmod : ∀ f : ℂ[X], f.coeff 0 = 0 → ‖aeval (matOp p st.T) f‖ ≤ 3 * st.Mmax →
      ∃ (N' : ℕ) (a : Fin N' → ℂ) (q' : Fin N' → ℂ[X]) (δ' : ℝ),
        aeval (matOp p st.T) (∑ i, a i • q' i) = aeval (matOp p st.T) f ∧
        lipConst (∑ i, a i • q' i) (5 + 1) * r ≤ (1 / 2) ^ m / 2 ∧
        (∑ i, ‖a i‖) * (2 * δ' + ηreq') ≤ 1 ∧
        ∀ i, (q' i).coeff 0 = 0 ∧ (q' i).natDegree < Dreq' ∧ coeffSum (q' i) ≤ Areq' ∧
          ∀ z, Metric.infDist z K ≤ ρreq' → ‖(q' i).eval z‖ ≤ δ' := by
    intro f hf0 hfM
    obtain ⟨a, ha, haeval⟩ := hrep f hf0
    have haA : (∑ i, ‖a i‖) ≤ A := ha.trans (hAdef ▸ mul_le_mul_of_nonneg_left hfM hC)
    refine ⟨N, a, q, δ, haeval, hrlip a haA, ?_, fun i => ⟨hq0 i, ?_, ?_,
      fun z hz => hqK i z (hz.trans (hρreq'def ▸ min_le_right _ _))⟩⟩
    · have hη' : ηreq' ≤ 1 / (2 * (A + 1)) := hηreq'def ▸ min_le_right _ _
      calc (∑ i, ‖a i‖) * (2 * δ + ηreq') ≤ A * (2 * δ + ηreq') :=
            mul_le_mul_of_nonneg_right haA (by positivity)
        _ ≤ A * (2 * δ + 1 / (2 * (A + 1))) := by gcongr
        _ = A / (A + 1) := by rw [hδdef]; field_simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    · have h1 : (q i).natDegree + 1 ≤ ∑ j, ((q j).natDegree + 1) :=
        Finset.single_le_sum (f := fun j => (q j).natDegree + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [hDreq'def]
      exact lt_of_lt_of_le (Nat.lt_of_succ_le h1) (le_max_right _ _)
    · rw [hAreq'def]
      exact (Finset.single_le_sum (f := fun j => coeffSum (q j))
        (fun j _ => coeffSum_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hρreq_le : ρreq' ≤ st.ρreq := hρreq'def ▸ min_le_left _ _
  have hηreq_le : ηreq' ≤ st.ηreq := hηreq'def ▸ min_le_left _ _
  have hDreq_le : st.Dreq ≤ Dreq' := hDreq'def ▸ le_max_left _ _
  have hAreq_le : st.Areq ≤ Areq' := hAreq'def ▸ le_max_left _ _
  exact ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hrcap', hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩

/-- **One step of the recursion of §7.** -/
theorem exists_stepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected K) (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) {m : ℕ}
    (st : Stage p m) : Nonempty (StepOut p hp K st) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have hinv1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm1]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  /- 1. The resolvent bound `B m`, the radius `r m`, the requests including the new family
  and the modified representatives (`exists_stepNumbers`). -/
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, -, hrB, hρreq', hρreq_le, hηreq',
    hηreq_le, hDreq_le, hAreq_le, hmod⟩ := exists_stepNumbers p hK h0 hK1 st one_pos
  /- 2. The middle block. -/
  obtain ⟨ρP, hρPdef⟩ : ∃ x : ℝ, x = min ρreq' (1 / ((m : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨ηP, hηPdef⟩ : ∃ x : ℝ, x = min ηreq' (1 / (8 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hρP : 0 < ρP := hρPdef ▸ lt_min hρreq' (by positivity)
  have hηP : 0 < ηP := hηPdef ▸ lt_min hηreq' (by positivity)
  have hρP_le : ρP ≤ ρreq' := hρPdef ▸ min_le_left _ _
  have hρP_le' : ρP ≤ 1 / ((m : ℝ) + 1) := hρPdef ▸ min_le_right _ _
  have hηP_le : ηP ≤ ηreq' := hηPdef ▸ min_le_left _ _
  have hηP_le' : ηP ≤ 1 / (8 * ((m : ℝ) + 1)) := hηPdef ▸ min_le_right _ _
  have hηP_le'' : ηP ≤ 1 / ((m : ℝ) + 1) :=
    hηP_le'.trans (one_div_le_one_div_of_le hm1 (by linarith))
  obtain ⟨L, U, hL, hUnil, hUnorm, hUeig, hUpoly, hUres⟩ :=
    exists_pathNilpotent hK hKc h0 p (κ := 1 / ((m : ℝ) + 1)) (by positivity) hρP hηP Dreq'
      Areq' (2 * st.d + 1)
  obtain ⟨Um, rfl⟩ := (matOp_bijective p).2 U
  have hUm : IsNilpotent Um := (isNilpotent_matOp_iff p Um).1 hUnil
  have h2d : 2 * st.d ≤ L := by omega
  have hUle : ‖matOp p Um‖ ≤ 4 := by
    refine (hUnorm 2 fun z hz => norm_le_two_of_mem hK1 hz).trans ?_
    have : ηP ≤ 1 := hηP_le''.trans hinv1
    linarith
  -- the middle action
  set V := (midStep p hp h2d).diag (matOp p Um) 0 (matOp p Um) with hVdef
  have hVle : ‖V‖ ≤ 4 := ((midStep p hp h2d).norm_diag_zero_le _).trans hUle
  have hres_V : ∀ j ≤ m, ∀ w ∈ resolventZone K j,
      IsUnit (algebraMap ℂ (FinLp p (Roots (slotCh h2d)) →L[ℂ] FinLp p (Roots (slotCh h2d))) w -
        V) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Roots (slotCh h2d)) →L[ℂ]
        FinLp p (Roots (slotCh h2d))) w - V)‖ ≤ 2 * ((j : ℝ) + 1) := by
    intro j hj w hw
    obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone h0 hw
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hjm : 1 / ((m : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hj1 (by exact_mod_cast Nat.add_le_add_right hj 1)
    have h4 : 4 * ηP < 1 / ((j : ℝ) + 1) := by
      have h' : 4 * (1 / (8 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) / 2 := by
        field_simp; ring
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨hu, hinv⟩ := hUres (1 / ((j : ℝ) + 1)) w (hρP_le'.trans hjm) h4 hw.2
    obtain ⟨hV1, hV2⟩ :=
      (midStep p hp h2d).isUnit_algebraMap_sub_diag_zero (matOp p Um) hw0 hu
    refine ⟨hV1, hV2.trans (max_le ?_ (by linarith))⟩
    calc _ ≤ 2 / (1 / ((j : ℝ) + 1)) := hinv
      _ = 2 * ((j : ℝ) + 1) := by field_simp
  have heig : ∀ μ ∈ K, ∃ c : FinLp p (Roots (slotCh h2d)), ‖c‖ = 1 ∧
      ‖V c - μ • c‖ ≤ 2 / ((m : ℝ) + 1) := by
    intro μ hμ
    obtain ⟨e, he, hUe⟩ := hUeig μ hμ
    refine (midStep p hp h2d).exists_norm_diag_zero_sub_smul_le (matOp p Um) he (hUe.trans ?_)
    calc 1 / ((m : ℝ) + 1) + ηP ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by linarith
      _ = 2 / ((m : ℝ) + 1) := by ring
  have hpoly : ∀ f : ℂ[X], f.coeff 0 = 0 → f.natDegree < Dreq' → coeffSum f ≤ Areq' →
      ∀ s : ℝ, (∀ z, Metric.infDist z K ≤ ρreq' → ‖f.eval z‖ ≤ s) →
        ‖aeval V f‖ ≤ 2 * s + ηreq' := by
    intro f hf0 hfd hfA s hs
    refine ((midStep p hp h2d).norm_aeval_diag_zero_le _ hf0).trans ?_
    refine (hUpoly f hfd hfA s fun z hz => hs z (hz.trans hρP_le)).trans ?_
    linarith
  /- 3. The coupling (Lemma 2A). -/
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  obtain ⟨ηl, hηldef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * st.etaFac := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hηl : 0 < ηl := hηldef ▸ mul_pos (by positivity) st.etaFac_pos
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨S, hScyc, hSinc, hSlift, hSreach⟩ :=
    lemma2A_op p h2d st.T st.isNilpotent_T Um Um hUm hUm hθ hηl
  have hdiag := diag_matOp_slotBlocks p hp h2d st.T Um
  have hSB : ‖matOp p (slotBlocks h2d st.T Um Um)‖ ≤ 5 - (1 / 2) ^ m := by
    rw [← norm_matOp_reindex p finProdFinEquiv, ← hdiag]
    refine ((coordStep p hp (slotCh h2d)).norm_diag_le _ _ _).trans
      (max_le st.norm_T_le (max_le (hVle.trans ?_) st.norm_T_le))
    linarith
  have hT'le : ‖matOp p (reindex finProdFinEquiv finProdFinEquiv S)‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    rw [norm_matOp_reindex, hpow1]
    have h1 := norm_sub_norm_le (matOp p S) (matOp p (slotBlocks h2d st.T Um Um))
    linarith
  have hinc : ‖matOp p (reindex finProdFinEquiv finProdFinEquiv S) -
      (coordStep p hp (slotCh h2d)).diag (matOp p st.T) V (matOp p st.T)‖ ≤ θ := by
    rw [hdiag, ← matOp_sub, ← reindex_sub, norm_matOp_reindex, matOp_sub]
    exact hSinc
  have hlift : ∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
      ‖aeval (matOp p (reindex finProdFinEquiv finProdFinEquiv S)) k -
        (coordStep p hp (slotCh h2d)).diag (aeval (matOp p st.T) f) 0
          (aeval (matOp p st.T) g)‖ ≤
        ηl * (‖aeval (matOp p st.T) f‖ + ‖aeval (matOp p st.T) g‖) := by
    intro f g hf hg
    obtain ⟨k, hk0, hk⟩ := hSlift f g hf hg
    refine ⟨k, hk0, ?_⟩
    simp only [aeval_matOp]
    rw [aeval_reindex, diag_matOp_zero, ← matOp_sub, ← reindex_sub, norm_matOp_reindex,
      matOp_sub]
    exact hk
  /- 4. The new target family. -/
  obtain ⟨Mbd, hMbd, hintro⟩ := (coordStep p hp (slotCh h2d)).exists_intro_bound
    (matOp p (reindex finProdFinEquiv finProdFinEquiv S)) (reach_slotCh p hp h2d hSreach)
    (ε := (1 / 2) ^ m / 4) (by positivity)
  let nx : Stage p (m + 1) :=
    { d := 4 * L
      T := reindex finProdFinEquiv finProdFinEquiv S
      isNilpotent_T := isNilpotent_reindex finProdFinEquiv hScyc.1
      norm_T_le := hT'le
      rmin := min st.rmin r
      rmin_pos := lt_min st.rmin_pos hr
      rmin_le_one := (min_le_left _ _).trans st.rmin_le_one
      etaFac := min st.etaFac ((1 / 2) ^ m / (6 * Mbd + 1))
      etaFac_pos := lt_min st.etaFac_pos (div_pos hhalf (by linarith))
      etaFac_le_one := (min_le_left _ _).trans st.etaFac_le_one
      Mmax := max st.Mmax Mbd
      Mmax_nonneg := le_max_of_le_left st.Mmax_nonneg
      ρreq := ρreq'
      ρreq_pos := hρreq'
      ηreq := ηreq'
      ηreq_pos := hηreq'
      Dreq := Dreq'
      Areq := Areq' }
  exact ⟨{
    nx := nx
    ch := slotCh h2d
    V := V
    θ := θ
    ηl := ηl
    r := r
    B := B
    Mbd := Mbd
    roots := exists_notMem_range_slotCh h2d (by omega)
    norm_V_le := hVle.trans (by norm_num)
    inc := hinc
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := hres_V
    eig := heig
    ηl_nonneg := hηl.le
    ηl_le := hηldef.le
    etaFac_le := min_le_left _ _
    etaFac_le_Mbd := min_le_right _ _
    lift := hlift
    Mbd_nonneg := hMbd
    intro := hintro
    Mmax_le := le_max_left _ _
    Mbd_le_Mmax := le_max_right _ _
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := hpoly
    mod := hmod }⟩

end TransitiveOperators
