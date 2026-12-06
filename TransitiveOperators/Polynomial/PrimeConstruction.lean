module

public import TransitiveOperators.Polynomial.DecRecursion
public import TransitiveOperators.Polynomial.PolyRecord
public import TransitiveOperators.Polynomial.PrimeStep

/-!
# The prime construction (§12, Theorem `prime`)

Section 12 of the manuscript ("Increasing the grading order", "Scheduling positive
requirements", "Preserving the exclusions"). The recursion of §7 for `K = {0}` and `p = 2`
(`DecRun`), one round per ordinary step (`exists_prStep`):

* the grading order of level `m` is `gradOrd P m = ∏_{ℓ ∈ P, ℓ ≤ m} ℓ`;
* round `m` serves the family `schedFam P m`: the stratum `stratum I M` for the pair
  `(I, M) = schedPair m` if `I` is an admissible support (`0 ∉ I` and every `ℓ ∈ P` misses some
  `i ∈ I`), and `∅` otherwise; every pair is scheduled infinitely often (`exists_schedPair_ge`);
* the decoration of level `m + 1` records the recovery estimates of round `m` with error
  `(1/2) ^ m` and one Lipschitz bound `Λrec`, and step `m + 1` chooses its radius with
  `r · Λrec ≤ (1/2) ^ (m + 1)`.

The record with these data is `PolyData` (`PolyRecord.lean`): the twists are the powers
`G ^ (gradOrd P m / ℓ)` from level `ℓ` on (`prTwist`), and the recovery estimates of `PolyData`
come from the normalization of an admissible polynomial into a stratum
(`exists_stratum_of_admissible`) and the schedule.

The only leaf here is `exists_stratum_of_admissible` [easy-medium, ~120 lines].
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

namespace PrimeConstruction

variable (P : Set ℕ)

/-- The members of `P` up to `m`. -/
def primesUpTo (m : ℕ) : Finset ℕ :=
  haveI := Classical.decPred (· ∈ P)
  (Finset.range (m + 1)).filter (· ∈ P)

theorem mem_primesUpTo {m ℓ : ℕ} : ℓ ∈ primesUpTo P m ↔ ℓ ≤ m ∧ ℓ ∈ P := by
  simp [primesUpTo]

/-- The grading order of level `m`. -/
def gradOrd (m : ℕ) : ℕ := ∏ ℓ ∈ primesUpTo P m, ℓ

variable {P}

theorem gradOrd_pos (hP : ∀ ℓ ∈ P, ℓ.Prime) (m : ℕ) : 0 < gradOrd P m :=
  Finset.prod_pos fun ℓ hℓ => (hP ℓ ((mem_primesUpTo P).1 hℓ).2).pos

theorem gradOrd_dvd_succ (m : ℕ) : gradOrd P m ∣ gradOrd P (m + 1) :=
  Finset.prod_dvd_prod_of_subset _ _ _ fun ℓ hℓ => by
    rw [mem_primesUpTo] at hℓ ⊢
    exact ⟨hℓ.1.trans (Nat.le_succ m), hℓ.2⟩

theorem dvd_gradOrd {ℓ m : ℕ} (hℓ : ℓ ∈ P) (hm : ℓ ≤ m) : ℓ ∣ gradOrd P m :=
  Finset.dvd_prod_of_mem _ ((mem_primesUpTo P).2 ⟨hm, hℓ⟩)

theorem gradOrd_div_mul (hP : ∀ ℓ ∈ P, ℓ.Prime) {ℓ m : ℕ} (hℓ : ℓ ∈ P) (hm : ℓ ≤ m) :
    gradOrd P (m + 1) / gradOrd P m * (gradOrd P m / ℓ) = gradOrd P (m + 1) / ℓ := by
  obtain ⟨a, ha⟩ := gradOrd_dvd_succ (P := P) m
  obtain ⟨b, hb⟩ := dvd_gradOrd hℓ hm
  have hq := gradOrd_pos hP m
  have hℓ0 := (hP ℓ hℓ).pos
  rw [ha, Nat.mul_div_cancel_left a hq, hb, Nat.mul_div_cancel_left b hℓ0, mul_assoc,
    Nat.mul_div_cancel_left _ hℓ0, mul_comm]

/-- An admissible support: no constant term, and every `ℓ ∈ P` misses some exponent. -/
def AdmSupport (P : Set ℕ) (I : Finset ℕ) : Prop :=
  0 ∉ I ∧ ∀ ℓ ∈ P, ∃ i ∈ I, ¬ ℓ ∣ i

/-- The grading orders are prime to the exponents of an admissible support. -/
theorem coprime_gradOrd (hP : ∀ ℓ ∈ P, ℓ.Prime) {I : Finset ℕ} (hI : AdmSupport P I) (m : ℕ) :
    Nat.Coprime (gradOrd P m) (I.gcd id) := by
  refine Nat.Coprime.prod_left fun ℓ hℓ => ?_
  have hℓP := ((mem_primesUpTo P).1 hℓ).2
  refine (Nat.Prime.coprime_iff_not_dvd (hP ℓ hℓP)).2 fun hdvd => ?_
  obtain ⟨i, hi, hni⟩ := hI.2 ℓ hℓP
  exact hni (hdvd.trans (Finset.gcd_dvd hi))

/-- The pair `(support, bound)` scheduled at round `m`. -/
def schedPair (m : ℕ) : Finset ℕ × ℕ :=
  (Encodable.decode (α := Finset ℕ × ℕ) (Nat.unpair m).1).getD (∅, 0)

/-- Every pair is scheduled at arbitrarily late rounds. -/
theorem exists_schedPair_ge (x : Finset ℕ × ℕ) (N : ℕ) : ∃ m, N ≤ m ∧ schedPair m = x :=
  ⟨Nat.pair (Encodable.encode x) N, Nat.right_le_pair _ _, by
    simp [schedPair, Nat.unpair_pair, Encodable.encodek]⟩

variable (P) in
/-- The family served at round `m`. -/
def schedFam (m : ℕ) : Set ℂ[X] :=
  {f | AdmSupport P (schedPair m).1 ∧ f ∈ stratum (schedPair m).1 (schedPair m).2}

theorem schedFam_familyOK (hP : ∀ ℓ ∈ P, ℓ.Prime) (m : ℕ) :
    FamilyOK (gradOrd P m) (schedFam P m) := by
  by_cases h : AdmSupport P (schedPair m).1
  · exact (familyOK_stratum (gradOrd_pos hP m) h.1 (coprime_gradOrd hP h m) _).mono
      fun f hf => hf.2
  · exact (familyOK_empty _).mono fun f hf => h hf.1

/-- **Normalization.** An admissible polynomial becomes a member of a stratum with admissible
support after multiplication by a nonzero scalar (the inverse of its trailing coefficient). -/
theorem exists_stratum_of_admissible {f : ℂ[X]} (hf : Admissible P f) :
    ∃ (I : Finset ℕ) (M : ℕ) (a : ℂ), a ≠ 0 ∧ AdmSupport P I ∧ C a * f ∈ stratum I M := by
  obtain ⟨hf0, hdeg, hexp⟩ := hf
  have hne : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have htc : f.trailingCoeff ≠ 0 := mt trailingCoeff_eq_zero.1 hne
  have ha : f.trailingCoeff⁻¹ ≠ 0 := inv_ne_zero htc
  refine ⟨f.support, ⌈∑ i ∈ f.support,
    (‖f.trailingCoeff⁻¹ * f.coeff i‖ + ‖f.trailingCoeff⁻¹ * f.coeff i‖⁻¹)⌉₊,
    f.trailingCoeff⁻¹, ha, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_support_iff, not_not]
    exact hf0
  · intro ℓ hℓ
    by_contra hall
    push Not at hall
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
    · have h0 := hall _ (natDegree_mem_support_of_ne_zero hne)
      rw [zero_dvd_iff] at h0
      omega
    · refine hexp ℓ hℓ ⟨contract ℓ f, ?_⟩
      ext n
      rw [coeff_expand hℓ0]
      split_ifs with h
      · rw [coeff_contract hℓ0.ne', Nat.div_mul_cancel h]
      · by_contra hn
        exact h (hall n (mem_support_iff.2 (Ne.symm hn)))
  · ext n
    rw [mem_support_iff, mem_support_iff, coeff_C_mul]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero ha h⟩
  · rw [trailingCoeff_mul]
    have hC : (C f.trailingCoeff⁻¹).trailingCoeff = f.trailingCoeff⁻¹ := by
      rw [trailingCoeff, natTrailingDegree_C, coeff_C_zero]
    rw [hC, inv_mul_cancel₀ htc]
  · intro i hi
    rw [coeff_C_mul]
    have hpos : 0 < ‖f.trailingCoeff⁻¹ * f.coeff i‖ :=
      norm_pos_iff.2 (mul_ne_zero ha (mem_support_iff.1 hi))
    have hle : ‖f.trailingCoeff⁻¹ * f.coeff i‖ + ‖f.trailingCoeff⁻¹ * f.coeff i‖⁻¹ ≤
        (⌈∑ i ∈ f.support,
          (‖f.trailingCoeff⁻¹ * f.coeff i‖ + ‖f.trailingCoeff⁻¹ * f.coeff i‖⁻¹)⌉₊ : ℕ) :=
      (Finset.single_le_sum (f := fun i =>
        ‖f.trailingCoeff⁻¹ * f.coeff i‖ + ‖f.trailingCoeff⁻¹ * f.coeff i‖⁻¹)
        (fun j _ => by positivity) hi).trans (Nat.le_ceil _)
    have hinv := inv_pos.2 hpos
    refine ⟨(inv_le_comm₀ (by linarith) hpos).2 (by linarith), by linarith⟩

variable (P) in
/-- The decoration of a stage of the prime construction. -/
structure PrDec (m : ℕ) (st : Stage 2 m) where
  /-- the grading, of order `gradOrd P m` -/
  G : Matrix (Fin st.d) (Fin st.d) ℂ
  /-- a cyclic vector of grade zero -/
  e : Fin st.d → ℂ
  graded : IsGraded (gradOrd P m) st.T G e
  one_lt : 1 < st.d
  /-- the Lipschitz bound of the recovery estimates of the previous round -/
  Λrec : ℝ
  /-- the recovery estimates of the previous round -/
  recov : ∀ m', m = m' + 1 → ∀ f ∈ schedFam P m', ∃ r : ℂ[X], r.coeff 0 = 0 ∧
    ‖aeval (matOp 2 st.T) (r.comp f - X)‖ ≤ (1 / 2) ^ m' ∧
    lipConst (r.comp f - X) (5 + 1) ≤ Λrec

variable (P) in
/-- One round at a decorated stage, with the decoration of the next stage. -/
structure PrStep (m : ℕ) (st : Stage 2 m) (dec : PrDec P m st) where
  /-- the step -/
  o : StepOut 2 two_ne_top_ennreal {0} st
  /-- the decoration of the next stage -/
  dec' : PrDec P (m + 1) o.nx
  V_eq : o.V = 0
  r_mul : o.r * dec.Λrec ≤ (1 / 2) ^ m
  /-- the power of the grading on the new roots -/
  W : FinLp 2 (Roots o.ch) →L[ℂ] FinLp 2 (Roots o.ch)
  norm_W : ∀ y, ‖W y‖ = ‖y‖
  G_pow : matOp 2 dec'.G ^ (gradOrd P (m + 1) / gradOrd P m) =
    (coordStep 2 two_ne_top_ennreal o.ch).diag (matOp 2 dec.G) W (matOp 2 dec.G)

theorem nonempty_prStep (hP : ∀ ℓ ∈ P, ℓ.Prime) (m : ℕ) (st : Stage 2 m) (dec : PrDec P m st) :
    Nonempty (PrStep P m st dec) := by
  obtain ⟨o, G', e', W, Λ', hg, hV, hr, hW, hG, hrec⟩ :=
    exists_prStep (gradOrd_pos hP m) (gradOrd_pos hP (m + 1)) (gradOrd_dvd_succ m) st
      (by have := dec.one_lt; omega) dec.graded (schedFam_familyOK hP m) dec.Λrec
      (ρ := (1 / 2) ^ m) (by positivity)
  have h1 : 1 < o.nx.d := by have := o.two_mul_d_le; have := dec.one_lt; omega
  refine ⟨{ o := o
            dec' := { G := G', e := e', graded := hg, one_lt := h1, Λrec := Λ'
                      recov := fun m' hm' f hf => ?_ }
            V_eq := hV
            r_mul := hr
            W := W
            norm_W := hW
            G_pow := hG }⟩
  obtain rfl : m = m' := Nat.succ_injective hm'
  exact hrec f hf

variable (P) in
/-- The initial stage with its decoration. -/
structure PrInit where
  /-- the initial stage -/
  st : Stage 2 0
  /-- its decoration -/
  dec : PrDec P 0 st

theorem nonempty_prInit (hP : ∀ ℓ ∈ P, ℓ.Prime) : Nonempty (PrInit P) := by
  obtain ⟨st, G, e, hd, hg, -⟩ := exists_initStage 2 (gradOrd_pos hP 0)
  exact ⟨{ st := st
           dec := { G := G, e := e, graded := hg, one_lt := hd, Λrec := 0
                    recov := fun m' h => absurd h (Nat.succ_ne_zero m').symm } }⟩

/-- The run of the prime construction. -/
def prRun (hP : ∀ ℓ ∈ P, ℓ.Prime) : DecRun 2 two_ne_top_ennreal {0} where
  D := PrDec P
  st₀ := (nonempty_prInit hP).some.st
  d_pos := by have := (nonempty_prInit hP).some.dec.one_lt; omega
  d₀ := (nonempty_prInit hP).some.dec
  next m st dec := ⟨(nonempty_prStep hP m st dec).some.o, (nonempty_prStep hP m st dec).some.dec'⟩

/-- The round taken at level `m`. -/
def stepAt (hP : ∀ ℓ ∈ P, ℓ.Prime) (m : ℕ) :
    PrStep P m ((prRun hP).stages m) ((prRun hP).decs m) :=
  (nonempty_prStep hP m ((prRun hP).stages m) ((prRun hP).decs m)).some

/-- The record of the prime construction. -/
def prRecord (hP : ∀ ℓ ∈ P, ℓ.Prime) : SpecRecord 2 {0} := (prRun hP).specRecord

/-- The twist excluding the polynomials in `z ^ ℓ`: the powers `G ^ (gradOrd P m / ℓ)` from
level `ℓ` on. -/
def prTwist (hP : ∀ ℓ ∈ P, ℓ.Prime) (ℓ : ℕ) (hℓ : ℓ ∈ P) : TwistData (prRecord hP) (rootQ ℓ) where
  m₀ := ℓ
  U m := matOp 2 ((prRun hP).decs m).G ^ (gradOrd P m / ℓ)
  Umid m := (stepAt hP m).W ^ (gradOrd P m / ℓ)
  norm_Umid_le m _ := norm_le_one_of_isometry (norm_pow_apply_of_isometry (stepAt hP m).norm_W _)
  U_succ m hm := by
    show matOp 2 (stepAt hP m).dec'.G ^ (gradOrd P (m + 1) / ℓ) =
      (coordStep 2 two_ne_top_ennreal (stepAt hP m).o.ch).diag
        (matOp 2 ((prRun hP).decs m).G ^ (gradOrd P m / ℓ)) ((stepAt hP m).W ^ (gradOrd P m / ℓ))
        (matOp 2 ((prRun hP).decs m).G ^ (gradOrd P m / ℓ))
    rw [← gradOrd_div_mul hP hℓ hm, pow_mul, (stepAt hP m).G_pow, OrdStep.diag_pow]
  comm m hm := by
    show matOp 2 ((prRun hP).decs m).G ^ (gradOrd P m / ℓ) * matOp 2 ((prRun hP).stages m).T =
      rootQ ℓ • (matOp 2 ((prRun hP).stages m).T *
        matOp 2 ((prRun hP).decs m).G ^ (gradOrd P m / ℓ))
    rw [← matOp_pow, ← matOp_mul, ← matOp_mul, ← matOp_smul,
      twist_pow ((prRun hP).decs m).graded.twist,
      rootQ_pow_div (gradOrd_pos hP m) (dvd_gradOrd hℓ hm)]
  comm_V m _ := by
    show (stepAt hP m).W ^ (gradOrd P m / ℓ) * (stepAt hP m).o.V =
      rootQ ℓ • ((stepAt hP m).o.V * (stepAt hP m).W ^ (gradOrd P m / ℓ))
    rw [(stepAt hP m).V_eq, mul_zero, zero_mul, smul_zero]
  v := WithLp.toLp 2 ((prRun hP).decs ℓ).e
  U_v := by
    show (matOp 2 ((prRun hP).decs ℓ).G ^ (gradOrd P ℓ / ℓ))
      (WithLp.toLp 2 ((prRun hP).decs ℓ).e) = WithLp.toLp 2 ((prRun hP).decs ℓ).e
    rw [← matOp_pow]
    exact congrArg (WithLp.toLp 2) (pow_mulVec_eq_self ((prRun hP).decs ℓ).graded.fixed _)
  t_v := by
    show matOp 2 ((prRun hP).stages ℓ).T (WithLp.toLp 2 ((prRun hP).decs ℓ).e) ≠ 0
    rw [matOp_apply, WithLp.ofLp_toLp]
    have h := ((prRun hP).decs ℓ).graded.mulVec_ne_zero
      (by rw [Fintype.card_fin]; exact ((prRun hP).decs ℓ).one_lt)
    exact fun h0 => h (by simpa using congrArg WithLp.ofLp h0)

/-- The data of the prime construction on its record. -/
def prData (hP : ∀ ℓ ∈ P, ℓ.Prime) : PolyData P (prRecord hP) where
  V_eq_zero m := (stepAt hP m).V_eq
  twist ℓ hℓ := prTwist hP ℓ hℓ
  recov f hf ε hε := by
    obtain ⟨I, M, a, -, hI, hfI⟩ := exists_stratum_of_admissible hf
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨m', hm', hsched⟩ := exists_schedPair_ge (I, M) N
    have hmem : C a * f ∈ schedFam P m' := by
      show AdmSupport P (schedPair m').1 ∧ C a * f ∈ stratum (schedPair m').1 (schedPair m').2
      rw [hsched]
      exact ⟨hI, hfI⟩
    obtain ⟨r, hr0, hrt, hrl⟩ := ((prRun hP).decs (m' + 1)).recov m' rfl (C a * f) hmem
    have hpow : ((1 : ℝ) / 2) ^ m' ≤ ε :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm').trans hN.le
    have hcomp : (r.comp (C a * X)).comp f = r.comp (C a * f) := by
      rw [comp_assoc, mul_comp, C_comp, X_comp]
    refine ⟨m' + 1, r.comp (C a * X), ?_, ?_, ?_⟩
    · rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X, mul_zero,
        ← coeff_zero_eq_eval_zero, hr0]
    · rw [hcomp]
      exact hrt.trans hpow
    · rw [hcomp]
      have hr := (stepAt hP (m' + 1)).o.r_pos
      show lipConst (r.comp (C a * f) - X) (5 + 1) * (stepAt hP (m' + 1)).o.r ≤ ε
      calc _ ≤ ((prRun hP).decs (m' + 1)).Λrec * (stepAt hP (m' + 1)).o.r :=
            mul_le_mul_of_nonneg_right hrl hr.le
        _ = (stepAt hP (m' + 1)).o.r * ((prRun hP).decs (m' + 1)).Λrec := mul_comm _ _
        _ ≤ (1 / 2) ^ (m' + 1) := (stepAt hP (m' + 1)).r_mul
        _ ≤ (1 / 2) ^ m' := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m')
        _ ≤ ε := hpow

end PrimeConstruction

open PrimeConstruction in
/-- **The prime construction**: for a set `P` of primes, a record for `K = {0}` on `L²[0,1]`
with the data of Theorem `prime`. -/
theorem exists_polyRecord {P : Set ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime) : ∃ 𝔯 : SpecRecord 2 {0},
    Nonempty (PolyData P 𝔯) ∧ Nonempty (TowerEmbedding 𝔯.J (FunLp 2)) :=
  ⟨prRecord hP, ⟨prData hP⟩, (prRun hP).exists_towerEmbedding⟩

end TransitiveOperators
