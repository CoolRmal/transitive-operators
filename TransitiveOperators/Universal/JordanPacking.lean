module

public import TransitiveOperators.Universal.JordanModel

/-! # Removing edges in Jordan chains

A uniform bound on the length of the chains makes the diagonal similarities bounded on the
whole Hilbert space, even if infinitely many edges are removed.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TransitiveOperators

namespace JordanPacking

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem pairwise_inner_smul_basis (b : HilbertBasis κ ℂ H) (d : κ → ℂ) :
    Pairwise fun i j => ⟪d i • b i, d j • b j⟫_ℂ = 0 := by
  intro i j hij
  rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]

private theorem norm_smul_basis (b : HilbertBasis κ ℂ H) (d : κ → ℂ) (i : κ) :
    ‖d i • b i‖ = ‖d i‖ := by rw [norm_smul, b.orthonormal.1 i, mul_one]

variable [CompleteSpace H]

/-- A diagonal similarity from coefficients bounded above by one and away from zero. -/
private def diagonalUnit (b : HilbertBasis κ ℂ H) (d : κ → ℂ) {r : ℝ}
    (hr : 0 < r) (hlo : ∀ i, r ≤ ‖d i‖) (hhi : ∀ i, ‖d i‖ ≤ 1) :
    (H →L[ℂ] H)ˣ := by
  let e (i : κ) : ℂ := (r : ℂ) * (d i)⁻¹
  have hd0 (i : κ) : d i ≠ 0 := norm_pos_iff.mp (hr.trans_le (hlo i))
  have he (i : κ) : ‖e i‖ ≤ 1 := by
    rw [show e i = (r : ℂ) * (d i)⁻¹ by rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, norm_inv, ← div_eq_mul_inv]
    exact (div_le_one (hr.trans_le (hlo i))).2 (hlo i)
  let D := basisMap b (fun i => d i • b i)
  let E := (r : ℂ)⁻¹ • basisMap b (fun i => e i • b i)
  have hD (i : κ) : D (b i) = d i • b i :=
    basisMap_apply (pairwise_inner_smul_basis b d)
      (fun j => (norm_smul_basis b d j).trans_le (hhi j)) i
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hE (i : κ) : E (b i) = (d i)⁻¹ • b i := by
    change (r : ℂ)⁻¹ • basisMap b (fun i => e i • b i) (b i) = _
    rw [basisMap_apply (pairwise_inner_smul_basis b e)
      (fun j => (norm_smul_basis b e j).trans_le (he j)), smul_smul]
    simp [e, hr0]
  refine ⟨D, E, ext_hilbertBasis_end b (fun i => ?_), ext_hilbertBasis_end b (fun i => ?_)⟩
  · rw [mul_apply_eq_comp, hE, map_smul, hD, smul_smul, inv_mul_cancel₀ (hd0 i), one_smul]
    rfl
  · rw [mul_apply_eq_comp, hD, map_smul, hE, smul_smul, mul_inv_cancel₀ (hd0 i), one_smul]
    rfl

private theorem diagonalUnit_apply (b : HilbertBasis κ ℂ H) (d : κ → ℂ) {r : ℝ}
    (hr : 0 < r) (hlo : ∀ i, r ≤ ‖d i‖) (hhi : ∀ i, ‖d i‖ ≤ 1) (i : κ) :
    (diagonalUnit b d hr hlo hhi : H →L[ℂ] H) (b i) = d i • b i :=
  basisMap_apply (pairwise_inner_smul_basis b d)
    (fun j => (norm_smul_basis b d j).trans_le (hhi j)) i

private theorem diagonalUnit_inv_apply (b : HilbertBasis κ ℂ H) (d : κ → ℂ) {r : ℝ}
    (hr : 0 < r) (hlo : ∀ i, r ≤ ‖d i‖) (hhi : ∀ i, ‖d i‖ ≤ 1) (i : κ) :
    (↑(diagonalUnit b d hr hlo hhi)⁻¹ : H →L[ℂ] H) (b i) = (d i)⁻¹ • b i := by
  let D := diagonalUnit b d hr hlo hhi
  have hD : (D : H →L[ℂ] H) (b i) = d i • b i := diagonalUnit_apply b d hr hlo hhi i
  have h1 : (↑D⁻¹ : H →L[ℂ] H) ((D : H →L[ℂ] H) (b i)) = b i := by
    rw [← mul_apply_eq_comp, Units.inv_mul]
    rfl
  rw [hD, map_smul] at h1
  change (↑D⁻¹ : H →L[ℂ] H) (b i) = (d i)⁻¹ • b i
  calc
    _ = (d i)⁻¹ • (d i • (↑D⁻¹ : H →L[ℂ] H) (b i)) := by
      rw [smul_smul, inv_mul_cancel₀ (norm_pos_iff.mp (hr.trans_le (hlo i))), one_smul]
    _ = _ := by rw [h1]

private def cutWeight (r : ℂ) (cut : ℕ → ℕ → Bool) (n : ℕ) (i : ℕ) : ℂ :=
  match i with
  | 0 => 1
  | j + 1 => cutWeight r cut n j * (if cut (j + 1) n then r else 1)

private theorem cutWeight_bound (r : ℂ) (hr : ‖r‖ ≤ 1) (cut : ℕ → ℕ → Bool) (n i : ℕ) :
    ‖r‖ ^ i ≤ ‖cutWeight r cut n i‖ ∧ ‖cutWeight r cut n i‖ ≤ 1 := by
  induction i with
  | zero => simp [cutWeight]
  | succ i ih =>
    have hterm : ‖r‖ ≤ ‖if cut (i + 1) n then r else 1‖ ∧
        ‖if cut (i + 1) n then r else 1‖ ≤ 1 := by
      split_ifs <;> simp [hr]
    rw [cutWeight, norm_mul, pow_succ]
    refine ⟨mul_le_mul ih.1 hterm.1 (norm_nonneg r) (norm_nonneg _), ?_⟩
    simpa using mul_le_mul ih.2 hterm.2 (norm_nonneg _) zero_le_one

def isCut {M : ℕ} (cut : ℕ → ℕ → Bool) : ((Fin M × ℕ) ⊕ ℕ) → Bool
  | .inl (i, n) => cut i n
  | .inr _ => false

def markedPred {M : ℕ} (cut : ℕ → ℕ → Bool) (mark : Bool)
    (i : (Fin M × ℕ) ⊕ ℕ) : Option ((Fin M × ℕ) ⊕ ℕ) :=
  if isCut cut i = mark then jordanPred M i else none

private theorem markedPred_injective {M : ℕ} (cut : ℕ → ℕ → Bool) (mark : Bool)
    (i j k : (Fin M × ℕ) ⊕ ℕ)
    (hi : markedPred cut mark i = some k) (hj : markedPred cut mark j = some k) : i = j := by
  apply jordanPred_injective M (z := k)
  · unfold markedPred at hi
    split_ifs at hi
    exact hi
  · unfold markedPred at hj
    split_ifs at hj
    exact hj

omit [CompleteSpace H] in
/-- A shear adds `E` to `U` when `E = S * U` and `S` is square-zero on a complementary
summand annihilated by `U`. -/
theorem add_mem_similarityOrbit_of_shear {U E S : H →L[ℂ] H} (hSU : S * U = E)
    (hUS : U * S = 0) (hS : S * S = 0) : U + E ∈ similarityOrbit U := by
  let V : (H →L[ℂ] H)ˣ :=
    ⟨1 + S, 1 - S, by noncomm_ring [hS], by noncomm_ring [hS]⟩
  refine ⟨V, ?_⟩
  change (1 + S) * U * (1 - S) = U + E
  calc
    (1 + S) * U * (1 - S) = U + S * U - U * S - S * (U * S) := by noncomm_ring
    _ = _ := by rw [hSU, hUS, mul_zero, sub_zero, sub_zero]

/-- The successor within a nontrivial Jordan chain. -/
def jordanSucc (M : ℕ) : ((Fin M × ℕ) ⊕ ℕ) → Option ((Fin M × ℕ) ⊕ ℕ)
  | .inl (i, n) => if h : (i : ℕ) + 1 < M then some (.inl (⟨(i : ℕ) + 1, h⟩, n)) else none
  | .inr _ => none

private theorem jordanSucc_injective (M : ℕ) (x y z : (Fin M × ℕ) ⊕ ℕ)
    (hx : jordanSucc M x = some z) (hy : jordanSucc M y = some z) : x = y := by
  rcases x with ⟨i, n⟩ | n <;> rcases y with ⟨j, m⟩ | m <;> simp only [jordanSucc] at hx hy
  · split_ifs at hx hy
    rw [← hy] at hx
    obtain ⟨he, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj hx))
    have hij : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val he))
    rw [hij]
  · contradiction
  · contradiction
  · contradiction

/-- The raising shift on the active coordinates of a Jordan model. -/
def jordanRaise {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) : H →L[ℂ] H :=
  basisMap b (shiftVec b (jordanSucc M))

theorem jordanRaise_apply {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (x : (Fin M × ℕ) ⊕ ℕ) : jordanRaise b (b x) = (jordanSucc M x).elim 0 b :=
  basisMap_shiftVec_apply (jordanSucc_injective M) x

def zeroSlotPred {M : ℕ} : ((Fin M × ℕ) ⊕ ℕ) → Option ((Fin M × ℕ) ⊕ ℕ)
  | .inl _ => none
  | .inr n => some (.inr n)

/-- The coordinate projection onto the zero summand of a Jordan model. -/
def zeroSlotProjection {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) : H →L[ℂ] H :=
  basisMap b (shiftVec b zeroSlotPred)

private theorem zeroSlotProjection_apply {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (x : (Fin M × ℕ) ⊕ ℕ) : zeroSlotProjection b (b x) = (zeroSlotPred x).elim 0 b := by
  unfold zeroSlotProjection
  apply basisMap_shiftVec_apply
  intro i j k hi hj
  cases i <;> cases j <;> simp_all [zeroSlotPred]

private theorem jordanRaise_mul_jordanModelOf_apply {M : ℕ}
    (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) (x : (Fin M × ℕ) ⊕ ℕ) :
    (jordanRaise b * jordanModelOf b) (b x) =
      (jordanPred M x).elim 0 (fun _ => b x) := by
  rw [mul_apply_eq_comp, jordanModelOf_apply]
  cases x with
  | inr n => simp [jordanPred]
  | inl p =>
    obtain ⟨i, n⟩ := p
    by_cases hi : (i : ℕ) = 0
    · simp [jordanPred, hi]
    · have hs : ((i : ℕ) - 1) + 1 = (i : ℕ) := by omega
      simp [jordanPred, hi, jordanRaise_apply, jordanSucc, hs, i.isLt]

/-- Cut arbitrary edges in the chains of `J_M^{(∞)} ⊕ 0^{(∞)}` and adjoin any bounded map
from the non-bottom active coordinates into the zero summand. The resulting operator is in
the norm closure of the similarity orbit of the initial model. -/
theorem cut_add_mem_closure_similarityOrbit {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (cut : ℕ → ℕ → Bool) (E : H →L[ℂ] H) (hE_range : zeroSlotProjection b * E = E)
    (hE_domain : E * (jordanRaise b * jordanModelOf b) = E) :
    basisMap b (shiftVec b (markedPred cut false)) + E ∈
      closure (similarityOrbit (jordanModel M)) := by
  rw [← similarityOrbit_jordanModelOf b, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr0, hr1⟩ := exists_between (lt_min one_pos hε)
  have hrle : r ≤ 1 := hr1.le.trans (min_le_left _ _)
  have hrε : r < ε := hr1.trans_le (min_le_right _ _)
  let d : ((Fin M × ℕ) ⊕ ℕ) → ℂ
    | .inl (i, n) => cutWeight (r : ℂ) cut n i
    | .inr _ => 1
  have hbase : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hlo (i : (Fin M × ℕ) ⊕ ℕ) : r ^ M ≤ ‖d i‖ := by
    cases i with
    | inl p =>
      obtain ⟨i, n⟩ := p
      exact (pow_le_pow_of_le_one hr0.le hrle i.isLt.le).trans
        (hbase ▸ (cutWeight_bound (r : ℂ) (hbase.trans_le hrle) cut n i).1)
    | inr n =>
      change r ^ M ≤ ‖(1 : ℂ)‖
      rw [norm_one]
      exact pow_le_one₀ hr0.le hrle
  have hhi (i : (Fin M × ℕ) ⊕ ℕ) : ‖d i‖ ≤ 1 := by
    cases i with
    | inl p => exact (cutWeight_bound (r : ℂ) (hbase.trans_le hrle) cut p.2 p.1).2
    | inr _ => simp [d]
  let D := diagonalUnit b d (pow_pos hr0 M) hlo hhi
  let U := (↑D⁻¹ : H →L[ℂ] H) * jordanModelOf b * (D : H →L[ℂ] H)
  have hdiff : U = basisMap b (shiftVec b (markedPred cut false)) +
      (r : ℂ) • basisMap b (shiftVec b (markedPred cut true)) := by
    refine ext_hilbertBasis_end b fun x => ?_
    rw [show U (b x) = (↑D⁻¹ : H →L[ℂ] H) (jordanModelOf b
      ((D : H →L[ℂ] H) (b x))) by rfl,
      diagonalUnit_apply, map_smul, map_smul, jordanModelOf_apply,
      add_apply, smul_apply,
      basisMap_shiftVec_apply (markedPred_injective cut false),
      basisMap_shiftVec_apply (markedPred_injective cut true)]
    cases x with
    | inr n => simp [markedPred, isCut, jordanPred]
    | inl p =>
      obtain ⟨i, n⟩ := p
      by_cases hzero : (i : ℕ) = 0
      · simp [markedPred, isCut, jordanPred, hzero]
      · have hsub : ((i : ℕ) - 1) + 1 = (i : ℕ) := by omega
        let j : Fin M := ⟨(i : ℕ) - 1, by omega⟩
        have hd : d (.inl (i, n)) =
            d (.inl (j, n)) * (if cut i n then (r : ℂ) else 1) := by
          change cutWeight _ _ _ (i : ℕ) = cutWeight _ _ _ ((i : ℕ) - 1) * _
          conv_lhs => rw [← hsub]
          conv_rhs => rw [← hsub]
          simp only [cutWeight]
          rw [hsub]
        have hd0 : d (.inl (j, n)) ≠ 0 := norm_pos_iff.mp ((pow_pos hr0 M).trans_le (hlo (.inl (j, n))))
        simp only [markedPred, isCut, jordanPred, hzero]
        change d (.inl (i, n)) • (↑D⁻¹ : H →L[ℂ] H) (b (.inl (j, n))) = _
        rw [diagonalUnit_inv_apply, smul_smul, hd, mul_right_comm, mul_inv_cancel₀ hd0, one_mul]
        cases cut i n <;> simp [j]
  let W := (↑D⁻¹ : H →L[ℂ] H) * jordanRaise b * (D : H →L[ℂ] H)
  let S := E * W
  have hWU : W * U = jordanRaise b * jordanModelOf b := by
    change ((↑D⁻¹ : H →L[ℂ] H) * jordanRaise b * (D : H →L[ℂ] H)) *
          ((↑D⁻¹ : H →L[ℂ] H) * jordanModelOf b * (D : H →L[ℂ] H)) = _
    calc
      _ = (↑D⁻¹ : H →L[ℂ] H) * (jordanRaise b * jordanModelOf b) * (D : H →L[ℂ] H) := by
        simp [mul_assoc]
      _ = _ := by
        refine ext_hilbertBasis_end b fun x => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonalUnit_apply, map_smul,
          jordanRaise_mul_jordanModelOf_apply]
        cases h : jordanPred M x with
        | none => simp
        | some k =>
          simp only [Option.elim_some, map_smul]
          rw [diagonalUnit_inv_apply, smul_smul,
            mul_inv_cancel₀ (norm_pos_iff.mp ((pow_pos hr0 M).trans_le (hlo x))), one_smul]
  have hDP : (D : H →L[ℂ] H) * zeroSlotProjection b = zeroSlotProjection b := by
    refine ext_hilbertBasis_end b fun x => ?_
    rw [mul_apply_eq_comp, zeroSlotProjection_apply]
    cases x with
    | inl _ => simp [zeroSlotPred]
    | inr n => simp [zeroSlotPred, D, diagonalUnit_apply, d]
  have hJP : jordanModelOf b * zeroSlotProjection b = 0 := by
    refine ext_hilbertBasis_end b fun x => ?_
    rw [mul_apply_eq_comp, zeroSlotProjection_apply]
    cases x with
    | inl _ => simp [zeroSlotPred]
    | inr n => simp [zeroSlotPred, jordanModelOf_apply_inr]
  have hRP : jordanRaise b * zeroSlotProjection b = 0 := by
    refine ext_hilbertBasis_end b fun x => ?_
    rw [mul_apply_eq_comp, zeroSlotProjection_apply]
    cases x with
    | inl _ => simp [zeroSlotPred]
    | inr n => simp [zeroSlotPred, jordanRaise_apply, jordanSucc]
  have hDE : (D : H →L[ℂ] H) * E = E := by
    rw [← hE_range, ← mul_assoc, hDP]
  have hJE : jordanModelOf b * E = 0 := by
    rw [← hE_range, ← mul_assoc, hJP, zero_mul]
  have hRE : jordanRaise b * E = 0 := by
    rw [← hE_range, ← mul_assoc, hRP, zero_mul]
  have hSU : S * U = E := by rw [show S = E * W by rfl, mul_assoc, hWU, hE_domain]
  have hUS : U * S = 0 := by
    calc
      _ = (↑D⁻¹ : H →L[ℂ] H) * (jordanModelOf b * ((D : H →L[ℂ] H) * E)) * W := by
        dsimp [U, S]
        noncomm_ring
      _ = _ := by simp [hDE, hJE]
  have hS : S * S = 0 := by
    calc
      _ = E * (↑D⁻¹ : H →L[ℂ] H) * (jordanRaise b * ((D : H →L[ℂ] H) * E)) * W := by
        change (E * ((↑D⁻¹ : H →L[ℂ] H) * jordanRaise b * (D : H →L[ℂ] H))) * (E * W) = _
        noncomm_ring
      _ = _ := by simp [hDE, hRE]
  have hu : U ∈ similarityOrbit (jordanModelOf b) := units_conj_mem_similarityOrbit D⁻¹ _
  refine ⟨U + E, similarityOrbit_eq_of_mem hu ▸ add_mem_similarityOrbit_of_shear hSU hUS hS, ?_⟩
  rw [dist_comm, dist_eq_norm, add_sub_add_right_eq_sub, hdiff, add_sub_cancel_left, norm_smul,
    hbase]
  exact (mul_le_of_le_one_right hr0.le
    (norm_basisMap_shiftVec_le (markedPred_injective cut true))).trans_lt hrε

/-- Removing an arbitrary set of edges of a Jordan model gives a norm limit of similar operators. -/
theorem cut_mem_closure_similarityOrbit {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (cut : ℕ → ℕ → Bool) :
    basisMap b (shiftVec b (markedPred cut false)) ∈ closure (similarityOrbit (jordanModel M)) := by
  simpa using cut_add_mem_closure_similarityOrbit b cut 0 (mul_zero _) (zero_mul _)

set_option maxHeartbeats 600000 in
/-- A partial injection on the coordinates of a uniform Jordan model can be obtained by
cutting and grafting if every edge is either an original predecessor or an edge from a
non-bottom active coordinate to a zero slot. -/
theorem layout_mem_closure_similarityOrbit {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (p : ((Fin M × ℕ) ⊕ ℕ) → Option ((Fin M × ℕ) ⊕ ℕ))
    (hp : ∀ i j k, p i = some k → p j = some k → i = j)
    (hlayout : ∀ i j, p i = some j → jordanPred M i = some j ∨
      ((jordanPred M i).isSome ∧ ∃ n, j = .inr n)) :
    basisMap b (shiftVec b p) ∈ closure (similarityOrbit (jordanModel M)) := by
  classical
  let cut : ℕ → ℕ → Bool := fun t n =>
    if ht : t < M then decide
      (p (.inl (⟨t, ht⟩, n)) ≠ jordanPred M (.inl (⟨t, ht⟩, n))) else true
  let graft : ((Fin M × ℕ) ⊕ ℕ) → Option ((Fin M × ℕ) ⊕ ℕ) := fun x =>
    match p x with
    | some (.inr n) => some (.inr n)
    | _ => none
  have hgraft_sub (i k) (hi : graft i = some k) : p i = some k := by
    cases he : p i with
    | none => simp [graft, he] at hi
    | some z =>
      cases z with
      | inl z => simp [graft, he] at hi
      | inr z => simpa [graft, he] using hi
  have hgraft : ∀ i j k, graft i = some k → graft j = some k → i = j := by
    intro i j k hi hj
    exact hp i j k (hgraft_sub i k hi) (hgraft_sub j k hj)
  let E := basisMap b (shiftVec b graft)
  have hEa (x) : E (b x) = (graft x).elim 0 b := basisMap_shiftVec_apply hgraft x
  have hE_range : zeroSlotProjection b * E = E := by
    apply ext_hilbertBasis_end b
    intro x
    rw [mul_apply_eq_comp, hEa]
    dsimp [graft]
    split
    · simp [zeroSlotProjection_apply, zeroSlotPred]
    · simp
  have hdom (x) (hx : jordanPred M x = none) : graft x = none := by
    dsimp [graft]
    split
    next n hx' =>
      have := hlayout x (.inr n) hx'
      simp [hx] at this
    · rfl
  have hE_domain : E * (jordanRaise b * jordanModelOf b) = E := by
    apply ext_hilbertBasis_end b
    intro x
    rw [mul_apply_eq_comp, jordanRaise_mul_jordanModelOf_apply]
    cases hx : jordanPred M x
    · rw [hEa, hdom x hx]
      simp
    · rfl
  have hcut (x) : markedPred cut false x =
      if p x = jordanPred M x then jordanPred M x else none := by
    rcases x with ⟨i, n⟩ | n
    · simp [markedPred, isCut, cut, i.isLt]
    · by_cases he : p (.inr n) = none <;> simp [markedPred, isCut, jordanPred, he]
  have hnotZero (x n) : jordanPred M x ≠ some (.inr n) := by
    rcases x with ⟨i, j⟩ | j
    · dsimp [jordanPred]
      split <;> simp
    · simp [jordanPred]
  have hsplit : basisMap b (shiftVec b p) =
      basisMap b (shiftVec b (markedPred cut false)) + E := by
    apply ext_hilbertBasis_end b
    intro x
    rw [basisMap_shiftVec_apply hp, add_apply,
      basisMap_shiftVec_apply (markedPred_injective cut false), hEa, hcut]
    cases hx : p x with
    | none =>
      by_cases h : jordanPred M x = none
      · simp [graft, hx, h]
      · simp [graft, hx, Ne.symm h]
    | some y =>
      rcases hlayout x y hx with h | ⟨_, n, rfl⟩
      · rcases y with ⟨i, j⟩ | j
        · simp [graft, hx, h]
        · exact (hnotZero x j h).elim
      · simp [graft, hx, Ne.symm (hnotZero x n)]
  rw [hsplit]
  exact cut_add_mem_closure_similarityOrbit b cut E hE_range hE_domain

end JordanPacking

end TransitiveOperators
