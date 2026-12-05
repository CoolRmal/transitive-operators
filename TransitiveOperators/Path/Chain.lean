module

public import TransitiveOperators.Path.Model
public import TransitiveOperators.Path.ListModel

/-!
# Chains of list models

A chain `0 = ν₀, ν₁, …, νₙ` in `K` with steps `676 |νⱼ - νⱼ₋₁| ≤ ε` gives, for every `δ > 0`, a
nilpotent `δ`-close to a block model (`IsModel`) with a coordinate `o` that is a block of its
own with value `νₙ` (`IsChainEnd`). A step `ν₀ → ν` passes from `A` on `ι` to
`A ⊗ 1 + (ν - ν₀) (e_o e_o* ⊗ C)` on `ι × {0, …, n}` (`stepMat`), with `C` the one-list model
(`exists_listModel`). The new model `A' ⊗ 1 + (ν - ν₀) (e_o e_o* ⊗ C̃)`,
`C̃ = P₀ + (1 - P₀) C (1 - P₀)`, has the old blocks tensored with the identity, the block
`{o} × {1, …, n}` equal to `ν₀ + (ν - ν₀) (1 - P₀) C (1 - P₀)` (error at most
`676 |ν - ν₀| ≤ ε`), and the new special coordinate `(o, 0)` with value `ν` (`IsModel.step`).
The new matrix is nilpotent by `isNilpotent_add_of_filtration`.

By connectedness every point of `K` is the end of such a chain (`isChainEnd_of_mem`).
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal Kronecker Topology

namespace TransitiveOperators

/-! ### Nilpotence along a filtration -/

/-- **Nilpotence along a filtration.** If `N` is nilpotent and preserves every step of an
antitone filtration `⊤ = F 0 ⊇ F 1 ⊇ … ⊇ F m = ⊥`, and `S` maps `F k` into `F (k + 1)`, then
`N + S` is nilpotent: on `F k`, `(N + S)^a ≡ N^a = 0` modulo `F (k + 1)`, where `N^a = 0`. -/
theorem isNilpotent_add_of_filtration {n : Type*} [Fintype n] [DecidableEq n]
    {N S : Matrix n n ℂ} (hN : IsNilpotent N) (F : ℕ → Submodule ℂ (n → ℂ)) (hF : Antitone F)
    (h0 : F 0 = ⊤) {m : ℕ} (hm : F m = ⊥) (hNF : ∀ k, ∀ x ∈ F k, N *ᵥ x ∈ F k)
    (hSF : ∀ k, ∀ x ∈ F k, S *ᵥ x ∈ F (k + 1)) : IsNilpotent (N + S) := by
  obtain ⟨a, ha⟩ := hN
  have hpres : ∀ k j, ∀ x ∈ F k, (N + S) ^ j *ᵥ x ∈ F k := by
    intro k j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ', ← mulVec_mulVec, add_mulVec]
      exact add_mem (hNF k _ (ih x hx)) (hF (Nat.le_succ k) (hSF k _ (ih x hx)))
  have hdiff : ∀ k j, ∀ x ∈ F k, (N + S) ^ j *ᵥ x - N ^ j *ᵥ x ∈ F (k + 1) := by
    intro k j
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      have e : (N + S) ^ (j + 1) *ᵥ x - N ^ (j + 1) *ᵥ x =
          N *ᵥ ((N + S) ^ j *ᵥ x - N ^ j *ᵥ x) + S *ᵥ ((N + S) ^ j *ᵥ x) := by
        rw [pow_succ' (N + S), pow_succ' N, ← mulVec_mulVec, ← mulVec_mulVec, add_mulVec,
          mulVec_sub]
        abel
      rw [e]
      exact add_mem (hNF _ _ (ih x hx)) (hSF k _ (hpres k j x hx))
  have hjump : ∀ k, ∀ x ∈ F k, (N + S) ^ a *ᵥ x ∈ F (k + 1) := by
    intro k x hx
    have := hdiff k a x hx
    rwa [ha, zero_mulVec, sub_zero] at this
  have hall : ∀ k x, (N + S) ^ (a * k) *ᵥ x ∈ F k := by
    intro k
    induction k with
    | zero => intro x; simp [h0]
    | succ k ih =>
      intro x
      rw [show a * (k + 1) = a + a * k by ring, pow_add, ← mulVec_mulVec]
      exact hjump k _ (ih x)
  refine ⟨a * m, ?_⟩
  ext i j
  have := hall m (Pi.single j 1)
  rw [hm, Submodule.mem_bot, mulVec_single_one] at this
  exact congrFun this i

section Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kronecker_one_pow (A : Matrix ι ι ℂ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix κ κ ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix κ κ ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (A ⊗ₖ (1 : Matrix κ κ ℂ)), ih, ← mul_kronecker_mul, mul_one, pow_succ A]

/-- `A ⊗ 1 + c (e_o e_o* ⊗ C)` is nilpotent for nilpotent `A` and `C`: along the filtration by
the vectors whose rows lie in the range of `C^k`, `A ⊗ 1` preserves every step and the second
term moves one step down. -/
theorem isNilpotent_kronecker_add {A : Matrix ι ι ℂ} {C : Matrix κ κ ℂ} (hA : IsNilpotent A)
    (hC : IsNilpotent C) (o : ι) (c : ℂ) :
    IsNilpotent (A ⊗ₖ (1 : Matrix κ κ ℂ) + c • (single o o (1 : ℂ) ⊗ₖ C)) := by
  obtain ⟨m, hm⟩ := hC
  let F : ℕ → Submodule ℂ (ι × κ → ℂ) := fun k =>
    ⨅ i : ι, (LinearMap.range (C ^ k).mulVecLin).comap (LinearMap.funLeft ℂ ℂ (Prod.mk i))
  have hmem : ∀ k z, z ∈ F k ↔ ∀ i, ∃ w, C ^ k *ᵥ w = fun t => z (i, t) := by
    intro k z
    simp only [F, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range, mulVecLin_apply]
    rfl
  refine isNilpotent_add_of_filtration ?_ F ?_ ?_ (m := m) ?_ ?_ ?_
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, by rw [kronecker_one_pow, ha, zero_kronecker]⟩
  · intro k l hkl z hz
    rw [hmem] at hz ⊢
    intro i
    obtain ⟨w, hw⟩ := hz i
    refine ⟨C ^ (l - k) *ᵥ w, ?_⟩
    rw [mulVec_mulVec, ← pow_add, Nat.add_sub_of_le hkl, hw]
  · exact eq_top_iff.2 fun z _ => (hmem 0 z).2 fun i => ⟨fun t => z (i, t), by simp⟩
  · refine eq_bot_iff.2 fun z hz => ?_
    rw [hmem] at hz
    rw [Submodule.mem_bot]
    ext ⟨i, t⟩
    obtain ⟨w, hw⟩ := hz i
    rw [hm, zero_mulVec] at hw
    exact (congrFun hw t).symm
  · intro k z hz
    rw [hmem] at hz ⊢
    intro i
    choose w hw using hz
    refine ⟨∑ j, A i j • w j, ?_⟩
    ext t
    rw [kronecker_one_mulVec_apply, mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, Pi.smul_apply, hw j, smul_eq_mul]
  · intro k z hz
    rw [hmem] at hz ⊢
    intro i
    obtain ⟨w, hw⟩ := hz o
    refine ⟨if i = o then c • w else 0, ?_⟩
    ext t
    rw [smul_mulVec, Pi.smul_apply, single_kronecker_mulVec_apply]
    split_ifs with hi
    · rw [pow_succ', ← mulVec_mulVec, mulVec_smul, hw, mulVec_smul, Pi.smul_apply]
      simp [mulVec, dotProduct]
    · simp

end Kronecker

/-! ### The special coordinate -/

section Alone

variable {ι β : Type*} [DecidableEq ι] {A' : Matrix ι ι ℂ} {π : ι → β} {o : ι} {ν : ℂ}

/-- If `o` is a block of its own, its column is `ν e_o`. -/
theorem col_eq_of_alone (hD : IsBlockDiag π A') (halone : ∀ i, π i = π o → i = o)
    (hval : A' o o = ν) (i : ι) : A' i o = if i = o then ν else 0 := by
  by_cases hi : i = o
  · subst hi
    simp [hval]
  · simpa [hi] using hD i o fun h => hi (halone i h)

/-- If `o` is a block of its own, its row is `ν e_o*`. -/
theorem row_eq_of_alone (hD : IsBlockDiag π A') (halone : ∀ i, π i = π o → i = o)
    (hval : A' o o = ν) (j : ι) : A' o j = if j = o then ν else 0 := by
  by_cases hj : j = o
  · subst hj
    simp [hval]
  · simpa [hj] using hD o j fun h => hj (halone j h.symm)

end Alone

/-! ### One step of a chain -/

section Step

variable {ι β κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- One step of a chain: `A ⊗ 1 + c (e_o e_o* ⊗ B)` on `ι × κ`. -/
def stepMat (A : Matrix ι ι ℂ) (o : ι) (c : ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ (1 : Matrix κ κ ℂ) + c • (single o o (1 : ℂ) ⊗ₖ B)

/-- The partition after a step: `(o, 0)` is split off as a block of its own. -/
def stepPart (π : ι → β) (o : ι) {n : ℕ} (x : ι × Fin (n + 1)) : Option β :=
  if x.1 = o ∧ x.2 = 0 then none else some (π x.1)

/-- The block values after a step: `ν` on the new block. -/
def stepLam (lam : β → ℂ) (ν : ℂ) (b : Option β) : ℂ := b.elim ν lam

theorem stepMat_apply (A : Matrix ι ι ℂ) (o : ι) (c : ℂ) (B : Matrix κ κ ℂ) (i j : ι)
    (t s : κ) : stepMat A o c B (i, t) (j, s) =
      A i j * (1 : Matrix κ κ ℂ) t s + c * (single o o (1 : ℂ) i j * B t s) := by
  simp only [stepMat, Matrix.add_apply, Matrix.smul_apply, kronecker_apply, smul_eq_mul]

theorem stepMat_sub_stepMat (A A' : Matrix ι ι ℂ) (o : ι) (c : ℂ) (B B' : Matrix κ κ ℂ) :
    stepMat A o c B - stepMat A' o c B' =
      (A - A') ⊗ₖ (1 : Matrix κ κ ℂ) + c • (single o o (1 : ℂ) ⊗ₖ (B - B')) := by
  ext ⟨i, t⟩ ⟨j, s⟩
  simp only [Matrix.sub_apply, stepMat_apply, Matrix.add_apply, Matrix.smul_apply,
    kronecker_apply, smul_eq_mul]
  ring

theorem stepPart_eq_none_iff {n : ℕ} (π : ι → β) (o : ι) (x : ι × Fin (n + 1)) :
    stepPart π o x = none ↔ x = (o, 0) := by
  rcases x with ⟨i, t⟩
  simp only [stepPart, Prod.mk.injEq]
  split_ifs with h <;> simp [h]

theorem stepPart_alone {n : ℕ} (π : ι → β) (o : ι) (x : ι × Fin (n + 1))
    (hx : stepPart π o x = stepPart π o ((o, 0) : ι × Fin (n + 1))) : x = (o, 0) :=
  (stepPart_eq_none_iff π o x).1 (hx.trans ((stepPart_eq_none_iff π o _).2 rfl))

theorem stepLam_stepPart_self {n : ℕ} (π : ι → β) (o : ι) (lam : β → ℂ) (ν : ℂ) :
    stepLam lam ν (stepPart π o ((o, 0) : ι × Fin (n + 1))) = ν := by
  simp [stepPart, stepLam]

theorem stepMat_listModel_self {n : ℕ} {A' : Matrix ι ι ℂ} {o : ι} {ν₀ : ℂ} (hval : A' o o = ν₀)
    (c : ℂ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    stepMat A' o c (listModel C) (o, 0) (o, 0) = ν₀ + c := by
  rw [stepMat_apply, hval, listModel_apply]
  simp

omit [DecidableEq ι] in
theorem IsBlockDiag.smul {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A) (c : ℂ) :
    IsBlockDiag π (c • A) := by
  intro i j hij
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

/-- `A' ⊗ 1` is block diagonal for the partition after a step, if the row and the column of `o`
vanish off `o`. -/
theorem isBlockDiag_kronecker_one_stepPart {n : ℕ} {π : ι → β} {A' : Matrix ι ι ℂ} {o : ι}
    (hD : IsBlockDiag π A') (hcol : ∀ i, i ≠ o → A' i o = 0) (hrow : ∀ j, j ≠ o → A' o j = 0) :
    IsBlockDiag (stepPart π o) (A' ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  rintro ⟨i, t⟩ ⟨j, s⟩ hne
  rw [kronecker_apply]
  by_cases hts : t = s
  · subst hts
    by_cases hi : i = o ∧ t = 0
    · have hj : j ≠ o := fun hj => hne (by simp [stepPart, hi, hj])
      rw [hi.1, hrow j hj, zero_mul]
    · by_cases hj : j = o ∧ t = 0
      · have hi' : i ≠ o := fun h' => hi ⟨h', hj.2⟩
        rw [hj.1, hcol i hi', zero_mul]
      · have hπ : π i ≠ π j := fun h' => hne (by simp [stepPart, hi, hj, h'])
        rw [hD i j hπ, zero_mul]
  · rw [one_apply_ne hts, mul_zero]

/-- `e_o e_o* ⊗ C̃` is block diagonal for the partition after a step. -/
theorem isBlockDiag_single_kronecker_listModel {n : ℕ} (π : ι → β) (o : ι)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    IsBlockDiag (stepPart π o) (single o o (1 : ℂ) ⊗ₖ listModel C) := by
  rintro ⟨i, t⟩ ⟨j, s⟩ hne
  rw [kronecker_apply, single_apply]
  by_cases hij : o = i ∧ o = j
  · obtain ⟨rfl, rfl⟩ := hij
    rw [listModel_apply]
    by_cases ht : t = 0 <;> by_cases hs : s = 0
    · exact absurd (by simp [stepPart, ht, hs]) hne
    · simp [ht, hs]
    · simp [ht, hs]
    · exact absurd (by simp [stepPart, ht, hs]) hne
  · simp [hij]

variable [Fintype ι] [Fintype κ]

theorem stepMat_sub_algebraMap (A : Matrix ι ι ℂ) (o : ι) (c : ℂ) (B : Matrix κ κ ℂ) (μ : ℂ) :
    stepMat A o c B - algebraMap ℂ (Matrix (ι × κ) (ι × κ) ℂ) μ =
      stepMat (A - algebraMap ℂ (Matrix ι ι ℂ) μ) o c B := by
  ext ⟨i, t⟩ ⟨j, s⟩
  simp only [Matrix.sub_apply, stepMat_apply, algebraMap_matrix_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hts : t = s
  · by_cases hij : i = j
    · simp only [hts, hij, and_self, ite_true, mul_one]
      ring
    · simp [hts, hij]
  · simp [hts]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem lpOp_single_kronecker_eq_zero (o : ι) (B : Matrix κ κ ℂ) (z : FinLp p (ι × κ))
    (hz : ∀ t, z (o, t) = 0) : lpOp p (single o o (1 : ℂ) ⊗ₖ B) z = 0 := by
  ext ⟨i, t⟩
  rw [lpOp_apply, PiLp.toLp_apply, single_kronecker_mulVec_apply, PiLp.zero_apply]
  split_ifs
  · exact Finset.sum_eq_zero fun s _ => by rw [hz s, mul_zero]
  · rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem lpOp_listModel_apply {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (x : FinLp p (Fin (n + 1))) (hx : x 0 = 0) :
    lpOp p (listModel C) x = lpOp p (listCore C) x := by
  rw [listModel, map_add, _root_.add_apply, lpOp_apply (single (0 : Fin (n + 1)) 0 (1 : ℂ)),
    single_mulVec_eq_smul, hx, zero_smul, toLp_zero, zero_add]

/-- **One step of a chain.** If `o` is a block of its own with value `ν₀ = lam (π o)`, `ν ∈ K`
and `676 |ν - ν₀| ≤ ε`, then the step with a nilpotent `C` with `‖(1 - P₀) C (1 - P₀)‖ ≤ 676`
is again a model, with error increased by `|ν - ν₀| ‖C - C̃‖`. -/
theorem IsModel.step {K : Set ℂ} {ε δ : ℝ} {A A' : Matrix ι ι ℂ} {π : ι → β} {lam : β → ℂ}
    {o : ι} {ν₀ ν : ℂ} (h : IsModel p K ε δ A A' π lam) (halone : ∀ i, π i = π o → i = o)
    (hval : A' o o = ν₀) (hlam : lam (π o) = ν₀) (hν : ν ∈ K) (hstep : 676 * ‖ν - ν₀‖ ≤ ε)
    {n : ℕ} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hC : IsNilpotent C)
    (hcore : ‖lpOp p (listCore C)‖ ≤ 676) :
    IsModel p K ε (δ + ‖ν - ν₀‖ * ‖lpOp p (C - listModel C)‖) (stepMat A o (ν - ν₀) C)
      (stepMat A' o (ν - ν₀) (listModel C)) (stepPart π o) (stepLam lam ν) := by
  have hε : 0 ≤ ε := le_trans (by positivity) hstep
  have hcol := col_eq_of_alone h.diag halone hval
  have hrow := row_eq_of_alone h.diag halone hval
  refine ⟨isNilpotent_kronecker_add h.nil hC o _, ?_, ?_, ?_, ?_⟩
  · -- the error
    rw [stepMat_sub_stepMat, map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_lpOp_kronecker_one_le _).trans h.err) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_lpOp_single_kronecker_le _ _) (norm_nonneg _)
  · -- block diagonal
    exact (isBlockDiag_kronecker_one_stepPart h.diag (fun i hi => by simpa [hi] using hcol i)
      (fun j hj => by simpa [hj] using hrow j)).add
      ((isBlockDiag_single_kronecker_listModel π o C).smul _)
  · -- the block values lie in `K`
    rintro (_ | b)
    · exact hν
    · exact h.mem b
  · rintro (_ | b) y hy
    · -- the new special coordinate: its column is `ν e_(o, 0)`
      show ‖lpOp p (stepMat A' o (ν - ν₀) (listModel C) - algebraMap ℂ _ ν) y‖ ≤ ε * ‖y‖
      rw [lpOp_eq_zero_of_cols _ {(o, 0)} ?_ y ?_, norm_zero]
      · exact mul_nonneg hε (norm_nonneg y)
      · rintro ⟨i, t⟩ x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [Matrix.sub_apply, stepMat_apply, hcol, algebraMap_matrix_apply, single_apply,
          listModel_apply, Matrix.one_apply]
        by_cases hi : i = o
        · subst hi
          by_cases ht : t = 0
          · subst ht
            simp
          · simp [ht]
        · simp [hi, Ne.symm hi]
      · rintro x hx
        refine hy x fun h' => hx ?_
        rw [Set.mem_singleton_iff]
        exact (stepPart_eq_none_iff π o x).1 h'
    · by_cases hb : b = π o
      · -- the rest of the row `o`: the block `ν₀ + (ν - ν₀) (1 - P₀) C (1 - P₀)`
        subst hb
        have hy' : ∀ i t, ¬(i = o ∧ t ≠ 0) → y (i, t) = 0 := by
          intro i t hit
          refine hy _ ?_
          simp only [stepPart]
          split_ifs with h'
          · simp
          · intro heq
            have hπ : π i = π o := Option.some_injective _ heq
            exact hit ⟨halone i hπ, fun ht => h' ⟨halone i hπ, ht⟩⟩
        show ‖lpOp p (stepMat A' o (ν - ν₀) (listModel C) - algebraMap ℂ _ (lam (π o))) y‖ ≤
          ε * ‖y‖
        rw [hlam, stepMat_sub_algebraMap, stepMat, map_add, map_smul, _root_.add_apply,
          _root_.smul_apply]
        have h1 : lpOp p ((A' - algebraMap ℂ (Matrix ι ι ℂ) ν₀) ⊗ₖ
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) y = 0 := by
          refine lpOp_eq_zero_of_cols _ {x | x.1 = o} ?_ y ?_
          · rintro ⟨i, t⟩ ⟨j, s⟩ hj
            have hj' : j = o := hj
            subst hj'
            rw [kronecker_apply, Matrix.sub_apply, hcol, algebraMap_matrix_apply]
            by_cases hi : i = j <;> simp [hi]
          · rintro ⟨i, t⟩ hi
            exact hy' i t fun h' => hi h'.1
        have h2 : ‖lpOp p (single o o (1 : ℂ) ⊗ₖ listModel C) y‖ ≤ 676 * ‖y‖ := by
          refine norm_lpOp_single_kronecker_apply_le o _ y (by norm_num) ?_
          rw [lpOp_listModel_apply C _ (hy' o 0 (by simp))]
          exact ((lpOp p (listCore C)).le_opNorm _).trans (by gcongr)
        rw [h1, zero_add, norm_smul]
        calc ‖ν - ν₀‖ * ‖lpOp p (single o o (1 : ℂ) ⊗ₖ listModel C) y‖
            ≤ ‖ν - ν₀‖ * (676 * ‖y‖) := by gcongr
          _ = 676 * ‖ν - ν₀‖ * ‖y‖ := by ring
          _ ≤ ε * ‖y‖ := by gcongr
      · -- an old block, tensored with the identity
        have hyo : ∀ t, y (o, t) = 0 := fun t => hy _ (by
          simp only [stepPart]
          split_ifs <;> simp [Ne.symm hb])
        have hcolS : ∀ t i, π i ≠ b → y (i, t) = 0 := fun t i hi => hy _ (by
          simp only [stepPart]
          split_ifs <;> simp [hi])
        show ‖lpOp p (stepMat A' o (ν - ν₀) (listModel C) - algebraMap ℂ _ (lam b)) y‖ ≤ ε * ‖y‖
        rw [stepMat_sub_algebraMap, stepMat, map_add, map_smul, _root_.add_apply,
          _root_.smul_apply, lpOp_single_kronecker_eq_zero o _ y hyo, smul_zero, add_zero]
        exact norm_lpOp_kronecker_one_apply_le _ y hε fun t =>
          h.near b _ fun i hi => hcolS t i hi

end Step

/-! ### Chains -/

/-- `ν` is the end of a chain of list models in `K`: for every `δ > 0` there is a model whose
special coordinate `o` is a block of its own with value `ν`. -/
def IsChainEnd (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Set ℂ) (ε : ℝ) (ν : ℂ) : Prop :=
  ∀ δ > 0, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A A' : Matrix ι ι ℂ) (β : Type)
    (π : ι → β) (lam : β → ℂ) (o : ι),
    IsModel p K ε δ A A' π lam ∧ (∀ i, π i = π o → i = o) ∧ A' o o = ν ∧ lam (π o) = ν

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set ℂ} {ε : ℝ}

theorem isChainEnd_zero (hε : 0 ≤ ε) (h0 : (0 : ℂ) ∈ K) : IsChainEnd p K ε 0 :=
  fun _ hδ => ⟨Unit, inferInstance, inferInstance, 0, 0, Unit, fun _ => (), fun _ => 0, (),
    isModel_zero hε hδ.le h0 Unit, fun _ _ => rfl, rfl, rfl⟩

theorem IsChainEnd.step {ν₀ ν : ℂ} (h : IsChainEnd p K ε ν₀) (hν : ν ∈ K)
    (hstep : 676 * ‖ν - ν₀‖ ≤ ε) : IsChainEnd p K ε ν := by
  intro δ hδ
  obtain ⟨ι, _, _, A, A', β, π, lam, o, hM, halone, hval, hlam⟩ := h (δ / 2) (by positivity)
  have hpos : 0 < ‖ν - ν₀‖ + 1 := by positivity
  obtain ⟨n, C, hCnil, hCerr, hCcore⟩ :=
    exists_listModel p (δ := δ / 2 / (‖ν - ν₀‖ + 1)) (by positivity)
  refine ⟨ι × Fin (n + 1), inferInstance, inferInstance, _, _, Option β, stepPart π o,
    stepLam lam ν, (o, 0), (hM.step halone hval hlam hν hstep hCnil hCcore).mono_err ?_,
    stepPart_alone π o, ?_, stepLam_stepPart_self π o lam ν⟩
  · calc δ / 2 + ‖ν - ν₀‖ * ‖lpOp p (C - listModel C)‖
        ≤ δ / 2 + (‖ν - ν₀‖ + 1) * (δ / 2 / (‖ν - ν₀‖ + 1)) := by
          gcongr
          linarith
      _ = δ := by rw [mul_div_cancel₀ _ hpos.ne']; ring
  · rw [stepMat_listModel_self hval]
    ring

theorem isChainEnd_of_reach (hε : 0 ≤ ε) (h0 : (0 : ℂ) ∈ K) {ν : ℂ}
    (h : Relation.ReflTransGen (fun a b : ℂ => b ∈ K ∧ 676 * ‖b - a‖ ≤ ε) 0 ν) :
    IsChainEnd p K ε ν := by
  induction h with
  | refl => exact isChainEnd_zero hε h0
  | tail _ hbc ih => exact ih.step hbc.1 hbc.2

/-- **Every point of a connected `K ∋ 0` is the end of a chain.** -/
theorem isChainEnd_of_mem (hK : IsPreconnected K) (h0 : (0 : ℂ) ∈ K) (hε : 0 < ε) {ν : ℂ}
    (hν : ν ∈ K) : IsChainEnd p K ε ν := by
  have hreach : Relation.ReflTransGen (fun a b : ℂ => b ∈ K ∧ 676 * ‖b - a‖ ≤ ε) 0 ν := by
    refine hK.induction₂'
      (fun x y => Relation.ReflTransGen (fun a b : ℂ => b ∈ K ∧ 676 * ‖b - a‖ ≤ ε) x y)
      (fun x hx => ?_) (fun x y z _ _ _ hxy hyz => hxy.trans hyz) h0 hν
    have hball : ∀ᶠ y in 𝓝[K] x, y ∈ Metric.ball x (ε / 676) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity))
    filter_upwards [eventually_mem_nhdsWithin, hball] with y hyK hyx
    rw [Metric.mem_ball, dist_eq_norm] at hyx
    refine ⟨.single ⟨hyK, by linarith⟩, .single ⟨hx, ?_⟩⟩
    rw [norm_sub_rev]
    linarith
  exact isChainEnd_of_reach hε.le h0 hreach

end TransitiveOperators
