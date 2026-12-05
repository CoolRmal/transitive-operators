module

public import Mathlib
public import TransitiveOperators.FunLp.Indicators

/-!
# Intervals for the coordinates of a splitting tree

Let `ι m` be finite coordinate types and `ch m : ι m × Fin (k m) ↪ ι (m + 1)` the children maps
of a splitting tree; the coordinates of level `m + 1` outside the range of `ch m` are the *new
roots* of step `m` (`newRoots`). We assign to every coordinate `c` of level `m` an interval
`intv ch m c = [left, left + len)` of positive length (`len_pos`):

* the coordinates of level `0` share `[0, 1/2)` in equal consecutive parts;
* the new roots of step `m` share `[1 - 2^{-(m+1)}, 1 - 2^{-(m+2)})` in equal consecutive parts
  (in the order of an enumeration of `newRoots ch m`);
* the child `ch m (c, j)` gets the `j`-th of the `k m` equal consecutive parts of the interval
  of `c`.

Then the intervals of level `m` lie in `[0, 1 - 2^{-(m+1)})` (`left_add_len_le`), are pairwise
disjoint (`pairwise_disjoint_intv`), have total length `1 - 2^{-(m+1)}` (`sum_len`), and the
interval of `c` is the disjoint union of the intervals of its children
(`sum_indicator_intv_ch`). If infinitely many steps split (`2 ≤ k m`), all intervals of some
level beyond any given one are shorter than any given `δ > 0` (`exists_len_lt`).
-/

@[expose] public section

noncomputable section

open Function

namespace TransitiveOperators

namespace TreeInterval

variable {ι : ℕ → Type} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)] {k : ℕ → ℕ}
  (ch : ∀ m, ι m × Fin (k m) ↪ ι (m + 1))

/-! ### The definitions -/

/-- The new roots of step `m`: the coordinates of level `m + 1` that are not children. -/
def newRoots (m : ℕ) : Finset (ι (m + 1)) := (Finset.univ.map (ch m))ᶜ

/-- The common length of the intervals of the new roots of step `m`: they share
`[1 - 2^{-(m+1)}, 1 - 2^{-(m+2)})` equally. -/
def rootLen (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (m + 2) / (newRoots ch m).card

/-- The position of a new root of step `m` in an enumeration of the new roots. -/
def rootSlot (m : ℕ) (i : ι (m + 1)) : ℕ :=
  if h : i ∈ newRoots ch m then (newRoots ch m).equivFin ⟨i, h⟩ else 0

/-- The length of the interval of the coordinate `c` of level `m`. -/
def len : ∀ m, ι m → ℝ
  | 0 => fun _ ↦ (2 * Fintype.card (ι 0) : ℝ)⁻¹
  | m + 1 => extend (ch m) (fun cj ↦ len m cj.1 / k m) fun _ ↦ rootLen ch m

/-- The left endpoint of the interval of the coordinate `c` of level `m`. -/
def left : ∀ m, ι m → ℝ
  | 0 => fun c ↦ (Fintype.equivFin (ι 0) c : ℕ) * len ch 0 c
  | m + 1 => extend (ch m) (fun cj ↦ left m cj.1 + (cj.2 : ℕ) * (len ch m cj.1 / k m))
      fun i ↦ 1 - (2 : ℝ)⁻¹ ^ (m + 1) + rootSlot ch m i * rootLen ch m

/-- The interval `[left, left + len)` of the coordinate `c` of level `m`. -/
def intv (m : ℕ) (c : ι m) : Set ℝ := Set.Ico (left ch m c) (left ch m c + len ch m c)

/-! ### Unfolding the definitions -/

theorem mem_newRoots {m : ℕ} {i : ι (m + 1)} : i ∈ newRoots ch m ↔ i ∉ Set.range (ch m) := by
  simp [newRoots]

theorem eq_ch_or_mem_newRoots {m : ℕ} (i : ι (m + 1)) :
    (∃ c j, ch m (c, j) = i) ∨ i ∈ newRoots ch m := by
  by_cases h : i ∈ Set.range (ch m)
  · obtain ⟨⟨c, j⟩, rfl⟩ := h
    exact Or.inl ⟨c, j, rfl⟩
  · exact Or.inr ((mem_newRoots ch).2 h)

theorem card_newRoots_pos {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    0 < (newRoots ch m).card :=
  Finset.card_pos.2 ⟨i, hi⟩

theorem rootSlot_lt {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    rootSlot ch m i < (newRoots ch m).card := by
  rw [rootSlot, dite_eq_left hi]
  exact Fin.isLt _

theorem rootSlot_injOn {m : ℕ} {i i' : ι (m + 1)} (hi : i ∈ newRoots ch m)
    (hi' : i' ∈ newRoots ch m) (h : rootSlot ch m i = rootSlot ch m i') : i = i' := by
  rw [rootSlot, dite_eq_left hi, rootSlot, dite_eq_left hi'] at h
  exact congrArg Subtype.val ((newRoots ch m).equivFin.injective (Fin.ext h))

theorem len_zero (c : ι 0) : len ch 0 c = (2 * Fintype.card (ι 0) : ℝ)⁻¹ := rfl

theorem left_zero (c : ι 0) :
    left ch 0 c = (Fintype.equivFin (ι 0) c : ℕ) * (2 * Fintype.card (ι 0) : ℝ)⁻¹ := rfl

@[simp]
theorem len_ch (m : ℕ) (c : ι m) (j : Fin (k m)) :
    len ch (m + 1) (ch m (c, j)) = len ch m c / k m :=
  (ch m).injective.extend_apply _ _ (c, j)

@[simp]
theorem left_ch (m : ℕ) (c : ι m) (j : Fin (k m)) :
    left ch (m + 1) (ch m (c, j)) = left ch m c + (j : ℕ) * (len ch m c / k m) :=
  (ch m).injective.extend_apply _ _ (c, j)

theorem len_of_mem_newRoots {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    len ch (m + 1) i = rootLen ch m :=
  extend_apply' _ _ _ ((mem_newRoots ch).1 hi)

theorem left_of_mem_newRoots {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    left ch (m + 1) i = 1 - (2 : ℝ)⁻¹ ^ (m + 1) + rootSlot ch m i * rootLen ch m :=
  extend_apply' _ _ _ ((mem_newRoots ch).1 hi)

/-! ### Lengths and positions -/

theorem rootLen_pos {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) : 0 < rootLen ch m := by
  have := card_newRoots_pos ch hi
  unfold rootLen
  positivity

theorem len_pos : ∀ (m : ℕ) (c : ι m), 0 < len ch m c
  | 0, c => by
    have : 0 < Fintype.card (ι 0) := Fintype.card_pos_iff.2 ⟨c⟩
    rw [len_zero]
    positivity
  | m + 1, i => by
    rcases eq_ch_or_mem_newRoots ch i with ⟨c, j, rfl⟩ | hi
    · rw [len_ch]
      exact div_pos (len_pos m c) (Nat.cast_pos.2 j.pos)
    · rw [len_of_mem_newRoots ch hi]
      exact rootLen_pos ch hi

theorem len_nonneg (m : ℕ) (c : ι m) : 0 ≤ len ch m c := (len_pos ch m c).le

/-- The `k` equal parts of a nonnegative length `l` fill it: `(j + 1) (l / k) ≤ l`. -/
theorem parts_le {l : ℝ} (hl : 0 ≤ l) {n : ℕ} (j : Fin n) :
    (j : ℕ) * (l / n) + l / n ≤ l := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h1 : (((j : ℕ) : ℝ) + 1) * (l / n) ≤ n * (l / n) :=
    mul_le_mul_of_nonneg_right hj (div_nonneg hl hn.le)
  rw [mul_div_cancel₀ _ hn.ne'] at h1
  linarith

theorem rootSlot_le {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    rootSlot ch m i * rootLen ch m + rootLen ch m ≤ (2 : ℝ)⁻¹ ^ (m + 2) := by
  have hN : (0 : ℝ) < (newRoots ch m).card := Nat.cast_pos.2 (card_newRoots_pos ch hi)
  have hj : (rootSlot ch m i : ℝ) + 1 ≤ (newRoots ch m).card := by
    exact_mod_cast rootSlot_lt ch hi
  have h1 : ((rootSlot ch m i : ℝ) + 1) * rootLen ch m ≤ (newRoots ch m).card * rootLen ch m :=
    mul_le_mul_of_nonneg_right hj (rootLen_pos ch hi).le
  rw [rootLen, mul_div_cancel₀ _ hN.ne'] at h1
  rw [rootLen] at *
  linarith

theorem two_inv_pow_succ_le (m : ℕ) : (2 : ℝ)⁻¹ ^ (m + 2) ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The interval of a coordinate of level `m` lies in `[0, 1 - 2^{-(m+1)})`. -/
theorem left_nonneg_and_le : ∀ (m : ℕ) (c : ι m),
    0 ≤ left ch m c ∧ left ch m c + len ch m c ≤ 1 - (2 : ℝ)⁻¹ ^ (m + 1)
  | 0, c => by
    have hN : (0 : ℝ) < Fintype.card (ι 0) := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
    have hj : ((Fintype.equivFin (ι 0) c : ℕ) : ℝ) + 1 ≤ Fintype.card (ι 0) := by
      exact_mod_cast (Fintype.equivFin (ι 0) c).isLt
    have h1 : (((Fintype.equivFin (ι 0) c : ℕ) : ℝ) + 1) * (2 * Fintype.card (ι 0) : ℝ)⁻¹ ≤
        Fintype.card (ι 0) * (2 * Fintype.card (ι 0) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    have h2 : (Fintype.card (ι 0) : ℝ) * (2 * Fintype.card (ι 0) : ℝ)⁻¹ = 2⁻¹ := by
      field_simp
    have h3 : (1 : ℝ) - 2⁻¹ ^ (0 + 1) = 2⁻¹ := by norm_num
    rw [left_zero, len_zero, h3]
    exact ⟨by positivity, by linarith⟩
  | m + 1, i => by
    rcases eq_ch_or_mem_newRoots ch i with ⟨c, j, rfl⟩ | hi
    · obtain ⟨h0, h1⟩ := left_nonneg_and_le m c
      rw [left_ch, len_ch]
      have h2 := parts_le (len_nonneg ch m c) j
      have h3 := two_inv_pow_succ_le m
      have h4 : 0 ≤ ((j : ℕ) : ℝ) * (len ch m c / k m) := by
        have := len_nonneg ch m c
        positivity
      constructor <;> linarith
    · rw [left_of_mem_newRoots ch hi, len_of_mem_newRoots ch hi]
      have h1 := rootSlot_le ch hi
      have h2 : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : 0 ≤ (rootSlot ch m i : ℝ) * rootLen ch m := by
        have := (rootLen_pos ch hi).le
        positivity
      have h4 : (2 : ℝ)⁻¹ ^ (m + 2) = 2⁻¹ ^ (m + 1) * 2⁻¹ := pow_succ _ _
      constructor <;> linarith

theorem left_nonneg (m : ℕ) (c : ι m) : 0 ≤ left ch m c := (left_nonneg_and_le ch m c).1

theorem left_add_len_le (m : ℕ) (c : ι m) :
    left ch m c + len ch m c ≤ 1 - (2 : ℝ)⁻¹ ^ (m + 1) :=
  (left_nonneg_and_le ch m c).2

/-! ### The intervals -/

theorem measurableSet_intv (m : ℕ) (c : ι m) : MeasurableSet (intv ch m c) := measurableSet_Ico

theorem left_mem_intv (m : ℕ) (c : ι m) : left ch m c ∈ intv ch m c :=
  ⟨le_rfl, lt_add_of_pos_right _ (len_pos ch m c)⟩

theorem intv_subset_Ico (m : ℕ) (c : ι m) :
    intv ch m c ⊆ Set.Ico 0 (1 - (2 : ℝ)⁻¹ ^ (m + 1)) :=
  Set.Ico_subset_Ico (left_nonneg ch m c) (left_add_len_le ch m c)

theorem intv_subset_Icc (m : ℕ) (c : ι m) : intv ch m c ⊆ Set.Icc 0 1 := by
  refine (intv_subset_Ico ch m c).trans (Set.Ico_subset_Icc_self.trans
    (Set.Icc_subset_Icc le_rfl ?_))
  have : (0 : ℝ) ≤ 2⁻¹ ^ (m + 1) := by positivity
  linarith

theorem intv_ch_subset (m : ℕ) (c : ι m) (j : Fin (k m)) :
    intv ch (m + 1) (ch m (c, j)) ⊆ intv ch m c := by
  rw [intv, intv, left_ch, len_ch]
  have h1 := parts_le (len_nonneg ch m c) j
  have h2 : 0 ≤ ((j : ℕ) : ℝ) * (len ch m c / k m) := by
    have := len_nonneg ch m c
    positivity
  exact Set.Ico_subset_Ico (by linarith) (by linarith)

theorem intv_of_mem_newRoots_subset {m : ℕ} {i : ι (m + 1)} (hi : i ∈ newRoots ch m) :
    intv ch (m + 1) i ⊆ Set.Ici (1 - (2 : ℝ)⁻¹ ^ (m + 1)) := by
  intro t ht
  have h1 := ht.1
  rw [left_of_mem_newRoots ch hi] at h1
  have h2 : 0 ≤ (rootSlot ch m i : ℝ) * rootLen ch m := by
    have := (rootLen_pos ch hi).le
    positivity
  exact Set.mem_Ici.2 (by linarith)

/-- The intervals of the coordinates of one level are pairwise disjoint. -/
theorem pairwise_disjoint_intv : ∀ m, Pairwise (Disjoint on intv ch m)
  | 0 => fun c c' hcc' => by
    have hne : (Fintype.equivFin (ι 0) c : ℕ) ≠ (Fintype.equivFin (ι 0) c' : ℕ) :=
      fun h ↦ hcc' ((Fintype.equivFin (ι 0)).injective (Fin.ext h))
    have := disjoint_Ico_parts 0 (len_nonneg ch 0 c) hne
    simpa only [onFun, intv, left_zero, len_zero, zero_add] using this
  | m + 1 => fun i i' hii' => by
    have hchild_root : ∀ (c : ι m) (j : Fin (k m)) {i : ι (m + 1)}, i ∈ newRoots ch m →
        Disjoint (intv ch (m + 1) (ch m (c, j))) (intv ch (m + 1) i) := fun c j i hi ↦
      Set.disjoint_of_subset ((intv_ch_subset ch m c j).trans
        ((intv_subset_Ico ch m c).trans Set.Ico_subset_Iio_self))
        (intv_of_mem_newRoots_subset ch hi) (Set.Iio_disjoint_Ici le_rfl)
    rcases eq_ch_or_mem_newRoots ch i with ⟨c, j, rfl⟩ | hi <;>
      rcases eq_ch_or_mem_newRoots ch i' with ⟨c', j', rfl⟩ | hi'
    · by_cases hcc : c = c'
      · subst hcc
        have hjj : (j : ℕ) ≠ j' := fun h ↦ hii' (by rw [Fin.ext h])
        have := disjoint_Ico_parts (left ch m c) (div_nonneg (len_nonneg ch m c) (k m).cast_nonneg)
          hjj
        simpa only [onFun, intv, left_ch, len_ch] using this
      · exact (pairwise_disjoint_intv m hcc).mono (intv_ch_subset ch m c j)
          (intv_ch_subset ch m c' j')
    · exact hchild_root c j hi'
    · exact (hchild_root c' j' hi).symm
    · have hne : rootSlot ch m i ≠ rootSlot ch m i' := fun h ↦ hii' (rootSlot_injOn ch hi hi' h)
      have := disjoint_Ico_parts (1 - (2 : ℝ)⁻¹ ^ (m + 1)) (rootLen_pos ch hi).le hne
      simpa only [onFun, intv, left_of_mem_newRoots ch hi, left_of_mem_newRoots ch hi',
        len_of_mem_newRoots ch hi, len_of_mem_newRoots ch hi'] using this

/-- The interval of `c` is the disjoint union of the intervals of its children. -/
theorem sum_indicator_intv_ch {M : Type*} [AddCommMonoid M] {m : ℕ} (hk : 0 < k m) (c : ι m)
    (f : ℝ → M) (t : ℝ) :
    ∑ j : Fin (k m), (intv ch (m + 1) (ch m (c, j))).indicator f t = (intv ch m c).indicator f t
    := by
  have := sum_indicator_Ico_parts f (left ch m c)
    (div_nonneg (len_nonneg ch m c) (k m).cast_nonneg) (k m) t
  rw [mul_div_cancel₀ _ (Nat.cast_pos.2 hk).ne'] at this
  simpa only [intv, left_ch, len_ch] using this

/-! ### Total length -/

/-- The intervals of level `m` have total length `1 - 2^{-(m+1)}`. -/
theorem sum_len (h0 : Nonempty (ι 0)) (hk : ∀ m, 0 < k m)
    (hroots : ∀ m, ∃ i, i ∉ Set.range (ch m)) :
    ∀ m, ∑ c, len ch m c = 1 - (2 : ℝ)⁻¹ ^ (m + 1)
  | 0 => by
    have hN : (0 : ℝ) < Fintype.card (ι 0) := by exact_mod_cast Fintype.card_pos_iff.2 h0
    simp only [len_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    norm_num
  | m + 1 => by
    obtain ⟨i₀, hi₀⟩ := hroots m
    have hN : (0 : ℝ) < (newRoots ch m).card :=
      Nat.cast_pos.2 (card_newRoots_pos ch ((mem_newRoots ch).2 hi₀))
    have hkm : (0 : ℝ) < k m := Nat.cast_pos.2 (hk m)
    rw [← Finset.sum_add_sum_compl (Finset.univ.map (ch m)), Finset.sum_map]
    change _ + ∑ i ∈ newRoots ch m, len ch (m + 1) i = _
    rw [Finset.sum_congr rfl fun i hi ↦ len_of_mem_newRoots ch hi, Finset.sum_const,
      nsmul_eq_mul, rootLen, mul_div_cancel₀ _ hN.ne', Fintype.sum_prod_type]
    simp only [len_ch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hkm.ne']
    rw [sum_len h0 hk hroots m, pow_succ (2⁻¹ : ℝ) (m + 1)]
    ring

/-! ### Short intervals -/

/-- Beyond level `M`, every interval is shorter than `2^{-(M+2)}` or than the reciprocal of the
number of descendants of a coordinate of level `M`. -/
theorem len_le_max (M : ℕ) : ∀ m, M ≤ m → ∀ c : ι m,
    len ch m c ≤ max ((2 : ℝ)⁻¹ ^ (M + 2)) ((∏ j ∈ Finset.Ico M m, k j : ℕ) : ℝ)⁻¹ := by
  refine Nat.le_induction ?_ ?_
  · intro c
    have h1 : len ch M c ≤ 1 := by
      have := left_add_len_le ch M c
      have := left_nonneg ch M c
      have : (0 : ℝ) ≤ 2⁻¹ ^ (M + 1) := by positivity
      linarith
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_one, inv_one]
    exact h1.trans (le_max_right _ _)
  · intro m hMm ih i
    rcases eq_ch_or_mem_newRoots ch i with ⟨c, j, rfl⟩ | hi
    · rw [len_ch, Finset.prod_Ico_succ_top hMm, Nat.cast_mul, mul_inv]
      have hk : (1 : ℝ) ≤ k m := by exact_mod_cast j.pos
      have hk0 : (0 : ℝ) < k m := by linarith
      rcases le_max_iff.1 (ih c) with h | h
      · refine le_max_of_le_left ?_
        calc len ch m c / k m ≤ len ch m c := div_le_self (len_nonneg ch m c) hk
          _ ≤ _ := h
      · refine le_max_of_le_right ?_
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right h hk0.le
    · rw [len_of_mem_newRoots ch hi]
      refine le_max_of_le_left ?_
      have hN : (1 : ℝ) ≤ (newRoots ch m).card := by
        exact_mod_cast card_newRoots_pos ch hi
      calc rootLen ch m ≤ (2 : ℝ)⁻¹ ^ (m + 2) := div_le_self (by positivity) hN
        _ ≤ (2 : ℝ)⁻¹ ^ (M + 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- With infinitely many splitting steps, the numbers of descendants grow beyond every bound. -/
theorem exists_two_pow_le_prod (hk : ∀ m, 0 < k m) (hsplits : ∀ N, ∃ m, N ≤ m ∧ 2 ≤ k m)
    (M : ℕ) : ∀ n : ℕ, ∃ m, M ≤ m ∧ 2 ^ n ≤ ∏ j ∈ Finset.Ico M m, k j
  | 0 => ⟨M, le_rfl, by simp⟩
  | n + 1 => by
    obtain ⟨m, hMm, hm⟩ := exists_two_pow_le_prod hk hsplits M n
    obtain ⟨m', hmm', hm'⟩ := hsplits m
    refine ⟨m' + 1, by omega, ?_⟩
    rw [← Finset.prod_Ico_consecutive _ hMm (by omega : m ≤ m' + 1), pow_succ]
    exact Nat.mul_le_mul hm (hm'.trans (Finset.single_le_prod (fun j _ ↦ hk j)
      (Finset.mem_Ico.2 ⟨hmm', Nat.lt_succ_self m'⟩)))

/-- With infinitely many splitting steps, beyond any level there is a level all of whose
intervals are shorter than `δ`. -/
theorem exists_len_lt (hk : ∀ m, 0 < k m) (hsplits : ∀ N, ∃ m, N ≤ m ∧ 2 ≤ k m) {δ : ℝ}
    (hδ : 0 < δ) (M₀ : ℕ) : ∃ m, M₀ ≤ m ∧ ∀ c : ι m, len ch m c < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨m, hMm, hm⟩ := exists_two_pow_le_prod hk hsplits (max n M₀) n
  refine ⟨m, (le_max_right _ _).trans hMm, fun c ↦ (len_le_max ch _ m hMm c).trans_lt
    (max_lt ?_ ?_)⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : n ≤ max n M₀ + 2)).trans_lt hn
  · have h2 : (2 : ℝ) ^ n ≤ ((∏ j ∈ Finset.Ico (max n M₀) m, k j : ℕ) : ℝ) := by
      exact_mod_cast hm
    calc ((∏ j ∈ Finset.Ico (max n M₀) m, k j : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
          inv_anti₀ (by positivity) h2
      _ = (2 : ℝ)⁻¹ ^ n := (inv_pow _ _).symm
      _ < δ := hn

end TreeInterval

end TransitiveOperators
