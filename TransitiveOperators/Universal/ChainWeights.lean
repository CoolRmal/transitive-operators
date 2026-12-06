module

public import Mathlib

/-! # Scalar weights for a graded chain -/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

/-- A finite list of factors in `(0,1]` gives nondecreasing positive weights whose
successive ratios are the reciprocals of the factors. -/
theorem exists_chainWeights {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ j, 0 < a j ∧ a j ≤ 1) :
    ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ Monotone w ∧
      ∀ j : Fin n, w j.succ / w j.castSucc = (a j)⁻¹ := by
  let f (k : ℕ) : ℝ := if h : k < n then a ⟨k, h⟩ else 1
  have hf (k) : 0 < f k ∧ f k ≤ 1 := by
    dsimp [f]
    split
    · exact ha _
    · exact ⟨zero_lt_one, le_rfl⟩
  let W (m : ℕ) : ℝ := ∏ k ∈ Finset.range m, f k
  have hW (m) : 0 < W m :=
    Finset.prod_pos fun k _ => (hf k).1
  have hWa : Antitone W := antitone_nat_of_succ_le fun m => by
    change W (m + 1) ≤ W m
    rw [show W (m + 1) = W m * f m from Finset.prod_range_succ _ _]
    exact mul_le_of_le_one_right (hW m).le (hf m).2
  refine ⟨fun i => (W i.val)⁻¹, fun i => inv_pos.mpr (hW i.val), ?_, ?_⟩
  · intro i j hij
    exact inv_anti₀ (hW j.val) (hWa hij)
  · intro j
    change (W (j.val + 1))⁻¹ / (W j.val)⁻¹ = (a j)⁻¹
    rw [show W (j.val + 1) = W j.val * a j by
      simpa [W, f, j.isLt] using Finset.prod_range_succ f j.val]
    field_simp [(hW j.val).ne', (ha j).1.ne']

/-- A sequence of lists with entries uniformly bounded above and away from zero has
an infinite subsequence on which each entry is as close as desired to a fixed value,
in relative error. -/
theorem exists_subseq_chainWeights {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (c : ℕ → Fin n → ℝ) (hc : ∀ m j, δ ≤ c m j ∧ c m j ≤ 1) :
    ∃ a : Fin n → ℝ, (∀ j, 0 < a j ∧ a j ≤ 1) ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧
        ∀ m j, ‖(a j)⁻¹ * c (f m) j - 1‖ ≤ ε := by
  classical
  let K := Set.pi (Set.univ : Set (Fin n)) fun _ => Set.Icc δ 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcK (m) : c m ∈ K := Set.mem_pi.mpr fun j _ => hc m j
  obtain ⟨a, ha, f, hf, hlim⟩ := hK.tendsto_subseq hcK
  have ha' (j : Fin n) : δ ≤ a j ∧ a j ≤ 1 :=
    Set.mem_pi.mp ha j (Set.mem_univ j)
  have he (j : Fin n) : ∀ᶠ m in atTop, ‖(a j)⁻¹ * c (f m) j - 1‖ < ε := by
    have hlim' : Tendsto (fun m => c (f m) j) atTop (𝓝 (a j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hlim
    have ha0 : a j ≠ 0 := (hδ.trans_le (ha' j).1).ne'
    have h0 := ((tendsto_const_nhds (x := (a j)⁻¹)).mul hlim').sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [inv_mul_cancel₀ ha0, sub_self] at h0
    exact (h0.norm).eventually (gt_mem_nhds (by simpa using hε))
  have hall : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, ‖(a j)⁻¹ * c (f m) j - 1‖ < ε :=
    Filter.eventually_all.mpr he
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨a, fun j => ⟨hδ.trans_le (ha' j).1, (ha' j).2⟩,
    fun m => f (N + m), fun _ _ h => hf (Nat.add_lt_add_left h _), ?_⟩
  exact fun m j => (hN (N + m) (Nat.le_add_right _ _) j).le

end TransitiveOperators
