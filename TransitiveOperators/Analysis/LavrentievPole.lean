module

public import TransitiveOperators.Analysis.LavrentievLog

/-!
# Pushing poles (Runge)

For a compact set `K ⊆ ℂ`, `polyClosure K` is the uniform closure `P(K)` of the polynomial
functions in `C(K, ℂ)`, and `GoodPole K ζ` says that `w ↦ (ζ - w)⁻¹` belongs to `P(K)`.

* `goodPole_of_mul_eq`: if `a, x ∈ P(K)`, `‖x‖ < 1` and `a(w) (ζ - w) = 1 - x(w)` on `K`, then
  `(ζ - w)⁻¹ = a(w) ∑ x(w)ⁿ` and `ζ` is a good pole (`P(K)` is a closed subalgebra).
* `goodPole_of_norm_lt`: points beyond `sup_K |w|` are good poles (geometric series in `w / ζ`).
* `GoodPole.of_lt_infDist`: if `ζ₀` is a good pole and `|ζ - ζ₀| < dist(ζ₀, K)`, so is `ζ`
  (geometric series in `(ζ₀ - ζ) / (ζ₀ - w)`).
* `goodPole_of_logs`: if `w ↦ w - ζ` has a continuous logarithm on `K` for every `ζ ∉ K`, then
  every `ζ ∉ K` is a good pole. The bad poles form a bounded set whose frontier lies in `K`, which
  `false_of_log_of_frontier_subset` rules out; this replaces the connectedness of `ℂ \ K`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- The uniform closure `P(K)` of the polynomial functions on `K`. -/
abbrev polyClosure (K : Set ℂ) [CompactSpace K] : Subalgebra ℂ C(K, ℂ) :=
  (polynomialFunctions K).topologicalClosure

/-- `ζ` is a good pole for `K`: the function `w ↦ (ζ - w)⁻¹` on `K` belongs to `P(K)`. -/
def GoodPole (K : Set ℂ) [CompactSpace K] (ζ : ℂ) : Prop :=
  ∃ F ∈ polyClosure K, ∀ w : K, F w = (ζ - w)⁻¹

variable {K : Set ℂ}

theorem toContinuousMapOn_mem_polyClosure [CompactSpace K] (p : Polynomial ℂ) :
    p.toContinuousMapOn K ∈ polyClosure K :=
  Subalgebra.le_topologicalClosure _ ⟨p, Algebra.mem_top, rfl⟩

theorem restrict_id_mem_polyClosure [CompactSpace K] :
    ContinuousMap.restrict K (ContinuousMap.id ℂ) ∈ polyClosure K := by
  rw [← Polynomial.toContinuousMapOn_X_eq_restrict_id]
  exact toContinuousMapOn_mem_polyClosure _

/-- The geometric series criterion for good poles. -/
theorem goodPole_of_mul_eq [CompactSpace K] {ζ : ℂ} {a x : C(K, ℂ)} (ha : a ∈ polyClosure K)
    (hx : x ∈ polyClosure K) (hxn : ‖x‖ < 1) (hax : ∀ w : K, a w * (ζ - w) = 1 - x w) :
    GoodPole K ζ := by
  have hsum := summable_geometric_of_norm_lt_one hxn
  have hS : ∑' n, x ^ n ∈ polyClosure K :=
    (polynomialFunctions K).isClosed_topologicalClosure.mem_of_tendsto
      hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun n =>
        Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ hx i)
  refine ⟨a * ∑' n, x ^ n, Subalgebra.mul_mem _ ha hS, fun w => ?_⟩
  have h1 := congrArg (fun g : C(K, ℂ) => g w) (mul_neg_geom_series x hxn)
  simp only [_root_.mul_apply, _root_.sub_apply, _root_.one_apply] at h1
  rw [← hax w] at h1
  rw [_root_.mul_apply]
  exact eq_inv_of_mul_eq_one_left (by rw [← h1]; ring)

/-- Points beyond `sup_K |w|` are good poles. -/
theorem goodPole_of_norm_lt [CompactSpace K] {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    {ζ : ℂ} (hζ : R < ‖ζ‖) : GoodPole K ζ := by
  have hζ0 : 0 < ‖ζ‖ := hR0.trans_lt hζ
  refine goodPole_of_mul_eq (a := algebraMap ℂ C(K, ℂ) ζ⁻¹)
    (x := ζ⁻¹ • ContinuousMap.restrict K (ContinuousMap.id ℂ)) (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.smul_mem _ restrict_id_mem_polyClosure _) ?_ fun w => ?_
  · refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun w => ?_)
      ((div_lt_one hζ0).2 hζ)
    simp only [_root_.smul_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hR w w.2) (norm_nonneg _)
  · have hζ0' : ζ ≠ 0 := norm_pos_iff.1 hζ0
    simp only [_root_.algebraMap_apply, _root_.smul_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp

/-- **Pushing a pole**: a point closer to a good pole `ζ₀` than `ζ₀` is to `K` is a good pole. -/
theorem GoodPole.of_lt_infDist [CompactSpace K] {ζ₀ ζ : ℂ} (h : GoodPole K ζ₀)
    (hζ : ‖ζ - ζ₀‖ < infDist ζ₀ K) : GoodPole K ζ := by
  obtain ⟨F, hF, hFw⟩ := h
  have hd : 0 < infDist ζ₀ K := (norm_nonneg _).trans_lt hζ
  have hdist : ∀ w : K, infDist ζ₀ K ≤ ‖ζ₀ - w‖ := fun w => by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem w.2
  have hne : ∀ w : K, ζ₀ - (w : ℂ) ≠ 0 := fun w h => by
    have := hdist w
    rw [h, norm_zero] at this
    linarith
  refine goodPole_of_mul_eq (a := F) (x := (ζ₀ - ζ) • F) hF (Subalgebra.smul_mem _ hF _) ?_
    fun w => ?_
  · have h1 : ‖ζ₀ - ζ‖ / infDist ζ₀ K < 1 := by rw [div_lt_one hd, norm_sub_rev]; exact hζ
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun w => ?_) h1
    rw [_root_.smul_apply, hFw w, smul_eq_mul, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hdist w)
  · rw [_root_.smul_apply, hFw w, smul_eq_mul]
    field_simp [hne w]
    ring

/-- **Runge's theorem for trees**: if `w ↦ w - ζ` has a continuous logarithm on the compact set
`K` for every `ζ ∉ K`, then every `ζ ∉ K` is a good pole. -/
theorem goodPole_of_logs [CompactSpace K]
    (hlog : ∀ ζ ∉ K, ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ w ∈ K, exp (L w) = w - ζ) :
    ∀ ζ ∉ K, GoodPole K ζ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact fun ζ _ => ⟨0, Subalgebra.zero_mem _, fun w =>
      (Set.eq_empty_iff_forall_notMem.1 hK0 w w.2).elim⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ζ₀, hζ₀K, hζ₀⟩ := hcon
  -- the bad poles
  set V := {ζ | ζ ∉ K ∧ ¬GoodPole K ζ} with hV
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨w₀, hw₀⟩ := hKne
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR hw₀)
  have hVb : Bornology.IsBounded V := (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
    fun ζ hζ => by
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      push Not at h
      exact hζ.2 (goodPole_of_norm_lt hR0 (fun w hw => by simpa using hR hw) h)
  have hfr : frontier V ⊆ K := by
    intro ζ hζ
    by_contra hζK
    have hd : 0 < infDist ζ K := (hK.isClosed.notMem_iff_infDist_pos ⟨w₀, hw₀⟩).1 hζK
    by_cases hg : GoodPole K ζ
    · -- the ball of radius `infDist ζ K` about `ζ` consists of good poles
      obtain ⟨b, hbV, hb⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hζ) _ hd
      rw [dist_comm, dist_eq_norm] at hb
      exact hbV.2 (hg.of_lt_infDist hb)
    · -- the ball of radius `infDist ζ K / 2` about `ζ` consists of bad poles
      have hball : ball ζ (infDist ζ K / 2) ⊆ V := by
        intro ζ' hζ'
        rw [mem_ball] at hζ'
        have h1 : infDist ζ K ≤ infDist ζ' K + dist ζ ζ' := infDist_le_infDist_add_dist
        rw [dist_comm] at h1
        have h2 : infDist ζ K / 2 < infDist ζ' K := by linarith
        refine ⟨fun hζ'K => ?_, fun hg' => hg (hg'.of_lt_infDist ?_)⟩
        · rw [infDist_zero_of_mem hζ'K] at h2
          linarith
        · rw [← dist_eq_norm, dist_comm]
          linarith
      exact hζ.2 (mem_interior.2 ⟨_, hball, isOpen_ball, mem_ball_self (by linarith)⟩)
  obtain ⟨L, hL, hLexp⟩ := hlog ζ₀ hζ₀K
  exact false_of_log_of_frontier_subset hK hL hLexp hVb hfr ⟨hζ₀K, hζ₀⟩

end TransitiveOperators.Lavrentiev
