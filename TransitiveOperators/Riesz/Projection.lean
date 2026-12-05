module

public import TransitiveOperators.Riesz.Integral
public import TransitiveOperators.Riesz.Winding

/-!
# Riesz projections over grid regions

For a finite set `Q` of grid squares whose boundary misses the spectrum of `a`, we study
`riesz g Q a = (2πi)⁻¹ • sqSum Q (resolvent a)`, where `resolvent a z = (z - a)⁻¹`.

* It commutes with `a`.
* It is nonzero if a spectral point lies in the open interior of a square of `Q`, and different
  from `1` if a spectral point lies outside all squares of `Q`.
* It is idempotent if the neighbouring squares of `Q` form a region `Q'` whose extra squares and
  boundary miss the spectrum: then `riesz g Q a = riesz g Q' a`, and the resolvent identity
  together with the Cauchy integral formula over `Q'` gives `riesz g Q a ^ 2 = riesz g Q a`.
* It depends continuously on `a` and vanishes when no square of `Q` meets the spectrum.
-/

@[expose] public section

noncomputable section

open Complex Set Filter Topology Real
open scoped Interval

namespace TransitiveOperators.Riesz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-! ### Algebraic facts about the resolvent -/

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem commute_ringInverse {b x : A} (h : Commute b x) : Commute b (Ring.inverse x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit x hx]
    exact Commute.zero_right b

omit [CompleteSpace A] in
theorem commute_resolvent (a : A) (z : ℂ) : Commute a (resolvent a z) :=
  commute_ringInverse ((Algebra.commute_algebraMap_left z a).symm.sub_right (Commute.refl a))

omit [CompleteSpace A] in
theorem commute_sub_resolvent (a : A) (c w : ℂ) :
    Commute (algebraMap ℂ A c - a) (resolvent a w) :=
  commute_ringInverse ((Algebra.commute_algebraMap_left c _).sub_left
    ((Algebra.commute_algebraMap_left w a).symm.sub_right (Commute.refl a)))

theorem continuousOn_inv_sub_left {s : Set ℂ} {c : ℂ} (hc : c ∉ s) :
    ContinuousOn (fun w => (c - w)⁻¹) s :=
  ContinuousOn.inv₀ (f := fun w => c - w) (by fun_prop) fun w hw h0 =>
    hc (by rw [sub_eq_zero.1 h0]; exact hw)

theorem continuousOn_inv_sub_right {s : Set ℂ} {c : ℂ} (hc : c ∉ s) :
    ContinuousOn (fun w => (w - c)⁻¹) s :=
  ContinuousOn.inv₀ (f := fun w => w - c) (by fun_prop) fun w hw h0 =>
    hc (by rw [← sub_eq_zero.1 h0]; exact hw)

omit [CompleteSpace A] in
/-- The resolvent identity. -/
theorem resolvent_mul_resolvent {a : A} {v w : ℂ} (hv : v ∉ spectrum ℂ a)
    (hw : w ∉ spectrum ℂ a) (hvw : v ≠ w) :
    resolvent a w * resolvent a v = (v - w)⁻¹ • resolvent a w - (v - w)⁻¹ • resolvent a v := by
  have hv1 : (algebraMap ℂ A v - a) * resolvent a v = 1 :=
    Ring.mul_inverse_cancel _ (spectrum.notMem_iff.1 hv)
  have hw1 : resolvent a w * (algebraMap ℂ A w - a) = 1 :=
    Ring.inverse_mul_cancel _ (spectrum.notMem_iff.1 hw)
  have key : (v - w) • (resolvent a w * resolvent a v) = resolvent a w - resolvent a v := by
    have e : (v - w) • (1 : A) = (algebraMap ℂ A v - a) - (algebraMap ℂ A w - a) := by
      rw [sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one]
    calc (v - w) • (resolvent a w * resolvent a v)
        = resolvent a w * ((v - w) • (1 : A)) * resolvent a v := by
          rw [mul_smul_comm, mul_one, smul_mul_assoc]
      _ = resolvent a w - resolvent a v := by
          rw [e, mul_sub, sub_mul, mul_assoc, hv1, mul_one, hw1, one_mul]
  rw [← smul_sub, ← key, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hvw), one_smul]

omit [CompleteSpace A] in
theorem mul_smul_resolvent {a : A} {c w : ℂ} (hw : w ∉ spectrum ℂ a) (hcw : c ≠ w) :
    (algebraMap ℂ A c - a) * ((c - w)⁻¹ • resolvent a w) =
      resolvent a w - (w - c)⁻¹ • (1 : A) := by
  have h1 : (algebraMap ℂ A w - a) * resolvent a w = 1 :=
    Ring.mul_inverse_cancel _ (spectrum.notMem_iff.1 hw)
  have h2 : algebraMap ℂ A c - a = (c - w) • (1 : A) + (algebraMap ℂ A w - a) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  rw [mul_smul_comm, h2, add_mul, h1, smul_mul_assoc, one_mul, smul_add, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hcw), one_smul, ← neg_sub w c, inv_neg, neg_smul]
  exact (sub_eq_add_neg _ _).symm

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem isUnit_of_mul_eq_one_of_commute {x y : A} (h : x * y = 1) (hc : Commute x y) :
    IsUnit x :=
  ⟨⟨x, y, h, by rw [← hc.eq]; exact h⟩, rfl⟩

/-! ### The Riesz projection of a grid region -/

namespace Grid

variable {g : Grid}

/-- The Riesz integral `(2πi)⁻¹ ∮ (z - a)⁻¹ dz` over the boundary of the grid region `Q`. -/
def riesz (g : Grid) (Q : Finset (ℤ × ℤ)) (a : A) : A :=
  (2 * π * I)⁻¹ • g.sqSum Q (resolvent a)

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem commute_riesz {Q : Finset (ℤ × ℤ)} {a : A}
    (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) : Commute (g.riesz Q a) a := by
  refine Commute.symm (Commute.smul_right ?_ _)
  rw [sqSum_eq_bdry]
  exact g.commute_bdry (continuousOn_resolvent hQ) fun z _ => commute_resolvent a z

/-- `(c - a) S = sqSum Q (resolvent a) - w • 1`, where `w` is `2πi` times the winding number
of the boundary of `Q` around `c` and `S = bdry Q (fun z ↦ (c - z)⁻¹ • resolvent a z)`. -/
theorem mul_bdry_eq {Q : Finset (ℤ × ℤ)} {a : A} (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a)
    {c : ℂ} (hc : c ∉ g.bdrySet Q) :
    (algebraMap ℂ A c - a) * g.bdry Q (fun w => (c - w)⁻¹ • resolvent a w) =
      g.sqSum Q (resolvent a) - g.sqSum Q (fun w => (w - c)⁻¹) • (1 : A) := by
  rw [← g.bdry_mul_left (f := fun w => (c - w)⁻¹ • resolvent a w) _
      ((continuousOn_inv_sub_left hc).smul (continuousOn_resolvent hQ)),
    sqSum_eq_bdry, sqSum_eq_bdry, ← g.bdry_smul_const,
    ← g.bdry_sub (f₂ := fun w => (w - c)⁻¹ • (1 : A)) (continuousOn_resolvent hQ)
      ((continuousOn_inv_sub_right hc).smul continuousOn_const)]
  exact g.bdry_congr fun w hw =>
    mul_smul_resolvent (hQ w hw) fun h => hc (h ▸ hw)

theorem commute_bdry_smul_resolvent {Q : Finset (ℤ × ℤ)} {a : A}
    (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) {c : ℂ} (hc : c ∉ g.bdrySet Q) :
    Commute (algebraMap ℂ A c - a) (g.bdry Q (fun w => (c - w)⁻¹ • resolvent a w)) := by
  exact g.commute_bdry ((continuousOn_inv_sub_left hc).smul (continuousOn_resolvent hQ))
    fun w _ => (commute_sub_resolvent a c w).smul_right _

/-- The Riesz projection is nonzero if a spectral point lies in the open interior of a square of
the region. -/
theorem riesz_ne_zero (hδ : 0 < g.δ) {Q : Finset (ℤ × ℤ)} {a : A}
    (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) {c : ℂ} (hca : c ∈ spectrum ℂ a) {q₀ : ℤ × ℤ}
    (hq₀ : q₀ ∈ Q) (hc : g.IsInner q₀ c) : g.riesz Q a ≠ 0 := by
  intro h0
  have hS0 : g.sqSum Q (resolvent a) = 0 := by
    rwa [riesz, smul_eq_zero, or_iff_right (inv_ne_zero two_pi_I_ne_zero)] at h0
  have hcb : c ∉ g.bdrySet Q := fun h => hQ c h hca
  set S := g.bdry Q (fun w => (c - w)⁻¹ • resolvent a w)
  have hmul := mul_bdry_eq hQ hcb
  rw [hS0, sqSum_inv_sub_of_isInner hδ hq₀ hc, zero_sub] at hmul
  have hunit : IsUnit (algebraMap ℂ A c - a) := by
    refine isUnit_of_mul_eq_one_of_commute (y := -((2 * π * I)⁻¹ • S)) ?_ ?_
    · rw [mul_neg, mul_smul_comm, hmul, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
    · exact ((commute_bdry_smul_resolvent hQ hcb).smul_right _).neg_right
  exact hca hunit

/-- The Riesz projection is not the identity if a spectral point lies outside all squares of the
region. -/
theorem riesz_ne_one {Q : Finset (ℤ × ℤ)} {a : A} (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a)
    {c : ℂ} (hca : c ∈ spectrum ℂ a) (hc : ∀ q ∈ Q, c ∉ g.square q) : g.riesz Q a ≠ 1 := by
  intro h1
  have hS1 : g.sqSum Q (resolvent a) = (2 * π * I) • (1 : A) := by
    rw [← h1, riesz, smul_smul, mul_inv_cancel₀ two_pi_I_ne_zero, one_smul]
  have hcb : c ∉ g.bdrySet Q := fun h => hQ c h hca
  set S := g.bdry Q (fun w => (c - w)⁻¹ • resolvent a w)
  have hmul := mul_bdry_eq hQ hcb
  rw [hS1, sqSum_inv_sub_of_forall_notMem hc, zero_smul, sub_zero] at hmul
  have hunit : IsUnit (algebraMap ℂ A c - a) := by
    refine isUnit_of_mul_eq_one_of_commute (y := (2 * π * I)⁻¹ • S) ?_ ?_
    · rw [mul_smul_comm, hmul, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
    · exact ((commute_bdry_smul_resolvent hQ hcb).smul_right _)
  exact hca hunit

/-- The Riesz integral vanishes when no square of the region meets the spectrum. -/
theorem riesz_eq_zero {Q : Finset (ℤ × ℤ)} {a : A}
    (hQ : ∀ q ∈ Q, ∀ z ∈ g.square q, z ∉ spectrum ℂ a) : g.riesz Q a = 0 := by
  rw [riesz, g.sqSum_eq_zero fun q hq z hz =>
    (differentiableAt_resolvent (hQ q hq z hz)).differentiableWithinAt, smul_zero]

/-- The Riesz integral depends continuously on the element. -/
theorem continuousAt_riesz {Q : Finset (ℤ × ℤ)} {a : A}
    (hQ : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) : ContinuousAt (fun b : A => g.riesz Q b) a := by
  simp only [riesz, sqSum_eq_bdry]
  exact (g.continuousAt_bdry_resolvent hQ).const_smul _

/-! ### Idempotence -/

/-- The winding number of the boundary of `Q'` around any point of a square of `Q` is one,
provided `Q'` contains all neighbours of the squares of `Q`. -/
theorem bdry_inv_sub_eq_of_mem_square (hδ : 0 < g.δ) {Q Q' : Finset (ℤ × ℤ)}
    (hnb : ∀ q ∈ Q, ∀ q' : ℤ × ℤ, |q'.1 - q.1| ≤ 1 → |q'.2 - q.2| ≤ 1 → q' ∈ Q')
    {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ Q) {c : ℂ} (hc : c ∈ g.square q₀) (hcb : c ∉ g.bdrySet Q') :
    g.bdry Q' (fun u => (u - c)⁻¹) = 2 * π * I := by
  have hW : ContinuousAt (fun z => g.bdry Q' (fun u => (u - z)⁻¹)) c := by
    have := g.differentiableAt_bdry_inv_sub_smul (φ := fun _ => (1 : ℂ)) continuousOn_const hcb
    simp only [smul_eq_mul, mul_one] at this
    exact this.continuousAt
  obtain ⟨q, hcq, ε, hε, hin⟩ := g.exists_isInner_add hδ c
  have hq : q ∈ Q' := by
    obtain ⟨h1, h2⟩ := abs_sub_le_one_of_mem_square hδ hc hcq
    exact hnb q₀ hq₀ q h1 h2
  have hlim : Tendsto (fun t : ℝ => c + t * (1 + I)) (𝓝[>] 0) (𝓝 c) := by
    have : Continuous fun t : ℝ => c + t * (1 + I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := hW.tendsto.comp hlim
  have h2 : (fun t : ℝ => g.bdry Q' (fun u => (u - (c + t * (1 + I)))⁻¹)) =ᶠ[𝓝[>] 0]
      fun _ => 2 * π * I := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [← sqSum_eq_bdry, sqSum_inv_sub_of_isInner hδ hq (hin t ht)]
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)

/-- **Idempotence of the Riesz projection.** -/
theorem isIdempotentElem_riesz (hδ : 0 < g.δ) {Q Q' : Finset (ℤ × ℤ)} {a : A} (hQQ' : Q ⊆ Q')
    (h1 : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) (h2 : ∀ z ∈ g.bdrySet Q', z ∉ spectrum ℂ a)
    (h3 : ∀ q ∈ Q', q ∉ Q → ∀ z ∈ g.square q, z ∉ spectrum ℂ a)
    (h4 : ∀ q ∈ Q, ∀ z ∈ g.square q, z ∉ g.bdrySet Q')
    (h5 : ∀ q ∈ Q, ∀ q' : ℤ × ℤ, |q'.1 - q.1| ≤ 1 → |q'.2 - q.2| ≤ 1 → q' ∈ Q') :
    IsIdempotentElem (g.riesz Q a) := by
  -- The squares of `Q' \ Q` contribute nothing.
  have hQ' : g.sqSum Q' (resolvent a) = g.sqSum Q (resolvent a) := by
    have h0 : g.sqSum (Q' \ Q) (resolvent a) = 0 := g.sqSum_eq_zero fun q hq z hz =>
      (differentiableAt_resolvent
        (h3 q (Finset.mem_sdiff.1 hq).1 (Finset.mem_sdiff.1 hq).2 z hz)).differentiableWithinAt
    rw [sqSum, ← Finset.sum_sdiff hQQ']
    rw [sqSum] at h0
    rw [h0, zero_add]
    rfl
  -- The Cauchy integral of the resolvent over the boundary of `Q'` is holomorphic off it.
  have hG : ∀ w ∉ g.bdrySet Q', DifferentiableAt ℂ
      (fun w => g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v)) w := fun w hw =>
    g.differentiableAt_bdry_inv_sub_smul (continuousOn_resolvent h2) hw
  have hbQ : ∀ w ∈ g.bdrySet Q, w ∉ g.bdrySet Q' := fun w hw => by
    obtain ⟨q, hq, hwq, -⟩ := g.exists_of_mem_bdrySet hw
    exact h4 q hq w hwq
  -- On the boundary of `Q`, `R w * P' = 2πi • R w - G w`.
  have hkey : ∀ w ∈ g.bdrySet Q, resolvent a w * g.sqSum Q' (resolvent a) =
      (2 * π * I) • resolvent a w - g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v) := by
    intro w hw
    have hwQ' := hbQ w hw
    obtain ⟨q, hq, hwq, -⟩ := g.exists_of_mem_bdrySet hw
    have hinv := continuousOn_inv_sub_right hwQ'
    rw [sqSum_eq_bdry, ← g.bdry_mul_left _ (continuousOn_resolvent h2),
      g.bdry_congr (f₂ := fun v => (v - w)⁻¹ • resolvent a w - (v - w)⁻¹ • resolvent a v)
        fun v hv => resolvent_mul_resolvent (h2 v hv) (h1 w hw) fun h => hwQ' (h ▸ hv),
      g.bdry_sub (f₁ := fun v => (v - w)⁻¹ • resolvent a w)
        (f₂ := fun v => (v - w)⁻¹ • resolvent a v)
        (hinv.smul continuousOn_const) (hinv.smul (continuousOn_resolvent h2)),
      g.bdry_smul_const, bdry_inv_sub_eq_of_mem_square hδ h5 hq hwq hwQ']
  -- The Cauchy integral is holomorphic on the squares of `Q`, so its integral vanishes.
  have hGQ : g.sqSum Q (fun w => g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v)) = 0 :=
    g.sqSum_eq_zero fun q hq z hz => (hG z (h4 q hq z hz)).differentiableWithinAt
  have hGc : ContinuousOn (fun w => g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v))
      (g.bdrySet Q) := fun w hw => (hG w (hbQ w hw)).continuousAt.continuousWithinAt
  have hRc : ContinuousOn (resolvent a) (g.bdrySet Q) := continuousOn_resolvent h1
  have hsq : g.sqSum Q (resolvent a) * g.sqSum Q (resolvent a) =
      (2 * π * I) • g.sqSum Q (resolvent a) := by
    calc g.sqSum Q (resolvent a) * g.sqSum Q (resolvent a)
        = g.bdry Q (resolvent a) * g.sqSum Q' (resolvent a) := by rw [hQ', sqSum_eq_bdry]
      _ = g.bdry Q (fun w => (2 * π * I) • resolvent a w -
            g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v)) := by
          rw [← g.bdry_mul_right _ hRc]
          exact g.bdry_congr hkey
      _ = (2 * π * I) • g.sqSum Q (resolvent a) := by
          rw [g.bdry_sub (f₁ := fun w => (2 * π * I) • resolvent a w)
              (f₂ := fun w => g.bdry Q' (fun v => (v - w)⁻¹ • resolvent a v))
              (hRc.const_smul _) hGc, g.bdry_const_smul, ← sqSum_eq_bdry,
            ← sqSum_eq_bdry, hGQ, sub_zero]
  change g.riesz Q a * g.riesz Q a = g.riesz Q a
  rw [riesz, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero,
    mul_one]

end Grid

end TransitiveOperators.Riesz
