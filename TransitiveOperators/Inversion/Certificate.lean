module

public import TransitiveOperators.Basic.Transitive

/-!
# The scalar certificate of §8 and its consequences

Section 8 of the manuscript ("A scalar certificate and the hole in the spectrum" and "What
happens on the two components of the resolvent set?"). Let `T` be an invertible transitive
operator on a Banach space `X` with `σ(T) = 𝕋`, `S = T⁻¹`, and let `x ∈ X`, `Φ ∈ X*` with
`Φ x = 1` and `Φ (S^(k+1) x) = 0` for all `k` (the certificate). Put
`M = closure (span {S^(k+1) x : k ≥ 0})`. Then

* `M` is `S`-invariant, contains `S x ≠ 0` and lies in `ker Φ`, so `S` is not transitive;
* `T M ⊄ M` (since `T (S x) = x ∉ M`); hence `M` is neither finite-dimensional (else `S M = M`
  by injectivity and dimension, so `T M = M`) nor finite-codimensional (else `S M ⊆ M` with
  `codim S M = codim M`, so again `S M = M`);
* for `|z| < 1`, `(T - z)⁻¹ = S (1 - z S)⁻¹` is a norm limit of polynomials in `S`, because the
  spectral radius of `z S` is `|z| < 1`; so it leaves `M` invariant and is not transitive;
* for `|z| > 1`, `R = (T - z)⁻¹` has `σ(z R)` in the open left half-plane, so for small `a > 0`
  the spectral radius of `1 + a z R` is `< 1` and `R⁻¹ = -a z ∑ (1 + a z R)^j` is a norm limit of
  polynomials in `R`; every closed `R`-invariant subspace is then `T = R⁻¹ + z`-invariant, and
  `R` is transitive with `T`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open Filter in
/-- In a complex Banach algebra, the geometric series of an element of spectral radius `< 1`
converges (by Gelfand's formula, `‖aⁿ‖ ≤ rⁿ` eventually for some `r < 1`). -/
theorem summable_pow_of_spectralRadius_lt_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} (h : spectralRadius ℂ a < 1) : Summable fun n : ℕ => a ^ n := by
  obtain ⟨b, hρb, hb1⟩ := exists_between h
  have hb0 : 0 < b.toReal := ENNReal.toReal_pos (pos_of_gt hρb).ne' hb1.ne_top
  have hρr : spectralRadius ℂ a < ENNReal.ofReal b.toReal := by
    rwa [ENNReal.ofReal_toReal hb1.ne_top]
  have hr1 : b.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hb1.ne_top ENNReal.one_ne_top).mpr hb1
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (Iio_mem_nhds hρr)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => b.toReal ^ n)
    (summable_geometric_of_lt_one hb0.le hr1) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  rw [ENNReal.ofReal_lt_ofReal_iff hb0] at hn
  calc ‖a ^ n‖ = (‖a ^ n‖ ^ (1 / n : ℝ)) ^ n := by
        rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
    _ ≤ b.toReal ^ n := pow_le_pow_left₀ (by positivity) hn.le n

/-- If `a` has spectral radius `< 1` and leaves the closed subspace `M` invariant, then `1 - a`
has a two-sided inverse (the Neumann series `∑ aⁿ`) that also leaves `M` invariant. -/
theorem exists_inverse_one_sub_mapsTo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {a : X →L[ℂ] X} (h : spectralRadius ℂ a < 1) {M : Submodule ℂ X}
    (hM : IsClosed (M : Set X)) (hinv : ∀ y ∈ M, a y ∈ M) :
    ∃ s : X →L[ℂ] X, (1 - a) * s = 1 ∧ s * (1 - a) = 1 ∧ ∀ y ∈ M, s y ∈ M := by
  have hs := summable_pow_of_spectralRadius_lt_one h
  refine ⟨∑' n, a ^ n, ?_, ?_, ?_⟩
  · rw [sub_mul, one_mul, ← hs.tsum_mul_left, sub_eq_iff_eq_add, hs.tsum_eq_zero_add]
    simp [pow_succ']
  · rw [mul_sub, mul_one, ← hs.tsum_mul_right, sub_eq_iff_eq_add, hs.tsum_eq_zero_add]
    simp [pow_succ]
  · intro y hy
    have hpow : ∀ n : ℕ, (a ^ n) y ∈ M := by
      intro n
      induction n with
      | zero => simpa using hy
      | succ n ih => simpa [pow_succ'] using hinv _ ih
    have hsum : HasSum (fun n => (a ^ n) y) ((∑' n, a ^ n) y) :=
      hs.hasSum.mapL (ContinuousLinearMap.apply ℂ X y)
    exact hM.mem_of_tendsto hsum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun n => M.sum_mem fun i _ => hpow i)

/-- The Möbius computation behind `σ(1 - c R) ⊆ {|k| = 1/|z|}` for `c = z̄⁻¹ - z`: if `|w| = 1`,
`|z| > 1` and `(k - 1)(z - w) = z̄⁻¹ - z`, then `|k| = |z|⁻¹`. -/
theorem norm_eq_inv_of_mul_sub_eq {z w k : ℂ} (hz : 1 < ‖z‖) (hw : ‖w‖ = 1)
    (hk : (k - 1) * (z - w) = (starRingEnd ℂ z)⁻¹ - z) : ‖k‖ = ‖z‖⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz)
  have hzc : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz0
  have hww : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have h1 : k * (z - w) = (starRingEnd ℂ z)⁻¹ - w := by linear_combination hk
  have h2 : starRingEnd ℂ z * ((starRingEnd ℂ z)⁻¹ - w) =
      starRingEnd ℂ (starRingEnd ℂ w * (w - z)) := by
    simp only [map_mul, map_sub, Complex.conj_conj]
    rw [mul_sub, mul_inv_cancel₀ hzc]
    linear_combination -hww
  have h3 : ‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - w‖ = ‖z - w‖ := by
    have := congrArg norm h2
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj, norm_mul, Complex.norm_conj, hw,
      one_mul, norm_sub_rev w z] at this
    exact this
  have hzw : 0 < ‖z - w‖ := by
    have := norm_sub_norm_le z w
    linarith
  have h4 : ‖k‖ * ‖z - w‖ = ‖z - w‖ / ‖z‖ := by
    rw [← norm_mul, h1, ← h3]
    field_simp
  field_simp at h4 ⊢
  nlinarith

/-- **The certificate gives the statement of §8.** An invertible transitive operator with
spectrum the unit circle and a pair `x`, `Φ` with `Φ x = 1` and `Φ (T⁻⁽ᵏ⁺¹⁾ x) = 0` for all `k`
witnesses `HasNontransitiveInverse X`. -/
theorem hasNontransitiveInverse_of_certificate {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X)
    (hσ : spectrum ℂ T = Metric.sphere (0 : ℂ) 1) (hT : IsTransitive T) (x : X)
    (Φ : X →L[ℂ] ℂ) (hx : Φ x = 1) (hmom : ∀ k : ℕ, Φ ((Ring.inverse T ^ (k + 1)) x) = 0) :
    HasNontransitiveInverse X := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have : Nontrivial X := ⟨⟨x, 0, hx0⟩⟩
  have hTu : IsUnit T := by
    by_contra h
    have h0 := (spectrum.zero_mem_iff ℂ).mpr h
    rw [hσ] at h0
    simp at h0
  set S := Ring.inverse T with hSdef
  have hTS : T * S = 1 := Ring.mul_inverse_cancel T hTu
  have hST : S * T = 1 := Ring.inverse_mul_cancel T hTu
  have hTSx : ∀ y, T (S y) = y := fun y => by
    change (T * S) y = y
    rw [hTS, one_apply_eq_self]
  have hSTx : ∀ y, S (T y) = y := fun y => by
    change (S * T) y = y
    rw [hST, one_apply_eq_self]
  set M := (Submodule.span ℂ (Set.range fun k : ℕ => (S ^ (k + 1)) x)).topologicalClosure
    with hMdef
  have hMc : M = cyclicSubspace S (S x) := by
    rw [hMdef, cyclicSubspace]
    congr 3
  have hMcl : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  have hSM : ∀ y ∈ M, S y ∈ M := by
    rw [hMc]
    exact fun y hy => apply_mem_cyclicSubspace S _ hy
  have hSxM : S x ∈ M := hMc ▸ mem_cyclicSubspace_self S (S x)
  have hMΦ : M ≤ LinearMap.ker (Φ : X →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ Φ.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hmom k
  have hxM : x ∉ M := fun h => by simpa [hx] using hMΦ h
  have hSx0 : S x ≠ 0 := fun h => hx0 (by rw [← hTSx x, h, map_zero])
  have hMbot : M ≠ ⊥ := fun h => hSx0 (by rw [h] at hSxM; simpa using hSxM)
  have hMtop : M ≠ ⊤ := fun h => hxM (h ▸ Submodule.mem_top)
  have hnt : ∀ R : X →L[ℂ] X, (∀ y ∈ M, R y ∈ M) → ¬ IsTransitive R := fun R hR hRt =>
    (hRt M hMcl hR).elim hMbot hMtop
  refine ⟨T, S, hTS, hST, hσ, hT, hnt S hSM, ⟨x, hx0, ?_, ?_⟩, ?_⟩
  · -- `S` maps `M` injectively into itself; were `M` finite-dimensional, `x ∈ M`.
    intro hfin
    let f : M →ₗ[ℂ] M := (S : X →ₗ[ℂ] X).restrict hSM
    have hinj : Function.Injective f := fun a b hab => by
      have h := congrArg Subtype.val hab
      simp only [f, LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe] at h
      exact Subtype.ext (by rw [← hTSx a, h, hTSx])
    obtain ⟨⟨m, hm⟩, hfm⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨S x, hSxM⟩
    have hm' : S m = S x := congrArg Subtype.val hfm
    exact hxM (by rw [← hTSx x, ← hm', hTSx]; exact hm)
  · -- `S` induces a surjection of `X ⧸ M`; were it finite-dimensional, `x ∈ M`.
    intro hfin
    let g := M.mapQ M (S : X →ₗ[ℂ] X) fun y hy => hSM y hy
    have hsurj : Function.Surjective g := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H y => exact ⟨Submodule.Quotient.mk (T y), by simp [g, hSTx]⟩
    have hinj := LinearMap.injective_iff_surjective.mpr hsurj
    apply hxM
    have hgx : g (Submodule.Quotient.mk x) = g 0 := by
      simp [g, (Submodule.Quotient.mk_eq_zero M).mpr hSxM]
    exact (Submodule.Quotient.mk_eq_zero M).mp (hinj hgx)
  · intro z hz R hR1 hR2
    rcases lt_or_gt_of_ne hz with hz1 | hz1
    · -- `|z| < 1`: `R = S (1 - z S)⁻¹` leaves `M` invariant.
      refine iff_of_false (hnt R ?_) (by linarith)
      have hρS : spectralRadius ℂ S ≤ 1 := by
        rw [spectralRadius_eq_of_unital]
        refine iSup₂_le fun k hk => ?_
        have hSu : S = ↑hTu.unit⁻¹ := by
          rw [hSdef, ← Ring.inverse_unit, hTu.unit_spec]
        rw [hSu, ← spectrum.map_inv, hTu.unit_spec, hσ, Set.mem_inv,
          mem_sphere_zero_iff_norm, norm_inv, inv_eq_one] at hk
        rw [← ofReal_norm, hk, ENNReal.ofReal_one]
      have hρ : spectralRadius ℂ (z • S) < 1 := by
        rw [spectralRadius_smul]
        calc ‖z‖ₑ * spectralRadius ℂ S ≤ ‖z‖ₑ * 1 := by gcongr
          _ < 1 := by
            rw [mul_one, ← ofReal_norm]
            exact ENNReal.ofReal_lt_one.mpr hz1
      obtain ⟨s, hs1, -, hsM⟩ := exists_inverse_one_sub_mapsTo hρ hMcl
        (fun y hy => by simpa using M.smul_mem z (hSM y hy))
      have hRS : R = S * s := by
        have h : (T - algebraMap ℂ (X →L[ℂ] X) z) * S = 1 - z • S := by
          rw [sub_mul, hTS, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        calc R = R * ((T - algebraMap ℂ (X →L[ℂ] X) z) * S * s) := by rw [h, hs1, mul_one]
          _ = S * s := by rw [← mul_assoc, ← mul_assoc, hR1, one_mul]
      intro y hy
      rw [hRS]
      exact hSM _ (hsM y hy)
    · -- `|z| > 1`: `T - z` is a norm limit of polynomials in `R`.
      refine iff_of_true ?_ hz1
      set c : ℂ := (starRingEnd ℂ z)⁻¹ - z with hcdef
      have hc : c ≠ 0 := by
        intro h
        have h' : ‖(starRingEnd ℂ z)⁻¹‖ = ‖z‖ := by rw [sub_eq_zero.mp h]
        rw [norm_inv, Complex.norm_conj] at h'
        have hz0 : 0 < ‖z‖ := one_pos.trans hz1
        field_simp at h'
        nlinarith
      let u : (X →L[ℂ] X)ˣ := ⟨T - algebraMap ℂ (X →L[ℂ] X) z, R, hR2, hR1⟩
      have hRu : IsUnit R := ⟨⟨R, T - algebraMap ℂ (X →L[ℂ] X) z, hR1, hR2⟩, rfl⟩
      set B : X →L[ℂ] X := 1 - c • R with hBdef
      have hBspec : ∀ k ∈ spectrum ℂ B, ‖k‖ ≤ ‖z‖⁻¹ := by
        intro k hk
        rw [spectrum.mem_iff] at hk
        by_cases hk1 : k = 1
        · exfalso
          apply hk
          rw [hk1, map_one, hBdef, sub_sub_cancel, Algebra.smul_def]
          exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (X →L[ℂ] X))).mul hRu
        · have hk1' : k - 1 ≠ 0 := sub_ne_zero.mpr hk1
          set w : ℂ := z - c / (k - 1) with hwdef
          have hwk : (k - 1) * w = (k - 1) * z - c := by
            rw [hwdef]
            field_simp
          have key : (algebraMap ℂ (X →L[ℂ] X) k - B) * (T - algebraMap ℂ (X →L[ℂ] X) z) =
              (k - 1) • (T - algebraMap ℂ (X →L[ℂ] X) w) := by
            have e1 : algebraMap ℂ (X →L[ℂ] X) k - B = (k - 1) • 1 + c • R := by
              rw [hBdef, Algebra.algebraMap_eq_smul_one]
              module
            rw [e1, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hR1]
            simp only [Algebra.algebraMap_eq_smul_one]
            rw [smul_sub (k - 1) T (w • 1), smul_smul, hwk]
            module
          have hw : w ∈ spectrum ℂ T := by
            rw [spectrum.mem_iff]
            intro hwu
            apply hk
            have h : IsUnit ((algebraMap ℂ (X →L[ℂ] X) k - B) * ↑u) := by
              rw [show (↑u : X →L[ℂ] X) = T - algebraMap ℂ (X →L[ℂ] X) z from rfl, key,
                Algebra.smul_def]
              exact ((isUnit_iff_ne_zero.mpr hk1').map (algebraMap ℂ (X →L[ℂ] X))).mul
                (by simpa [neg_sub] using hwu.neg)
            exact (Units.isUnit_mul_units _ u).mp h
          rw [hσ, mem_sphere_zero_iff_norm] at hw
          refine (norm_eq_inv_of_mul_sub_eq hz1 hw ?_).le
          rw [hwdef, sub_sub_cancel, mul_div_cancel₀ _ hk1']
      have hρB : spectralRadius ℂ B < 1 := by
        rw [spectralRadius_eq_of_unital]
        refine lt_of_le_of_lt (iSup₂_le fun k hk => ?_)
          (ENNReal.ofReal_lt_one.mpr (inv_lt_one_of_one_lt₀ hz1))
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hBspec k hk)
      intro N hN hRN
      refine hT N hN fun y hy => ?_
      obtain ⟨s, -, hs2, hsN⟩ := exists_inverse_one_sub_mapsTo hρB hN (fun v hv => by
        rw [hBdef, sub_apply, one_apply_eq_self,
          smul_apply]
        exact N.sub_mem hv (N.smul_mem c (hRN v hv)))
      have hTz : T - algebraMap ℂ (X →L[ℂ] X) z = c • s := by
        rw [hBdef, sub_sub_cancel] at hs2
        calc T - algebraMap ℂ (X →L[ℂ] X) z
            = s * (c • R) * (T - algebraMap ℂ (X →L[ℂ] X) z) := by rw [hs2, one_mul]
          _ = c • s := by rw [mul_smul_comm, smul_mul_assoc, mul_assoc, hR1, mul_one]
      have h := congrArg (fun A : X →L[ℂ] X => A y) hTz
      simp only [sub_apply, smul_apply,
        Algebra.algebraMap_eq_smul_one, one_apply_eq_self] at h
      rw [sub_eq_iff_eq_add] at h
      rw [h]
      exact N.add_mem (N.smul_mem c (hsN y hy)) (N.smul_mem z hy)

end TransitiveOperators
