module

public import TransitiveOperators.Riesz.Grid

/-!
# Winding numbers of unions of grid squares

The boundary integral of `u ↦ (u - c)⁻¹` over a rectangle containing `c` in its interior is
`2πi`: on each edge the integrand has an explicit primitive, a branch of `log (u - c)` or of
`log (c - u)`, and the four contributions add up to `2πi`. Summing over the squares of a finite
set `Q`, the integral is `2πi` when `c` lies in the open interior of a square of `Q`, and `0` when
`c` lies in no square of `Q` (Cauchy–Goursat).
-/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory intervalIntegral Real
open scoped Interval

namespace TransitiveOperators.Riesz

/-- Integral of a logarithmic derivative along a segment avoiding the negative real axis. -/
theorem integral_mul_inv_eq_log_sub {γ : ℝ → ℂ} {v : ℂ} {α β : ℝ}
    (hγ : ∀ t, HasDerivAt γ v t) (hs : ∀ t ∈ [[α, β]], γ t ∈ slitPlane) :
    ∫ t : ℝ in α..β, v * (γ t)⁻¹ = log (γ β) - log (γ α) := by
  apply integral_eq_sub_of_hasDerivAt
  · intro t ht
    have := (hγ t).clog_real (hs t ht)
    rwa [div_eq_mul_inv] at this
  · apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun t ht => slitPlane_ne_zero (hs t ht))
    exact fun t _ => (hγ t).continuousAt.continuousWithinAt

theorem log_neg_sub_log {x : ℂ} (hx : x.im < 0) : log (-x) - log x = π * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hx]
  push_cast; ring

theorem log_sub_log_neg {x : ℂ} (hx : 0 < x.im) : log x - log (-x) = π * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hx]
  push_cast; ring

/-- The winding number of the boundary of a rectangle around an interior point is one. -/
theorem rectIntegral_inv_sub {z w c : ℂ} (h1 : z.re < c.re) (h2 : c.re < w.re)
    (h3 : z.im < c.im) (h4 : c.im < w.im) :
    rectIntegral (fun u => (u - c)⁻¹) z w = 2 * π * I := by
  have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - c)⁻¹ =
      log (w.re + z.im * I - c) - log (z.re + z.im * I - c) := by
    have := integral_mul_inv_eq_log_sub (γ := fun x : ℝ => (x : ℂ) + z.im * I - c) (v := 1)
      (α := z.re) (β := w.re)
      (fun t => by simpa using ((hasDerivAt_id t).ofReal_comp.add_const ((z.im : ℂ) * I)).sub_const c)
      (fun t _ => Or.inr (by simp; linarith))
    simpa only [one_mul] using this
  have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - c)⁻¹ =
      log (w.re + w.im * I - c) - log (z.re + w.im * I - c) := by
    have := integral_mul_inv_eq_log_sub (γ := fun x : ℝ => (x : ℂ) + w.im * I - c) (v := 1)
      (α := z.re) (β := w.re)
      (fun t => by simpa using ((hasDerivAt_id t).ofReal_comp.add_const ((w.im : ℂ) * I)).sub_const c)
      (fun t _ => Or.inr (by simp; linarith))
    simpa only [one_mul] using this
  have hR : I • ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - c)⁻¹ =
      log (w.re + w.im * I - c) - log (w.re + z.im * I - c) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact integral_mul_inv_eq_log_sub (γ := fun y : ℝ => (w.re : ℂ) + y * I - c) (v := I)
      (fun t => by
        simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (w.re : ℂ)).sub_const c)
      (fun t _ => Or.inl (by simp; linarith))
  have hL : I • ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - c)⁻¹ =
      log (c - (z.re + w.im * I)) - log (c - (z.re + z.im * I)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have := integral_mul_inv_eq_log_sub (γ := fun y : ℝ => c - ((z.re : ℂ) + y * I)) (v := -I)
      (α := z.im) (β := w.im)
      (fun t => by
        simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (z.re : ℂ)).const_sub c)
      (fun t _ => Or.inl (by simp; linarith))
    rw [← this]
    refine integral_congr fun t _ => ?_
    rw [show c - ((z.re : ℂ) + t * I) = -((z.re : ℂ) + t * I - c) by ring, inv_neg]
    ring
  simp only [rectIntegral]
  rw [hB, hT, hR, hL]
  have e1 := log_neg_sub_log (x := (z.re : ℂ) + z.im * I - c) (by simp; linarith)
  have e2 := log_sub_log_neg (x := (z.re : ℂ) + w.im * I - c) (by simp; linarith)
  rw [show c - ((z.re : ℂ) + w.im * I) = -((z.re : ℂ) + w.im * I - c) by ring,
    show c - ((z.re : ℂ) + z.im * I) = -((z.re : ℂ) + z.im * I - c) by ring]
  linear_combination e1 + e2

namespace Grid

variable {g : Grid}

/-- The winding number of the boundary of `Q` around a point outside all squares of `Q` is
zero. -/
theorem sqSum_inv_sub_of_forall_notMem {Q : Finset (ℤ × ℤ)} {c : ℂ}
    (hc : ∀ q ∈ Q, c ∉ g.square q) : g.sqSum Q (fun u => (u - c)⁻¹) = 0 :=
  g.sqSum_eq_zero fun q hq =>
    (differentiableOn_id.sub_const c).inv fun _ hu => sub_ne_zero.2 fun h => hc q hq (h ▸ hu)

/-- The winding number of the boundary of `Q` around a point in the open interior of a square
of `Q` is one. -/
theorem sqSum_inv_sub_of_isInner (hδ : 0 < g.δ) {Q : Finset (ℤ × ℤ)} {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ Q)
    {c : ℂ} (hc : g.IsInner q₀ c) : g.sqSum Q (fun u => (u - c)⁻¹) = 2 * π * I := by
  have h0 : g.sqSum (Q.erase q₀) (fun u => (u - c)⁻¹) = 0 :=
    sqSum_inv_sub_of_forall_notMem fun q hq hcq =>
      (Finset.mem_erase.1 hq).1 (hc.eq_of_mem_square hδ hcq)
  rw [sqSum, ← Finset.add_sum_erase Q _ hq₀]
  rw [sqSum] at h0
  rw [h0, add_zero]
  exact rectIntegral_inv_sub hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end Grid

end TransitiveOperators.Riesz
