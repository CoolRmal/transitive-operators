module

public import TransitiveOperators.Basic.PolyLip

/-!
# Roots of `e^{iy} = 1 + g(y)` near the roots of `e^{iy} = 1`

If `e^{i w₀} = 1` and `g` is small and `1/8`-Lipschitz on the disc `|w - w₀| ≤ 1/16`, then
`e^{iy} = 1 + g(y)` has a root in that disc (`exists_exp_I_mul_eq_one_add`): it is the fixed
point of the contraction `T(w) = w + i (e^{iw} - 1 - g(w))`, whose derivative
`1 - e^{iw} - i g'(w)` is small near `w₀`. No logarithm is needed. This gives the roots
`ν_j ≈ 2π (j + 1)/μ` of `e^{iμν} = 1 + P(ν)` in the finite power lemma (`exists_powerRoots`).
-/

@[expose] public section

noncomputable section

open Metric

namespace TransitiveOperators

/-- **Roots of `e^{iy} = 1 + g(y)`.** If `e^{i w₀} = 1`, `|g(w₀)| ≤ 1/32` and `g` is
`1/8`-Lipschitz on the closed disc of radius `1/16` about `w₀`, then `e^{iy} = 1 + g(y)` for some
`y` in that disc. -/
theorem exists_exp_I_mul_eq_one_add {g : ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : Complex.exp (Complex.I * w₀) = 1)
    (hg : ∀ w ∈ closedBall w₀ (1 / 16), ∀ w' ∈ closedBall w₀ (1 / 16),
      ‖g w - g w'‖ ≤ 1 / 8 * ‖w - w'‖)
    (hg0 : ‖g w₀‖ ≤ 1 / 32) :
    ∃ y ∈ closedBall w₀ (1 / 16), Complex.exp (Complex.I * y) = 1 + g y := by
  set T : ℂ → ℂ := fun w => w + Complex.I * (Complex.exp (Complex.I * w) - 1 - g w) with hT
  have hnI : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
  -- `T` is a contraction with constant `1/2` on the disc
  have hLip : ∀ w ∈ closedBall w₀ (1 / 16), ∀ w' ∈ closedBall w₀ (1 / 16),
      ‖T w - T w'‖ ≤ 1 / 2 * ‖w - w'‖ := by
    intro w hw w' hw'
    rw [mem_closedBall, dist_eq_norm] at hw hw'
    set u := Complex.exp (Complex.I * w') with hu_def
    have hu1 : ‖u - 1‖ ≤ 1 / 8 := by
      have h1 : u = Complex.exp (Complex.I * (w' - w₀)) := by
        rw [hu_def, mul_sub, Complex.exp_sub, hw₀, div_one]
      rw [h1]
      calc _ ≤ 2 * ‖Complex.I * (w' - w₀)‖ := Complex.norm_exp_sub_one_le (by rw [hnI]; linarith)
        _ ≤ 1 / 8 := by rw [hnI]; linarith
    have hu : ‖u‖ ≤ 9 / 8 := by
      have := norm_sub_norm_le u 1
      rw [norm_one] at this
      linarith
    have hζ : ‖w - w'‖ ≤ 1 / 8 := by
      calc ‖w - w'‖ = ‖(w - w₀) - (w' - w₀)‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w' - w₀‖ := norm_sub_le _ _
        _ ≤ 1 / 8 := by linarith
    have hR : ‖Complex.exp (Complex.I * (w - w')) - 1 - Complex.I * (w - w')‖ ≤
        ‖w - w'‖ ^ 2 := by
      have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (w - w'))
        (by rw [hnI]; linarith)
      rwa [hnI] at this
    have he : Complex.exp (Complex.I * w) = u * Complex.exp (Complex.I * (w - w')) := by
      rw [hu_def, ← Complex.exp_add]
      ring_nf
    -- `T w - T w' = (w - w')(1 - u) + i u R - i (g w - g w')` with `R = O(|w - w'|²)`
    have hid : T w - T w' = (w - w') * (1 - u) +
        Complex.I * u * (Complex.exp (Complex.I * (w - w')) - 1 - Complex.I * (w - w')) -
        Complex.I * (g w - g w') := by
      simp only [hT]
      rw [he]
      linear_combination (u * (w - w')) * Complex.I_sq
    rw [hid]
    calc _ ≤ ‖(w - w') * (1 - u)‖ +
          ‖Complex.I * u * (Complex.exp (Complex.I * (w - w')) - 1 - Complex.I * (w - w'))‖ +
          ‖Complex.I * (g w - g w')‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = ‖w - w'‖ * ‖u - 1‖ +
          ‖u‖ * ‖Complex.exp (Complex.I * (w - w')) - 1 - Complex.I * (w - w')‖ +
          ‖g w - g w'‖ := by
        rw [norm_mul, norm_sub_rev 1 u, mul_assoc, hnI, norm_mul, hnI]
      _ ≤ ‖w - w'‖ * (1 / 8) + 9 / 8 * ‖w - w'‖ ^ 2 + 1 / 8 * ‖w - w'‖ := by
        gcongr
        · exact hg w (by rw [mem_closedBall, dist_eq_norm]; exact hw) w'
            (by rw [mem_closedBall, dist_eq_norm]; exact hw')
      _ ≤ 1 / 2 * ‖w - w'‖ := by nlinarith [norm_nonneg (w - w')]
  -- `T` maps the disc to itself, since `|T w₀ - w₀| = |g w₀| ≤ 1/32`
  have hmaps : Set.MapsTo T (closedBall w₀ (1 / 16)) (closedBall w₀ (1 / 16)) := by
    intro w hw
    have h0 : T w₀ - w₀ = -(Complex.I * g w₀) := by
      simp only [hT, hw₀]
      ring
    rw [mem_closedBall, dist_eq_norm]
    calc ‖T w - w₀‖ = ‖(T w - T w₀) + (T w₀ - w₀)‖ := by ring_nf
      _ ≤ ‖T w - T w₀‖ + ‖T w₀ - w₀‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖w - w₀‖ + ‖g w₀‖ := by
        rw [h0, norm_neg, hnI]
        gcongr
        exact hLip w hw w₀ (mem_closedBall_self (by norm_num))
      _ ≤ 1 / 16 := by
        rw [mem_closedBall, dist_eq_norm] at hw
        linarith
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, hmaps.lipschitzOnWith_iff_restrict.1
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)⟩
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact hLip x hx y hy
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have h1 : Complex.I * (Complex.exp (Complex.I * y) - 1 - g y) = 0 := by
    have h := hfix.eq
    simp only [hT] at h
    linear_combination h
  have h2 := (mul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
  linear_combination h2

end TransitiveOperators
