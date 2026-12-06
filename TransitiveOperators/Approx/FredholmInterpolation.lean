module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial interpolation of analytic germs

At each interpolation point we take the required Taylor polynomial after
dividing by the product of the vanishing factors at all the other points.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace TransitiveOperators

theorem exists_polynomial_sub_eq_pow_mul_locally {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (n : ℕ) :
    ∃ p : Polynomial ℂ, ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
      ∀ᶠ z in 𝓝 a, f z - p.eval z = (z - a) ^ n * r z := by
  induction n generalizing f with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨q, r, hr, hqr⟩ := ih (hf.dslope a)
    refine ⟨Polynomial.C (f a) + (Polynomial.X - Polynomial.C a) * q, r, hr, ?_⟩
    filter_upwards [hqr] with z hz
    have h := sub_smul_dslope f a (b := z)
    change (z - a) * dslope f a z = f z - f a at h
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X]
    linear_combination -h + (z - a) * hz + (pow_succ' (z - a) n).symm * r z

/-- Polynomially interpolate at finitely many points to prescribed orders. -/
theorem exists_polynomial_interpolate_analytic_germs
    (F : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ) (hf : ∀ a ∈ F, AnalyticAt ℂ f a) :
    ∃ q : Polynomial ℂ, ∀ a ∈ F,
      ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
        ∀ᶠ z in 𝓝 a, f z - q.eval z = (z - a) ^ m a * r z := by
  classical
  let P (S : Finset ℂ) : Polynomial ℂ := ∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ m s
  have hP (S : Finset ℂ) (z : ℂ) : (P S).eval z = ∏ s ∈ S, (z - s) ^ m s := by simp [P, Polynomial.eval_prod]
  have hne (a : ℂ) : (P (F.erase a)).eval a ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr
      (fun s hs ↦ pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm))
  have hfact (a : ℂ) (ha : a ∈ F) (b : ℂ) (hb : b ∈ F.erase a) (z : ℂ) :
      (P (F.erase b)).eval z = (z - a) ^ m a * (P ((F.erase b).erase a)).eval z := by
    have hab : a ∈ F.erase b := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hb).symm, ha⟩
    simp only [hP]
    exact (Finset.mul_prod_erase _ _ hab).symm
  have hl (a : ℂ) (ha : a ∈ F) :
      ∃ q : Polynomial ℂ, ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
        ∀ᶠ z in 𝓝 a, f z / (P (F.erase a)).eval z - q.eval z = (z - a) ^ m a * r z :=
    exists_polynomial_sub_eq_pow_mul_locally ((hf a ha).div
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P (F.erase a)) _ (mem_univ _)) (hne a)) (m a)
  choose Q R hR hQR using hl
  let q := ∑ a ∈ F.attach, P (F.erase a) * Q a a.2
  refine ⟨q, fun a ha ↦ ?_⟩
  let a' : F := ⟨a, ha⟩
  let S := F.attach.erase a'
  let r (z : ℂ) := (P (F.erase a)).eval z * R a ha z -
    ∑ b ∈ S, (P ((F.erase b).erase a)).eval z * (Q b b.2).eval z
  have hr : AnalyticAt ℂ r a := by
    apply AnalyticAt.sub
    · exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P (F.erase a)) _ (mem_univ _)).mul (hR a ha)
    · apply Finset.analyticAt_fun_sum
      intro b hb
      exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P ((F.erase b).erase a)) _ (mem_univ _)).mul
        (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (Q b b.2) _ (mem_univ _))
  have hPa : ∀ᶠ z in 𝓝 a, (P (F.erase a)).eval z ≠ 0 :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P (F.erase a)) _ (mem_univ _)).continuousAt.eventually_ne (hne a))
  refine ⟨r, hr, ?_⟩
  filter_upwards [hQR a ha, hPa] with z hz hPa'
  have hmain : f z - ((P (F.erase a)).eval z * (Q a ha).eval z) =
      (z - a) ^ m a * ((P (F.erase a)).eval z * R a ha z) := by
    linear_combination (P (F.erase a)).eval z * hz +
      (mul_div_cancel₀ (f z) hPa').symm
  have heval : q.eval z = (P (F.erase a)).eval z * (Q a ha).eval z +
      ((z - a) ^ m a) * ∑ b ∈ S, (P ((F.erase b).erase a)).eval z * (Q b b.2).eval z := by
    dsimp [q]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach F a')]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hba : (b : ℂ) ∈ F.erase a := by
      refine Finset.mem_erase.mpr ⟨?_, b.2⟩
      intro h
      exact Finset.ne_of_mem_erase hb (Subtype.ext h)
    rw [hfact a ha b hba, mul_assoc]
  rw [heval]
  dsimp [r]
  linear_combination hmain

end TransitiveOperators
