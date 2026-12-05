module

public import TransitiveOperators.Riesz.Projection

/-!
# Riesz idempotents in complex Banach algebras

If the spectrum of an element `a` of a complex Banach algebra splits into two disjoint nonempty
closed pieces, the Riesz integral `(2πi)⁻¹ ∮_Γ (λ - a)⁻¹ dλ` over a cycle `Γ` surrounding one
piece and not the other is a nontrivial idempotent commuting with `a`. The integral depends
continuously on `a`, which shows that disconnectedness of the spectrum is an open condition.
These are the two facts from the holomorphic functional calculus that the manuscript uses
(Section 1 and Proposition C1 of Section 11).

The cycle is the boundary of a finite union of closed squares of a grid; Mathlib provides the
Cauchy–Goursat theorem for rectangles.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric Complex

namespace TransitiveOperators

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

namespace Riesz

/-- A compact set which is not preconnected splits into two disjoint nonempty compact pieces. -/
theorem exists_split_of_not_isPreconnected {s : Set ℂ} (hs : IsCompact s)
    (h : ¬ IsPreconnected s) :
    ∃ K₁ K₂ : Set ℂ, IsCompact K₁ ∧ IsCompact K₂ ∧ Disjoint K₁ K₂ ∧ s = K₁ ∪ K₂ ∧
      K₁.Nonempty ∧ K₂.Nonempty := by
  simp only [IsPreconnected, not_forall, exists_prop, not_nonempty_iff_eq_empty] at h
  obtain ⟨u, v, hu, hv, hsuv, ⟨x, hxs, hxu⟩, ⟨y, hys, hyv⟩, h0⟩ := h
  have hnot : ∀ z ∈ s, z ∈ u → z ∈ v → False := fun z hz h1 h2 =>
    (h0 ▸ ⟨hz, h1, h2⟩ : z ∈ (∅ : Set ℂ))
  refine ⟨s \ v, s \ u, hs.diff hv, hs.diff hu, ?_, ?_, ⟨x, hxs, hnot x hxs hxu⟩,
    ⟨y, hys, fun h => hnot y hys h hyv⟩⟩
  · rw [Set.disjoint_left]
    rintro z ⟨hzs, hzv⟩ ⟨-, hzu⟩
    rcases hsuv hzs with h | h
    · exact hzu h
    · exact hzv h
  · ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => h.1) fun h => h.1⟩
    by_cases hzv : z ∈ v
    · exact Or.inr ⟨hz, fun hzu => hnot z hz hzu hzv⟩
    · exact Or.inl ⟨hz, hzv⟩

theorem Grid.isInner_center {δ : ℝ} (hδ : 0 < δ) (z₀ : ℂ) :
    (Grid.mk δ (z₀ - ((δ / 2 : ℝ) : ℂ) * (1 + I))).IsInner (0, 0) z₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Grid.x, Grid.y] <;> linarith

/-- A grid region around a compact part `K` of the spectrum which is separated from the rest `L`
of the spectrum: its boundary misses the spectrum, its squares stay close to `K`, a given point
of `K` lies in the open interior of one of its squares, and its Riesz projection is
idempotent. -/
theorem exists_grid_region {a : A} {K L : Set ℂ} (hK : IsCompact K)
    (hσ : spectrum ℂ a ⊆ K ∪ L) {r : ℝ} (hr : 0 < r) (hKL : Disjoint (thickening r K) L)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) :
    ∃ g : Grid, ∃ Q : Finset (ℤ × ℤ), 0 < g.δ ∧ (∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) ∧
      (∀ q ∈ Q, g.square q ⊆ thickening r K) ∧ (∃ q₀ ∈ Q, g.IsInner q₀ z₀) ∧
      IsIdempotentElem (g.riesz Q a) := by
  have hδ : 0 < r / 8 := by positivity
  set g : Grid := Grid.mk (r / 8) (z₀ - ((r / 8 / 2 : ℝ) : ℂ) * (1 + I)) with hg
  have hgδ : g.δ = r / 8 := rfl
  have hδ' : 0 < g.δ := hδ
  obtain ⟨Q, hQ⟩ := g.exists_region hδ' hK.isBounded
  have hnear : ∀ z, (∃ p ∈ K, dist z p ≤ 4 * g.δ) → z ∈ thickening r K := by
    rintro z ⟨p, hp, hzp⟩
    exact mem_thickening_iff.2 ⟨p, hp, by rw [hgδ] at hzp; linarith⟩
  have hspec : ∀ z, z ∉ K → z ∈ thickening r K → z ∉ spectrum ℂ a := fun z h1 h2 h3 =>
    (hσ h3).elim h1 fun hL => hKL.ne_of_mem h2 hL rfl
  have hin : g.IsInner (0, 0) z₀ := Grid.isInner_center hδ z₀
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ Q := (hQ _).2 ⟨z₀, hin.mem_square, hz₀⟩
  have hbd : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a := fun z hz => by
    obtain ⟨h1, h2⟩ := g.mem_bdrySet_region hδ' hQ hz
    exact hspec z h1 (hnear z h2)
  refine ⟨g, Q, hδ', hbd, fun q hq z hz => ?_, ⟨(0, 0), h00, hin⟩, ?_⟩
  · exact hnear z (g.exists_dist_le_of_mem_nbhd hδ' hQ (Grid.subset_nbhd Q hq) hz)
  · refine Grid.isIdempotentElem_riesz hδ' (Grid.subset_nbhd Q) hbd (fun z hz => ?_)
      (fun q hq hqQ z hz => ?_) (fun q hq z hz => g.notMem_bdrySet_nbhd hδ' hq hz)
      (fun q hq q' h1 h2 => Grid.mem_nbhd.2 ⟨q, hq, h1, h2⟩)
    · obtain ⟨h1, h2⟩ := g.mem_bdrySet_nbhd hδ' hQ hz
      exact hspec z h1 (hnear z h2)
    · exact hspec z (g.notMem_of_mem_square hQ hqQ hz)
        (hnear z (g.exists_dist_le_of_mem_nbhd hδ' hQ hq hz))

end Riesz

open Riesz

/-- A disconnection of the spectrum gives a nontrivial idempotent commuting with the element. -/
theorem exists_isIdempotentElem_of_not_isPreconnected_spectrum {a : A}
    (ha : ¬ IsPreconnected (spectrum ℂ a)) :
    ∃ P : A, IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Commute P a := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hdisj, hσ, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ :=
    exists_split_of_not_isPreconnected (spectrum.isCompact ℂ a) ha
  obtain ⟨r, hr, hsep⟩ := hdisj.exists_thickenings hK₁ hK₂.isClosed
  have hKL : Disjoint (thickening r K₁) K₂ := hsep.mono_right (self_subset_thickening hr K₂)
  obtain ⟨g, Q, hδ, hbd, hsq, ⟨q₀, hq₀, hin⟩, hidem⟩ :=
    exists_grid_region hK₁ hσ.subset hr hKL hz₁
  refine ⟨g.riesz Q a, hidem,
    Grid.riesz_ne_zero hδ hbd (hσ ▸ Or.inl hz₁) hq₀ hin,
    Grid.riesz_ne_one hbd (hσ ▸ Or.inr hz₂) fun q hq hz => hKL.ne_of_mem (hsq q hq hz) hz₂ rfl,
    (Grid.commute_riesz hbd)⟩

/-- Elements with disconnected spectrum form an open set. -/
theorem eventually_not_isPreconnected_spectrum {a : A}
    (ha : ¬ IsPreconnected (spectrum ℂ a)) :
    ∀ᶠ b in 𝓝 a, ¬ IsPreconnected (spectrum ℂ b) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hdisj, hσ, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ :=
    exists_split_of_not_isPreconnected (spectrum.isCompact ℂ a) ha
  obtain ⟨r, hr, hsep⟩ := hdisj.exists_thickenings hK₁ hK₂.isClosed
  obtain ⟨g₁, Q₁, hδ₁, hbd₁, hsq₁, ⟨q₁, hq₁, hin₁⟩, -⟩ :=
    exists_grid_region hK₁ hσ.subset hr (hsep.mono_right (self_subset_thickening hr K₂)) hz₁
  obtain ⟨g₂, Q₂, hδ₂, hbd₂, hsq₂, ⟨q₂, hq₂, hin₂⟩, -⟩ :=
    exists_grid_region hK₂ (by rw [hσ, union_comm]) hr
      (hsep.symm.mono_right (self_subset_thickening hr K₁)) hz₂
  have hP₁ : g₁.riesz Q₁ a ≠ 0 := Grid.riesz_ne_zero hδ₁ hbd₁ (hσ ▸ Or.inl hz₁) hq₁ hin₁
  have hP₂ : g₂.riesz Q₂ a ≠ 0 := Grid.riesz_ne_zero hδ₂ hbd₂ (hσ ▸ Or.inr hz₂) hq₂ hin₂
  have hU : spectrum ℂ a ⊆ thickening r K₁ ∪ thickening r K₂ :=
    hσ ▸ union_subset_union (self_subset_thickening hr _) (self_subset_thickening hr _)
  have hev₀ : ∀ᶠ b in 𝓝 a, spectrum ℂ b ⊆ thickening r K₁ ∪ thickening r K₂ := by
    have := upperHemicontinuousAt_iff.1 (upperHemicontinuous_iff.1
      (upperHemicontinuous_spectrum ℂ A) a) _
      ((isOpen_thickening.union isOpen_thickening).mem_nhdsSet.2 hU)
    filter_upwards [this] with b hb using subset_of_mem_nhdsSet hb
  have hev₁ := (Grid.continuousAt_riesz hbd₁).eventually_ne hP₁
  have hev₂ := (Grid.continuousAt_riesz hbd₂).eventually_ne hP₂
  filter_upwards [hev₀, hev₁, hev₂] with b hb h1 h2
  have hm₁ : (spectrum ℂ b ∩ thickening r K₁).Nonempty := by
    by_contra hne
    exact h1 (Grid.riesz_eq_zero fun q hq z hz hzb => hne ⟨z, hzb, hsq₁ q hq hz⟩)
  have hm₂ : (spectrum ℂ b ∩ thickening r K₂).Nonempty := by
    by_contra hne
    exact h2 (Grid.riesz_eq_zero fun q hq z hz hzb => hne ⟨z, hzb, hsq₂ q hq hz⟩)
  intro hpre
  obtain ⟨z, -, hz1, hz2⟩ := hpre _ _ isOpen_thickening isOpen_thickening hb hm₁ hm₂
  exact hsep.ne_of_mem hz1 hz2 rfl

end TransitiveOperators
