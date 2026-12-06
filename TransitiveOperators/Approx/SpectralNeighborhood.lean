module

public import Mathlib
public import TransitiveOperators.Approx.FredholmSpectrum

/-! # Compact neighborhoods in complementary components

A compact set inside an open set meets only finitely many connected components of the
open set. If the open set is the complement of a closed connected set, then each of its
components has connected complement. In a bounded component, a compact set can be
enlarged to a compact neighborhood whose complement is connected.
-/

@[expose] public section

open Set

namespace TransitiveOperators

section Components

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

omit [LocallyConnectedSpace X] in
private theorem connectedComponentIn_disjoint_of_ne {U : Set X} {x y : X}
    (h : connectedComponentIn U x ≠ connectedComponentIn U y) :
    Disjoint (connectedComponentIn U x) (connectedComponentIn U y) :=
  Set.disjoint_left.mpr fun _ hx hy => h ((connectedComponentIn_eq hx).trans
    (connectedComponentIn_eq hy).symm)

/-- A component of an open set is closed relative to that open set. -/
theorem closure_connectedComponentIn_inter_eq {U : Set X} (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ∩ U = connectedComponentIn U x := by
  refine Subset.antisymm (fun y hy => ?_)
    (fun _ hy => ⟨subset_closure hy, connectedComponentIn_subset U x hy⟩)
  by_contra hy'
  have hne : connectedComponentIn U x ≠ connectedComponentIn U y := fun he =>
    hy' (he ▸ mem_connectedComponentIn hy.2)
  obtain ⟨z, hz₁, hz₂⟩ :=
    mem_closure_iff.mp hy.1 _ hU.connectedComponentIn (mem_connectedComponentIn hy.2)
  exact Set.disjoint_left.mp (connectedComponentIn_disjoint_of_ne hne) hz₂ hz₁

/-- A compact subset of an open set has a finite cover by components of the open set, and
its intersection with each component is compact. -/
theorem exists_finset_connectedComponentIn_cover [T2Space X] {C U : Set X}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ t : Finset C, C ⊆ ⋃ i ∈ t, connectedComponentIn U (i : X) ∧
      ∀ x : X, IsCompact (C ∩ connectedComponentIn U x) := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun x : C => connectedComponentIn U (x : X))
    (fun _ => hU.connectedComponentIn)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn (hCU hx)⟩)
  refine ⟨t, ht, fun x => ?_⟩
  have heq : C ∩ connectedComponentIn U x = C ∩ closure (connectedComponentIn U x) := by
    refine Subset.antisymm (inter_subset_inter_right C subset_closure) ?_
    rintro y ⟨hyC, hycl⟩
    exact ⟨hyC, closure_connectedComponentIn_inter_eq hU x ▸ ⟨hycl, hCU hyC⟩⟩
  rw [heq]
  exact hC.inter_right isClosed_closure

/-- Removing any collection of components of the complement of a closed connected set
leaves a connected set. The closures of the remaining components attach to the original set. -/
theorem isConnected_compl_iUnion_connectedComponentIn_compl [PreconnectedSpace X]
    {K : Set X} (hKc : IsClosed K) (hK : IsConnected K) {ι : Type*} (a : ι → X) :
    IsConnected (⋃ i, connectedComponentIn Kᶜ (a i))ᶜ := by
  let U := ⋃ i, connectedComponentIn Kᶜ (a i)
  have hUK : U ⊆ Kᶜ := iUnion_subset fun i => connectedComponentIn_subset _ (a i)
  have hKU : K ⊆ Uᶜ := fun _ hz hzU => hUK hzU hz
  have ho : IsOpen Kᶜ := hKc.isOpen_compl
  have hmeet (y : X) (hy : y ∈ Kᶜ) :
      (K ∩ closure (connectedComponentIn Kᶜ y)).Nonempty := by
    by_contra hw
    have hs : closure (connectedComponentIn Kᶜ y) ⊆ Kᶜ := fun z hz hzK => hw ⟨z, hzK, hz⟩
    have hcl : closure (connectedComponentIn Kᶜ y) = connectedComponentIn Kᶜ y :=
      (inter_eq_left.mpr hs).symm.trans (closure_connectedComponentIn_inter_eq ho y)
    have htotal := IsClopen.eq_univ
      (⟨closure_eq_iff_isClosed.mp hcl, ho.connectedComponentIn⟩ :
        IsClopen (connectedComponentIn Kᶜ y))
      ⟨y, mem_connectedComponentIn hy⟩
    obtain ⟨z, hz⟩ := hK.nonempty
    have hz' : z ∈ connectedComponentIn Kᶜ y := htotal.symm ▸ mem_univ _
    exact connectedComponentIn_subset Kᶜ y hz' hz
  let f : Option {y : X // y ∈ Kᶜ ∧ y ∉ U} → Set X
    | none => K
    | some y => K ∪ closure (connectedComponentIn Kᶜ y.val)
  have hfconn (i) : IsConnected (f i) := by
    cases i with
    | none => exact hK
    | some y =>
      exact IsConnected.union (hmeet y.val y.property.1) hK
        ((isConnected_connectedComponentIn_iff.mpr y.property.1).closure)
  have hsub (i) : K ⊆ f i := by cases i <;> simp [f]
  have heq : Uᶜ = ⋃ i, f i := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · by_cases hyK : y ∈ K
      · exact mem_iUnion.mpr ⟨none, hyK⟩
      · refine mem_iUnion.mpr ⟨some ⟨y, hyK, hy⟩, ?_⟩
        exact Or.inr (subset_closure (mem_connectedComponentIn hyK))
    · apply iUnion_subset
      intro i
      cases i with
      | none => exact hKU
      | some y =>
        refine union_subset hKU fun z hzcl hzU => ?_
        obtain ⟨j, hzj⟩ := mem_iUnion.mp hzU
        have hz : z ∈ connectedComponentIn Kᶜ y.val :=
          closure_connectedComponentIn_inter_eq ho y.val ▸ ⟨hzcl, hUK hzU⟩
        have he := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzj).symm
        exact y.property.2 (mem_iUnion.mpr ⟨j, he ▸ mem_connectedComponentIn y.property.1⟩)
  change IsConnected Uᶜ
  rw [heq]
  obtain ⟨z, hz⟩ := hK.nonempty
  refine ⟨⟨z, mem_iUnion.mpr ⟨none, hz⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨z, mem_iInter.mpr fun i => hsub i hz⟩ fun i =>
    (hfconn i).isPreconnected

/-- Each component of the complement of a closed connected set has connected complement. -/
theorem isConnected_compl_connectedComponentIn_compl [PreconnectedSpace X] {K : Set X}
    (hKc : IsClosed K) (hK : IsConnected K) (x : X) :
    IsConnected (connectedComponentIn Kᶜ x)ᶜ := by
  have he : (⋃ _ : Unit, connectedComponentIn Kᶜ x) = connectedComponentIn Kᶜ x := by
    ext y
    exact ⟨fun hy => (mem_iUnion.mp hy).choose_spec,
      fun hy => mem_iUnion.mpr ⟨(), hy⟩⟩
  have h := isConnected_compl_iUnion_connectedComponentIn_compl hKc hK (fun _ : Unit => x)
  rwa [he] at h

/-- Finitely many closed sets with connected complements, in distinct complementary components
of a closed connected set, still have connected complement. -/
theorem isConnected_compl_iUnion_of_subset_complementary_components [PreconnectedSpace X]
    {K : Set X} (hKc : IsClosed K) (hK : IsConnected K) {ι : Type*} [Finite ι]
    {a : ι → X} (ha : Pairwise fun i j =>
      Disjoint (connectedComponentIn Kᶜ (a i)) (connectedComponentIn Kᶜ (a j)))
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i))
    (hFU : ∀ i, F i ⊆ connectedComponentIn Kᶜ (a i))
    (hFc : ∀ i, IsConnected (F i)ᶜ) :
    IsConnected (⋃ i, F i)ᶜ := by
  let U := fun i => connectedComponentIn Kᶜ (a i)
  let C := (⋃ i, U i)ᶜ
  let V := (⋃ i, F i)ᶜ
  have hC : IsConnected C := isConnected_compl_iUnion_connectedComponentIn_compl hKc hK a
  have hCV : C ⊆ V := compl_subset_compl.mpr (iUnion_mono hFU)
  have hKV : K ⊆ C := by
    intro z hz hzU
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
    exact connectedComponentIn_subset _ (a i) hzi hz
  have hV : IsOpen V := (isClosed_iUnion_of_finite hF).isOpen_compl
  obtain ⟨p, hp⟩ := hC.nonempty
  have hCpp := hC.isPreconnected.subset_connectedComponentIn hp hCV
  have hVp : V = connectedComponentIn V p := by
    refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
    let D := connectedComponentIn V z
    have hzz : z ∈ D := mem_connectedComponentIn hz
    by_cases hDC : (D ∩ C).Nonempty
    · obtain ⟨w, hwD, hwC⟩ := hDC
      have he := connectedComponentIn_eq hwD
      change connectedComponentIn V z = connectedComponentIn V w at he
      rw [connectedComponentIn_eq (hCpp hwC), ← he]
      exact hzz
    · have hDCc : D ⊆ Cᶜ := fun w hwD hwC => hDC ⟨w, hwD, hwC⟩
      have hzU : z ∈ ⋃ i, U i := compl_compl (⋃ i, U i) ▸ hDCc hzz
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
      have hDs : D ⊆ U i := by
        change D ⊆ connectedComponentIn Kᶜ (a i)
        have he : connectedComponentIn Kᶜ (a i) = connectedComponentIn Kᶜ z :=
          connectedComponentIn_eq hzi
        rw [he]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzz
          (hDCc.trans (compl_subset_compl.mpr hKV))
      have hDcl : closure D ∩ (F i)ᶜ ⊆ D := by
        rintro w ⟨hw, hwi⟩
        have hwV : w ∈ V := by
          intro hwF
          obtain ⟨j, hwj⟩ := mem_iUnion.mp hwF
          by_cases hij : i = j
          · exact hwi (hij ▸ hwj)
          · have hwu : w ∈ U j := hFU j hwj
            have hw' : w ∈ U i := by
              change w ∈ connectedComponentIn Kᶜ (a i)
              rw [← closure_connectedComponentIn_inter_eq hKc.isOpen_compl (a i)]
              exact ⟨closure_mono hDs hw, connectedComponentIn_subset _ (a j) hwu⟩
            exact Set.disjoint_left.mp (ha hij) hw' hwu
        change w ∈ connectedComponentIn V z
        rw [← closure_connectedComponentIn_inter_eq hV z]
        exact ⟨hw, hwV⟩
      have hcover : (F i)ᶜ ⊆ D ∪ (closure D)ᶜ := fun w hw => by
        by_cases h : w ∈ closure D
        · exact Or.inl (hDcl ⟨h, hw⟩)
        · exact Or.inr h
      have hDD : Disjoint D (closure D)ᶜ :=
        Set.disjoint_left.mpr fun _ hD hc => hc (subset_closure hD)
      rcases (hFc i).isPreconnected.subset_or_subset hV.connectedComponentIn
          isClosed_closure.isOpen_compl hDD hcover with hh | hh
      · have hpF : p ∈ (F i)ᶜ := fun h => hp (mem_iUnion.mpr ⟨i, hFU i h⟩)
        exact (hDCc (hh hpF) hp).elim
      · have hzF : z ∈ (F i)ᶜ := fun h => hz (mem_iUnion.mpr ⟨i, h⟩)
        exact (hh hzF (subset_closure hzz)).elim
  change IsConnected V
  rw [hVp]
  exact isConnected_connectedComponentIn_iff.mpr (hCV hp)

end Components

/-- A compact subset of a bounded open set with connected complement admits a compact
neighborhood inside the open set whose complement is connected. -/
theorem exists_compact_between_connected_compl {X : Type*} [MetricSpace X] [ProperSpace X]
    [LocallyConnectedSpace X] {C U : Set X} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (hb : Bornology.IsBounded U) (hc : IsConnected Uᶜ) :
    ∃ F : Set X, IsCompact F ∧ C ⊆ interior F ∧ F ⊆ U ∧ IsConnected Fᶜ := by
  obtain ⟨F, hF, hCF, hFU⟩ := exists_compact_between hC hU hCU
  obtain ⟨x, hx⟩ := hc.nonempty
  have hxF : x ∈ Fᶜ := fun hxF => hx (hFU hxF)
  let F' := (connectedComponentIn Fᶜ x)ᶜ
  have hs : F' ⊆ U :=
    compl_compl U ▸ compl_subset_compl.mpr
      (hc.isPreconnected.subset_connectedComponentIn hx (compl_subset_compl.mpr hFU))
  have hFF' : F ⊆ F' :=
    compl_compl F ▸ compl_subset_compl.mpr (connectedComponentIn_subset Fᶜ x)
  have hclosed : IsClosed F' := (hF.isClosed.isOpen_compl.connectedComponentIn).isClosed_compl
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hb
  refine ⟨F', (isCompact_closedBall x r).of_isClosed_subset hclosed (hs.trans hr),
    hCF.trans (interior_mono hFF'), hs, ?_⟩
  simpa [F'] using isConnected_connectedComponentIn_iff.mpr hxF

/-- The exterior of a nonnegative-radius disk is connected. It is the image of the
product of the positive radial interval and the unit circle. -/
theorem isConnected_complex_disk_exterior {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
  let g (p : ℝ × ℂ) : ℂ := p.1 • p.2
  have hg : Continuous g := continuous_fst.smul continuous_snd
  have hSphere : IsConnected (Metric.sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      _ zero_le_one
  have himage : g '' (Ioi r ×ˢ Metric.sphere (0 : ℂ) 1) =
      (Metric.closedBall (0 : ℂ) r)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      change r < s at hs
      rw [Metric.mem_sphere, dist_zero_right] at hw
      simp [g, Metric.mem_closedBall, dist_zero_right, hw, abs_of_nonneg
        (hr.trans hs.le), hs]
    · intro hz
      have hz' : r < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hz0 : 0 < ‖z‖ := hr.trans_lt hz'
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz', ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hz0.le), inv_mul_cancel₀ hz0.ne']
      · change ‖z‖ • (‖z‖⁻¹ • z) = z
        rw [smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
  rw [← himage]
  exact (isConnected_Ioi.prod hSphere).image _ hg.continuousOn

/-- Every unbounded component of the complement of a subset of a disk contains the
entire exterior of that disk. -/
theorem complex_disk_exterior_subset_connectedComponentIn_compl {K : Set ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hK : K ⊆ Metric.closedBall 0 r) {x : ℂ}
    (hx : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)) :
    (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ connectedComponentIn Kᶜ x := by
  have hne : ¬ connectedComponentIn Kᶜ x ⊆ Metric.closedBall 0 r :=
    fun h => hx ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨r, h⟩)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hne
  rw [connectedComponentIn_eq hz]
  exact (isConnected_complex_disk_exterior hr).isPreconnected.subset_connectedComponentIn
    hz' (compl_subset_compl.mpr hK)

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a component of the index-zero Fredholm set contains a spectral point and the
full spectrum is connected, then the whole component is contained in the spectrum. -/
theorem connectedComponentIn_essentialSpectrum_compl_subset_spectrum {T : H →L[ℂ] H}
    (hi : IndexZeroAtSemiFredholmPoints T) (hσ : IsPreconnected (spectrum ℂ T))
    (hₑ : (essentialSpectrum T).Nonempty) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) (hzₑ : z ∉ essentialSpectrum T) :
    connectedComponentIn (essentialSpectrum T)ᶜ z ⊆ spectrum ℂ T := by
  intro w hw
  by_contra hwσ
  let U := connectedComponentIn (essentialSpectrum T)ᶜ z
  have hd : Disjoint U (spectrum ℂ T) := disjoint_spectrum_of_connected_indexZero
    hi hσ hₑ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    ⟨w, hw, hwσ⟩
  exact Set.disjoint_left.mp hd (mem_connectedComponentIn hzₑ) hz

/-- Under the AFV index and connectedness conditions, the spectrum outside the
essential spectrum is a union of bounded open components. -/
theorem isOpen_spectrum_sdiff_essentialSpectrum {T : H →L[ℂ] H}
    (hi : IndexZeroAtSemiFredholmPoints T) (hσ : IsPreconnected (spectrum ℂ T))
    (hₑ : (essentialSpectrum T).Nonempty) :
    IsOpen (spectrum ℂ T \ essentialSpectrum T) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let U := connectedComponentIn (essentialSpectrum T)ᶜ x
  have hU : IsOpen U := (isCompact_essentialSpectrum T).isClosed.isOpen_compl.connectedComponentIn
  have hxs : x ∈ U := mem_connectedComponentIn hx.2
  refine Filter.mem_of_superset (hU.mem_nhds hxs) fun z hz => ⟨?_, ?_⟩
  · exact connectedComponentIn_essentialSpectrum_compl_subset_spectrum hi hσ hₑ hx.1 hx.2 hz
  · exact connectedComponentIn_subset (essentialSpectrum T)ᶜ x hz

/-- The portion of the spectrum outside a neighborhood of the essential spectrum is
covered by finitely many Fredholm components. In each selected component it has a
compact neighborhood with connected complement. -/
theorem exists_finset_spectral_components_runge_neighborhoods {T : H →L[ℂ] H}
    (hi : IndexZeroAtSemiFredholmPoints T) (hσ : IsPreconnected (spectrum ℂ T))
    (hₑ : IsConnected (essentialSpectrum T)) {V : Set ℂ} (hV : IsOpen V)
    (hₑV : essentialSpectrum T ⊆ V) :
    ∃ t : Finset {z : ℂ // z ∈ spectrum ℂ T \ V},
      (spectrum ℂ T \ V) ⊆ ⋃ x ∈ t, connectedComponentIn (essentialSpectrum T)ᶜ (x : ℂ) ∧
      ∀ x ∈ t, ∃ F : Set ℂ, IsCompact F ∧
        ((spectrum ℂ T \ V) ∩ connectedComponentIn (essentialSpectrum T)ᶜ (x : ℂ)) ⊆
          interior F ∧
        F ⊆ connectedComponentIn (essentialSpectrum T)ᶜ (x : ℂ) ∧ IsConnected Fᶜ := by
  have hC := (spectrum.isCompact ℂ T).diff hV
  have hₑc : IsClosed (essentialSpectrum T) := (isCompact_essentialSpectrum T).isClosed
  have hU : IsOpen (essentialSpectrum T)ᶜ := hₑc.isOpen_compl
  have hCU : (spectrum ℂ T \ V) ⊆ (essentialSpectrum T)ᶜ :=
    fun _ hz he => hz.2 (hₑV he)
  obtain ⟨t, ht, hc⟩ := exists_finset_connectedComponentIn_cover hC hU hCU
  refine ⟨t, ht, fun x _ => ?_⟩
  have hxs : (x : ℂ) ∈ spectrum ℂ T := x.property.1
  have hxₑ : (x : ℂ) ∉ essentialSpectrum T := hCU x.property
  have hB := (spectrum.isCompact ℂ T).isBounded.subset
    (connectedComponentIn_essentialSpectrum_compl_subset_spectrum
      hi hσ hₑ.nonempty hxs hxₑ)
  exact exists_compact_between_connected_compl (hc x) hU.connectedComponentIn inter_subset_right
    hB (isConnected_compl_connectedComponentIn_compl hₑc hₑ x)

/-- The finite Runge neighborhoods may be indexed by distinct components. -/
theorem exists_finite_spectral_components_runge_neighborhoods {T : H →L[ℂ] H}
    (hi : IndexZeroAtSemiFredholmPoints T) (hσ : IsPreconnected (spectrum ℂ T))
    (hₑ : IsConnected (essentialSpectrum T)) {V : Set ℂ} (hV : IsOpen V)
    (hₑV : essentialSpectrum T ⊆ V) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (F : ι → Set ℂ),
      (∀ i, a i ∈ spectrum ℂ T ∧ a i ∉ essentialSpectrum T ∧ a i ∈ F i) ∧
      (Pairwise fun i j =>
        Disjoint (connectedComponentIn (essentialSpectrum T)ᶜ (a i))
          (connectedComponentIn (essentialSpectrum T)ᶜ (a j))) ∧
      (spectrum ℂ T \ V) ⊆ ⋃ i, F i ∧
      ∀ i, IsCompact (F i) ∧
        ((spectrum ℂ T \ V) ∩ connectedComponentIn (essentialSpectrum T)ᶜ (a i)) ⊆
          interior (F i) ∧
        F i ⊆ connectedComponentIn (essentialSpectrum T)ᶜ (a i) ∧ IsConnected (F i)ᶜ := by
  classical
  obtain ⟨t, ht, hF⟩ := exists_finset_spectral_components_runge_neighborhoods hi hσ hₑ hV hₑV
  let s := fun x : {z : ℂ // z ∈ spectrum ℂ T \ V} =>
    connectedComponentIn (essentialSpectrum T)ᶜ (x : ℂ)
  let u := t.image s
  let b (i : u) := Classical.choose (Finset.mem_image.mp i.property)
  have hb (i : u) : b i ∈ t ∧ s (b i) = i := Classical.choose_spec (Finset.mem_image.mp i.property)
  let F (i : u) : Set ℂ := Classical.choose (hF (b i) (hb i).1)
  have hFi (i : u) := Classical.choose_spec (hF (b i) (hb i).1)
  refine ⟨u, inferInstance, fun i => (b i : ℂ), F, ?_, ?_, ?_, hFi⟩
  · intro i
    have hbₑ : (b i : ℂ) ∉ essentialSpectrum T := fun h => (b i).property.2 (hₑV h)
    exact ⟨(b i).property.1, hbₑ, interior_subset ((hFi i).2.1
      ⟨(b i).property, mem_connectedComponentIn hbₑ⟩)⟩
  · intro i j hij
    apply connectedComponentIn_disjoint_of_ne
    intro h
    apply hij
    exact Subtype.ext ((hb i).2.symm.trans (h.trans (hb j).2))
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hxt, hxC⟩ := mem_iUnion.mp hx
    let i : u := ⟨s x, Finset.mem_image.mpr ⟨x, hxt, rfl⟩⟩
    have he : s (b i) = s x := (hb i).2
    change z ∈ s x at hxC
    have hzb : z ∈ s (b i) := he.symm ▸ hxC
    exact mem_iUnion.mpr ⟨i, interior_subset ((hFi i).2.1 ⟨hz, hzb⟩)⟩

end Spectrum

end TransitiveOperators
