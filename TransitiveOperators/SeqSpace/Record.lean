module

public import TransitiveOperators.SeqSpace.RecordCyclic

/-!
# The limit argument on sequence towers

Assembly of `SeqSpace/RecordLimit.lean` (reference operators, `T`, `σ(T) = K`) and
`SeqSpace/RecordCyclic.lean` (transitivity): a `SeqRecord` with a weight certificate and a
dense embedding of its tower into a Banach space give a transitive operator with spectrum `K`
(manuscript §7, l. 1389–1411, together with §4 l. 619–660 and §5 l. 955–962, 1084–1092).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqRecord

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord p α ω K)

/-- **The limit argument, sequence spaces.** -/
theorem exists_isTransitive_spectrum_eq (hw : SeqWeights p α ω) (hK : IsCompact K)
    (hK₀ : K.Nonempty) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (𝔈 : TowerEmbedding 𝔯.J X) : ∃ T : X →L[ℂ] X, IsTransitive T ∧ spectrum ℂ T = K := by
  obtain ⟨R, hR⟩ := 𝔯.exists_ref 𝔈
  obtain ⟨T, hT⟩ := 𝔯.exists_tendsto_R hR
  exact ⟨T, 𝔯.isTransitive hR hT hw,
    (𝔯.spectrum_subset hR hT hK hK₀).antisymm (𝔯.subset_spectrum hR hT)⟩

end SeqRecord

end TransitiveOperators
