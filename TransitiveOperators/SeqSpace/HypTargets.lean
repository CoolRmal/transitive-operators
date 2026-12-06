module

public import TransitiveOperators.SeqSpace.HypConstruction
public import TransitiveOperators.SeqSpace.Weights

/-!
# Hypercyclic exponentials on `ℓ^p` and `c₀` (§10, sequence-space case)

The targets `hypercyclicExponential_seqLp` and `hypercyclicExponential_c0` of `Main.lean`. The
power recursion (`exists_seqPowRecord_seqLp`, `exists_seqPowRecord_c0`) gives a power record
whose tower embeds densely into the space; its limit argument
(`SeqPowRecord.hasHypercyclicExponential`) gives a transitive quasinilpotent `Q` with
`σ(e^{iQ}) = {1}` and every nonzero orbit of `e^{iQ}` dense. The weights are those of
`SeqSpace/Spectra.lean`: the endpoint cases need no separate argument, since `c₀` is the
machine at `p = ∞` with the weights of `ℓ^p` and `ℓ^1` the machine at `p = 1` with the weights
of §5 (the draft's "simultaneous endpoint version", l. 2239–2261, is not needed).

## Organization (`SeqSpace/Hyp*.lean`)

* `HypRecord.lean`: the record `SeqPowRecord` and its limit argument, `SeqRecord.one_lt_rank`;
* `HypLemmas.lean`: the leaves of the power stage (enlarged coordinate step, two-norm power
  lemma, power fields, transfer of the multiplier fields);
* `HypStep.lean`: states `SeqPowStage`, steps `SeqPowStepOut`, one step `exists_seqPowStepOut`;
* `HypConstruction.lean`: the recursion and the record;
* this file: the targets.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- **Hypercyclic exponentials on `ℓ^p`**, `1 ≤ p < ∞` (§10 with §4, §5). -/
theorem hasHypercyclicExponential_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (SeqLp p) := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have hw := seqWeights_l1
    obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqPowRecord_seqLp 1 hp l1Alpha l1Omega hw.α_pos hw.α_lt_one
      hw.ω_pos
    exact 𝔯.hasHypercyclicExponential hw 𝔈
  · have hw := seqWeights_lp p (lt_of_le_of_ne Fact.out hp1.symm) hp
    obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqPowRecord_seqLp p hp lpAlpha lpOmega hw.α_pos hw.α_lt_one
      hw.ω_pos
    exact 𝔯.hasHypercyclicExponential hw 𝔈

/-- **Hypercyclic exponentials on `c₀`** (§10 with §5). -/
theorem hasHypercyclicExponential_c0 : HasHypercyclicExponential C0 := by
  have hw := seqWeights_c0
  obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqPowRecord_c0 lpAlpha lpOmega hw.α_pos hw.α_lt_one hw.ω_pos
  exact 𝔯.hasHypercyclicExponential hw 𝔈

end TransitiveOperators
