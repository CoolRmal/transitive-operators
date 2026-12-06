module

public import TransitiveOperators.Universal.JordanPacking
public import TransitiveOperators.Universal.PackingLayout

/-! # A uniform Jordan model approximates arbitrary finite-length Jordan models -/

@[expose] public section

noncomputable section

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def chainVertexEquiv {m : ℕ} (n : Fin m → Type) :
    (Σ k : Fin m, Fin (k.val + 1) × n k) ≃ (Σ x : (Σ k : Fin m, n k), Fin (x.1.val + 1)) :=
  ⟨fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun x => ⟨x.1.1, (x.2, x.1.2)⟩,
    fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩

omit [CompleteSpace H] in
private theorem exists_infinite_jordan_chain_family {m : ℕ} {J : H →L[ℂ] H}
    (c : JordanBasis m J) (hH : ¬ FiniteDimensional ℂ H) : ∃ k : Fin m, Infinite (c.ι k) := by
  by_contra! h
  have hf : Finite (Σ k : Fin m, Fin (k.val + 1) × c.ι k) := inferInstance
  exact (not_infinite_iff_finite.mpr hf) (infinite_of_hilbertBasis hH c.basis)

set_option maxHeartbeats 600000 in
/-- Every bounded-size Jordan model is a norm limit of similarities of a single
uniform Jordan model, with infinitely many zero slots. -/
theorem JordanBasis.exists_mem_closure_similarityOrbit_jordanModel {m : ℕ} {J : H →L[ℂ] H}
    (c : JordanBasis m J) (hH : ¬ FiniteDimensional ℂ H) :
    ∃ M : ℕ, 0 < M ∧ J ∈ closure (similarityOrbit (jordanModel M)) := by
  classical
  let : ∀ k : Fin m, Countable (c.ι k) := c.countable
  obtain ⟨k, hk⟩ := exists_infinite_jordan_chain_family c hH
  let l (x : Σ k : Fin m, c.ι k) : ℕ := x.fst.val + 1
  let : Infinite {x : (Σ k : Fin m, c.ι k) // l x = k.val + 1} :=
    Infinite.of_injective
      (fun x : c.ι k => (⟨⟨k, x⟩, rfl⟩ : {x : (Σ k : Fin m, c.ι k) // l x = k.val + 1}))
      (fun _ _ h => (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2 |> eq_of_heq)
  obtain ⟨M, hM, e, he⟩ := JordanPacking.exists_jordan_layout l
    (m := m) (k := k.val) (fun x => x.fst.isLt)
  let E := (chainVertexEquiv c.ι).trans e
  let b := c.basis.reindex E
  let p (z : (Fin M × ℕ) ⊕ ℕ) := (JordanBasis.pred (E.symm z)).map E
  have hp : ∀ i j k, p i = some k → p j = some k → i = j := by
    intro x y z hx hy
    obtain ⟨x', hx', hxE⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨y', hy', hyE⟩ := Option.map_eq_some_iff.mp hy
    have hxy : x' = y' := E.injective (hxE.trans hyE.symm)
    exact E.symm.injective (JordanBasis.pred_injective _ _ _ hx' (hxy ▸ hy'))
  have hlayout : ∀ x y, p x = some y → jordanPred M x = some y ∨
      ((jordanPred M x).isSome ∧ ∃ n : ℕ, y = .inr n) := by
    intro x y hxy
    obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.mp hxy
    cases hxold : E.symm x with
    | mk j ia =>
    obtain ⟨i, a⟩ := ia
    have hx : x = e ⟨⟨j, a⟩, i⟩ := by
      calc
        x = E (E.symm x) := (E.apply_symm_apply x).symm
        _ = _ := by rw [hxold]; rfl
    rw [hx] at hz ⊢
    change JordanBasis.pred (E.symm (E ⟨j, i, a⟩)) = some z at hz
    rw [Equiv.symm_apply_apply] at hz
    by_cases hi : i = 0
    · simp [JordanBasis.pred, hi] at hz
    · have hzz : z = ⟨j, (i - 1, a)⟩ := by
        simpa [JordanBasis.pred, hi] using hz.symm
      rw [hzz] at hzy
      change e ⟨⟨j, a⟩, i - 1⟩ = y at hzy
      rw [← hzy]
      apply he ⟨j, a⟩ i (i - 1)
      rw [Fin.coe_sub_one, ite_eq_right hi]
      have hinz : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
      omega
  have hJ : J = basisMap b (shiftVec b p) := by
    apply ext_hilbertBasis_end b
    intro x
    rw [basisMap_shiftVec_apply hp]
    change J (c.basis.reindex E x) = _
    rw [HilbertBasis.reindex_apply, c.apply_basis']
    cases heq : JordanBasis.pred (E.symm x) with
    | none => simp [p, heq]
    | some z => simp [b, p, heq]
  rw [hJ]
  exact ⟨M, hM, JordanPacking.layout_mem_closure_similarityOrbit b p hp hlayout⟩

end TransitiveOperators
