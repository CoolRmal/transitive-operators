module

public import TransitiveOperators.Polynomial.DecRecursion
public import TransitiveOperators.Polynomial.SquareRecord
public import TransitiveOperators.Polynomial.Grading

/-!
# The square construction (§12, Theorem `square`)

Section 12 of the manuscript ("The limit and the square problem"). The recursion of §7 for
`K = {0}` and `p = 2` (`DecRun`), every stage decorated with a grading of order `2` that is an
isometric involution (`SqDec`), every step given by `exists_gradedStep` (Lemma `graded` with the
middle action `0`). The grading of level `m + 1` is `diag (G, W, G)` with `W` isometric, so the
gradings form a twist by `-1` of the record in the sense of `Twist.lean`, and they stay isometric
involutions: this is `SquareData`, which `SquareRecord.lean` turns into the operator of
Theorem `square`.

Everything here is proved from the leaves of `Grading.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

namespace SquareConstruction

/-- The decoration of a stage: a grading of order `2` that is an isometric involution. -/
structure SqDec (m : ℕ) (st : Stage 2 m) where
  /-- the grading -/
  G : Matrix (Fin st.d) (Fin st.d) ℂ
  /-- a cyclic vector of grade zero -/
  e : Fin st.d → ℂ
  graded : IsGraded 2 st.T G e
  d_pos : 0 < st.d
  isom : ∀ x, ‖matOp 2 G x‖ = ‖x‖

/-- A step at a decorated stage, with the decoration of the next stage. -/
structure SqStep (m : ℕ) (st : Stage 2 m) (dec : SqDec m st) where
  /-- the step -/
  o : StepOut 2 two_ne_top_ennreal {0} st
  /-- the decoration of the next stage -/
  dec' : SqDec (m + 1) o.nx
  V_eq : o.V = 0
  /-- the grading on the new roots -/
  W : FinLp 2 (Roots o.ch) →L[ℂ] FinLp 2 (Roots o.ch)
  norm_W : ∀ y, ‖W y‖ = ‖y‖
  G_eq : matOp 2 dec'.G =
    (coordStep 2 two_ne_top_ennreal o.ch).diag (matOp 2 dec.G) W (matOp 2 dec.G)

theorem nonempty_sqStep (m : ℕ) (st : Stage 2 m) (dec : SqDec m st) :
    Nonempty (SqStep m st dec) := by
  obtain ⟨o, G', e', W, hg, hV, hW, hG⟩ :=
    exists_gradedStep 2 two_ne_top_ennreal two_pos st dec.d_pos dec.graded
  have hd : 0 < o.nx.d := by have := o.two_mul_d_le; have := dec.d_pos; omega
  exact ⟨{ o := o
           dec' := { G := G', e := e', graded := hg, d_pos := hd
                     isom := fun x => by
                       rw [hG]
                       exact norm_coordStep_diag_apply 2 _ o.ch dec.isom hW x }
           V_eq := hV
           W := W
           norm_W := hW
           G_eq := hG }⟩

/-- The initial stage with its decoration. -/
structure SqInit where
  /-- the initial stage -/
  st : Stage 2 0
  one_lt : 1 < st.d
  /-- its decoration -/
  dec : SqDec 0 st

theorem nonempty_sqInit : Nonempty SqInit := by
  obtain ⟨st, G, e, hd, hg, hG⟩ := exists_initStage 2 (q := 2) two_pos
  exact ⟨{ st := st, one_lt := hd
           dec := { G := G, e := e, graded := hg, d_pos := by omega, isom := hG } }⟩

/-- The initial stage. -/
def sqInit : SqInit := nonempty_sqInit.some

/-- The run of the square construction. -/
def sqRun : DecRun 2 two_ne_top_ennreal {0} where
  D := SqDec
  st₀ := sqInit.st
  d_pos := sqInit.dec.d_pos
  d₀ := sqInit.dec
  next m st dec := ⟨(nonempty_sqStep m st dec).some.o, (nonempty_sqStep m st dec).some.dec'⟩

/-- The step taken at level `m`. -/
def stepAt (m : ℕ) : SqStep m (sqRun.stages m) (sqRun.decs m) :=
  (nonempty_sqStep m (sqRun.stages m) (sqRun.decs m)).some

theorem outs_eq (m : ℕ) : sqRun.outs m = (stepAt m).o := rfl

/-- The record of the square construction. -/
def sqRecord : SpecRecord 2 {0} := sqRun.specRecord

/-- The gradings of the run are square data for its record. -/
def sqData : SquareData sqRecord where
  m₀ := 0
  U m := matOp 2 (sqRun.decs m).G
  Umid m := (stepAt m).W
  norm_Umid_le m _ := norm_le_one_of_isometry (stepAt m).norm_W
  U_succ m _ := (stepAt m).G_eq
  comm m _ := by
    show matOp 2 (sqRun.decs m).G * matOp 2 (sqRun.stages m).T =
      (-1 : ℂ) • (matOp 2 (sqRun.stages m).T * matOp 2 (sqRun.decs m).G)
    rw [← matOp_mul, ← matOp_mul, ← matOp_smul, (sqRun.decs m).graded.twist, rootQ_two]
  comm_V m _ := by
    show (stepAt m).W * (stepAt m).o.V = (-1 : ℂ) • ((stepAt m).o.V * (stepAt m).W)
    rw [(stepAt m).V_eq, mul_zero, zero_mul, smul_zero]
  v := WithLp.toLp 2 (sqRun.decs 0).e
  U_v := congrArg (WithLp.toLp 2) (sqRun.decs 0).graded.fixed
  t_v := by
    show matOp 2 (sqRun.stages 0).T (WithLp.toLp 2 (sqRun.decs 0).e) ≠ 0
    rw [matOp_apply, WithLp.ofLp_toLp]
    have h := (sqRun.decs 0).graded.mulVec_ne_zero
      (by rw [Fintype.card_fin]; exact sqInit.one_lt)
    exact fun h0 => h (by simpa using congrArg WithLp.ofLp h0)
  norm_U_apply m _ x := (sqRun.decs m).isom x
  U_mul_U m _ := by
    show matOp 2 (sqRun.decs m).G * matOp 2 (sqRun.decs m).G = 1
    rw [← matOp_mul, ← sq, (sqRun.decs m).graded.pow_eq_one, matOp_one]

end SquareConstruction

open SquareConstruction in
/-- **The square construction**: a record for `K = {0}` on `L²[0,1]` with square data. -/
theorem exists_squareRecord : ∃ 𝔯 : SpecRecord 2 {0},
    Nonempty (SquareData 𝔯) ∧ Nonempty (TowerEmbedding 𝔯.J (FunLp 2)) :=
  ⟨sqRecord, ⟨sqData⟩, sqRun.exists_towerEmbedding⟩

end TransitiveOperators
