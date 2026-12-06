module

public import TransitiveOperators.Universal.JordanModel

/-! # Indexing packets of Jordan chains -/

@[expose] public section

noncomputable section

namespace TransitiveOperators.JordanPacking

set_option maxHeartbeats 1000000

/-- The vertices in one packet consist of its extra chain followed by intact donor
chains and donor chains whose bottoms go into zero slots. -/
def Packet (a k r w : ℕ) := Fin a ⊕ ((Fin r ⊕ Fin w) × Fin (k + 1))

def splitBottom (k w : ℕ) :
    Fin w × Fin (k + 1) ≃ (Fin w × Fin k) ⊕ Fin w :=
  ((Equiv.refl _).prodCongr ((finSuccEquiv k).trans (Equiv.optionEquivSumPUnit.{0} _))).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.prodPUnit _)))

private theorem splitBottom_zero {k w : ℕ} (x : Fin w) :
    splitBottom k w (x, 0) = .inr x := by
  simp [splitBottom, finSuccEquiv_zero]

private theorem splitBottom_succ {k w : ℕ} (x : Fin w) (i : Fin k) :
    splitBottom k w (x, i.succ) = .inl (x, i) := by
  simp [splitBottom, finSuccEquiv_succ]

/- Put the intact chains before the shortened chains, so a shortened chain never
starts at active coordinate zero. -/
def packetEquiv {a k r w M : ℕ} (hM : (a + r * (k + 1)) + w * k = M) :
    Packet a k r w ≃ Fin M ⊕ Fin w :=
  calc
    Packet a k r w ≃ Fin a ⊕
        ((Fin r × Fin (k + 1)) ⊕ (Fin w × Fin (k + 1))) :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _)
    _ ≃ (Fin a ⊕ (Fin r × Fin (k + 1))) ⊕ (Fin w × Fin (k + 1)) :=
      (Equiv.sumAssoc _ _ _).symm
    _ ≃ Fin (a + r * (k + 1)) ⊕ ((Fin w × Fin k) ⊕ Fin w) :=
      Equiv.sumCongr
        ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
        (splitBottom k w)
    _ ≃ (Fin (a + r * (k + 1)) ⊕ (Fin w × Fin k)) ⊕ Fin w :=
      (Equiv.sumAssoc _ _ _).symm
    _ ≃ Fin M ⊕ Fin w :=
      Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
        (finSumFinEquiv.trans (finCongr hM))) (Equiv.refl _)

theorem packetEquiv_extra {a k r w M : ℕ} (hM : (a + r * (k + 1)) + w * k = M)
    (i : Fin a) :
    ∃ j : Fin M, packetEquiv hM (.inl i) = .inl j ∧ j.val = i.val := by
  exact ⟨_, rfl, rfl⟩

theorem packetEquiv_intact {a k r w M : ℕ} (hM : (a + r * (k + 1)) + w * k = M)
    (x : Fin r) (i : Fin (k + 1)) :
    ∃ j : Fin M, packetEquiv hM (.inr (.inl x, i)) = .inl j ∧
      j.val = a + (i.val + (k + 1) * x.val) := by
  exact ⟨_, rfl, rfl⟩

theorem packetEquiv_bottom {a k r w M : ℕ} (hM : (a + r * (k + 1)) + w * k = M)
    (x : Fin w) : packetEquiv hM (.inr (.inr x, 0)) = .inr x := by
  have h := splitBottom_zero (k := k) x
  unfold packetEquiv
  change ((Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr hM))) (Equiv.refl _)) ((Equiv.sumAssoc _ _ _).symm
      (.inr (splitBottom k w (x, 0))))) = _
  rw [h]
  rfl

theorem packetEquiv_shortened {a k r w M : ℕ}
    (hM : (a + r * (k + 1)) + w * k = M) (x : Fin w) (i : Fin k) :
    ∃ j : Fin M, packetEquiv hM (.inr (.inr x, i.succ)) = .inl j ∧
      j.val = a + r * (k + 1) + (i.val + k * x.val) := by
  let j : Fin M := (finCongr hM) (Fin.natAdd (a + r * (k + 1)) (finProdFinEquiv (x, i)))
  refine ⟨j, ?_, rfl⟩
  unfold packetEquiv
  change ((Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr hM))) (Equiv.refl _)) ((Equiv.sumAssoc _ _ _).symm
      (.inr (splitBottom k w (x, i.succ))))) = _
  rw [splitBottom_succ]
  rfl

section Packets

variable {α : Type*} (l : α → ℕ) (m k : ℕ)

/-- There is a packet for each non-donor chain and an infinite family of donor-only
packets. -/
abbrev PacketId := {x : α // l x ≠ k + 1} ⊕ ℕ

def extraLength : PacketId l k → ℕ
  | .inl x => l x.val
  | .inr _ => 0

/-- Put `m+2` donor chains in each packet and use one additional zero slot for
each vertex of its extra chain. -/
def intactCount (p : PacketId l k) : ℕ := m + 2 - (extraLength l k p + 1)

def zeroCount (p : PacketId l k) : ℕ := extraLength l k p + 1

abbrev DonorId := Σ p : PacketId l k, Fin (intactCount l m k p) ⊕ Fin (zeroCount l k p)

abbrev PacketVertex := Σ p : PacketId l k,
  Packet (extraLength l k p) k (intactCount l m k p) (zeroCount l k p)

private theorem extraLength_le (hl : ∀ x, l x ≤ m) (p : PacketId l k) :
    extraLength l k p ≤ m := by
  cases p with
  | inl x => exact hl x.val
  | inr _ => exact Nat.zero_le _

private theorem intactCount_pos (hl : ∀ x, l x ≤ m) (p : PacketId l k) :
    0 < intactCount l m k p := by
  have := extraLength_le l m k hl p
  unfold intactCount
  omega

theorem packet_size (hl : ∀ x, l x ≤ m) (p : PacketId l k) :
    (extraLength l k p + intactCount l m k p * (k + 1)) + zeroCount l k p * k =
      (m + 2) * (k + 1) - 1 := by
  have he : intactCount l m k p + zeroCount l k p = m + 2 := by
    have := extraLength_le l m k hl p
    unfold intactCount zeroCount
    omega
  have ha : extraLength l k p + 1 = zeroCount l k p := rfl
  have hb := congrArg (· * (k + 1)) he
  rw [Nat.add_mul] at hb
  simp only [Nat.mul_succ] at hb ⊢
  omega

instance instInfiniteDonorId : Infinite (DonorId l m k) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨.inr n, .inr ⟨0, Nat.zero_lt_succ _⟩⟩ : DonorId l m k)) fun _ _ h =>
      Sum.inr.inj (congrArg Sigma.fst h)

/-- The donor labels of fixed size can be allocated to all the available donor
chains in the packets. -/
def donorEquiv [Countable α] [Infinite {x : α // l x = k + 1}] :
    DonorId l m k ≃ {x : α // l x = k + 1} :=
  nonempty_equiv_of_countable.some

def extraVertexEquiv :
    (Σ p : PacketId l k, Fin (extraLength l k p)) ≃
      Σ x : {x : α // l x ≠ k + 1}, Fin (l x.val) := by
  letI : IsEmpty (Σ n : ℕ, Fin (extraLength l k (.inr n))) := ⟨fun x => x.2.elim0⟩
  exact (Equiv.sumSigmaDistrib (fun p => Fin (extraLength l k p))).trans (Equiv.sumEmpty _ _)

/-- Packet labels with their internal vertices are a reindexing of all the Jordan
chains. -/
def packetVertexEquiv [DecidablePred fun x => l x ≠ k + 1]
    (d : DonorId l m k ≃ {x : α // l x = k + 1}) :
    PacketVertex l m k ≃ Σ x : α, Fin (l x) :=
  calc
    PacketVertex l m k ≃
        (Σ p : PacketId l k, Fin (extraLength l k p)) ⊕
          (Σ p : PacketId l k,
            (Fin (intactCount l m k p) ⊕ Fin (zeroCount l k p)) × Fin (k + 1)) :=
      Equiv.sigmaSumDistrib _ _
    _ ≃ (Σ x : {x : α // l x ≠ k + 1}, Fin (l x.val)) ⊕
          (DonorId l m k × Fin (k + 1)) :=
      Equiv.sumCongr (extraVertexEquiv l k) (Equiv.sigmaProdDistrib _ _).symm
    _ ≃ (Σ x : {x : α // l x ≠ k + 1}, Fin (l x.val)) ⊕
          ({x : α // l x = k + 1} × Fin (k + 1)) :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr d (Equiv.refl _))
    _ ≃ (Σ x : {x : α // l x ≠ k + 1}, Fin (l x.val)) ⊕
          (Σ x : {x : α // ¬l x ≠ k + 1}, Fin (l x.val)) :=
      Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaEquivProd _ _).symm.trans
        (Equiv.sigmaCongr (Equiv.subtypeEquivRight fun _ => not_not.symm)
          (fun x => finCongr x.property.symm)))
    _ ≃ Σ x : ({x : α // l x ≠ k + 1} ⊕ {x : α // ¬l x ≠ k + 1}),
          Fin (l (Sum.elim Subtype.val Subtype.val x)) :=
      (Equiv.sumSigmaDistrib
        (fun x : {x : α // l x ≠ k + 1} ⊕ {x : α // ¬ l x ≠ k + 1} =>
          Fin (l (x.elim Subtype.val Subtype.val)))).symm
    _ ≃ Σ x : α, Fin (l x) :=
      Equiv.sigmaCongrLeft (β := fun x => Fin (l x))
        (Equiv.sumCompl (fun x => l x ≠ k + 1))

theorem packetVertexEquiv_extra [DecidablePred fun x => l x ≠ k + 1]
    (d : DonorId l m k ≃ {x : α // l x = k + 1})
    (x : {x : α // l x ≠ k + 1}) (i : Fin (l x.val)) :
    packetVertexEquiv l m k d ⟨.inl x, .inl i⟩ = ⟨x, i⟩ := rfl

theorem packetVertexEquiv_donor [DecidablePred fun x => l x ≠ k + 1]
    (d : DonorId l m k ≃ {x : α // l x = k + 1})
    (p : DonorId l m k) (i : Fin (k + 1)) :
    packetVertexEquiv l m k d ⟨p.fst, .inr (p.snd, i)⟩ =
      ⟨d p, i.cast (d p).property.symm⟩ := rfl

abbrev ZeroSlot := Σ p : PacketId l k, Fin (zeroCount l k p)

instance instInfiniteZeroSlot : Infinite (ZeroSlot l k) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨.inr n, ⟨0, Nat.zero_lt_succ _⟩⟩ : ZeroSlot l k)) fun _ _ h =>
      Sum.inr.inj (congrArg Sigma.fst h)

/-- Enumerating the packets and the zero slots realizes the layout in the
coordinates of a single uniform Jordan model. -/
def packetCoordinates (hl : ∀ x, l x ≤ m)
    (u : PacketId l k ≃ ℕ) (v : ZeroSlot l k ≃ ℕ) :
    PacketVertex l m k ≃ (Fin ((m + 2) * (k + 1) - 1) × ℕ) ⊕ ℕ :=
  let M := (m + 2) * (k + 1) - 1
  calc
    PacketVertex l m k ≃ Σ p : PacketId l k, Fin M ⊕ Fin (zeroCount l k p) :=
      Equiv.sigmaCongrRight fun p => packetEquiv (packet_size l m k hl p)
    _ ≃ (Σ _ : PacketId l k, Fin M) ⊕ ZeroSlot l k := Equiv.sigmaSumDistrib _ _
    _ ≃ (Fin M × ℕ) ⊕ ℕ :=
      Equiv.sumCongr
        ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans
          (Equiv.prodCongr (Equiv.refl _) u))) v

private theorem coordinates_left (hl : ∀ x, l x ≤ m)
    (u : PacketId l k ≃ ℕ) (v : ZeroSlot l k ≃ ℕ) (x : PacketVertex l m k) {j}
    (hj : packetEquiv (packet_size l m k hl x.fst) x.snd = .inl j) :
    packetCoordinates l m k hl u v x = .inl (j, u x.fst) := by
  unfold packetCoordinates
  simp [Equiv.sigmaCongrRight_apply, hj]

private theorem coordinates_right (hl : ∀ x, l x ≤ m)
    (u : PacketId l k ≃ ℕ) (v : ZeroSlot l k ≃ ℕ) (x : PacketVertex l m k) {j}
    (hj : packetEquiv (packet_size l m k hl x.fst) x.snd = .inr j) :
    packetCoordinates l m k hl u v x = .inr (v ⟨x.fst, j⟩) := by
  unfold packetCoordinates
  simp [Equiv.sigmaCongrRight_apply, hj]

private theorem jordanPred_inl_of_adjacent {M : ℕ} {i j : Fin M} (n : ℕ)
    (hij : i.val = j.val + 1) :
    jordanPred M (.inl (i, n)) = some (.inl (j, n)) := by
  have hi0 : i.val ≠ 0 := by omega
  unfold jordanPred
  simp only [ite_eq_right hi0, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true]
  apply Fin.ext
  change i.val - 1 = j.val
  omega

private theorem jordanPred_inl_isSome_of_pos {M : ℕ} {i : Fin M} (n : ℕ)
    (h : 0 < i.val) : (jordanPred M (.inl (i, n))).isSome := by
  simp [jordanPred, Nat.ne_of_gt h]

private abbrev JordanIndex (M : ℕ) := (Fin M × ℕ) ⊕ ℕ

private def ValidEdge {M : ℕ} (x y : JordanIndex M) : Prop :=
  jordanPred M x = some y ∨ ((jordanPred M x).isSome ∧ ∃ n, y = .inr n)

private theorem extra_validEdge (hl : ∀ x, l x ≤ m)
    (u : PacketId l k ≃ ℕ) (v : ZeroSlot l k ≃ ℕ) (p : PacketId l k)
    (i j : Fin (extraLength l k p)) (h : i.val = j.val + 1) :
    ValidEdge (packetCoordinates l m k hl u v ⟨p, .inl i⟩)
      (packetCoordinates l m k hl u v ⟨p, .inl j⟩) := by
  obtain ⟨i', hi, hival⟩ := packetEquiv_extra (packet_size l m k hl p) i
  obtain ⟨j', hj, hjval⟩ := packetEquiv_extra (packet_size l m k hl p) j
  rw [coordinates_left l m k hl u v ⟨p, .inl i⟩ (j := i') hi,
    coordinates_left l m k hl u v ⟨p, .inl j⟩ (j := j') hj]
  exact Or.inl (jordanPred_inl_of_adjacent _ (by omega))

private theorem donor_validEdge (hl : ∀ x, l x ≤ m)
    (u : PacketId l k ≃ ℕ) (v : ZeroSlot l k ≃ ℕ) (p : DonorId l m k)
    (i j : Fin (k + 1)) (h : i.val = j.val + 1) :
    ValidEdge (packetCoordinates l m k hl u v ⟨p.fst, .inr (p.snd, i)⟩)
      (packetCoordinates l m k hl u v ⟨p.fst, .inr (p.snd, j)⟩) := by
  obtain ⟨p, d | d⟩ := p
  · obtain ⟨i', hi, hival⟩ := packetEquiv_intact (packet_size l m k hl p) d i
    obtain ⟨j', hj, hjval⟩ := packetEquiv_intact (packet_size l m k hl p) d j
    rw [coordinates_left l m k hl u v ⟨p, .inr (.inl d, i)⟩ (j := i') hi,
      coordinates_left l m k hl u v ⟨p, .inr (.inl d, j)⟩ (j := j') hj]
    exact Or.inl (jordanPred_inl_of_adjacent _ (by omega))
  · have hi0 : i.val ≠ 0 := by omega
    let ii : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hii : i = ii.succ := Fin.ext (by change i.val = i.val - 1 + 1; omega)
    obtain ⟨i', hi, hival⟩ := packetEquiv_shortened (packet_size l m k hl p) d ii
    rw [hii, coordinates_left l m k hl u v ⟨p, .inr (.inr d, ii.succ)⟩ (j := i') hi]
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj, coordinates_right l m k hl u v ⟨p, .inr (.inr d, 0)⟩ (j := d) (packetEquiv_bottom
        (packet_size l m k hl p) d)]
      have hrr : 0 < intactCount l m k p := intactCount_pos l m k hl p
      refine Or.inr ⟨jordanPred_inl_isSome_of_pos _ ?_, _, rfl⟩
      have hmul : 0 < intactCount l m k p * (k + 1) := Nat.mul_pos hrr (Nat.zero_lt_succ _)
      omega
    · let jj : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hjj : j = jj.succ := Fin.ext (by change j.val = j.val - 1 + 1; omega)
      obtain ⟨j', hj, hjval⟩ := packetEquiv_shortened (packet_size l m k hl p) d jj
      rw [hjj, coordinates_left l m k hl u v ⟨p, .inr (.inr d, jj.succ)⟩ (j := j') hj]
      exact Or.inl (jordanPred_inl_of_adjacent _ (by dsimp [ii, jj] at hival hjval; omega))

end Packets

/-- A bounded countable family of finite chains with an infinite donor family
can be placed into the coordinates of a uniform Jordan model. Every consecutive
pair becomes either an ordinary predecessor or a graft into a zero slot. -/
theorem exists_jordan_layout {α : Type*} [Countable α] (l : α → ℕ)
    {m k : ℕ} (hl : ∀ x, l x ≤ m) [Infinite {x : α // l x = k + 1}] :
    ∃ M : ℕ, 0 < M ∧ ∃ e : (Σ x : α, Fin (l x)) ≃ ((Fin M × ℕ) ⊕ ℕ),
      ∀ (x : α) (i j : Fin (l x)), i.val = j.val + 1 →
        jordanPred M (e ⟨x, i⟩) = some (e ⟨x, j⟩) ∨
          ((jordanPred M (e ⟨x, i⟩)).isSome ∧ ∃ n : ℕ, e ⟨x, j⟩ = .inr n) := by
  classical
  let M := (m + 2) * (k + 1) - 1
  let u : PacketId l k ≃ ℕ := nonempty_equiv_of_countable.some
  let v : ZeroSlot l k ≃ ℕ := nonempty_equiv_of_countable.some
  let d := donorEquiv l m k
  let e := packetVertexEquiv l m k d
  let f := packetCoordinates l m k hl u v
  refine ⟨M, ?_, e.symm.trans f, ?_⟩
  · have hh : m + 2 ≤ (m + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    dsimp [M]
    omega
  · intro x i j hij
    change ValidEdge (f (e.symm ⟨x, i⟩)) (f (e.symm ⟨x, j⟩))
    by_cases hx : l x = k + 1
    · let p := d.symm ⟨x, hx⟩
      have hp : d p = ⟨x, hx⟩ := d.apply_symm_apply _
      let toPacket (s : Fin (l x)) : PacketVertex l m k :=
        ⟨p.fst, .inr (p.snd, s.cast hx)⟩
      have he (s : Fin (l x)) : e (toPacket s) = ⟨x, s⟩ := by
        change packetVertexEquiv l m k d ⟨p.fst, .inr (p.snd, s.cast hx)⟩ = _
        rw [packetVertexEquiv_donor, hp]
        rfl
      rw [← he i, ← he j, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact donor_validEdge l m k hl u v p (i.cast hx) (j.cast hx) hij
    · let p : {x : α // l x ≠ k + 1} := ⟨x, hx⟩
      have he (s : Fin (l x)) : e ⟨.inl p, .inl s⟩ = ⟨x, s⟩ :=
        packetVertexEquiv_extra l m k d p s
      rw [← he i, ← he j, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact extra_validEdge l m k hl u v (.inl p) i j hij

end TransitiveOperators.JordanPacking
