import GITheory.FPT.Classification
import Isomorphism.LogSquared.Receipt

/-! # A second statement of the M5 contract

Keep the classification, input promises, output test, fuel and bit charge
visible together. This statement uses the interpreter on arbitrary row
orders. Its negative branch also requires both group equalities.
-/

set_option autoImplicit false
namespace GI.Verification.M5
open GI.Simple

def Classification : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    ClassicalFamily T ∨ SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T ∨
    (∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group))

theorem classification_iff : Classification ↔ GI.CFSG := Iff.rfl

def Literal (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
    (∀ i, (G.neighborSet i).ncard ≤ d) → (∀ i, (H.neighborSet i).ncard ≤ d) →
    (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
    (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
    let w := encodeInput r s
    let L := 2 ^ (a * (Nat.clog 2 (d+2))^2) * (n+2)^b
    ∃ (c : ℕ) (t : RAM.State) (z : FullReply n),
      RAM.run L ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ = some (c,t) ∧
      w.length + c + (t.reg 1).length ≤ L ∧
      t.reg 1 = (Codec.fullReply n).put z ∧
      (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
      (∀ σ, z.1 = some σ → ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) ∧
      z.2.1.length ≤ (n+1)^2 ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∈ Subgroup.closure {g | g ∈ z.2.1} ↔
        ∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)) ∧
      z.2.2.length ≤ (n+1)^2 ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∈ Subgroup.closure {g | g ∈ z.2.2} ↔
        ∀ i j, H.Adj i j ↔ H.Adj (σ i) (σ j))

variable {n : ℕ} {p : RAM.Program} {a b : ℕ}
    {G H : SimpleGraph (Fin n)} {z : FullReply n}

theorem witness (h : FullCorrect G H z) :
    (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
    (∀ σ, z.1 = some σ → ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
  have hit := h.1
  cases e : z.1 with
  | none =>
    rw [e] at hit
    exact ⟨⟨fun _ => hit,fun _ => rfl⟩,fun _ e => nomatch e⟩
  | some σ =>
    rw [e] at hit
    refine ⟨⟨(fun h => nomatch h),fun h => (h ⟨isoOfCorrect hit⟩).elim⟩,?_⟩
    rintro τ e
    cases e
    exact hit

theorem literal_iff : FullBound p a b ↔ Literal p a b := by
  constructor
  · intro bound n d G H r s dg dh hr hs
    obtain ⟨z,hz,c,t,run,out,charge⟩ :=
      bound n d G H _ dg dh ⟨r,s,hr,hs,rfl⟩
    rw [← out] at charge
    exact ⟨c,t,z,run.run_eq (LogSquaredBudget a b n d) (by omega),charge,out,(witness hz).1,(witness hz).2,
      hz.2.1.1,hz.2.1.2,hz.2.2⟩
  rintro run n d G H w dg dh ⟨r,s,hr,hs,rfl⟩
  obtain ⟨c,t,z,steps,charge,out,miss,hit,gl,gg,hl,hg⟩ := run n d G H r s dg dh hr hs
  have answer : Correct G H z.1 := by
    cases e : z.1 with
    | none => exact miss.mp e
    | some σ => exact hit σ e
  exact ⟨z,⟨answer,⟨gl,gg⟩,hl,hg⟩,c,t,RAM.halts_of_run _ steps,out,by rwa [← out]⟩

theorem no_duplicate_row {r : Rows n} (hr : Presents r G) (i : Fin n) :
    (r i).Nodup := (hr i).1

theorem order_zero (h : FullBound p a b) (G H : SimpleGraph (Fin 0)) (d : ℕ) :
    FullAnswers p G H (encodeInput (n := 0) (fun _ => []) (fun _ => [])) (LogSquaredBudget a b 0 d) :=
  h 0 d G H _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    ⟨fun _ => [],fun _ => [],fun i => Fin.elim0 i,fun i => Fin.elim0 i,rfl⟩

/-- On edgeless inputs both output groups must be the entire symmetric group. -/
theorem zero_degree (h : FullBound p a b) (n : ℕ) :
    let w := encodeInput (n := n) (fun _ => []) (fun _ => [])
    ∃ (u : Equiv.Perm (Fin n)) (s t : List (Equiv.Perm (Fin n))),
      RAM.RunsIn p w ((Codec.fullReply n).put (some u,s,t)) (LogSquaredBudget a b n 0) ∧
      Subgroup.closure {g | g ∈ s} = ⊤ ∧ Subgroup.closure {g | g ∈ t} = ⊤ := by
  let E : SimpleGraph (Fin n) := ⊥
  let r : Rows n := fun _ => []
  have hr : Presents r E := by
    intro i
    exact ⟨List.nodup_nil,fun j => by simp [r,E]⟩
  have deg : DegreeBound E 0 := by
    intro v
    have hv : E.neighborSet v = ∅ := by ext; simp [E]
    simp [hv]
  have whole (l : List (Equiv.Perm (Fin n))) (hl : GeneratesAut E l) :
      Subgroup.closure {g | g ∈ l} = ⊤ := by
    apply top_unique
    intro σ _
    exact (hl.2 σ).mpr (fun _ _ => by simp [E])
  obtain ⟨⟨hit,s,t⟩,⟨hw,hs,ht⟩,run⟩ := h n 0 E E _ deg deg ⟨r,r,hr,hr,rfl⟩
  cases hit with
  | none => exact (hw ⟨⟨Equiv.refl _,fun {_ _} => Iff.rfl⟩⟩).elim
  | some u => exact ⟨u,s,t,run,whole _ hs,whole _ ht⟩

theorem negative (h : FullBound p a b) (miss : ¬ Nonempty (G ≃g H))
    {w : Bits} {d : ℕ} (dg : DegreeBound G d) (dh : DegreeBound H d) (inWord : GraphEncoding G H w) :
    ∃ s t, GeneratesAut G s ∧ GeneratesAut H t ∧
      RAM.RunsIn p w ((Codec.fullReply n).put (none,s,t)) (LogSquaredBudget a b n d) := by
  obtain ⟨z,hz,run⟩ := h n d G H w dg dh inWord
  refine ⟨z.2.1,z.2.2,hz.2.1,hz.2.2,?_⟩
  rw [← (witness hz).1.mpr miss]
  exact run

/-- Changing a legal upper bound can change the permitted fuel. It cannot
even change the order of either list in the reply to a fixed input word. -/
theorem degree_independent (h : FullBound p a b) {w : Bits} {d e : ℕ}
    (dg : DegreeBound G d) (dh : DegreeBound H d)
    (eg : DegreeBound G e) (eh : DegreeBound H e) (hw : GraphEncoding G H w) :
    ∃! z : FullReply n, FullCorrect G H z ∧
      RAM.RunsIn p w ((Codec.fullReply n).put z) (LogSquaredBudget a b n d) ∧
      RAM.RunsIn p w ((Codec.fullReply n).put z) (LogSquaredBudget a b n e) := by
  obtain ⟨z,hz,r⟩ := h n d G H w dg dh hw
  obtain ⟨y,_,s⟩ := h n e G H w eg eh hw
  have eq : y = z := (Codec.fullReply n).injective (s.unique r)
  subst y
  exact ⟨z,⟨hz,r,s⟩,fun _ h' => (Codec.fullReply n).injective (h'.2.1.unique r)⟩

/-- Two indistinguishable connected components on the given labels. -/
def matching : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.val / 2 = j.val / 2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def exchange : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- Even on rejection, the two lists must generate a permutation that
exchanges the copies and a permutation that moves just one vertex pair. -/
theorem repeated_components {z : FullReply 4} (h : FullCorrect matching ⊥ z) :
    z.1 = none ∧ exchange ∈ Subgroup.closure {g | g ∈ z.2.1} ∧
      Equiv.swap (0 : Fin 4) 1 ∈ Subgroup.closure {g | g ∈ z.2.1} ∧
      Subgroup.closure {g | g ∈ z.2.2} = ⊤ := by
  refine ⟨(witness h).1.mpr ?_,(h.2.1.2 exchange).mpr ?_,(h.2.1.2 _).mpr ?_,top_unique ?_⟩
  · rintro ⟨e⟩
    have edge : matching.Adj 0 1 := ⟨by decide,rfl⟩
    exact (SimpleGraph.bot_adj _ _).mp (e.map_adj_iff.mpr edge)
  · unfold matching exchange
    dsimp
    decide
  · unfold matching
    dsimp
    decide
  · intro σ _
    exact (h.2.2.2 σ).mpr (fun _ _ => by simp)

end GI.Verification.M5
