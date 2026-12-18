import GIMachine.Graph.Rooted.Packet.Word

/-!
# Compiled packet operations

Expand the uniform polynomial bound for constructing a validated
request and for reading a count and two reply coordinates. Test
unequal degrees, repeated generators and the empty list.
-/

namespace GI.Verification.RootedPacket

open GI.RAM GI.RAM.Formula GI.Graph GI.Graph.Rooted GI.Graph.Rooted.Packet

variable {α : Type} {Γ : Context α} {a : α → Packet} {w : α → Payload}

theorem request (hp : Num Γ (fun y => (a y).p)) (hx : Num Γ (fun y => (a y).x))
    (hc : Num Γ (fun y => (a y).count))
    (hf : Num Γ.bind.bind (fun z => (a z.1.1).first z.1.2 z.2))
    (hs : Num Γ.bind.bind (fun z => (a z.1.1).second z.1.2 z.2))
    (hv : Num Γ.bind (fun z => (a z.1).color z.2))
    (h : ∀ y, (a y).Exact (w y)) (L : Layout Γ) :
    ∃ p : Program, ∃ C k : ℕ, ∀ (s : State) (x : α) (n : ℕ),
      (∀ i, s.reg (L.reg i) = Γ.val i x) → (∀ i, (Γ.val i x).length ≤ n) →
      (∀ j, L.base ≤ j → s.reg j = []) →
      RunsTo p s (s.set L.dst ((w x).encode ++ s.reg L.dst)) (C * (n+1)^k) := by
  exact ((word (a := a) hp hx hc hf hs hv).congr (fun y => (h y).encode_eq)).compile
    L.reg L.dst L.base L.below L.output L.apart

theorem replies {p x : α → ℕ} {xs : ∀ y, List (PermPair (p y) (x y))}
    (hp : Num Γ p) (hx : Num Γ x)
    (hw : Word Γ (fun y => (Payload.pairCodec (p y) (x y)).list.put (xs y)))
    (i : ∀ y, Fin (xs y).length) (j : ∀ y, Fin (p y)) (v : ∀ y, Fin (x y))
    (hi : Num Γ (fun y => (i y).val)) (hj : Num Γ (fun y => (j y).val))
    (hv : Num Γ (fun y => (v y).val)) (L : Layout Γ) :
    ∃ q : Program, ∃ C k : ℕ, ∀ (s : State) (y : α) (n : ℕ),
      (∀ i, s.reg (L.reg i) = Γ.val i y) → (∀ i, (Γ.val i y).length ≤ n) →
      (∀ j, L.base ≤ j → s.reg j = []) →
      RunsTo q s (s.set L.dst ((Codec.nat.put (xs y).length ++
        Codec.nat.put ((((xs y).get (i y)).1 (j y)).val) ++
        Codec.nat.put ((((xs y).get (i y)).2 (v y)).val)) ++ s.reg L.dst)) (C * (n+1)^k) := by
  have ha := hw.headField.congr (fun y => readCount_eq (xs y))
  have hb := (readFirst_num hp hx hw hi hj).congr (fun y => readFirst_eq (xs y) (i y) (j y))
  have hc := (readSecond_num hp hx hw hi hv).congr (fun y => readSecond_eq (xs y) (i y) (v y))
  exact ((ha.put.append hb.put).append hc.put).compile L.reg L.dst L.base L.below L.output L.apart

def sample : List (PermPair 3 2) :=
  [(Equiv.swap 0 2, 1), (1, Equiv.swap 0 1), (Equiv.swap 0 2, 1)]

def bits := (Payload.pairCodec 3 2).list.put sample

theorem entries :
    field bits 0 = 3 ∧ readFirst 3 2 bits 0 0 = 2 ∧ readFirst 3 2 bits 1 2 = 2 ∧
    readSecond 3 2 bits 1 1 = 0 ∧ readFirst 3 2 bits 2 2 = 0 ∧ readSecond 3 2 bits 2 1 = 1 ∧
    field ((Payload.pairCodec 0 0).list.put []) 0 = 0 := by decide

#print axioms request
#print axioms replies
#print axioms entries
#print axioms GI.Graph.Rooted.Packet.word
#print axioms GI.Graph.Rooted.Packet.Exact.encode_eq
#print axioms GI.Graph.Rooted.Packet.Exact.decode
#print axioms GI.Graph.Rooted.Packet.readCount_eq
#print axioms GI.Graph.Rooted.Packet.readFirst_eq
#print axioms GI.Graph.Rooted.Packet.readSecond_eq
#print axioms GI.Graph.Rooted.Packet.readFirst_num
#print axioms GI.Graph.Rooted.Packet.readSecond_num

end GI.Verification.RootedPacket
