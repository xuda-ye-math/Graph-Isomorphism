import Isomorphism.First.Quartic.First.Linear.Probe
import Isomorphism.First.Alternative.Short.Compress.Read
import GIMachine.First.Image.Membership

/-!
# Common input words for the ordinary linear chain

A sample is the internal instance with its degree parameter. Both
normal chains run on its one-coordinate question. The only contents
of a slice on the wire are its numbered generators in their given
order. A pair answer uses two ordinary permutations per entry.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer

structure Sample where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d

namespace Sample

variable (x : Sample)

abbrev t := x.j.single x.hd

abbrev Slice := Layer.Slice x.t.J

abbrev cap := Layer.allowance x.d x.t.measure

abbrev scale := (Scales.mk x.d).F

def list (B : x.Slice) := B.gens.map x.j.cover.group.subtype

def layer (B : x.Slice) := (Codec.permutation x.j.degree).list.put (x.list B)

/-- The single wreath coordinate identifies the source with a subgroup
of the permutation group on the original points. -/
def base : x.t.Source →* Perm x.j.degree :=
  x.j.cover.group.subtype.comp (Tables.Pair.base _)

def reply (y : x.t.Reply) :=
  (Payload.cosetCodec x.j.degree).option.put (y.map (GeneratorCoset.project x.base))

def terminal (y : Option x.t.Reply) : Bits :=
  match y with
  | none => [false]
  | some a => true :: x.reply a

def pairCodec (n : ℕ) :=
  let c := (Codec.permutation n).pair (Codec.permutation n)
  (c.list.pair c).option

def twin (g : x.t.Source × x.t.Source) := (x.base g.1,x.base g.2)

def pairs (z : x.t.Pairs) :=
  (pairCodec x.j.degree).put (z.answer.map fun a => (a.generators.map x.twin,x.twin a.rep))

def short (z : x.t.Pairs) :=
  ∀ a, z.answer = some a → a.generators.length ≤ x.t.measure^108

end Sample

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Sample}

structure Given (Γ : Context α) (x : α → Sample) : Prop where
  degree : Num Γ (fun i => (x i).d)
  payload : Word Γ (fun i => (x i).j.payload.encode)
  scale : Num Γ (fun i => (x i).scale)
  cap : Num Γ (fun i => (x i).cap)

abbrev At (Γ : Context α) (x : α → Sample) (B : ∀ i, (x i).Slice) :=
  First.Image.PermList Γ (fun i => (x i).list (B i))

abbrev AtPairs (Γ : Context α) (x : α → Sample) (z : ∀ i, (x i).t.Pairs) :=
  Word Γ (fun i => (x i).pairs (z i))

abbrev AtReply (Γ : Context α) (x : α → Sample) (y : ∀ i, (x i).t.Reply) :=
  Word Γ (fun i => (x i).reply (y i))

theorem Given.n (h : Given Γ x) : Num Γ (fun i => (x i).j.degree) :=
  h.payload.headField.congr (fun _ => field_zero _ _)

theorem Given.measure (h : Given Γ x) : Num Γ (fun i => (x i).j.measure) :=
  (Num.const _ 16).add h.payload.length

theorem Given.pull (h : Given Γ x) (f : β → α) (ι : Γ.Key → Δ.Key)
    (he : ∀ i a, Δ.val (ι i) a = Γ.val i (f a)) : Given Δ (fun a => x (f a)) :=
  ⟨h.degree.pull f ι he,h.payload.pull f ι he,h.scale.pull f ι he,h.cap.pull f ι he⟩

theorem Given.reindex (h : Given Γ x) (f : β → α) : Given (Γ.reindex f) (fun a => x (f a)) :=
  h.pull f id (fun _ _ => rfl)

theorem At.word {B : ∀ i, (x i).Slice} (h : At Γ x B) :
    Word Γ (fun i => (x i).layer (B i)) := h

end GI.Quartic.Large.Linear.Engine
