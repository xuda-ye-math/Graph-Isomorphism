import GIMachine.First.Affine.Chart.Seed.Result

/-!
# Checking the affine seed and the factor order decision

One machine obtains the seed, its exact list of generators and a
threshold decision. A positive answer is followed by the order and
the representatives in numbering order. A negative answer has no
enumeration. The input consists of two unary numbers and the two
generator lists of the given chief section.
-/

noncomputable section

namespace GI.Verification.FirstChartSeed

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine.Chart
open GI.Tables.Fixed

section Boundary

variable {d n : ℕ} {H : Type} [Group H] (u : Joint.Section d n H) (w : u.Seed)

theorem at_zero : Seed.bounded u w 0 = [] := by
  let := w.equality
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
    (Seed.limited_length (Seed.sectionAction u w) 1 w.groupGens 0 0))

theorem at_order : Seed.bounded u w w.order = Seed.sectionRoots u w := by
  let := w.equality
  exact Seed.limited_eq (Seed.sectionAction u w) 1 w.groupGens w.order w.order
    (Seed.sectionRoots_length u w).le

theorem below_order (c : ℕ) (h : c < Nat.card w.T) : Seed.bounded u w c = [] := by
  apply List.eq_nil_of_length_eq_zero
  by_contra hn
  exact h.not_ge (w.exact_order.symm.le.trans ((Seed.enough u w c).mp hn))

theorem exact_order (c : ℕ) (h : Nat.card w.T ≤ c) :
    (Seed.bounded u w c).length = Nat.card w.T :=
  (Seed.bounded_size u w c (w.exact_order.le.trans h)).trans w.exact_order

end Boundary

structure Request where
  d : ℕ
  n : ℕ
  cap : ℕ
  H : Type
  [group : Group H]
  u : Joint.Section d n H

attribute [instance] Request.group

def input (j : Request) (i : Fin 4) : Bits :=
  if i = 0 then ones j.n
  else if i = 1 then ones j.cap
  else if i = 2 then (Codec.permutation j.n).list.put (j.u.factor.lower.map j.u.base.action)
  else (Codec.permutation j.n).list.put (j.u.factor.upper.map j.u.base.action)

def answer (j : Request) : Bits :=
  let w := j.u.seed
  if w.order ≤ j.cap then
    true :: (Codec.nat.put w.order ++ (Codec.permutation j.n).list.put
      ((Seed.sectionRoots j.u w).map (j.u.upperBase.action.comp w.K.subtype)))
  else [false]

def output (j : Request) : Bits :=
  (Codec.permutation j.n).put (j.u.upperBase.action j.u.seed.g) ++
    ((Codec.permutation j.n).list.put (j.u.seed.gens.map j.u.upperBase.action) ++ answer j)

def ports {α : Type} (j : α → Request) : Context α :=
  ⟨Fin 4,fun i a => input (j a) i⟩

theorem formula {α : Type} (j : α → Request) :
    Word (ports j) (fun a => output (j a)) := by
  let Γ := ports j
  let u := fun i => (j i).u
  let w := fun i => (u i).seed
  have hn : Num Γ (fun i => (j i).n) := Word.input Γ (0 : Fin 4)
  have hc : Num Γ (fun i => (j i).cap) := Word.input Γ (1 : Fin 4)
  have hl : Image.PermList Γ (fun i => (u i).factor.lower.map (u i).base.action) :=
    Word.input Γ (2 : Fin 4)
  have hu : Image.PermList Γ (fun i => (u i).factor.upper.map (u i).base.action) :=
    Word.input Γ (3 : Fin 4)
  obtain ⟨mark,gen⟩ := Seed.sectionSeed u hn hl hu
  have low := Seed.relations u hl
  have test := Seed.sectionTest u w hn low gen hc
  refine Word.append mark (Word.append gen ?_)
  apply Image.cases_word (f := fun a => answer (j a)) test
  · let β := {i : α // (w i).order ≤ (j i).cap}
    let e : β → α := Subtype.val
    let v := fun b : β => u (e b)
    let t := fun b : β => w (e b)
    have order := Seed.sectionOrder v t (hn.reindex e) (low.reindex e) (gen.reindex e)
      (hc.reindex e) (fun b => b.property)
    have rows := Seed.sectionEnumerate v t (hn.reindex e) (low.reindex e)
      (gen.reindex e) order
    apply ((Word.bit _ true).append (order.put.append rows)).congr
    intro b
    rw [answer, ite_eq_left b.property]
    rfl
  · apply (Word.bit _ false).congr
    intro b
    rw [answer, ite_eq_right b.property]

def boundary (j : Request) := (input j, output j)

def sample (b : Set.range boundary) : Request := Classical.choose b.property

theorem uniform :
    ∃ (p : Program) (c d : ℕ), ∀ (r : State) (j : Request) (n : ℕ),
      (∀ i, r.reg i.val = input j i) →
      (∀ i, (input j i).length ≤ n) →
      (∀ k, 5 ≤ k → r.reg k = []) →
      RunsTo p r (r.set 4 (output j ++ r.reg 4)) (c * (n+1)^d) := by
  obtain ⟨p,c,d,h⟩ := (formula sample).compile (fun i => i.val) 4 5
    (fun i => Nat.lt_succ_of_lt i.isLt) (by decide) (fun i => i.isLt.ne)
  refine ⟨p,c,d,?_⟩
  intro r j n hr hn hf
  let b : Set.range boundary := ⟨boundary j, j, rfl⟩
  have he : boundary (sample b) = boundary j := Classical.choose_spec b.property
  have hi : input (sample b) = input j := congrArg Prod.fst he
  have ho : output (sample b) = output j := congrArg Prod.snd he
  rw [← ho]
  refine h r b n (fun i => (hr i).trans (congrFun hi i).symm) ?_ hf
  intro i
  change (input (sample b) i).length ≤ n
  rw [hi]
  exact hn i

#print axioms GI.RAM.First.Affine.Chart.Seed.duplicates_zero
#print axioms GI.RAM.First.Affine.Chart.Seed.duplicates_num
#print axioms GI.RAM.First.Affine.Chart.Seed.prune
#print axioms GI.RAM.First.Affine.Chart.Seed.limited_length
#print axioms GI.RAM.First.Affine.Chart.Seed.limited_eq
#print axioms GI.RAM.First.Affine.Chart.Seed.limited_ne
#print axioms GI.RAM.First.Affine.Chart.Seed.limited_next
#print axioms GI.RAM.First.Affine.Chart.Seed.trim_word
#print axioms GI.RAM.First.Affine.Chart.Seed.limited_word
#print axioms GI.RAM.First.Affine.Chart.Seed.stages
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionGenerators_map
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionRoots_map
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionRoots_length
#print axioms GI.RAM.First.Affine.Chart.Seed.generators_map
#print axioms GI.RAM.First.Affine.Chart.Seed.roots_map
#print axioms GI.RAM.First.Affine.Chart.Seed.roots_length
#print axioms GI.RAM.First.Affine.Chart.Seed.upperAct
#print axioms GI.RAM.First.Affine.Chart.Seed.upperMap
#print axioms GI.RAM.First.Affine.Chart.Seed.lowerMap
#print axioms GI.RAM.First.Affine.Chart.Seed.normalMap
#print axioms GI.RAM.First.Affine.Chart.Seed.relations
#print axioms GI.RAM.First.Affine.Chart.Seed.generators
#print axioms GI.RAM.First.Affine.Chart.Seed.givenRoot
#print axioms GI.RAM.First.Affine.Chart.Seed.sameImage
#print axioms GI.RAM.First.Affine.Chart.Seed.groupMap
#print axioms GI.RAM.First.Affine.Chart.Seed.compareImages
#print axioms GI.RAM.First.Affine.Chart.Seed.groupVisible
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionEnumerate
#print axioms GI.RAM.First.Affine.Chart.Seed.enumerate
#print axioms GI.RAM.First.Affine.Chart.Seed.regular_size
#print axioms GI.RAM.First.Affine.Chart.Seed.enough
#print axioms GI.RAM.First.Affine.Chart.Seed.bounded_size
#print axioms GI.RAM.First.Affine.Chart.Seed.boundedCount
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionTest
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionOrder
#print axioms GI.RAM.First.Affine.Chart.Seed.test
#print axioms GI.RAM.First.Affine.Chart.Seed.order
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionRun
#print axioms GI.RAM.First.Affine.Chart.Seed.runWith
#print axioms GI.RAM.First.Affine.Chart.Seed.sectionSeed
#print axioms GI.RAM.First.Affine.Chart.Seed.run
#print axioms at_zero
#print axioms at_order
#print axioms below_order
#print axioms exact_order
#print axioms formula
#print axioms uniform

end GI.Verification.FirstChartSeed
