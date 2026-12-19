import Isomorphism.SingleExponential.Auxiliary.Central.Join

/-!
# Returning to the generating list of the caller

The matrix labels for the local generators and the complement span
the current group. One faithful sift per input generator restores the
caller's original order and multiplicities.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

open First.Quartic.Inflation.Affine.ShortDomain

namespace Node

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

private theorem concatenate {M : α → Evaluate.Model} {s t : ∀ i, List (M i).v.G}
    (a : Evaluate.Tagged Γ M s) (b : Evaluate.Tagged Γ M t) :
    Evaluate.Tagged Γ M (fun i => s i ++ t i) := by
  constructor
  · exact Word.congr (a.perms.append b.perms) (fun _ => by simp only [List.map_append])
  exact (a.tags.append b.tags).congr (fun i => by
    simp only [Evaluate.Model.tags,Aligned.Common.fields,List.map_append,List.flatMap_append])

namespace Branch

variable {b : α → Branch} (h : Ready Γ (fun i => (b i).p))
    {r : ∀ i, (b i).child.Reply} (hr : Computed Γ (p := fun i => (b i).child) r)
include h hr

theorem locals :
    Evaluate.Tagged Γ (fun i => ((b i).join (r i)).table.model) (fun i => (b i).localList) := by
  let l := fun i => List.finRange (b i).count
  let n := fun i => (l i).length
  let k := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let j := fun z => (k z).divNat
  let t := fun z : Σ i, Fin (n i) => (b z.1).point (k z).modNat
  have hk := index Γ (fun i => (b i).count)
  have m := (layer h).letters.sub (Num.const _ 2)
  have hl := rangeLength ((layer h).count.mul m)
  have hj : Num (Γ.bindFin n) (fun z => (j z).val) := Atom.Prime.divide hk (m.liftFin n)
  have ht : Num (Γ.bindFin n) (fun z => (t z).val.val) :=
    (Coeff.residue hk (m.liftFin n)).add (Num.const _ 2)
  have p := h.liftFin n
  have q := hr.liftFin n
  have gen := generator (α := Σ i, Fin (n i)) (Γ := Γ.bindFin n) (b := fun z => b z.1)
    p t ht j hj
  have tag := localTag (α := Σ i, Fin (n i)) (Γ := Γ.bindFin n) (b := fun z => b z.1)
    p q j hj t ht
  constructor
  · apply Word.congr (Atom.Probe.mapTables (l := l) (fun i => (b i).p.v.act ∘ (b i).atIndex)
      hl gen)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (List.map_map (l := l i) (f := (b i).atIndex) (g := (b i).p.v.act)).symm
  exact Evaluate.tags_map (M := fun i => ((b i).join (r i)).table.model) l
    (fun i => (b i).atIndex) hl tag

theorem complement :
    Evaluate.Tagged Γ (fun i => ((b i).join (r i)).table.model)
      (fun i => (b i).ks.map (b i).L.K.subtype) := by
  let k := fun i => (b i).ks
  let n := fun i => (k i).length
  have a := hr.labels
  have hk := Atom.Probe.read (fun i => (b i).child.v) k h.degree a.perms
  constructor
  · apply Word.congr a.perms
    intro i
    exact congrArg (Codec.permutation (b i).p.v.n).list.put
      (List.map_map (l := k i) (f := (b i).L.K.subtype) (g := (b i).p.v.act)).symm
  have ht := complementTag (α := Σ i, Fin (n i)) (Γ := Γ.bindFin n)
    (b := fun z => b z.1) (h.liftFin n) (hr.liftFin n)
    (fun z => (k z.1).get z.2) hk a.entries
  exact Evaluate.tags_map (M := fun i => ((b i).join (r i)).table.model) k
    (fun i => (b i).L.K.subtype) a.count ht

theorem returnValue :
    Computed Γ (p := fun i => (b i).p) (fun i => (b i).join (r i)) := by
  let n := fun i => (b i).p.s.length
  have a := joined h hr
  have c := concatenate (locals h hr) (complement h hr)
  refine ⟨a,Evaluate.Tagged.make h.roots ?_⟩
  exact Evaluate.evaluate (a.operations.liftFin n) (c.liftFin n)
    (fun z => (b z.1).generated) (fun z => (b z.1).p.s.get z.2)
    (Atom.Probe.read (fun i => (b i).p.v) (fun i => (b i).p.s) h.degree h.roots)

end Branch
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
