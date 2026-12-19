import GIMachine.Auxiliary.SingleExponential.Central.Projection
import Isomorphism.SingleExponential.Auxiliary.Central.Route
import GIMachine.Quartic.Affine.Short.Swaps

/-!
# Computing complement generators in the original degree

An even relabelling is recognized by membership in the natural image.
Each correction is pulled back to the original permutation domain.
The running product stores just one permutation of that degree.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Service
open GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential

open First.Quartic.Inflation.Affine.ShortDomain
open GI.Auxiliary.SingleExponential.Central

private theorem product {α : Type} {Γ : Context α} (v : α → Atom.View)
    (l : ∀ i, List (v i).G) (hn : Num Γ (fun i => (v i).n))
    (hl : Num Γ (fun i => (l i).length))
    (hx : Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => (v z.1).act ((l z.1).get z.2))) :
    Scan.Table Γ (fun i => (v i).act (l i).prod) := by
  let m := fun i => (l i).length
  let t := fun i k => ((l i).take k).prod
  let Δ := (Γ.bindFin m).adjoin (fun z => (Codec.permutation _).put ((v z.1).act (t z.1 z.2.val)))
  have first : Scan.Table Γ (fun i => (v i).act (t i 0)) :=
    Word.congr (Scan.Table.identity hn) (fun i => by simp [t])
  have old : Scan.Table Δ (fun z => (v z.1).act (t z.1 z.2.val)) := Word.input Δ none
  have next : Scan.Table Δ (fun z => (v z.1).act (t z.1 (z.2.val+1))) := by
    apply Word.congr (old.mul (Word.pull hx id some (fun _ _ => rfl))
      ((hn.liftFin m).pull id some (fun _ _ => rfl)))
    intro z
    simp only [t,List.take_succ_eq_append_getElem z.2.isLt,List.prod_append,
      List.prod_singleton,map_mul,List.get_eq_getElem,id_eq]
  exact Word.congr (Atom.Strip.iterate v m t hn hl first next)
    (fun i => by simp only [t,m,List.take_length])

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Seed} (h : Visible Γ u)

include h

theorem even (p : ∀ i, Equiv.Perm (Fin (u i).n)) (hp : Scan.Table Γ p) :
    Num Γ (fun i => bit (Equiv.Perm.sign (p i) = 1)) := by
  apply (h.roster.member hp h.letters).congr
  intro i
  apply congrArg bit
  apply propext
  rw [listGroup_map,(u i).generated,Seed.natural,Subgroup.map_top,MonoidHom.range_comp,
    show (u i).model.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr (u i).model.surjective,Subgroup.map_top,
    Subgroup.subtype_range,Equiv.Perm.mem_alternatingGroup]

theorem adjust (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i)))
    (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => ((u i).adjust (g i) (j i)).val) := by
  let p := fun i => (u i).permutation (g i) (j i)
  have hp := h.permutation g hg j hj
  have hi := hp.inv h.letters
  have hs := swap (fun i => (u i).layer.a) (fun i => (u i).layer.b)
    h.letters (Num.const _ 0) (Num.const _ 1)
  apply Word.congr (Word.iteEq (h.even p hp) (Num.const _ 1) hi (hi.mul hs h.letters))
  intro i
  dsimp only [p,Seed.adjust,correction]
  by_cases he : Equiv.Perm.sign ((u i).permutation (g i) (j i)) = 1
  · rw [ite_eq_left (bit_true he),dite_eq_left he]
  rw [bit_false he,ite_eq_right (by decide : (0 : ℕ) ≠ 1),dite_eq_right he]

theorem corrections (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i))) :
    PermList Γ (fun i => ((u i).corrections (g i)).map (u i).v.act) := by
  let s := fun i => List.finRange (u i).reps.length
  let m := fun i => (s i).length
  let t := fun i j => (u i).layer.embed j ((u i).adjust (g i) j)
  have hj := index Γ (fun i => (u i).reps.length)
  have c := h.liftFin m
  have v := c.adjust (fun z => g z.1) (hg.liftFin m) (fun z => (s z.1).get z.2) hj
  have a := c.embed (fun z => (s z.1).get z.2) hj
    (fun z => (u z.1).adjust (g z.1) ((s z.1).get z.2)) v
  apply Word.congr (Atom.Probe.mapTables (l := s) (fun i => (u i).v.act ∘ t i)
    (rangeLength h.count) a)
  intro i
  simp only [Seed.corrections,List.map_map,s,t]

theorem project (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i))) :
    Scan.Table Γ (fun i => (u i).next.act ((u i).layer.project (g i))) := by
  let v := fun i => (u i).v
  let l := fun i => (u i).corrections (g i)
  have a := h.corrections g hg
  have p := product v l h.degree (Atom.Probe.length v l a) (Atom.Probe.read v l h.degree a)
  apply Word.congr (hg.mul p h.degree)
  intro i
  change _ = (Codec.permutation _).put ((u i).v.act ((u i).layer.project (g i)).val)
  rw [(u i).projection,map_mul]

theorem short : PermList Γ (fun i => (u i).short.map (u i).next.act) := by
  let v := fun i => (u i).v
  let l := fun i => (u i).s
  have c := h.liftFin (fun i => (l i).length)
  have p := c.project (fun z => (l z.1).get z.2) (Atom.Probe.read v l h.degree h.roots)
  apply Atom.Pointwise.reduced (fun i => (u i).next) (fun i => (u i).projected) h.degree
  apply Word.congr (Atom.Probe.mapTables (l := l) (fun i => (u i).next.act ∘ (u i).layer.project)
    (Atom.Probe.length v l h.roots) p)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (List.map_map (l := (u i).s) (f := (u i).layer.project) (g := (u i).next.act)).symm

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
