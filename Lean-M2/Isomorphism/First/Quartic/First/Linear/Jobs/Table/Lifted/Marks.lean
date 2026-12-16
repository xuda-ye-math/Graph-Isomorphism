import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Ground

/-!
# Marked actions with inert copy tags

Only the length of the tag interval involves the larger parameter.
The true image determines the radical profile and the mark action.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Ground

variable (z : Ground)

abbrev M := Fixed.Quartic.Labels.marks z.y.hd z.y.z
abbrev tags := max z.k (Fixed.Quartic.width z.y.d)
abbrev layer := Row.Upper.layer z.D z.y.hd z.y.z
abbrev rho := Fixed.Quartic.Copies.points (z.M.points.comap z.D.project) z.tags
abbrev sigma := z.M.parents.comap z.D.project

end Ground

namespace Ready

variable {α : Type} {Γ : Context α} {z : α → Ground} (h : Ready Γ z)

include h

theorem marked (g : ∀ i, (z i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (z i).M) g := by
  have e : (fun i => (z i).M) = (fun i =>
      Fixed.Quartic.Canonical.marks (z i).y.z.columns) := by
    funext i
    exact Fixed.Quartic.Canonical.marks_eq (z i).y.hd (z i).y.z (z i).y.canonical
  rw [e]
  exact First.Quartic.Profile.markings (fun i => (z i).y.hd) (fun i => (z i).y.z.toState)
    h.data h.profile h.scale g hg

theorem unit : Affine.Single.Marked Γ (fun i => (z i).M) (fun _ => 1) :=
  h.marked _ (Scan.Table.identity h.data.size)

theorem tags : Num Γ (fun i => (z i).tags) := by
  have w := First.Quartic.width_num h.data.degree
  apply (h.degree.iteLe w w h.degree).congr
  intro i
  split
  · exact (max_eq_right ‹_›).symm
  exact (max_eq_left (le_of_not_ge ‹_›)).symm

theorem n : Num Γ (fun i => ((z i).tags + 1) * (z i).M.n) :=
  (h.tags.add (Num.const _ 1)).mul h.unit.n

theorem parent : Word Γ (fun i =>
    (Codec.nat.vector _).put (fun j => ((z i).layer.parent j).val)) := by
  have hp := First.Quartic.copies_parents (u := fun i => (z i).tags) h.unit
  exact Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun i j => ((z i).layer.parent j).val) h.n hp.put

theorem points :
    Scan.Batch Γ (fun i => (z i).base.gens.map ((z i).base.action.prod
      (z i).rho.toPerm)) := by
  let s := fun i => (z i).base.gens
  let f := fun i => ⇑(z i).base.action
  let g := fun i => ⇑(z i).rho.toPerm
  let q := fun i t => ((z i).D.project t).val
  let n := fun i => (s i).length
  have hs := Atom.Probe.count (l := s) (f := f) h.home.gens
  have src : PermList Γ (fun i => (s i).map (q i)) := by
    refine Word.congr h.raw (fun i => ?_)
    apply congrArg (Codec.permutation _).list.put
    exact List.map_map
  have read := Atom.Probe.entries (l := s) (f := q) src h.data.size
  let elem := fun j : Σ i, Fin (n i) => (s j.1).get j.2
  have ex := h.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have labels := ex.marked (fun j => (z j.1).D.project (elem j)) read
  have table := First.Quartic.projected (fun j => (z j.1).D.project) elem labels
    (h.tags.liftFin n)
  exact First.Direct.Extension.paired s f g h.home.size h.n h.home.gens
    (Atom.Probe.mapTables (l := s) g hs table)

end Ready


end GI.Quartic.TableRAM.Lifted.Cover
