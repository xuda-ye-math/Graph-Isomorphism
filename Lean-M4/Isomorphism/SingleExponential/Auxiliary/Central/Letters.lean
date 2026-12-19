import Isomorphism.SingleExponential.Auxiliary.Central.Extract
import Isomorphism.SingleExponential.Ordinary.Alphabet.Support
import GIMachine.Auxiliary.SingleExponential.Central.Transport

/-!
# Natural coordinates for the simple factor

The recognition formula needs a bound on the letter count alone. Its
permutation on the alphabet converts elements in one direction. The
paired lifting service performs the inverse conversion.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Service
open GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

abbrev Seed.catalogue (u : Seed) : Catalogue where
  v := u.localView
  finite := inferInstanceAs (Finite u.T)
  simple := u.simple
  perfect := u.perfect
  s := u.generators
  hs := u.generated
  cap := Nat.card u.T
  bound := le_rfl

abbrev Seed.natural (u : Seed) : u.T →* Equiv.Perm (Fin u.n) :=
  (alternatingGroup _).subtype.comp u.model.toMonoidHom

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Seed} (h : Visible Γ u)

include h

theorem display : Catalogue.Display Γ (fun i => (u i).catalogue) :=
  ⟨h.degree,h.generators,_,h.degree.add (Num.const _ 2),fun i => (u i).bound⟩

theorem letters : Num Γ (fun i => (u i).n) := h.display.size

theorem relabel (e : ∀ i, MulAut (u i).T) (g : ∀ i, (u i).v.G)
    (hg : Scan.Table Γ (fun i => (u i).v.act (g i)))
    (he : ∀ i x, (e i x).val.val = g i * x.val.val * (g i)⁻¹) :
    Scan.Table Γ (fun i => (u i).alpha.perm (e i)) := by
  let l := fun i => (u i).generators
  let m := fun i => (l i).length
  have hn := Atom.Probe.length (fun i => (u i).localView) l h.generators
  have hx := Atom.Probe.read (fun i => (u i).localView) l h.degree h.generators
  have a := hg.liftFin m
  have d := h.degree.liftFin m
  apply h.display.action e
  apply Atom.Probe.mapTables (l := l) (fun i t => (u i).localView.act (e i t)) hn
  apply Word.congr ((a.mul hx d).mul (a.inv d) d)
  intro z
  change _ = (Codec.permutation _).put ((u z.1).v.act (e z.1 ((l z.1).get z.2)).val.val)
  rw [he,map_mul,map_mul,map_inv]
  rfl

theorem natural (x : ∀ i, (u i).T)
    (hx : Scan.Table Γ (fun i => (u i).localView.act (x i))) :
    Scan.Table Γ (fun i => (u i).natural (x i)) :=
  h.relabel (fun i => MulAut.conj (x i)) (fun i => (x i).val.val) hx (fun _ _ => rfl)

theorem roster : PermList Γ (fun i => (u i).generators.map (u i).natural) := by
  let l := fun i => (u i).generators
  have hn := Atom.Probe.length (fun i => (u i).localView) l h.generators
  apply Atom.Probe.mapTables (l := l) (fun i => (u i).natural) hn
  exact (h.liftFin (fun i => (l i).length)).natural (fun z => (l z.1).get z.2)
    (Atom.Probe.read (fun i => (u i).localView) l h.degree h.generators)

theorem inverse (t : ∀ i, alternatingGroup (Fin (u i).n))
    (ht : Scan.Table Γ (fun i => (t i).val)) :
    Scan.Table Γ (fun i => (u i).localView.act ((u i).model.symm (t i))) := by
  let x := fun i => (u i).model.symm (t i)
  have hx : Scan.Table Γ (fun i => (u i).natural (x i)) := by
    apply Word.congr ht
    intro i
    change _ = (Codec.permutation _).put ((u i).model ((u i).model.symm (t i))).val
    rw [MulEquiv.apply_symm_apply]
  have hm := Atom.Lift.transfer (G := fun i => (u i).T) (fun i => (u i).natural)
    (fun i => (u i).localView.act)
    (fun i => (alternatingGroup _).subtype_injective.comp (u i).model.injective)
    (fun i => (u i).generators) (fun i => [x i]) (fun i => (u i).generated)
    h.letters h.degree h.roster h.generators ((PermList.empty _).cons hx)
  exact Atom.Probe.get (l := fun i => [x i]) (f := fun i => (u i).localView.act) hm h.degree
    (i := fun _ => ⟨0,by simp⟩) (Num.const _ 0)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
