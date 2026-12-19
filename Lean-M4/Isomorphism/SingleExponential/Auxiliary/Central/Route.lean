import Isomorphism.SingleExponential.Auxiliary.Central.Letters

/-!
# Visible transitions of the simple factors

Find the target by comparing a shifted representative with the ordered
orbit. Conjugation with the corresponding transport then acts on the
recognized natural letters.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Service
open GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Seed} (h : Visible Γ u)

include h

theorem pos (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (u i).v.act ((u i).pos (j i))) :=
  Atom.Probe.get (l := fun i => (u i).reps) (f := fun i => (u i).v.act)
    h.representatives h.degree (i := j) hj

theorem destination (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i)))
    (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((u i).route (g i) (j i)).val) := by
  let m := fun i => (u i).reps.length
  let t := fun i => (u i).pos (j i) * (g i)⁻¹
  have ht : Scan.Table Γ (fun i => (u i).v.act (t i)) :=
    Word.congr ((h.pos j hj).mul (hg.inv h.degree) h.degree)
      (fun _ => by simp only [t,map_mul,map_inv])
  have hc := h.compare (Γ.bindFin m) Sigma.fst some (fun _ _ => rfl) (fun z => t z.1)
    (fun z => (u z.1).pos z.2) (ht.liftFin m)
    ((h.liftFin m).pos Sigma.snd (Num.finIndex Γ m))
  exact locate h.count _ (hc.congr (fun z =>
    congrArg bit (propext ((u z.1).destination (g z.1) (j z.1) z.2))))

theorem route (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i))) :
    Scan.Table Γ (fun i => (u i).route (g i)) := by
  let m := fun i => (u i).reps.length
  exact Scan.table h.count ((h.liftFin m).destination (fun z => g z.1)
    (hg.liftFin m) Sigma.snd (Num.finIndex Γ m))

theorem permutation (g : ∀ i, (u i).v.G) (hg : Scan.Table Γ (fun i => (u i).v.act (g i)))
    (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (u i).permutation (g i) (j i)) := by
  have dest := h.pos _ (h.destination g hg j hj)
  have ht : Scan.Table Γ (fun i => (u i).v.act ((u i).transport (g i) (j i))) :=
    Word.congr ((dest.mul hg h.degree).mul ((h.pos j hj).inv h.degree) h.degree)
      (fun _ => by simp only [Seed.transport,map_mul,map_inv])
  apply h.relabel (fun i => (u i).localMap (g i) (j i))
    (fun i => (u i).transport (g i) (j i)) ht
  intro i x
  exact (congrArg Subtype.val ((u i).transfer (g i) (j i) x)).symm

theorem embed (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (t : ∀ i, (u i).layer.T) (ht : Scan.Table Γ (fun i => (t i).val)) :
    Scan.Table Γ (fun i => (u i).v.act ((u i).layer.embed (j i) (t i))) := by
  have r := h.pos j hj
  apply Word.congr (((r.inv h.degree).mul (h.inverse t ht) h.degree).mul r h.degree)
  intro i
  change _ = (Codec.permutation _).put ((u i).v.act ((u i).layer.embed (j i) (t i)))
  rw [(u i).embedded,map_mul,map_mul,map_inv]
  rfl

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
