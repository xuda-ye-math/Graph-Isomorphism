import GIMachine.First.Quartic.Radical.Suffix

/-!
# Retaining the two coordinates of the original generators

The header uses the original adjusted generator list. Its second
coordinate is an element of the primitive image before any compression.
Only the standalone profile computation uses a compressed list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Labels

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Single

structure Job where
  y : Request
  p : ℕ
  gens : List (Faithful.Perm p × y.x.P)
  first : p = y.table.degree
  columns : (Packet.columnCodec p y.x.b).list.put (gens.map fun g => (g.1,g.2.val)) =
    (Packet.columnCodec y.table.degree y.table.rows).list.put y.table.body.1

namespace Job

variable (z : Job) (r : Rates)

def source := z.y.output r

def radical := (Fixed.Quartic.prepare r z.y.x).z

def marks := Fixed.Quartic.Labels.marks z.y.hd (z.radical r)

def count := (Fixed.Quartic.width z.y.d + 1) * (z.marks r).n

def row (g : z.y.x.P) :=
  (Fixed.Quartic.Copies.points (z.marks r).points (Fixed.Quartic.width z.y.d)).toPerm g

def pairs := z.gens.map (fun g => (g.1,z.row r g.2))

def header :=
  Codec.nat.put z.p ++ (Codec.nat.put (z.count r) ++ (Codec.nat.put (z.marks r).m ++
    ((Codec.nat.vector (z.count r)).put
      (fun i => ((z.marks r).layer.parent (Label.Columns.point i)).val) ++
    (Packet.columnCodec z.p (z.count r)).list.put (z.pairs r))))

end Job

variable (r : Rates) {α : Type} {Γ : Context α} (z : α → Job)
    (h : Word Γ (fun i => (z i).source r))

include h

theorem incoming :
    Word Γ (fun i => (z i).y.input) := Request.recover r (fun i => (z i).y) h

theorem degree : Num Γ (fun i => (z i).p) :=
  (Restrict.degree_num (Request.suffix r (fun i => (z i).y) h).2).congr
    (fun i => (z i).first.symm)

theorem columns : Scan.Batch Γ (fun i => (z i).gens.map fun g => (g.1,g.2.val)) :=
  (Restrict.columns_word (Request.suffix r (fun i => (z i).y) h).2).congr
    (fun i => (z i).columns.symm)

theorem scale : Num Γ (fun i => GI.Quartic.requestScale (z i).y.d) :=
  single_subst (fun i => (z i).y) Request.scale (incoming r z h)

theorem data : Affine.Data Γ (fun i => (z i).y.x) := by
  have w := incoming r z h
  let v := fun i => (z i).y
  exact ⟨⟨single_subst v Request.data.size w, single_subst v Request.data.bound w,
      single_subst v Request.data.ambient w⟩,single_subst v Request.data.degree w,
      single_subst v Request.data.measure w,single_subst v Request.data.scale w⟩

theorem marked (g : ∀ i, (z i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Marked Γ (fun i => (z i).marks r) g := by
  have e : (fun i => (z i).marks r) = (fun i =>
      Fixed.Quartic.Canonical.marks ((z i).radical r).columns) := by
    funext i
    exact Fixed.Quartic.Canonical.marks_eq (z i).y.hd ((z i).radical r)
      (Fixed.Quartic.Canonical.prepared r (z i).y.x)
  rw [e]
  exact Profile.markings (fun i => (z i).y.hd) (fun i => ((z i).radical r).toState)
    (data r z h) (Request.suffix r (fun i => (z i).y) h).1 (scale r z h) g hg

end GI.RAM.First.Quartic.Labels
