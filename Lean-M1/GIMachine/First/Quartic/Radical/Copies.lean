import GIMachine.First.Quartic.Radical.Markers

/-!
# Inert copies in the listed action

The copy tag remains fixed under every generator. Its point projection
uses a computed permutation of the original marking and its parent
projection uses the original cluster table. The generator may come from
a different group as long as its projected image is supplied.
-/

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic
open GI.Tables.Label GI.RAM.First.Affine.Single

variable {α : Type} {Γ : Context α} {d : α → ℕ}

theorem width_num (hd : Num Γ d) : Num Γ (fun i => width (d i)) := by
  have q := Cap.square hd
  have a := Atom.Prime.divide ((Num.const _ 9409).mul (Cap.fixed_power hd 2)) q
  exact (q.mul ((Num.const _ 34).add (a.add (Num.const _ 1)))).congr
    (fun i => (width_eq (d i)).symm)

variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {M : ∀ i, Marking (G i)} {u : α → ℕ} (hu : Num Γ u)
    {g : ∀ i, G i} (hm : Marked Γ M g)

include hu hm

omit hu in
theorem copies_parents :
    Num (Γ.bindFin fun i => (u i + 1) * (M i).n)
      (fun j => ((Copies.layer (M j.1).layer (u j.1)).parent j.2).val) := by
  let n := fun i => (u i + 1) * (M i).n
  have hp := Word.vector hm.n (f := fun i y => ((M i).layer.parent y).val) hm.parent
  have hi := Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun j => u j.1 + 1) (n := fun j => (M j.1).n)
    Sigma.snd (hm.n.liftFin n) (Num.finIndex Γ n)
  exact ((hp.liftFin n).field (hi.2.add (Num.const _ 1))).congr
    (fun j => field_vector _ (Columns.point j.2))

theorem copies_table :
    Scan.Table Γ (fun i => (Copies.points (M i).points (u i)).toPerm (g i)) := by
  let n := fun i => (u i + 1) * (M i).n
  have hn := (hu.add (Num.const _ 1)).mul hm.n
  have hp : Scan.Table Γ (fun i => (M i).points.toPerm (g i)) := Scan.table hm.n hm.move
  obtain ⟨hj,hy⟩ := Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun j => u j.1 + 1) (n := fun j => (M j.1).n)
    Sigma.snd (hm.n.liftFin n) (Num.finIndex Γ n)
  have ht := (hp.liftFin n).apply (j := fun j => Columns.point j.2) hy
  exact Scan.table hn (Affine.Chart.tagged (hm.n.liftFin n)
    (fun j => Columns.column j.2) hj
    (fun j => (M j.1).points.toPerm (g j.1) (Columns.point j.2)) ht)

omit hu hm in
theorem projected (φ : ∀ i, H i →* G i) (y : ∀ i, H i)
    (h : Marked Γ M (fun i => φ i (y i))) (hc : Num Γ u) :
    Scan.Table Γ (fun i => (Copies.points ((M i).points.comap (φ i)) (u i)).toPerm (y i)) := by
  apply Word.congr (copies_table hc h)
  intro i
  apply congrArg (Codec.permutation _).put
  apply Equiv.ext
  intro j
  change Columns.tag (Columns.column j) ((M i).points.act (Columns.point j) (φ i (y i))⁻¹) =
    Columns.tag (Columns.column j) ((M i).points.act (Columns.point j) (φ i (y i)⁻¹))
  rw [map_inv]

end GI.RAM.First.Quartic
