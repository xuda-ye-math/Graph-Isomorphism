import GIMachine.First.Quartic.Radical.Packet

/-!
# Replacing each row image by its action on the listed labels

The first image of each generator is preserved, including identity
entries and duplicates. The second image is evaluated by the numbered
action. The parent map is computed once, on the identity.
-/

namespace GI.RAM.First.Quartic.Labels

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Single

variable (r : Rates) {α : Type} {Γ : Context α} (z : α → Job)
    (h : Word Γ (fun i => (z i).source r))

include h

theorem entries :
    Scan.Record (Γ.bindFin fun i => (z i).gens.length)
      (fun j => (((z j.1).gens.get j.2).1,((z j.1).gens.get j.2).2.val)) := by
  let n := fun i => (z i).gens.length
  let l := fun i => (z i).gens.map fun g => (g.1,g.2.val)
  let k := fun j : Σ i, Fin (n i) =>
    (⟨j.2.val,by simpa only [l,List.length_map] using j.2.isLt⟩ : Fin (l j.1).length)
  have eq : (fun j : Σ i, Fin (n i) => (l j.1).get (k j)) =
      (fun j : Σ i, Fin (n i) => (((z j.1).gens.get j.2).1,((z j.1).gens.get j.2).2.val)) :=
    funext fun j => List.getElem_map (l := (z j.1).gens) (i := j.2.val) (h := (k j).isLt)
      (fun g => (g.1,g.2.val))
  rw [← eq]
  exact ((columns r z h).liftFin n).get ((degree r z h).liftFin n)
    ((data r z h).size.liftFin n) (i := k) (Num.finIndex Γ n)

theorem pairs : Scan.Batch Γ (fun i => (z i).pairs r) := by
  let n := fun i => (z i).gens.length
  let v := fun j : Σ i, Fin (n i) => z j.1
  let g := fun j : Σ i, Fin (n i) => (z j.1).gens.get j.2
  have input := entries r z h
  have mark := marked r v (h.liftFin n) (fun j => (g j).2) input.right
  have hw := width_num ((data r z h).degree.liftFin n)
  have output : Scan.Record (Γ.bindFin n) (fun j => ((g j).1,(v j).row r (g j).2)) :=
    ⟨input.left,copies_table hw mark⟩
  have hn : Num Γ n := (columns r z h).count.congr (fun _ => List.length_map _)
  have rows := Restrict.flatMap_word (l := fun i => (z i).gens)
    (f := fun i u => (Packet.columnCodec (z i).p ((z i).count r)).put
      (u.1,(z i).row r u.2)) hn output.word
  apply (hn.put.append rows).congr
  intro i
  unfold Job.pairs
  simp only [Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem identity : Marked Γ (fun i => (z i).marks r) (fun _ => 1) :=
  marked r z h (fun _ => 1) (Scan.Table.identity (data r z h).size)

theorem header : Word Γ (fun i => (z i).header r) := by
  have m := identity r z h
  have n := ((width_num (data r z h).degree).add (Num.const _ 1)).mul m.n
  have parent := Word.vector n (f := fun i j =>
      (((z i).marks r).layer.parent (Label.Columns.point j)).val)
    (copies_parents (u := fun i => Fixed.Quartic.width (z i).y.d) m)
  exact (degree r z h).put.append (n.put.append (m.m.put.append (parent.append (pairs r z h))))

end GI.RAM.First.Quartic.Labels
