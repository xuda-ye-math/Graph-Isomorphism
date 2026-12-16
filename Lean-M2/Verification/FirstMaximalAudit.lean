import GIMachine.First.Maximal.Domain

/-!
# Independent checks of the ordered maximal partition machine

Read the answer in terms of the original point list and the indices
of its quotient classes. Include the full-count decoder boundary and
a search with several acceptable first merges.
-/

namespace GI.Verification.FirstMaximalAudit

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.Window

variable (v : Atom.View) [Nontrivial v.X] (s : List v.G) (hs : listGroup s = ⊤)

theorem exponent : Maximal.E = 1440 := rfl

theorem expanded (k : ℕ) (u : State)
    (hl : ∀ i, i ≤ 29 → u.reg i = []) (hh : ∀ i, 30+k ≤ i → u.reg i = []) :
    let P := v.D.blocks s hs
    let classes := (v.D.points.map (Quotient.mk P.r)).dedup
    let indices := v.D.points.map (fun x => classes.idxOf (Quotient.mk P.r x))
    RunsTo (Maximal.program k)
      (u.set 0 (Codec.nat.put v.n ++ (Codec.permutation v.n).list.put
        (s.map (v.e.permCongrHom.toMonoidHom.comp v.D.ρ.toPerm))))
      (u.set 0 (Codec.nat.put (Fintype.card (Quotient P.r)) ++
        (Codec.nat.put v.D.points.length ++ fields indices)))
      (Maximal.A k * (16+v.n+s.length)^Maximal.E) ∧
    P.r ≠ ⊤ ∧ v.D.ρ.Invariant P.r ∧
    ∀ t : Setoid v.X, v.D.ρ.Invariant t → t ≠ ⊤ → P.r ≤ t → t ≤ P.r := by
  intro P classes indices
  have H := v.D.maximal s hs
  refine ⟨?_,H.proper,H.invariant,H.maximal⟩
  let r := Atom.Maximal.numbered v P
  have h := Maximal.run k (RightAction.ofPerm v.act) s r
    (Atom.Maximal.search_iff v s hs) u hl hh
  rw [RightAction.toPerm_ofPerm] at h
  change RunsTo _ _ (u.set 0 (Codec.nat.put (Tables.BlockIndex.count r) ++
    (Codec.nat.put (List.ofFn (Maximal.parent r)).length ++
      fields (List.ofFn (Maximal.parent r))))) _ at h
  have hp := Atom.Maximal.labels v P
  unfold r at h
  rw [hp.1,hp.2,List.length_map] at h
  exact h

theorem formulas {α : Type} {Γ : Context α} (w : α → Atom.View)
    [∀ a, Nontrivial (w a).X] (l : ∀ a, List (w a).G) (h : ∀ a, listGroup (l a) = ⊤)
    (hn : Num Γ (fun a => (w a).n))
    (hg : Word Γ (fun a => (Codec.permutation (w a).n).list.put ((l a).map (w a).act))) :
    Num Γ (fun a => Fintype.card (Quotient ((w a).D.blocks (l a) (h a)).r)) ∧
    Word Γ (fun a => fields ((w a).D.points.map fun x =>
      (((w a).D.points.map (Quotient.mk ((w a).D.blocks (l a) (h a)).r)).dedup.idxOf
        (Quotient.mk _ x)))) :=
  Atom.Maximal.compute w l h hn hg

theorem full_count (u : State) (hl : ∀ i, i ≤ 29 → u.reg i = []) :
    RunsTo Least.decode (u.set 0 (numeral 2 ++ row [0,1]))
      (u.set 0 (fields [2,2,0,1])) (220*3^3) :=
  Maximal.decode_run (fun i : Fin 2 => i.val) le_rfl (fun i => i.isLt) u hl

def trivialAction := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin 3)))

set_option maxRecDepth 4096 in
theorem first_merge :
    GI.Blocks.pick trivialAction (List.finRange 3) [] {(0,0),(1,1),(2,2)} = some (0,1) := by
  unfold GI.Blocks.pick GI.Blocks.close
  simp only [Fintype.card_prod,Fintype.card_fin]
  decide

#print axioms Maximal.complete_run
#print axioms Maximal.trial_run
#print axioms Maximal.merge_run
#print axioms Maximal.search_run
#print axioms Maximal.entry_wf
#print axioms Maximal.entry_run
#print axioms Maximal.run
#print axioms Maximal.Same.search
#print axioms Atom.Maximal.labels
#print axioms Atom.Maximal.compute
#print axioms exponent
#print axioms expanded
#print axioms formulas
#print axioms full_count
#print axioms first_merge

end GI.Verification.FirstMaximalAudit
