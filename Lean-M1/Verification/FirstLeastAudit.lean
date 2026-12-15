import Isomorphism.First.Caller.Layer.Chosen
import GIReduce.Table.Block.Build

/-!
# Exact choice of a hierarchy layer

The first two checks expand the action data, parent indices and
protected bit registers. The kernel examples check a tie between
different minimum closures, last occurrences in the class list and
the binary-to-unary decoder on labels that include a zero.
-/

namespace GI.Verification.FirstLeastAudit

open GI.RAM GI.RAM.First.Least GI.RAM.Window GraphIso GraphIso.Cost

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
  (gs : List G) (hg : listGroup gs = ⊤) (hn : 2 ≤ n)

include hg in
theorem exact_indices :
    let r := Tables.Least.relation ρ gs hn
    let codes := ((List.finRange n).map (Tables.BlockIndex.code r)).dedup
    let labels := fun i => codes.idxOf (Tables.BlockIndex.code r i)
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (First.base.proc Ty.denote)
        (solver.entry Ty.denote (n,(gs.map ρ.toPerm).map PermData.ofPerm))
        (codes.length,Array.ofFn labels) tr ∧ tr.localCost ≤ (16+n+gs.length)^10 := by
  have hr := solver.run ρ gs hg hn
  rw [input_eq] at hr
  exact hr

include hg in
theorem expanded (k : ℕ) (s : State)
    (hl : ∀ i, i ≤ 29 → s.reg i = []) (hh : ∀ i, 30+k ≤ i → s.reg i = []) :
    let r := Tables.Least.relation ρ gs hn
    let m := Tables.BlockIndex.count r
    let f := fun i => (Tables.BlockIndex.index r i).val
    RunsTo (choice.program k)
      (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put (gs.map ρ.toPerm)))
      (s.set 0 (Codec.nat.put m ++ (Codec.nat.vector n).put f))
      (choice.A k*(16+n+gs.length)^choice.b) ∧
    1 ≤ m ∧ m < n ∧ (∀ i j, f i = f j ↔ (i,j) ∈ selected ρ gs hn) := by
  refine ⟨choice.run k ρ gs hg hn s hl hh,Tables.Least.positive ρ gs hn,
    Tables.Least.decrease ρ gs hn,fun i j => ?_⟩
  exact Fin.ext_iff.symm.trans (Tables.BlockIndex.index_eq _ i j)

theorem prices : solver.k = 10 ∧ choice.b = 1200 := ⟨rfl,rfl⟩

def action := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin 3)))

set_option maxRecDepth 4096 in
theorem firstTie :
    (Tables.Least.seeds 3).argmin (Tables.Least.weight action []) = some (0,1) := by
  unfold Tables.Least.weight Tables.Least.close Blocks.close
  simp only [Fintype.card_prod,Fintype.card_fin]
  decide

@[instance_reducible] def blocks := Setoid.ker (fun x : Fin 5 => if x = 0 then 4 else x.val)

instance : DecidableRel blocks.r := fun x y =>
  inferInstanceAs (Decidable ((if x = 0 then 4 else x.val) = (if y = 0 then 4 else y.val)))

theorem last :
    (leaders blocks).map Fin.val = [1,2,3,4] ∧
    List.ofFn (fun x => (Tables.BlockIndex.index blocks x).val) = [3,0,1,2,3] := by
  decide

def trial (fuel : ℕ) :=
  (RAM.run fuel ⟨[decode], (State.initial (RAM.fields [0,1,2,11,1,2,11,2,11,1,2,10])).set 30 [true]⟩).map
    (fun p => (p.1,p.2.reg 0,p.2.reg 1,p.2.reg 6,p.2.reg 7,p.2.reg 30))

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
theorem decoder :
    trial 455 = none ∧ trial 456 = some (456,RAM.fields [2,3,1,0,1],[],[],[],[true]) := by
  decide

#print axioms exact_indices
#print axioms expanded
#print axioms firstTie
#print axioms last
#print axioms decoder

end GI.Verification.FirstLeastAudit
