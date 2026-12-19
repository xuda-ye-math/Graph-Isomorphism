import Isomorphism.SingleExponential.Auxiliary.SmallTable.Port
import Isomorphism.SingleExponential.Auxiliary.SmallTable.Sheet
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Bind
import GIMachine.First.Adjusted.Columns
import GIMachine.First.Direct.Extension.Columns
import GIMachine.First.Quartic.Radical.Copies
import GIMachine.First.Seed.Projection

/-!
# The packet of the whole table on the compressed generators

The row program works with the compressed generators of the numbered
group. Their images under another action are recovered from the pairs
on the supplied generators. The cells are shortened one at a time and
the tagged copies of the letters are computed from the letter tables.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables GI.Tables.Fixed
open GI.RAM.ShortRead
open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.TableRAM.Primitive.Labelled.Subsets (Place)
open GI.Auxiliary.SingleExponential.SmallTable
  (letterAction unitLayer copyPoints copyLayer shrunk)

namespace Problem

variable (q : Problem)

/-- The compressed presentation used by the row program. -/
abbrev base : Numbered q.s q.s q.G := (Scope.self q.numbered).base

theorem base_action : q.base.action = q.u := rfl

/-- The place of the row program is the whole numbered group. -/
abbrev place (hs : 0 < q.s) : Place := ⟨q.session, hs, q.G, Scope.self q.numbered⟩

/-- The letters as a marking with one point in every cluster. -/
abbrev letters : Label.Marking q.G :=
  ⟨q.s, q.s, letterAction q.numbered, letterAction q.numbered, unitLayer q.numbered, Finset.univ⟩

end Problem

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (V : Visible Γ q)

include V

/-- The compressed generators on the letters. -/
theorem Visible.compressed :
    PermList Γ (fun a => (q a).base.gens.map (q a).base.action) :=
  Word.congr (V.labels.compressed V.degree) (fun a =>
    congrArg (Codec.permutation _).list.put
      (Fibers.compress_map (Scope.self (q a).numbered).raw (q a).gens).symm)

theorem Visible.home (hs : ∀ a, 0 < (q a).s) :
    Labelled.Subsets.Data Γ (fun a => (q a).place (hs a)) :=
  ⟨V.degree, V.compressed,
    GI.Quartic.TableRAM.Base.start (x := fun a => (q a).session) ⟨V.degree, V.labels⟩⟩

/-- The compressed generators paired with their images under another action. -/
theorem Visible.batch {n : α → ℕ} (ρ : ∀ a, RightAction (q a).G (Fin (n a))) (hn : Num Γ n)
    (h : PermList Γ (fun a => (q a).gens.map (ρ a).toPerm)) :
    Scan.Batch Γ (fun a => (q a).base.gens.map ((q a).base.action.prod (ρ a).toPerm)) :=
  Adjusted.reduced_word (fun a => Adjusted.of_scope (Scope.self (q a).numbered) (ρ a))
    (V.degree.put.append (hn.put.append
      (First.Direct.Extension.paired (fun a => (q a).gens) (fun a => (q a).u)
        (fun a => (ρ a).toPerm) V.degree hn V.labels h)))

/-- All shortened cells in the matrix format of the place. -/
theorem Visible.grid (hs : ∀ a, 0 < (q a).s) :
    Word Γ (fun a => ((q a).place (hs a)).grid (shrunk (q a).numbered (q a).t)) := by
  let n := fun a => (q a).t.rows
  let Δ := (Γ.bindFin n).bindFin (fun z => n z.1)
  have inc : Inclusion Γ Δ (fun w => w.1.1) := ⟨fun k => some (some k), fun _ _ => rfl⟩
  have entry : Word Δ (fun w => Pullback.reply (q w.1.1).numbered.action
      (shrunk (q w.1.1).numbered (q w.1.1).t w.1.2 w.2)) :=
    shrinkWord (fun w : Σ z : (Σ a, Fin (n a)), Fin (n z.1) => (q w.1.1).numbered)
      (fun w => (q w.1.1).t.cell w.1.2 w.2) (V.degree.weaken inc)
      (V.cells inc (fun w => w.1.2) (fun w => w.2)
        ((Num.finIndex Γ n).liftFin (fun z => n z.1))
        (Num.finIndex (Γ.bindFin n) (fun z => n z.1)))
  have row : Word (Γ.bindFin n) (fun z =>
      ((Payload.cosetCodec (q z.1).s).option.vector (n z.1)).put
        (fun j => (shrunk (q z.1).numbered (q z.1).t z.2 j).map
          (GeneratorCoset.project (q z.1).base.action))) :=
    Restrict.vector_word (c := fun z : Σ a, Fin (n a) => (Payload.cosetCodec (q z.1).s).option)
      (f := fun z j => (shrunk (q z.1).numbered (q z.1).t z.2 j).map
        (GeneratorCoset.project (q z.1).base.action))
      (V.rows.liftFin n) entry
  exact Restrict.vector_word
    (c := fun a => (Payload.cosetCodec (q a).s).option.vector (n a))
    (f := fun a i j => (shrunk (q a).numbered (q a).t i j).map
      (GeneratorCoset.project (q a).base.action))
    V.rows row

/-- The packet of the whole shortened table. -/
theorem Visible.packet (hs : ∀ a, 0 < (q a).s) :
    Word Γ (fun a => (sheet ((q a).place (hs a)) (q a).t.action
      (shrunk (q a).numbered (q a).t)).encode) :=
  V.degree.put.append (V.rows.put.append
    (Word.append (V.batch (fun a => (q a).t.action) V.rows V.action) (V.grid hs)))

/-- A group element with a visible letter table acts on the marking of the letters. -/
theorem Visible.marked (g : ∀ a, (q a).G) (hg : Scan.Table Γ (fun a => (q a).u (g a))) :
    Affine.Single.Marked Γ (fun a => (q a).letters) g where
  n := V.degree
  m := V.degree
  parent := Num.finIndex Γ (fun a => (q a).s)
  active := (Num.const _ 1).congr (fun j => (bit_true (Finset.mem_univ j.2)).symm)
  move := ((hg.liftFin (fun a => (q a).s)).apply (j := fun z => z.2)
    (Num.finIndex Γ (fun a => (q a).s))).congr (fun j =>
      (congrArg (fun φ : (q j.1).G →* Perm (q j.1).s => (φ (g j.1) j.2).val)
        (RightAction.toPerm_ofPerm (q j.1).u)).symm)

/-- The supplied generators on the tagged copies of the letters. -/
theorem Visible.copies :
    PermList Γ (fun a => (q a).gens.map (copyPoints (q a).numbered).toPerm) := by
  let l := fun a => (q a).gens
  let n := fun a => (l a).length
  have hl : Num Γ n := Atom.Probe.count (l := l) (f := fun a => (q a).u) V.labels
  have read : Scan.Table (Γ.bindFin n) (fun z => (q z.1).u ((l z.1).get z.2)) :=
    Atom.Probe.entries (l := l) (f := fun a => (q a).u) V.labels V.degree
  have ex : Visible (Γ.bindFin n) (q ∘ Sigma.fst) := V.weaken ⟨some, fun _ _ => rfl⟩
  have table := First.Quartic.copies_table ex.degree
    (ex.marked (fun z => (l z.1).get z.2) read)
  exact Atom.Probe.mapTables (l := l) (fun a => (copyPoints (q a).numbered).toPerm) hl table

/-- The compressed generators paired with their action on the copies. -/
theorem Visible.points :
    Scan.Batch Γ (fun a => (q a).base.gens.map
      ((q a).base.action.prod (copyPoints (q a).numbered).toPerm)) :=
  V.batch (fun a => copyPoints (q a).numbered)
    ((V.degree.add (Num.const Γ 1)).mul V.degree) V.copies

/-- Every copy lies over its own letter. -/
theorem Visible.parents :
    Word Γ (fun a => (Codec.nat.vector (((q a).s + 1) * (q a).s)).put
      (fun j => ((copyLayer (q a).numbered).parent j).val)) := by
  have one : Scan.Table Γ (fun a => (q a).u 1) :=
    Word.congr (Scan.Table.identity V.degree)
      (fun a => congrArg (Codec.permutation _).put (map_one (q a).u).symm)
  exact Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun a j => ((copyLayer (q a).numbered).parent j).val)
    ((V.degree.add (Num.const Γ 1)).mul V.degree)
    (First.Quartic.copies_parents (u := fun a => (q a).s) (V.marked (fun _ => 1) one)).put

end GI.RAM.Auxiliary.SingleExponential.SmallTable
