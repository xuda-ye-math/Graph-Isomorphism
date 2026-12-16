import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Compress.Pair
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection
import Isomorphism.First.Alternative.Short.Read.Map

/-!
# Compressing the two base rows of a terminal call

A one-block pair exposes the ambient generators and the two original
operands in its first packet. Read the unique base column, compress
each generator list in this representation and rebuild the exact
pair packet. This is the same compression as in the dialogue.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Tables
open GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Table (request)

open GI.RAM.First GI.RAM.ShortRead

private def single {s : ℕ} (x : Perm s) : Faithful.Row s 1 := (fun _ => x, 1)

private def display {G : Type} [Group G] {k s : ℕ}
    (R : Numbered k s G) (a : GeneratorCoset G) : Faithful.Rows s 1 :=
  (a.generators.map fun g => single (R.action g), single (R.action a.rep))

private theorem layout {G : Type} [Group G] {k s : ℕ}
    (R : Numbered k s G) (hk : 1 ≤ k) (a b : GeneratorCoset G) :
    (request R (Pair.request hk a b).overBase).topQuestion.packet =
      ⟨s,1,(R.gens.map R.action,[],[]),(display R a,display R b)⟩ := by
  simp only [TopQuestion.packet, Short.topQuestion, request, WreathRequest.overBase,
    Pair.request, GeneratorCoset.project, Faithful.Packet.rows, Ordinary.Table.top,
    Ordinary.Table.cover, display, List.map_map, List.map_nil]
  rfl

variable {α : Type} {Γ : Context α} {k s : α → ℕ}
    {G : α → Type} [∀ j, Group (G j)]

private theorem read (hs : Num Γ s) (x : ∀ j, Perm (s j))
    (h : ShortRead.Row Γ (fun j => single (x j))) :
    Scan.Table Γ x := by
  have l : PermList Γ (fun j => List.ofFn (single (x j)).1) :=
    h.bases_word (Num.const _ 1)
  let ix := fun j => (⟨0, by simp⟩ : Fin (List.ofFn (single (x j)).1).length)
  apply Word.congr (l.get hs (i := ix) (Num.const _ 0))
  intro j
  apply congrArg (Codec.permutation (s j)).put
  dsimp only
  erw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

variable (R : ∀ j, Numbered (k j) (s j) (G j))

private theorem operand (a : ∀ j, GeneratorCoset (G j)) (hs : Num Γ s)
    (h : ShortRead.Rows Γ (fun j => display (R j) (a j))) :
    Word Γ (fun j => Pullback.coset (R j).action (Compress.short (R j) (a j))) := by
  let l := fun j => (a j).generators
  let f := fun j g => single ((R j).action g)
  let z := fun j => f j (a j).rep
  have len : Num Γ (fun j => (l j).length) := h.count.congr fun j => List.length_map _
  have entries := ShortRead.Rows.mapped (l := l) (f := f) (z := z) h
  have top := Atom.Probe.mapTables (l := l) (fun j => (R j).action) len
    (read (hs.liftFin fun j => (l j).length)
      (fun v => (R v.1).action ((l v.1).get v.2)) entries)
  have compact : PermList Γ (fun j => (Fibers.compress (R j) (l j)).map (R j).action) := by
    apply Word.congr (top.compressed hs)
    intro j
    simp only [Fibers.compress_map]
  exact Word.append compact (read hs (fun j => (R j).action (a j).rep) h.rep)

private theorem pair (hk : ∀ j, 1 ≤ k j) (a b : ∀ j, GeneratorCoset (G j))
    (h : Word Γ (fun j => (request (R j) (Pair.request (hk j) (a j) (b j)).overBase).encode)) :
    Word Γ (fun j => (request (R j)
      (Compress.question (R j) (Pair.request (hk j) (a j) (b j)).overBase)).encode) := by
  have top := (ShortRead.parseShort (r := fun j =>
    request (R j) (Pair.request (hk j) (a j) (b j)).overBase) h).1
  simp only [layout] at top
  simp only [Compress.pair_question]
  exact TableRAM.pairWord R hk _ _ top.degree top.gens
    (operand R a top.degree top.left) (operand R b top.degree top.right)

theorem compress (w : ∀ j, Tables.Question (k j) (G j))
    (hw : ∀ j, ∃ hk a b, w j = (Pair.request hk a b).overBase)
    (h : Word Γ (fun j => (request (R j) (w j)).encode)) :
    Word Γ (fun j => (request (R j) (Compress.question (R j) (w j))).encode) := by
  choose hk a b eq using hw
  rw [funext eq] at h ⊢
  exact pair R hk a b h

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
