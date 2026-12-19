import Isomorphism.SingleExponential.Auxiliary.Central.Return

/-!
# Computing the prescribed-character realization on a subgroup

The outer loop runs backwards through the chain. At each index it
recomputes the prefix of the chain and combines the result of the
preceding iteration with that frame. There is a single bound for all
replies, expressed using the original dimensions and the degree cap.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Node.Ready

variable {α : Type} {Γ : Formula.Context α} {p : α → Node} (h : Ready Γ p)

include h

theorem depth : Num Γ (fun i => (p i).depth) := (Num.const _ 256).mul h.degree

theorem solve : Computed Γ (p := p) (fun i => (p i).solve) := by
  let n := fun i => (p i).depth
  let w := fun i j => ((p i).path (n i - j)).result
  have base : Word Γ (fun i => w i 0) :=
    (h.path n h.depth).base (fun i => (p i).end_path)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have prev : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
  have u : Ready Δ (fun z => p z.1) := (h.liftFin n).pull id some (fun _ _ => rfl)
  have j : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  let k := fun z : Σ i, Fin (n i) => n z.1 - (z.2.val+1)
  have hk : Num Δ k := u.depth.sub (j.add (Num.const _ 1))
  have next : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply (u.path k hk).back
    apply prev.congr
    intro z
    have eq : n z.1 - z.2.val = k z + 1 := by unfold k; omega
    exact congrArg (fun r => ((p z.1).path r).result) eq
  have r := Word.iterateFin (v := w) base h.depth next h.room
    (fun i j _ => (p i).packet_bound (n i - j))
  exact h.unpack (r.congr fun i =>
    congrArg (fun j => ((p i).path j).result) (Nat.sub_self (n i)))

end Node.Ready

namespace Input.Ready

variable {α : Type} {Γ : Formula.Context α} {q : α → Input} (h : Ready Γ q)
    (hb : Num Γ (fun i => 2 ^ (q i).v.n)) (H : ∀ i, Subgroup (q i).v.G)
    (hs : ∀ i, Forest.Series (H i)) (s : ∀ i, List (H i))
    (ht : ∀ i, listGroup (s i) = ⊤)
    (hl : PermList Γ (fun i => (s i).map ((q i).v.restrict (H i)).act))

include h hb hl

theorem initial : Node.Ready Γ (fun i => Node.initial (q i) (H i) (hs i) (s i) (ht i)) :=
  ⟨h,hb,Atom.Pointwise.reduced (fun i => (q i).v.restrict (H i)) s h.degree hl⟩

theorem series :
    Node.Computed Γ (p := fun i => Node.initial (q i) (H i) (hs i) (s i) (ht i))
      (fun i => (Node.initial (q i) (H i) (hs i) (s i) (ht i)).solve) :=
  (h.initial hb H hs s ht hl).solve

end Input.Ready

end GI.RAM.Auxiliary.SingleExponential.Lifts
