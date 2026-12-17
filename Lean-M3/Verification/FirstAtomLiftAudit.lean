import GIMachine.First.Atom.Lift.Result
import GIMachine.First.Atom.Rename.Result

/-!
# Ordered permutation transfer and renumbering checks

A fixed register layout exposes both generator lists but only the first
projection of the requests. We also compose slice renumbering and transfer
back to the parent. The requests may repeat and have arbitrary length.
-/

noncomputable section

namespace GI.Verification.FirstAtomLift

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom
open GI.Faithful (Perm)

structure Job where
  n : ℕ
  m : ℕ
  s : Tables.Columns n m
  t : Tables.Columns n m
  inj : Set.InjOn Prod.fst (listGroup s : Set (Perm n × Perm m))
  inside : ∀ y ∈ t, y ∈ listGroup s

inductive Port | n | m | left | right | targets

def reg : Port → ℕ
  | .n => 0
  | .m => 1
  | .left => 2
  | .right => 3
  | .targets => 4

def input : Port → Job → Bits
  | .n, w => ones w.n
  | .m, w => ones w.m
  | .left, w => (Codec.permutation w.n).list.put (w.s.map Prod.fst)
  | .right, w => (Codec.permutation w.m).list.put (w.s.map Prod.snd)
  | .targets, w => (Codec.permutation w.n).list.put (w.t.map Prod.fst)

def ports : Context Job := ⟨Port, input⟩

theorem uniform :
    ∃ (p : Program) (A k : ℕ), ∀ (s : State) (w : Job) (n : ℕ),
      (∀ i, s.reg (reg i) = input i w) → (∀ i, (input i w).length ≤ n) →
      (∀ j, 6 ≤ j → s.reg j = []) →
      RunsTo p s (s.set 5 ((Codec.permutation w.m).list.put (w.t.map Prod.snd) ++ s.reg 5))
        (A * (n+1)^k) := by
  have out : Word ports (fun w => (Codec.permutation w.m).list.put (w.t.map Prod.snd)) :=
    Atom.Lift.transfer_on (Γ := ports) (G := fun w => Perm w.n × Perm w.m)
      (n := Job.n) (m := Job.m) (fun _ => MonoidHom.fst _ _) (fun _ => MonoidHom.snd _ _)
      Job.s Job.t (fun w _ hx _ hy e => congrArg Prod.snd (w.inj hx hy e)) Job.inside
      (Word.input ports Port.n) (Word.input ports Port.m)
      (Word.input ports Port.left) (Word.input ports Port.right) (Word.input ports Port.targets)
  exact out.compile reg 5 6 (by intro i; cases i <;> decide) (by decide)
    (by intro i; cases i <;> decide)

def cycle : Perm 3 := Equiv.swap 0 1 * Equiv.swap 1 2
def extend : Perm 3 →* Perm 4 :=
  (First.Lift.block 1 3).comp (MonoidHom.inr (Perm 1) (Perm 3))
def g : Perm 3 × Perm 4 := (cycle, extend cycle)

def repeated : Job where
  n := 3
  m := 4
  s := [g]
  t := [g⁻¹, g, g⁻¹, 1]
  inj := by
    have h : listGroup [g] ≤ equalPairs extend (MonoidHom.id (Perm 4)) := by
      apply (Subgroup.closure_le _).mpr
      intro y hy
      obtain rfl : y = g := List.mem_singleton.mp hy
      rfl
    intro x hx y hy e
    exact Prod.ext e (((mem_equalPairs _ _ x).mp (h hx)).symm.trans
      ((congrArg extend e).trans ((mem_equalPairs _ _ y).mp (h hy))))
  inside := by
    have hg : g ∈ listGroup [g] := Subgroup.subset_closure (List.mem_singleton.mpr rfl)
    have hi := (listGroup [g]).inv_mem hg
    simp [hg, hi]

theorem repeated_values :
    repeated.t.map (fun z => (z.1 (0 : Fin 3)).val) = [2, 1, 2, 0] ∧
    repeated.t.map (fun z => (z.2 (1 : Fin 4)).val) = [3, 2, 3, 1] := by decide

def emptyDegrees : Job where
  n := 0
  m := 0
  s := []
  t := [1, 1]
  inj := fun _ _ _ _ _ => Subsingleton.elim _ _
  inside := by simp

theorem block_kernel (v : View) (P : Service.Partition v.D) :
    (Rename.blockAction P).ker = P.action.toPerm.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  let e := (Rename.blockNumber P).permCongrHom
  change e (P.action.toPerm g) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff]

theorem roundtrip {α : Type} {Γ : Context α} (v : α → View)
    (s t : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (h : ∀ a, (v a).D.Stable (p a))
    (hf : ∀ a, ∀ g, (∀ x, p a x → (v a).D.ρ.act x g = x) → g = 1)
    (hn : Num Γ (fun a => (v a).n))
    (hg : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y))))
    (ht : Image.PermList Γ (fun a =>
      (t a).map (View.ofDomain ((v a).D.slice (p a) (h a) (hf a))).act)) :
    Word Γ (fun a => (Codec.permutation (v a).n).list.put ((t a).map (v a).act)) := by
  obtain ⟨hm, hu⟩ := Rename.slice v s p h hf hn hg hp
  let w := fun a => View.ofDomain ((v a).D.slice (p a) (h a) (hf a))
  exact Atom.Lift.transfer (G := fun a => (v a).G) (fun a => (w a).act)
    (fun a => (v a).act) (fun a => (w a).faithful) s t hs hm hn hu hg ht

#print axioms Atom.Lift.pack
#print axioms Atom.Lift.restore
#print axioms Atom.Lift.project
#print axioms Atom.Lift.transfer_on
#print axioms Atom.Lift.transfer
#print axioms Rename.Row.index
#print axioms Rename.Row.ofPoints
#print axioms Rename.Row.liftFin
#print axioms Rename.Row.read
#print axioms Rename.Row.locate
#print axioms Rename.table
#print axioms Rename.lists
#print axioms Rename.block_agrees
#print axioms Rename.blocks
#print axioms Rename.quotient
#print axioms Rename.survivors
#print axioms Rename.slice
#print axioms uniform
#print axioms repeated
#print axioms repeated_values
#print axioms emptyDegrees
#print axioms block_kernel
#print axioms roundtrip

end GI.Verification.FirstAtomLift
