import Isomorphism.SingleExponential.Auxiliary.Central.Seed

/-!
# The bounded forest loop for character reduction

Keep the current forest and ordered subgroup generators. Once the
inspector certifies a normalized frame, the loop preserves that frame
for the remaining iterations.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation First.Affine.Chart
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Central GI.Position.Batches
open First.Labels

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

namespace Chain

def wire {q : Instance} (x : Frame Forest.history q) :=
  pair (TreeWire.encode q (Forest.tree x)) ((Codec.permutation _).list.put (x.l.map (action q)))

def room (n : ℕ) :=
  2 * (2*n + 1 + 2*n * (2*n+1)) + 1 + Atom.Probe.space n (n^2)

theorem size {q : Instance} (x : Frame Forest.history q) :
    (wire x).length ≤ room q.degree := by
  rw [wire,pair_length,TreeWire.length]
  have e : (Forest.tree x).nodes.card ≤ 2*q.degree := (Forest.tree x).count
  have f := Nat.add_le_add (Nat.add_le_add_right e 1) (Nat.mul_le_mul_right (2*q.degree+1) e)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ f) _)
    (Atom.Probe.list_size _ (by rw [List.length_map]; exact short_length q x.short))

theorem capacity {n : α → ℕ} (hn : Num Γ n) : Num Γ (fun i => room (n i)) :=
  let k := (Num.const Γ 2).mul hn
  let m := k.add (Num.const Γ 1)
  (((Num.const Γ 2).mul (m.add (k.mul m))).add (Num.const Γ 1)).add
    (Atom.Probe.space_num hn ((hn.mul hn).congr fun _ => (pow_two _).symm))

theorem read (hn : Num Γ (fun i => (q i).degree)) (hb : Num Γ (fun i => 2 ^ (q i).degree))
    (hw : Word Γ (fun i => wire (x i))) : Input Γ x :=
  ⟨hn,hb,(First.Labels.readPair hw).1,(First.Labels.readPair hw).2⟩

theorem step {q : Instance} (x : Frame Forest.history q) (r : Forest.Outcome x) :
    let w := r.elim (fun b => Codec.nat.put 0 ++ wire b.seed)
      (fun a => Codec.nat.put 1 ++ DomainWire.encode a)
    (if field w 0 = 0 then w.drop 1 else wire x) = wire (r.elim Split.seed (fun _ => x)) := by
  cases r with
  | inl b => rfl
  | inr a => rfl

end Chain

namespace Input

variable (v : Input Γ x)
include v

theorem wire : Word Γ (fun i => Chain.wire (x i)) := writePair v.forest v.generators

theorem next : Word Γ (fun i => Chain.wire (Reduction.step (x i))) := by
  have s := v.inspect (fun _ b => Codec.nat.put 0 ++ Chain.wire b.seed)
    (fun e b t => (Num.const _ 0).put.append (((v.reindex e).seed b t).wire))
  apply (Word.iteEq s.headField (Num.const _ 0) (s.drop (Num.const _ 1)) v.wire).congr
  exact fun i => Chain.step (x i) (Forest.inspect (x i))

theorem run (n : α → ℕ) (hn : Num Γ n) : Input Γ (fun i => Reduction.run (x i) (n i)) := by
  let w := fun i j => Chain.wire (Reduction.run (x i) j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have a : Input Δ (fun z => Reduction.run (x z.1) z.2) :=
    Chain.read (v.degree.pull Prod.fst some (fun _ _ => rfl))
      (v.budget.pull Prod.fst some (fun _ _ => rfl)) (Word.input Δ none)
  have step : Word Δ (fun z => w z.1 (z.2+1)) :=
    a.next.congr fun z => congrArg Chain.wire (Reduction.advance (x z.1) z.2).symm
  exact Chain.read v.degree v.budget
    (Word.iterate (v := w) v.wire hn step (Chain.capacity v.degree) (fun _ _ _ => Chain.size _))

end Input

theorem reduce (s : ∀ i, List (q i).G) (ht : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (q i).degree)) (hb : Num Γ (fun i => 2 ^ (q i).degree))
    (hl : PermList Γ (fun i => (s i).map (action (q i)))) :
    Input Γ (fun i => Reduction.result (q i) (s i) (ht i)) := by
  have a : Input Γ (fun i => Frame.initial Forest.history (q i) (s i) (ht i)) := by
    refine ⟨hn,hb,TreeWire.initial q hn hb,?_⟩
    apply Word.congr (hl.compressed hn)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map (action (q i)) (faithful _) (q i).D.correct groupMember_spec _)
  exact a.run _ ((Num.const _ 242).mul hn)


end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
