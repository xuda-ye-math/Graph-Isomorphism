import Isomorphism.Quartic.Graph.Lower.Entry

/-!
# The lower loop at the physical request port

The true command is the resized traversal. Enlarging its mathematical
presentation for the intermediate induction inserts no physical calls.
The local fee below includes the parsing routine and the final return.
-/

noncomputable section

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables GI.Tables.Fixed

variable {deg k d : ℕ} {r : Rates}

namespace Case

variable (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r))
    (hv : ∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10) (hx : x.Valid)

def fromPort : Case r where
  d := d
  hd := hd
  w := w
  h := h
  hf := hf
  x := x
  hx := hx
  g := Primitive.Affine.answers w h hf (r := Fixed.Quartic.innerRates r d) f
  valid := Primitive.Affine.answers_good w h hf (r := Fixed.Quartic.innerRates r d) f hv

theorem transfer {s u : State} {block : Block} {n : ℕ}
    (run : let j := fromPort hd w h hf f hv x hx
      LocalRun (j.port k) block s (u.set 0 (j.answer (j.D.run j.g))) (j.D.requests j.g) n) :
    LocalRun (Resolve.rawPort k w h hf f) block s
      (u.set 0 (AdjustedBlock.answer x ((visit r hd x).run f))) ((visit r hd x).requests f) n := by
  let j := fromPort hd w h hf f hv x hx
  have hr : (visit r hd x).run f = j.D.run j.g := by
    rw [D_eq]
    exact Power.resize_run (w.firstBase h hf) (Fixed.Quartic.innerRates r d)
      (w.firstTable h hf) 13 (Power.size (w.firstBase h hf) (w.firstTable h hf) 13)
      (Fixed.Quartic.traverse r hd x j.prepared) f
  rw [hr]
  have hq : (visit r hd x).requests f =
      (Primitive.Affine.resize w h hf (r := Fixed.Quartic.innerRates r d) j.D).requests f := by
    rw [D_eq]
    rfl
  rw [hq]
  exact Primitive.Affine.transfer w h hf (r := Fixed.Quartic.innerRates r d) f j.D run

theorem local_cost :
    let j := fromPort hd w h hf f hv x hx
    j.D.localCost j.g = (visit r hd x).localCost f := by
  intro j
  rw [D_eq]
  exact (Power.resize_cost (w.firstBase h hf) (Fixed.Quartic.innerRates r d)
    (w.firstTable h hf) 13 (Power.size (w.firstBase h hf) (w.firstTable h hf) 13)
    (Fixed.Quartic.traverse r hd x j.prepared) f).symm

end Case

namespace Stage

variable (P : Stage deg k (Layers.Quartic.headerSpec r))
    (V : UpperBlock deg k (Layers.Quartic.headerSpec r))

def program : Block :=
  .seq (.basic ((Case.entry r).code (deg + 13))) (Control.program deg (P.code V))

def fee (j : Case r) :=
  1 + (Case.entry r).A * (j.initial.length + 1) ^ (Case.entry r).b +
    (P.factor V j * (j.D.localCost j.g + 1) + 14)

theorem physical (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r))
    (hv : ∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10) (hx : x.Valid)
    (s : State) (hs : (localPort (deg + 13)).prepared d s)
    (ht : s.reg (30 + deg) = Orbits.bits w h hf)
    (hw : s.reg (42 + deg) = (adjustInput x).reverse) :
    LocalRun (Resolve.rawPort k w h hf f) (P.program V) (s.set 0 (Layers.Quartic.prepared x r))
      (s.set 0 (AdjustedBlock.answer x ((visit r hd x).run f))) ((visit r hd x).requests f)
      (P.fee V (Case.fromPort hd w h hf f hv x hx)) := by
  let j := Case.fromPort hd w h hf f hv x hx
  obtain ⟨ready, empty⟩ := Case.Ready.start (j := j) hs ht hw
  exact Case.transfer hd w h hf f hv x hx
    (LocalRun.after (j.entry_run deg s hs) (P.run_loop V j s ready empty))

end Stage

end GI.Quartic.Table.Lower
