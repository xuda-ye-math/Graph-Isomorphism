import Isomorphism.First.Caller.Listed.Build

/-!
# Independent checks of the listed-branch program

The theorem below exposes the lifted permutations on the wire,
the reverse-order conjunction per lift, the optional coset stream
and the exact order of the calls. The kernel example also tests
restoring two frames in front of a nonempty accumulator.
-/

namespace GI.Verification.FirstListedAudit

open GI.RAM GI.Tables GI.Graph GI.Graph.FirstPlans.Frame

theorem expanded (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) :
    ∃ (code : Block) (A b : ℕ),
      ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
        (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
        (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
      ∀ {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
        (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
        (l : List (σ.stabilizer a)), n ≤ (w.firstTable h hf).rows → SmallCells w.p c →
        let R := w.firstBase h hf
        let t := w.firstTable h hf
        let hd' := (by decide : 1 ≤ 5).trans hd
        let D := p.listed R a c u r t hd' l
        let trial := fun z : σ.stabilizer a => Tables.Listed.conjunction R r t hd'
          ((p.children a).points.map (fun i => c i (ρ.act i (z.val * u))))
        let zs := l.map (fun i => (trial i).run f)
        let raw := (First.Blocks.raw R p a c u).encode
        ∀ s, (localPort (deg+12)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
          s.reg 0 = (Tables.Packet.columnCodec w.p (p.children a).points.length).list.put
            (l.map (fun g => (R.action g.val,(p.children a).action.toPerm g))) ++ raw →
          ∃ j, Block.Eval (Resolve.rawPort k w h hf f) code s
            (s.set 0 ((Faithful.Payload.cosetCodec w.p).option.put
              ((shrink R (GeneratorCoset.merge zs)).map (GeneratorCoset.project R.action))))
            j (l.flatMap (fun i => (trial i).requests f)) ∧
            j ≤ A*(Orbits.cost w h hf f D + l.length + raw.length)^b := by
  let B := Layers.ListedBlock.build deg k r hk
  refine ⟨B.code,B.A,B.b,?_⟩
  intro d hd w h hf f hv n m ρ σ p a c u l hn hc R t hd' D trial zs raw s hs hb hi
  obtain ⟨j,ev,cost⟩ := B.run d hd w h hf f hv p a c u l hn hc s hs hb hi
  have he : First.Listed.merged R zs = Orbits.wire w h hf (D.run f) :=
    Layers.ListedBlock.finish_eq f trial l
  have ht : D.requests f = l.flatMap (fun i => (trial i).requests f) :=
    Layers.ListedBlock.trace f trial l
  refine ⟨j,?_,cost⟩
  change Block.Eval _ _ _ (s.set 0 (First.Listed.merged R zs)) _ _
  rw [he,← ht]
  exact ev

def start := (((State.initial [false]).set 31
  (Driver.frame [true] ++ Driver.frame [true,false])).set 33 [false,true]).set 30 [true]

def visits := Program.seq (First.Listed.pop 0)
  (.seq (First.Listed.pop 0) (First.Listed.store 0))

def observe (fuel : ℕ) :=
  (RAM.run fuel ⟨[visits],start⟩).map fun p =>
    (p.1,p.2.reg 0,p.2.reg 31,p.2.reg 33,p.2.reg 30)

set_option maxRecDepth 4096 in
theorem order :
    observe 122 = none ∧ observe 123 = some (123,[],[],[false,true,false,true,false,true],[true]) := by
  decide

#print axioms Layers.ListedBlock.build
#print axioms Layers.ListedBlock.segment_run
#print axioms Layers.ListedBlock.outer_run
#print axioms Layers.ListedBlock.trace
#print axioms expanded
#print axioms order

end GI.Verification.FirstListedAudit
