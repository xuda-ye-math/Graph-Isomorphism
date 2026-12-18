import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Registered

/-!
# Independent checks for the first-domain table route

Check the literal columns and shared prefix, the projected generator
bound, the cost for every persistent reply function and the linked main
statement. The latter assumes an actual local caller and literal bit
simulation only for a compact intersection on a permutation cover.
-/

namespace GI.Verification.FirstTableAudit

open GI.Faithful GI.Tables GI.Bound GI.RAM

theorem columns {d : ℕ} (w : Graph.Payload) (h : GammaHat d (Subgroup.closure
    {g | g ∈ w.body.1}))
    (hf : ∀ a ∈ listGroup w.body.1, ∀ b ∈ listGroup w.body.1, a.1 = b.1 → a = b) :
    let R := w.firstBase h hf
    let pkt := (w.firstTable h hf).packet R
    let pre := Codec.nat.put w.p ++ (Codec.nat.put w.x ++
      (Graph.Payload.pairCodec w.p w.x).list.put w.body.1)
    Function.Injective R.action ∧ (∀ g, R.action g = g.val.1) ∧
    pkt.body.1 = w.body.1 ∧
    w.encode = pre ++ (Codec.nat.vector w.x).put w.body.2 ∧
    pkt.encode = pre ++ (Tables.Packet.matrixCodec w.p w.x).put (w.firstMatrix h hf) ∧
    16 + pkt.encode.length ≤ (16 + w.encode.length)^14 :=
  ⟨(w.firstBase h hf).injective, fun _ => rfl, w.first_columns h hf,
   (w.first_wires h hf).1, (w.first_wires h hf).2, w.first_size h hf⟩

theorem table (M : Graph.Strategy) (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) :
    let R := w.firstBase h hf
    let t := Tables.string R w.rowAction w.body.2 w.body.2
    let y := (M.tables d hd).solve (M.services d hd) R t
    let xs := (Tables.generators y.answer).map w.baseGroup.subtype
    (∀ g, g ∈ Subgroup.closure {z | z ∈ xs} ↔
        g ∈ Subgroup.closure {z | z ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
      xs.length ≤ w.p ^ 2 ∧
      y.tree.cost ≤ 1 * 2 ^ (M.first.work.param * d * (1 + Nat.log 2 (1 + Nat.log 2 (d+4)))) *
        (w.encode.length + 2) ^ (4 * M.first.work.size) := by
  intro R t y xs
  obtain ⟨he,hl,hp⟩ := M.first_result hd w h hf
  refine ⟨?_, (pow_two w.p).symm ▸ hl, hp⟩
  intro g
  change g ∈ listGroup (w.ambient (M.first.run hd w h hf).answer) ↔ _
  rw [he,Graph.Payload.answer,Graph.Payload.acting,Subgroup.mem_inf,Graph.mem_point_string]
  rfl

theorem adaptive (M : Graph.Strategy) (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf M.rates) :
    let R := w.firstBase h hf
    let t := Tables.string R w.rowAction w.body.2 w.body.2
    let D := (M.tables d hd).expand R t
    D.localCost f +
      ((D.requests f).map (fun q => (q.val.solve R (M.services d hd) M.rates.operation).tree.cost)).sum
      ≤ Budget 1 M.first.work.param (4 * M.first.work.size) w.encode.length d ∧
    ((∀ q ∈ D.requests f, q.val.Good w.p (f q)) →
      ∀ xs : w.Items, xs.Perm (w.ambient (D.run f)) →
        listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p) := by
  intro R t D
  exact ⟨M.first_price hd w h hf f, fun ok _ perm =>
    M.first_trace hd w h hf (f := f) ⟨ok, perm⟩⟩

section
variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Structural c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

theorem expanded {ctx inner : Graph.Interface} (controller : Graph.Controller ctx)
    (code : Block) (A k : ℕ)
    (caller : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (hw : GammaHat d w.baseGroup)
        (hf : w.FaithfulFirst) (g : ∀ x : Faithful.Input d, x.Reply),
      (∀ x : Faithful.Input d, x.Good (g x)) →
      let D := w.firstPlan hw hf (frameTables r h d hd)
      ∃ xs : w.Items, xs.Perm (w.ambient (D.run g)) ∧
        ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
          ∃ n, Block.Eval (fun x : Faithful.Input d => fun a b =>
              inner.prepared d a ∧ a.reg inner.slot = x.payload.encode ∧
                b = a.set inner.slot (x.encodeReply (g x)))
            code s (s.set ctx.slot (w.output xs)) n (D.requests g) ∧
            n ≤ A * (w.encode.length + 2 + d + D.localCost g)^k)
    (sub : Program) (L b : ℕ)
    (implementation : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      let y := ((firstFramePlans c r h ordinary correct priced).services d hd).solve x
      ∀ s, inner.prepared d s → s.reg inner.slot = x.payload.encode →
        RunsTo sub s (s.set inner.slot (x.encodeReply y.answer))
          (L * (x.degree + 2 + d + y.tree.cost)^b)) :
    ∃ (program : Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  let localCode : Graph.FirstPlans.Caller ctx inner (frameTables r h) := ⟨code,A,k,caller⟩
  let routine := Graph.FirstPlans.Intersections.direct (inner := inner)
    (exactFrameStrategy c r 0 h ordinary correct priced) sub L b implementation
  obtain ⟨program,C,u,v,hC,H⟩ :=
    main_of_models_and_linkedTable c r h ordinary correct priced controller localCode routine
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

end

namespace Register

open GI.Faithful.Ordinary

variable (c : Rules) (r : Rates) (h : GI.CFSG.Factors)
    (S : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (R : F.Register),
      (∀ i k, F.lift i k = R.lift i k) → F.top.ker = F.kernel →
      Matching.Blocked F hd c (h.aut (d := d)).order →
      Query (fun z : F.Request c => z.val.Reply) j.Reply)
    (cert : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (R : F.Register)
      (hr : ∀ i k, F.lift i k = R.lift i k) (ht : F.top.ker = F.kernel)
      (hb : Matching.Blocked F hd c (h.aut (d := d)).order)
      (f : ∀ z : F.Request c, z.val.Reply),
      let q := S d hd j F R hr ht hb
      ((∀ z ∈ q.requests f, z.val.Good (f z)) →
        (GeneratorCoset.interpret (q.run f)).solutions = j.left.solutions ∩ j.right.solutions ∧
          ∀ a, q.run f = some a → a.generators.length ≤ j.degree^2) ∧
      q.localCost f ≤ c.prices.work.eval (Scales.mk d).F j.measure ∧
      (q.requests f).length ≤ c.prices.calls.eval (Scales.mk d).P j.measure ∧
      ∀ z ∈ q.requests f, z.val.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure)

def registered (d : ℕ) (hd : 5 ≤ d) : Exact.Registered c d hd (h.aut (d := d)).order :=
  ⟨S d hd⟩

include cert in
theorem correct (d : ℕ) (hd : 5 ≤ d) : (registered c h S d hd).Correct :=
  fun j F R hr ht hb f => (cert d hd j F R hr ht hb f).1

include cert in
theorem priced (d : ℕ) (hd : 5 ≤ d) : (registered c h S d hd).Priced :=
  fun j F R hr ht hb f => (cert d hd j F R hr ht hb f).2

theorem expanded {ctx inner : Graph.Interface} (controller : Graph.Controller ctx)
    (caller : Graph.FirstPlans.Caller ctx inner (frameTables r h))
    (sub : Graph.FirstPlans.Intersections inner
      (registeredPlans c r h (registered c h S) (correct c h S cert) (priced c h S cert)).services) :
    ∃ (program : Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ :=
    main_of_models_and_linkedRegisters c r h (registered c h S) (correct c h S cert)
      (priced c h S cert) controller caller sub
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

end Register

#print axioms GI.main_of_models_and_linkedRegisters
#print axioms Register.expanded
#print axioms columns
#print axioms table
#print axioms adaptive
#print axioms GI.firstFramePlans_eq
#print axioms GI.Graph.FirstPlans.link
#print axioms GI.main_of_models_and_firstTable
#print axioms GI.main_of_models_and_linkedTable
#print axioms expanded

end GI.Verification.FirstTableAudit
