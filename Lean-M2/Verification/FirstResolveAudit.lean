import Isomorphism.First.Caller.Resolve.Actual

/-!
# Auditing the composition at every uncompressed request

The projection of the recovered answer agrees with the port output
for every returned list, even before imposing the solver's correctness
condition. The substitution theorem matches the exact request log.
-/

namespace GI.Verification.FirstResolveAudit

open GI.RAM GI.Tables GI.Faithful GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame.Resolve

theorem numbered {G : Type} [Group G] {d n : ℕ} (R : Numbered d n G)
    (a b : GeneratorCoset G) (z : (R.request a b).Reply) :
    (R.request a b).payload.data =
      (compressGenerators (R.gens.map R.action),[],
        ⟨compressGenerators (a.generators.map R.action),R.action a.rep⟩,
        ⟨compressGenerators (b.generators.map R.action),R.action b.rep⟩) ∧
    ((Payload.cosetCodec n).option.put
      ((R.recover z).map (GeneratorCoset.project R.action))) =
      (R.request a b).encodeReply z := by
  refine ⟨?_,R.visible_reply a b z⟩
  change ((compressWith R.member (R.gens.map R.action.rangeRestrict)).map
    R.action.range.subtype, ([] : List (Perm n)),(R.pack a).project R.cover.group.subtype,
      (R.pack b).project R.cover.group.subtype) = _
  rw [R.visible_compression,R.visible_pack,R.visible_pack]
  rfl

theorem literal_order {d : ℕ} {r : Rates} (w : Graph.Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (U : Reduction r d) (g : Graph.FirstPlans.Answers d) :
    (w.firstPlan h hf U).requests g =
      ((U.expand (w.firstBase h hf) (w.firstTable h hf)).requests (w.inducedFirst h hf g r)).map
        (fun q => q.val.problem.input (addAuxiliary (w.firstBase h hf) q.val.extra)) :=
  request_log w h hf U g

#print axioms GI.RAM.Block.Eval.substitute
#print axioms GI.Faithful.Numbered.visible_request
#print axioms GI.Faithful.Numbered.visible_reply
#print axioms GI.Graph.FirstPlans.Frame.Resolve.replaces
#print axioms GI.Graph.FirstPlans.Frame.Resolve.RawKernel.kernel
#print axioms GI.Graph.FirstPlans.Frame.Resolve.RawKernel.actual
#print axioms GI.Graph.FirstPlans.Frame.Resolve.RawKernel.actual_linked
#print axioms GI.Graph.FirstPlans.Frame.Resolve.RawKernel.actual_price
#print axioms GI.Verification.FirstResolveAudit.numbered
#print axioms GI.Verification.FirstResolveAudit.literal_order

end GI.Verification.FirstResolveAudit
