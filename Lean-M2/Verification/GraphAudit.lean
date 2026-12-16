import Isomorphism.GraphReduction
import GIMachine.Graph.Edgeless

/-!
# The public implication and its outstanding parameters

Only the controller and the string implementation are assumed. This
audit inspects the actual resulting code and time on all nonempty orders,
as well as the independent zero-degree program.
-/

open GI

example {ctx : Graph.Interface} (caller : Graph.Controller ctx)
    (kernel : Graph.StringImplementation ctx) (n : Nat) (hn : 0 < n)
    (G H : SimpleGraph (Fin n)) (r s : Rows n) (hr : Presents r G) (hs : Presents s H) :
    ∃ a, Correct G H a ∧
      RAM.RunsIn (RAM.Block.link kernel.program caller.code)
        (encodeInput r s) ((Codec.answer n).put a)
        ((caller.A + 12 * kernel.C * 409602 ^ kernel.b) *
         2 ^ (kernel.a * max 5 (max r.degree s.degree) *
           loglogUp (max 5 (max r.degree s.degree))) *
         (n+2) ^ max caller.k (2 + 12 * kernel.b)) :=
  positive_of_graph_services caller kernel n G H r s hn hr hs

example {ctx : Graph.Interface} (caller : Graph.Controller ctx)
    (kernel : Graph.StringImplementation ctx) :
    ∃ (p : RAM.Program) (C a b : Nat), 0 < C ∧
      ∀ n d (G H : SimpleGraph (Fin n)) w,
        DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
        ∃ output answer, RAM.RunsIn p w output (Budget C a b n d) ∧
          (Codec.answer n).decode output = some answer ∧ Correct G H answer :=
  main_of_graph_services caller kernel

example {n : Nat} (G H : SimpleGraph (Fin n)) (w : Bits) (g : DegreeBound G 0)
    (h : DegreeBound H 0) (enc : GraphEncoding G H w) :
    ∃ ans, Correct G H ans ∧ RAM.RunsIn RAM.edgeless w ((Codec.answer n).put ans)
      (14 * (n + 2) ^ 2) := by
  simpa [Budget] using answers_iff.mp (degree_zero_program _ _ _ _ g h enc)

#check @GI.main_of_graph_services
#check @GI.Graph.Controller.mk
#check @GI.Graph.StringImplementation.mk
#print axioms GI.main_of_graph_services
#print axioms GI.window_of_graph_services
#print axioms GI.degree_zero_program
#print axioms GI.uniform_iff_positive_rows
#print axioms GI.RAM.Block.Eval.realize
