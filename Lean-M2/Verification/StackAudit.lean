import GIMachine.Window.Cost

/-!
# The direct computation as one program with a charged output

The charge includes the actual serialized words at both ends. The
last clause checks the entire recovered intersection. The cost of
performing that recovery on bits is a separate obligation.
-/

open GI GI.RAM GI.RAM.Stacks GI.Faithful GI.Faithful.Window

example : ∃ (prog : GI.RAM.Program) (A c : ℕ), ∀ (d k : ℕ) (x : Input d),
    5 ≤ d → x.degree ≤ ceiling d k →
    ∃ y : Closed.outputType.denote,
      RunsIn prog (GI.RAM.Window.start (task x)) (Compiler.wire Closed.outputType y)
        (A * (Scales.mk d).W^((externalExponent k c + 1)*120)) ∧
      x.Good (restore x (Bridge.decode (task x) y)) := by
  obtain ⟨c,h⟩ := GI.RAM.Window.window
  refine ⟨GI.RAM.Window.program,GI.RAM.Window.price,c,fun d k x hd hx => ?_⟩
  obtain ⟨he,y,hw,hg⟩ := h d k x hd hx
  exact ⟨y,hw ▸ he,hg⟩

#print axioms GI.RAM.Stacks.linear
#print axioms GI.RAM.Stacks.Compiler.external_run
#print axioms GI.RAM.Stacks.Compiler.internal_run
#print axioms GI.RAM.Window.frame
#print axioms GI.RAM.Window.window
