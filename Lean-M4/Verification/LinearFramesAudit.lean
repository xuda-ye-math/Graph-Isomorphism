import GIReduce.Table.Fixed.Prefix.LinearFrames

/-!
# Independent checks on ordinary layer elimination

The first checks have no residual algorithm argument. The last
check distinguishes correctness on the actual trace from cost
bounds holding for every numerical reply.
-/

open GI GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (e : ℕ) (c : Rules)

example (hs : Group.IsSolvable j.cover.denote) :
    let p := j.solveSolvable hd e hs
    (GeneratorCoset.interpret p.1).solutions = j.target ∧
    (∀ a, p.1 = some a → a.generators.length ≤ j.degree ^ 2) ∧
    p.2 ≤ (Internal.linearPrice e).eval (Scales.mk d).F j.measure := by
  obtain ⟨⟨ha,hc⟩,hp⟩ := j.solvable hd e hs
  exact ⟨ha,hc,hp⟩

example [IsCyclic F.project.range] :
    (F.question hd).pureTop.topLog = Nat.clog 2 (Nat.card (j.cover.group ⧸ F.kernel)) ∧
    (F.question hd).pureTop.B.degree = 0 ∧
    (F.question hd).pureTop.measure ≤ j.measure^packetExponent :=
  ⟨F.top_eq hd (F.reached_of_cyclic hd),rfl,F.question_length hd⟩

example (h : Layer.SolvableSection j.cover.denominator F.kernel)
    (f : ∀ z : F.Request (c.withLinear e), z.val.Reply) :
    let p := F.send hd e (c.accept e j F (F.fits_of_reached hd c (F.reached_of_solvable hd h)))
    (p.requests f).length = 1 ∧
    p.localCost f ≤ (returnPrice e).eval (Scales.mk d).F j.measure ∧
    ((∀ z ∈ p.requests f, z.val.Good (f z)) → j.Good (p.run f)) :=
  ⟨rfl,F.send_price hd e _ f,F.send_good hd e _ f⟩

example (h : F.Hard hd c) :
    ¬ Group.IsSolvable j.cover.denote ∧
    ¬ Layer.SolvableSection j.cover.denominator F.kernel ∧
    Frame.allowance (j := j) hd < Nat.card F.project.range ∧
    (F.topLog ≠ 0 → c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) < F.m) ∧
    ∃ z : (F.route hd).last.Found (F.goal hd),
      Frame.allowance (j := j) hd < (F.route hd).last.width z.upper ∧
        (F.route hd).last.NoSolvable z.upper :=
  ⟨h.nonsolvable,h.action,h.large,h.many,h.obstruction.val,h.obstruction.property⟩

example (A : Ordinary.Residual c d hd) (hc : A.Correct) (hp : A.Priced)
    (f : ∀ z : F.Request (c.withLinear e), z.val.Reply) :
    let p := (A.lower e).expand j F
    ((∀ z ∈ p.requests f, z.val.Good (f z)) → j.Good (p.run f)) ∧
    p.localCost f ≤ (c.withLinear e).prices.work.eval (Scales.mk d).F j.measure ∧
    (p.requests f).length ≤ c.prices.calls.eval (Scales.mk d).P j.measure ∧
    ∀ z ∈ p.requests f, z.val.measure ≤ (c.withLinear e).prices.bits.eval (Scales.mk d).P j.measure :=
  ⟨A.lower_correct e hc j F f,A.lower_priced e hp j F f⟩

#print axioms GI.Faithful.Internal.solvable
#print axioms GI.Faithful.Ordinary.Frame.send_good
#print axioms GI.Faithful.Ordinary.Frame.send_price
#print axioms GI.Faithful.Ordinary.Frame.Hard.obstruction
#print axioms GI.Faithful.Ordinary.Residual.lower_correct
#print axioms GI.Faithful.Ordinary.Residual.lower_priced
#print axioms GI.payload_of_linearFrames
