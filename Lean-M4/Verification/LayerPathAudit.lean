import GIReduce.Bound.Ordinary.Layers.Specialize

/-!
# Direct checks of ordinary mixed descent

The plain questions have no top or index cost. The upper dialogue
counts every subsequent comparison. A residual algorithm can be
used only after exhibiting a large concrete obstruction.
-/

open GI GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {d a b : ℕ} (hd : 5 ≤ d) (j : Internal d) (F : Frame j) (e : ℕ)
  {c q : Rules} (s : Layers.Access c q j a b)

example (x : Input d) :
    let z := Plain.request x hd
    z.topLog = 0 ∧ z.J.logIndex = 0 ∧ z.B.degree = x.degree ∧
      z.measure ≤ (x.degree+2)^70 ∧
      ∀ r, z.Good r → (GeneratorCoset.interpret (Plain.recover x hd r)).solutions = x.target :=
  ⟨Plain.topLog x hd,Plain.index x hd,rfl,Plain.degree_length x hd,
    fun r hr => (Plain.recover_good x hd r hr).1⟩

example {L U : Layer.Slice (j.single hd).J} (v : Layer.PerfectStep L U)
    (bound : Simple.ExceptionalOrder.{0} d a)
    (h : Perfect.Narrow F hd c v)
    (z : GeneratorCoset ((j.single hd).Source × (j.single hd).Source)) :
    let u : Input d := Perfect.testOne hd v bound z
    u.degree + 1 ≤ (F.maxLog + 1) *
      (Perfect.base a c).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ∧
    u.measure^14 ≤ (Perfect.bits a).eval (Scales.mk d).P j.measure ∧
    v.multiplicity ≤ Nat.clog 2 (L.width U) :=
  ⟨Perfect.local_degree F hd c v bound z h,Perfect.packet_bits hd v bound z,v.multiplicity_le⟩

example (h : Layers.Fits F hd c) (f : ∀ z : F.Request q, z.val.Reply) :
    let p := Layers.perform s e h
    ((∀ z ∈ p.requests f, z.val.Good (f z)) → j.Good (p.run f)) ∧
    (p.requests f).length ≤ j.measure^3 ∧
    p.localCost f ≤ (Layers.returnCost a b e).eval (Scales.mk d).F j.measure ∧
    Layers.survey a e (Layers.start F hd c) ≤
      j.measure^3 * (Layers.scanPrice a e).eval (Scales.mk d).F j.measure :=
  ⟨Layers.correct s e h f, Layers.calls s e h f, Layers.priced s e h f,
    (Layers.survey_price s e _).trans (Nat.mul_le_mul_right _ (Layers.round_bound _))⟩

example (h : Layers.Blocked (whole j) hd c) :
    ∃ B U : Layer.Slice (j.single hd).J, B.group < U.group ∧
      Nonempty (B.VectorLayer U) ∧ B.NoSolvable U ∧
      Frame.allowance (j := j) hd < B.width U ∧
      (d+2+Nat.clog 2 (j.single hd).measure)^c.index < Nat.clog 2 (B.width U) :=
  ⟨_,_,h.whole_elementary⟩

example (A : Layers.Residual c d hd) (ha : A.Correct) (hp : A.Priced)
    (ord : Simple.ExceptionalOrder.{0} d a)
    (V : Inflated.AffineSolver d c.index) (hv : V.Priced b) :
    let B := A.lower e ord V hv
    B.Correct ∧ B.Priced :=
  ⟨A.lower_correct e ord V hv ha,A.lower_priced e ord V hv hp⟩

#print axioms GI.Faithful.Ordinary.Plain.recover_good
#print axioms GI.Faithful.Ordinary.Perfect.valid
#print axioms GI.Faithful.Ordinary.Layers.correct
#print axioms GI.Faithful.Ordinary.Layers.priced
#print axioms GI.Faithful.Ordinary.Layers.Blocked.whole_elementary
#print axioms GI.Faithful.Ordinary.Layers.Residual.lower_correct
#print axioms GI.Faithful.Ordinary.Layers.Residual.lower_priced
