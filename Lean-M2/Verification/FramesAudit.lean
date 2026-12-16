import GIReduce.Table.Fixed.Prefix.Frames

/-!
# Independent checks of the structural adapters

The first two statements have no algorithmic premises. The later
checks make the remaining ordinary algorithm explicit and require
answers only for questions actually asked.
-/

open GI GI.Bound GI.Faithful GI.Faithful.Ordinary

example {d : ℕ} (hd : 5 ≤ d) (x : Input d) (hx : 1 < x.degree) :
    let t := terminal hd x hx
    let F := t.frame
    t.promote.degree = x.degree ∧
    (Nat.clog 2 (Nat.card (t.extended ⧸ t.topMap.ker)) + 1)^2 ≤
      x.degree * ((Scales.mk d).P^6 * (Nat.clog 2 (x.degree + 2) + 1)^3)^2 ∧
    (F.maxLog+1)^2 ≤ x.degree * (Nat.clog 2 (x.degree + 2) + 1)^2 ∧
    Nat.card t.promote.cover.denote =
      (∏ i, Nat.card (F.Part i)) * Nat.card (t.promote.cover.group ⧸ F.kernel) ∧
    ∀ y, t.promote.Good y → x.Good (t.recover y) := by
  intro t F
  exact ⟨rfl,t.extended_top,t.frame_max hx.le,F.order,t.recover_good⟩

example {d : ℕ} (j : Internal d) :
    (whole j).topLog = 0 ∧
      (whole j).maxLog = Nat.clog 2 (Nat.card j.cover.denote) :=
  ⟨whole_top j,whole_max j⟩

example {d : ℕ} (hd : 5 ≤ d) {c : Rules} (e : ℕ) (A : Ordinary.Solver c d)
    (hc : A.Correct) (hp : A.Priced)
    (x : Input d) (hx : 1 < x.degree)
    (f : ∀ j : (c.parameters e).First x, j.val.Reply) :
    let p := A.perform e (terminal hd x hx) hx.le
    (∀ j ∈ p.requests f, j.val.Good (f j)) →
      x.Good (p.run f) ∧ p.localCost f ≤ (c.initial e).work.eval (Scales.mk d).F (x.degree+2) ∧
      (p.requests f).length ≤ (c.initial e).calls.eval (Scales.mk d).P (x.degree+2) ∧
      ∀ j ∈ p.requests f, j.val.measure ≤ (c.initial e).bits.eval (Scales.mk d).P (x.degree+2) := by
  intro p hf
  exact ⟨A.perform_correct e _ _ f hc hf,A.perform_priced e _ _ f hd hp⟩

example {d : ℕ} {c : Rules} (e : ℕ) (A : Ordinary.Solver c d)
    (hc : A.Correct) (hp : A.Priced) (j : Internal d) (hj : j.Beyond)
    (f : ∀ z : (c.parameters e).Request j, z.val.Reply) :
    let p := (A.second e).expand j hj
    (∀ z ∈ p.requests f, z.val.Good (f z)) →
      j.Good (p.run f) ∧ p.localCost f ≤ c.prices.work.eval (Scales.mk d).F j.measure ∧
      (p.requests f).length ≤ c.prices.calls.eval (Scales.mk d).P j.measure ∧
      ∀ z ∈ p.requests f, z.val.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure := by
  intro p hf
  exact ⟨A.second_correct e hc j hj f hf,A.second_priced e hp j hj f⟩

#print axioms GI.Faithful.terminal
#print axioms GI.Faithful.Terminal.decomposition
#print axioms GI.Faithful.Terminal.recover_good
#print axioms GI.Faithful.Ordinary.Frame.product
#print axioms GI.Faithful.Ordinary.Solver.first_correct
#print axioms GI.Faithful.Ordinary.Solver.first_priced
#print axioms GI.Faithful.Ordinary.Solver.second_correct
#print axioms GI.Faithful.Ordinary.Solver.second_priced
#print axioms GI.payload_of_frames
