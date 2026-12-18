import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Ordinary

/-!
# Verification of chart returns to ordinary recursion

Count the actual visits independently of fragment balance. In
particular, zero mass cannot create a recursive address. For an ordinary
test on a chart transcript, discharge its right-input condition directly
from membership and verify compression even on arbitrary replies.
-/

namespace GI.Verify.QuarticOrbitChild

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

section

open GI.Faithful.Ordinary.Frame.Mixed

open GI.Bound GI.Tasks GI.Height GI.Faithful.Ordinary

universe i

variable {d k : ℕ} {j u : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Ticket R k ⊕ X.Job} {y : State}
    (go : Respond R T k X node)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k y) (hl : (family R k X).label node = y.label)
    (F : Frame u) (he : F.Exact) (hc : u.Compact)
    (edge : Mixed.Edge d (Mixed.factor d k) y (Mixed.ordinary F))

theorem visits (f : R.ShortAnswers T.rules) :
    let p := reentry go models est price hd reach hl F he hc edge
    (p.visits f).length ≤ 1 ∧ (F.taskMass = 0 → p.visits f = []) := by
  by_cases h : F.Reached hd
  · simp only [reentry,Branch.Fragment.price,Branch.Fragment.charge,Raised.route,dite_eq_left h]
    exact ⟨Nat.zero_le _,fun _ => rfl⟩
  simp only [reentry,Branch.Fragment.price,Branch.Fragment.charge,Raised.route,dite_eq_right h]
  exact ⟨le_rfl,fun hz => False.elim (h (F.reached_of_zero hd hz))⟩

end

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Abelian.Preliminary.Cover.Chart

section

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Height GI.Faithful.Ordinary.Frame

variable (L : C.Layout)
    (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop} (r : Request H) (M : Lifts C.top r.left)
    (hr : gate → r.Full q) (a : ∀ s : GI.Abelian.Preliminary.Stage H H H, s.Reply)

theorem stage (f : R.ShortAnswers T.rules) :
    let guard := GI.Abelian.Preliminary.Stage.ordinary z ∈ (C.transcript r M).requests a
    let full : guard → gate → listGroup C.relations ≤ listGroup z.right.generators :=
      fun hz h₀ => h.toValid.ordinary_full r M (hr h₀) C.computed a z hz
    let p := h.ordinary B hb hg z L data hw moves equiv models est adm pos go price hd reach hl full
    Tables.Compact n (p.fragment.body.run f) ∧ (p.fragment.visits f).length ≤ 1 ∧
      ((h.frame B hb hg z L data).taskMass = 0 → p.fragment.visits f = []) := by
  intro guard full p
  have b := h.account B hb hg z L data hw rfl moves equiv models est adm pos
    (A := Mixed.factor d k)
  exact ⟨p.compact f,visits go models est price hd reach hl (h.frame B hb hg z L data)
    (h.frame_exact B hb hg z L data) (h.job_compact B hb hg z) b.2 f⟩

end

#print axioms visits
#print axioms stage
#print axioms Chart.Cut.job_good
#print axioms Chart.Cut.frame_exact
#print axioms Chart.Cut.mass_eq
#print axioms Chart.Cut.account
#print axioms Chart.Valid.ordinary_full
#print axioms Mixed.reentry
#print axioms Chart.Cut.dispatch
#print axioms Chart.Cut.Packed.checked
#print axioms Chart.Cut.ordinary

end GI.Verify.QuarticOrbitChild
