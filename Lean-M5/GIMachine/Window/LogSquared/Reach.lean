import GIMachine.Window.LogSquared.Leaf
import GIReduce.Bound.LogSquared.Intersection

/-!
# A single program covers every direct exit of the new dispatch

The leaf certificate concerns the live input register and the original
caller state. In particular, no bound is imposed on unreachable proposals.
-/

namespace GI.RAM.LogSquaredWindow
open GI.Faithful GI.Faithful.Window GI.LogSquared

variable {p : Parameters} {k d a b m : ℕ} {D : Direct (cutoff p.domains)} {code : Program}

def Live (k : ℕ) (S : Expansion p d) (D : Direct (cutoff p.domains)) (code : Program) : Prop :=
  (∀ x : Faithful.Input d, x.degree ≤ d →
    ∀ s : State, s.reg 0 = x.payload.encode → Window.scratch k s →
      RunsTo code s (s.set 0 (x.encodeReply (D.answer x))) (scale d ^ D.fee)) ∧
  ∀ (x : Faithful.Input d) (hs : 1 < x.degree) (hl : d < x.degree)
      (f : Quartic.Replies p x) (y : Quartic.Proposal p x),
    y ∈ (S.expand x hs hl).requests f → x.degree^3 < y.val.degree^4 →
    ∀ s : State, s.reg 0 = y.val.payload.encode → Window.scratch k s →
      RunsTo code s (s.set 0 (y.val.encodeReply (D.answer y.val))) (scale d ^ D.fee)

theorem live (impl : Implements k D code) (hd : 1 < d) {S : Expansion p d}
    (price : S.Priced a b m) : Live k S D code := by
  constructor
  · intro x hx
    have ht : 0 < cutoff p.domains := Nat.succ_pos _
    exact impl d x (hx.trans ((Nat.le_add_right _ 2).trans (Nat.le_self_pow ht.ne' _)))
  · intro x hs hl f y hy hf
    exact impl d y.val (price.short hd hl f y hy hf.not_ge)

open GI.Faithful.Ordinary
open GI.LogSquared.Exact (params passes arity timeA timeB)

theorem uniform {P : Lang.Program} {f : ℕ} (h : HJ.Strings P f)
    (k : ℕ) (c : Rules) (e a b m u i l : ℕ) :
    ∃ (D : Direct (cutoff (params c e i l).domains)) (code : Program),
    ∀ d (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (S : Project d c.index),
    A.Correct → LogSquared.Exact.Priced A a b m u → S.Correct → S.Priced i l →
    let T := Pass.join (passes (i := i) (l := l) hd A e S) hd
    Live k T D code ∧ ∀ x : Faithful.Input d,
      let r := (T.driver D (by omega)).solve x
      x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧ r.tree.Branches (frame d).sc.P 0 (arity m u) ∧
      r.tree.cost ≤ LogSquaredBudget (timeA c a b m i l e D.fee)
        (timeB c b m u i l e) x.degree d := by
  obtain ⟨D,code,run⟩ := dispatch h k (params c e i l).domains
  refine ⟨D,code,?_⟩
  intro d hd A S ha hw hs hp
  have price := LogSquared.Exact.priced hd A e S hw hs hp
  exact ⟨live run (by omega) (Pass.priced _ hd price),
    LogSquared.Exact.intersection hd A e S ha hw hs hp D⟩

end GI.RAM.LogSquaredWindow
