import Isomorphism.First.Quartic.Aligned.Joined.Start

/-!
# Synchronous implementation of the packet iteration

The physical loop may stop as soon as both restrictions stabilize.
Its execution is compared to the bounded query over exactly the
requests occurring on the current trace.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n K a e : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) (u : Perm n)
    {j v : Internal d} {R : Frame j} {F : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules} {E X : Type*}
    (D : Bus K E X (R.Request c)) (root : Bits) (P : Pipeline) (router : Router)
    [DecidableEq Q]
    (initial : Trial F a (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)
    (f : R.ShortAnswers c) (cost : ℕ)

def rounds : Option (A.Packet B u) → R.ShortProgram c (Option (A.Ready B u))
  | none => .done none
  | some z => Iteration.loop (Iteration.round A B u first second ord scope U T fee)
      none (Iteration.fuel s n) z

def loopCost (s n : ℕ) := Iteration.fuel s n * (1+roundCost root router cost s n) + 1

def fixedCost (s n : ℕ) := 1 + cost + (1 + (cost+5) + (1 + loopCost root router cost s n + 1))

variable [Finite G] [Finite Q] {Φ : ℝ}
    (J : A.Join B Φ) (hi : initial.Exact (A.equality B u))
    (hl : ∀ z, (first z).Exact (J.firstSet z.value))
    (hr : ∀ z, (second z).Exact (J.secondSet z.value))
    (ht : T.Correct) (hp : T.Priced)
    (start : Start A B u D root P initial ord scope U T f cost)
    (checks : Checks A B u D root P first second ord scope U T f cost)

include hl hr ht hp checks

theorem rounds_run (v : Option (A.Packet B u))
    (hs : ∀ z, v = some z → A.equality B u ⊆ z.value.solutions)
    (hf : ValidShort f (rounds A B u first second ord scope U T fee v)) :
    let q := rounds A B u first second ord scope U T fee v
    D.Runs (P.loop router K) (seed A B u root v) (false :: (data root A B u).done (q.run f))
      (q.requests f) (loopCost root router cost s n) := by
  cases v with
  | none => exact (D.halt (P.round router K) [false]).le (Nat.le_add_left _ _)
  | some z =>
    let good (z : A.Packet B u) := J.expanded u ⊆ z.value.solutions
    let step := Iteration.round A B u first second ord scope U T fee
    have drop (w : A.Packet B u) (h : good w) (hv : ValidShort f (step w))
        (v : A.Packet B u) (he : (step w).run f = .inr v) : good v ∧ v.height < w.height := by
      have hb := Iteration.round_exact A B u first second ord scope U T fee w f J
        (hl w) (hr w) ht hp h hv
      change (match (step w).run f with
        | .inl b => J.Concludes b
        | .inr t => J.expanded u ⊆ t.value.solutions ∧ t.height < w.height) at hb
      rw [he] at hb
      exact hb
    exact loop_run D (data root A B u) step (P.round router K) f good
      (roundCost root router cost s n)
      (fun w _ h => Checks.run root router fee checks w h) drop
      (Iteration.fuel s n) z (fun _ h => hs z rfl h.2.2)
      (Nat.lt_succ_of_le (A.rank_le B _)) hf

include hi start in
theorem fixed_run (hf : ValidShort f
    (Iteration.fixed A B u initial first second ord scope U T fee)) :
    let q := Iteration.fixed A B u initial first second ord scope U T fee
    D.Runs (P.settle router K) root ((data root A B u).done (q.run f))
      (q.requests f) (fixedCost root router cost s n) := by
  let test := initial.solve ord scope U T
  let v := A.accept B u (test.run f)
  let follow := rounds A B u first second ord scope U T fee v
  simp only [ValidShort,Iteration.fixed,Query.requests,Query.requests_bind] at hf
  change ∀ y ∈ test.requests f ++ follow.requests f, y.val.Good (f y) at hf
  have hv : ValidShort f test := fun i h => hf i (List.mem_append_left _ h)
  obtain ⟨h0,hs⟩ := start.begin_run hi ht hp hv
  have h1 := rounds_run A B u D root P router first second ord scope U T fee f cost J hl hr ht hp
    checks v hs (fun i h => hf i (List.mem_append_right _ h))
  have he := (start.initialRun hv).seq (h0.seq (h1.seq (D.pop false _)))
  rw [List.append_nil,List.nil_append] at he
  simp only [Iteration.fixed,Query.run,Query.requests,Query.run_bind,Query.requests_bind]
  exact he

end GI.Quartic.Joined
