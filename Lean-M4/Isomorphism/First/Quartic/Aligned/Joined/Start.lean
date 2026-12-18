import Isomorphism.First.Quartic.Aligned.Joined.Round

/-!
# Initial comparison and first active packet

No normalization runs on rejection. On success the coset from the
first trial satisfies the tested equality relation and is compressed,
so the normalization routine receives exactly its promised input.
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

def seed : Option (A.Packet B u) → Bits
  | none => [false,false]
  | some z => true :: packet root A B u z

structure Start : Prop where
  initialRun : ValidShort f (initial.solve ord scope U T) →
    D.Runs P.initial root
      (retained (A.covers B) root ((initial.solve ord scope U T).run f))
      ((initial.solve ord scope U T).requests f) cost
  accept : ∀ (z : GeneratorCoset (A.Product B)) (h : z.solutions ⊆ A.equality B u),
    z.generators.length ≤ ((s+n)+(s+n))^2 → ∀ b, First.high K b →
      RunsTo P.accept (b.set 0 (Driver.frame root ++ present (A.covers B) z))
        (b.set 0 (packet root A B u (A.packet B u z h))) cost

variable {A B u D root P initial ord scope U T f cost}

theorem Start.begin_run
    (start : Start A B u D root P initial ord scope U T f cost)
    (hi : initial.Exact (A.equality B u)) (ht : T.Correct) (hp : T.Priced)
    (hf : ValidShort f (initial.solve ord scope U T)) :
    let w := (initial.solve ord scope U T).run f
    let z := A.accept B u w
    D.Runs P.begin (retained (A.covers B) root w) (seed A B u root z) [] (cost + 5) ∧
      ∀ p, z = some p → A.equality B u ⊆ p.value.solutions := by
  have hr := initial.solve_exact ord scope U T f hi ht hp hf
  have hs := initial.short ord scope U T f
  dsimp only
  cases hw : (initial.solve ord scope U T).run f with
  | none =>
    refine ⟨((D.push false [false]).no _).le (by omega),?_⟩
    intro p he
    cases he
  | some z =>
    rw [hw] at hr hs
    change z.solutions = A.equality B u at hr
    rw [A.accept_some B u z hr.subset]
    have ha := D.basic (start.accept z hr.subset (hs z rfl))
    refine ⟨((ha.seq (D.push true _)).yes _).le (by omega),?_⟩
    rintro p he
    cases he
    rw [A.packet_eq]
    exact hr ▸ A.extensive B u z.solutions hr.subset

end GI.Quartic.Joined
