import Isomorphism.First.Quartic.Aligned.Joined.Start
import GIMachine.Quartic.Aligned.Joined.Runtime

/-!
# Discharging normalization and preparation in the loop

The local code has no access to the assertions that a paired reply is a
subcoset. Its response is bounded on every compact answer. Only on an
actual valid trace do we identify the selector with the exact rank test.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n K a e : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) (u : Perm n)
    {j v : Internal d} {R : Frame j} {F : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules} {E X : Type*}
    (D : Bus K E X (R.Request c)) (tail : Bits) (P : Pipeline) (ops : Layout.Programs)
    [DecidableEq Q]
    (initial : Trial F a (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)
    (f : R.ShortAnswers c) (cost : ℕ)

def headed := (Layout.ofSides A B).header tail

def localCost := (Layout.ofSides A B).fee tail ops

def localize (K : ℕ) (P : Pipeline) (ops : Layout.Programs) : Pipeline :=
  { P with accept := ops.initial.code K, prepare := ops.prepare.code K }

omit [DecidableEq Q] in
theorem normalize (hfee : localCost A B tail ops ≤ cost)
    (run : ValidShort f (initial.solve ord scope U T) →
      D.Runs P.initial (headed A B tail)
        (retained (A.covers B) (headed A B tail) ((initial.solve ord scope U T).run f))
        ((initial.solve ord scope U T).requests f) cost) :
    Start A B u D (headed A B tail) (localize K P ops) initial ord scope U T f cost := by
  refine ⟨run,?_⟩
  intro z h hz v hv
  exact ((Layout.ofSides A B).start_run tail ops K u z h hz v hv).mono hfee

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem prepare (K : ℕ)
    (fr : ∀ z, (first z).Exact (J.firstSet z.value))
    (sr : ∀ z, (second z).Exact (J.secondSet z.value))
    (ht : T.Correct) (hp : T.Priced) (hfee : localCost A B tail ops ≤ cost) :
    Preparation (K := K) A B u (headed A B tail) (localize K P ops)
      first second ord scope U T f cost := by
  let L := Layout.ofSides A B
  intro z l b hl hb
  refine ⟨L.select tail z.value l b,L.select_bound tail z.value l b z.short,?_,?_⟩
  · intro v hv
    exact (L.prepare_run tail ops K z.value l b z.short hl hb v hv).mono hfee
  intro hv hw el eb
  have e₁ : values l = J.firstSet z.value :=
    el ▸ (first z).solve_exact ord scope U T f (fr z) ht hp hv
  have e₂ : values b = J.secondSet z.value :=
    eb ▸ (second z).solve_exact ord scope U T f (sr z) ht hp hw
  have ha : values l ⊆ z.value.solutions := e₁.symm ▸ (fun _ h => h.1)
  have hc : values b ⊆ z.value.solutions := e₂.symm ▸ (fun _ h => h.1)
  exact @Layout.select_eq L tail u z (inferInstance : Finite Q)
    (inferInstance : DecidableEq Q) l b ha hc

end GI.Quartic.Joined
