import GIReduce.Abelian.Preliminary.Direct.Classes

/-!
# Constructing every restricted lift of the direct script

Only the four faithful domains, the top-kernel lifts, and the clipping
operation are used in addition to the three projection maps.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful GI.Service Subgroup

variable {H P U W : Type} [Group H] [Group P] [Group U] [Group W]
    {G Q I : Type*} [Group G] [Group Q]
    {K : I → Type} [∀ i, Group (K i)] [DecidableEq I] [DecidableEq P]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (θ : H →* Q) (hθ : θ = π.comp q)
    (clip : (I → Bool) → H → H) (hc : Clips q π e clip)
    (E : ∀ i, Subgroup (K i)) [(product π e E).Normal]
    (f : H →* P) (hf : Presents q f (joint π e E))
    (g : H →* U) (z : H →* W)
    (r : Request H) (L : Lifts θ r.left)
    {a b c d : ℕ} (D : Domain H (Fin a)) (V : Domain P (Fin b))
    (X : Domain U (Fin c)) (Y : Domain W (Fin d)) (rows : List I)

def build : Script (firstCopy r) r.second f g z where
  matched := assembled q π e θ hθ clip hc E f hf r L D V rows
  first := Lifts.compute D.ρ.toPerm V.ρ.toPerm D.faithful V.faithful f r.second.generators
  second t := Lifts.compute D.ρ.toPerm X.ρ.toPerm D.faithful X.faithful g t.generators
  left := Lifts.compute D.ρ.toPerm Y.ρ.toPerm D.faithful Y.faithful z r.first
  right := Lifts.compute D.ρ.toPerm Y.ρ.toPerm D.faithful Y.faithful z r.second.generators

variable [Finite I] [∀ i, (E i).Normal] [∀ i, Finite (K i)] [(product π e (centers E)).Normal]

theorem build_correct (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
    (uniform : ∀ i j, Nonempty (K i ≃* K j))
    (hq : Function.Surjective q) (hr : ∀ i, i ∈ rows)
    (hn : r.Normalized q π e) (hg : Presents q g (residualMap π e E))
    (hz : Presents q z (residualMap π e (centers E)))
    (service : ∀ x : Stage H P U, x.Reply) :
    let t := build q π e θ hθ clip hc E f hf g z r L D V X Y rows
    (∀ x ∈ t.dialogue.requests service,
      Stage.Good q (product π e (centers E)) x (service x)) →
    r.Good q (t.dialogue.run service) := by
  intro t
  have hm : t.matched.solutions = f '' (q ⁻¹' (expansion π e (r.left.map q) E m h : Set G)) :=
    assembled_correct q π e θ hθ clip hc E f hf r L D V rows m h hq hr
  exact Script.on_request r t m h uniform hn hf hg hz hm service

end GI.Abelian.Preliminary.Direct
