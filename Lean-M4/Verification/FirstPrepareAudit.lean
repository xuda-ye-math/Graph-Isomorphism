import Isomorphism.First.Caller.Parent.Prepare

/-!
# Exact interface for the automatic layer prefix

All values of k are allowed. The only external code here is the row
selector. The generator projection and reconstruction are both fixed.
-/

namespace GI.Verification.FirstPrepareAudit

open GI.RAM GI.Tables GI.RAM.First.Parent GI.Graph.FirstPlans.Frame.Layers

theorem run (L : Choice) {G : Type} [Group G] {n d s : ℕ} (R : Faithful.Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Cells G n) (hn : 2 ≤ n)
    (k : ℕ) (u : State) (lo : First.low u) (hi : First.high k u) :
    let p := Least.layer ρ R.gens R.generated hn
    RunsTo (.seq (L.select projection k) (parent.program k))
      (u.set 0 (packet R ρ c).encode)
      (u.set 0 (header R (Least.action ρ R.gens R.generated hn) ++
        (legend p ++ (packet R ρ c).encode)))
      ((prepare L).A k * ((packet R ρ c).encode.length+2)^
        (max (max projection.b L.b) (max 2 (2*parent.b)))) :=
  (prepare L).run k R ρ c hn u lo hi

#print axioms rows_word
#print axioms rows_eq
#print axioms preserve_run
#print axioms Choice.select_run
#print axioms Choice.price
#print axioms prepare
#print axioms run

end GI.Verification.FirstPrepareAudit
