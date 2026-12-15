import Isomorphism.First.Quartic.Radical.Call
import GIMachine.First.Quartic.Radical.Ambient

/-!
# Physical cost of a transitive call

Pass an extra framed copy of the ambient packet to the evaluator.
The cost is uniform in the row domain. Every recursive request keeps
its numerical input and output when the additional promise about the
auxiliary action is dropped.
-/

noncomputable section

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable (r : Rates)

def limit (N : ℕ) :=
  let b := Upper.cap N
  (b + b * b + 1 + capacity N) + (2 * b + 1 + Upper.inputCap (Layers.Quartic.headerSpec r) N)

theorem limit_poly : Poly (limit r) := by
  have t := Upper.cap_poly
  exact (((t.add (t.mul t)).add (Poly.const 1)).add capacity_poly).add
    ((((Poly.const 2).mul t).add (Poly.const 1)).add (Upper.input_poly _))

namespace Call

variable {r} (v : Call r)

theorem controlled :
    v.B.N ≤ limit r v.j.N ∧ v.original.length ≤ limit r v.j.N ∧
    v.input.length ≤ limit r v.j.N ∧ v.paired.length ≤ limit r v.j.N := by
  have hi : v.input.length ≤ Upper.inputCap (Layers.Quartic.headerSpec r) v.j.N :=
    Upper.input _ v.j v.τ v.c v.rows v.small
  have hb : v.original.length + 2 + v.j.d ≤ Upper.cap v.j.N := Upper.bits v.j
  have hp := Upper.degree v.j
  have hd : v.j.d ≤ Upper.cap v.j.N := by omega
  have hm := Nat.mul_le_mul hd (show v.j.w.p ≤ Upper.cap v.j.N by omega)
  have ha := allowance_le v.j
  have he : v.B.N = v.j.d + v.j.d * v.j.w.p + 1 + allowance v.j := rfl
  rw [he,paired,First.Labels.pair_length,limit]
  dsimp only
  omega

private theorem weaken {I : Type} {P Q : I → State → State → Prop} {a : Block}
    {s t : State} {n : ℕ} {l : List I}
    (hp : ∀ i s t, P i s t → Q i s t)
    (h : LocalRun P a s t l n) : LocalRun Q a s t l n := by
  have hr := Primitive.relabel id hp h
  rwa [List.map_id] at hr

theorem relay {k : ℕ} {a : Block} {s t : State} {n : ℕ}
    (h : LocalRun (Active.port k v.B.W v.B.f) a s t v.log n) :
    LocalRun (v.j.port k) a s t v.log n := by
  refine weaken (I := v.B.Request) (Q := v.j.port k) ?_ h
  intro q u y hq
  exact ⟨hq.2.1,hq.2.2⟩

end Call

end GI.Quartic.Table.Transitive
