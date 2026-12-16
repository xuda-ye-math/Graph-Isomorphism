import Isomorphism.First.Quartic.Impose.Engine

/-!
# A concrete implementation of the lower conjunction grid

The first program compiles the lists of projected conditions into a
nested stack. The loop invokes only the ordinary pair service. The
last program restores the row counts of the resulting grid.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Quartic.Impose GI.RAM.Formula GI.Tables

variable {deg k : ℕ}

def total (r : Rates) (hk : deg+25 ≤ k) (A a B b N : ℕ) :=
  1 + A*(initialSize (quota r N)+1)^a +
    (1 + loopCost r hk N + B*(finalSize (quota r N)+1)^b)

theorem total_poly (r : Rates) (hk : deg+25 ≤ k) (A a B b : ℕ) :
    Poly (total r hk A a B b) := by
  have hp := (initial_poly.comp (quota_poly r)).add (Poly.const 1)
  have hq := (final_poly.comp (quota_poly r)).add (Poly.const 1)
  have start := (Poly.const 1).add ((Poly.const A).mul (First.Stage.power hp a))
  have loop := (Poly.const 1).add (loop_poly hk r)
  exact start.add (loop.add ((Poly.const B).mul (First.Stage.power hq b)))

theorem available (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) :
    Nonempty (ImposeBlock deg k r) := by
  obtain ⟨P,A,a,start⟩ := Request.transform.program
  obtain ⟨Q,B,b,finish⟩ := Sheet.transform.program
  obtain ⟨C,c,price⟩ := total_poly r hk A a B b
  let code := Block.seq (.basic (P (deg+15))) (.seq (loopCode r hk) (.basic (Q (deg+15))))
  refine ⟨code,C*2^c,c,?_⟩
  intro j m cs _ hn hl hc D s hs ht _
  have hh : First.high (deg+15) s := fun i hi => hs.1 i (.inr hi)
  have pre := start _ (request j cs) s hh
  have post := finish _ (sheet j (D.run j.g)) s hh
  have main := engine hk j cs hn hl hc s hs ht
  have run := LocalRun.after pre (main.1.before post)
  rw [request_input,sheet_output] at run
  refine run.mono (le_trans ?_ ((price j.N).trans ?_))
  · unfold total
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left A
        (Nat.pow_le_pow_left (Nat.add_le_add_right (input_bound j cs hn hl hc) _) _)) 1)
      (Nat.add_le_add_left (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_left (Nat.add_le_add_right main.2 _) _)) _)
  · rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := j.nonzero; omega) _)

def build (deg k : ℕ) (r : Rates) (hk : deg+25 ≤ k) : ImposeBlock deg k r :=
  Classical.choice (available deg k r hk)

end GI.Quartic.Table.Lower.ImposeBlock
