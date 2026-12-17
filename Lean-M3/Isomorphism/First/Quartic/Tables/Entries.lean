import Isomorphism.First.Quartic.Tables.Sizes
import Isomorphism.First.Quartic.Tables.Impose
import GIMachine.First.Quartic.Tables.Queue

/-!
# Exact words at the orbit boundaries

The queue uses a roster built from the faithful table. It has exactly
the same numbering as the one used by the induced-action solver. The
initial stack and all returned answers are already in the numbering
expected by the ordinary intersection loop.
-/

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine.Upper GI.Tables
open GI.Tables.Fixed.Quartic

variable {r : Rates} (H : Header r) (j : Lower.Case r)
    {n : ℕ} (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)

def batch : First.Quartic.Tables.Batch where
  header := H.word j.hd j.x
  table := packet j.x.scope.base ρ c
  slice := Slice.ofCells j.x.scope.base ρ c
  source _ := rfl
  center _ := rfl

theorem initial :
    (batch H j ρ c).initial = Driver.frame (First.Listed.wire j.scope.base
      (Tables.Orbit.start j.scope.base)) := by
  apply congrArg Driver.frame
  apply seed_eq j.scope.base
  rw [columns,List.map_map]
  rfl

abbrev roster (i : Fin n) := Label.Orbit.roster j.scope ρ i
abbrev cells (i : Fin n) := Label.Orbit.cells j.scope ρ c i

theorem visit (i : Fin n) :
    (batch H j ρ c).visit i =
      H.input j.hd j.x (roster j ρ i).action (cells j ρ c i) := by
  exact congrArg (First.Labels.pair (H.word j.hd j.x)) (Slice.output_eq j.x.scope.base ρ c i)

abbrev call := Label.Orbit.one j.scope (Fixed.Quartic.baseRates r j.d) j.t (by have := j.hd; omega)
  ρ (Labels.rows j.hd j.z) (Labels.policy j.hd j.z j.proj)
    ((Labels.kernel j.hd j.z j.proj).le.trans hb) c

abbrev collect := Collect.fill none (call j ρ hb c) (List.finRange n)

def values := List.ofFn ((collect j ρ hb c).run j.g)

def output (i : Fin n) := j.answer ((call j ρ hb c i).run j.g)

theorem stack :
    frames (output j ρ hb c) (List.finRange n).reverse ++ (batch H j ρ c).initial =
      frames (First.Listed.wire j.scope.base) (values j ρ hb c).reverse ++
        Driver.frame (First.Listed.wire j.scope.base (Tables.Orbit.start j.scope.base)) := by
  rw [initial,values,List.ofFn_eq_map,← List.map_reverse,frames,frames,List.flatMap_map]
  have ev : (collect j ρ hb c).run j.g = fun i => (call j ρ hb c i).run j.g :=
    funext fun i => Collect.at_index _ _ _ _ (List.mem_finRange i)
  rw [ev]
  rfl

theorem compact : ∀ z ∈ values j ρ hb c, Compact j.w.p z :=
  Label.Orbit.all_compact j.scope (Fixed.Quartic.baseRates r j.d) j.t
    ((by decide : 1 ≤ 5).trans j.hd) ρ (Labels.rows j.hd j.z) (Labels.policy j.hd j.z j.proj)
    ((Labels.kernel j.hd j.z j.proj).le.trans hb) c j.g

theorem output_length (i : Fin n) : (output j ρ hb c i).length ≤ (cap j.N)^7 := by
  have hc : Compact j.w.p ((call j ρ hb c i).run j.g) :=
    compact j ρ hb c _ (List.mem_ofFn.mpr ⟨i,Collect.at_index _ _ _ _ (List.mem_finRange i)⟩)
  exact Primitive.display_length j.scope.base _ hc (degree j)
    ((by decide : 2 ≤ 16).trans ((j.t.min_measure j.R).trans (original j)))

end GI.Quartic.Table.Upper
