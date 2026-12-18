import Isomorphism.Quartic.Graph.Lower.Frame
import GIReduce.Table.Fixed.Prepare
import GIMachine.First.Stage.Grid

/-!
# Conjunction of the three conditions at every lower cell

One copy of the compressed acting subgroup precedes the entire grid.
The grid uses row-major order, including a unary count for each row.
The answer contains exactly the grid of projected compact cosets.
-/

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Stage GI.RAM.First.Sweep GI.Tables

namespace ImposeBlock

variable {r : Rates} (j : Case r) {m : ℕ}

def entry (l : List (Answer j.x.acting)) :=
  (Faithful.Payload.cosetCodec j.w.p).option.list.put
    (l.map fun z => z.map (GeneratorCoset.project j.x.scope.base.action))

def input (cs : Fin m → Fin m → List (Answer j.x.acting)) :=
  Codec.nat.put j.w.p ++ (j.answer (Orbit.start j.scope.base) ++
    (Codec.nat.put m ++ gridBits (fun a b => entry j (cs a b))))

def output (c : j.Grid m) :=
  gridBits (fun a b => j.answer (c a b))

def call (cs : Fin m → Fin m → List (Answer j.x.acting)) :=
  Fixed.matrix fun i k =>
    j.scope.impose j.Inner j.t ((by decide : 1 ≤ 5).trans j.hd) (cs i k)

end ImposeBlock

structure ImposeBlock (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ (j : Case r) {m : ℕ} (cs : Fin m → Fin m → List (Answer j.x.acting)),
    1 ≤ m → m ≤ j.size ^ 4 → (∀ i u, (cs i u).length = 3) →
    (∀ i u, ∀ z ∈ cs i u, Compact j.w.p z) →
    let D := ImposeBlock.call j cs
    ∀ s, (localPort (deg + 15)).prepared j.d s →
      s.reg (30 + deg) = Orbits.bits j.w j.h j.hf →
      s.reg (42 + deg) = (adjustInput j.x).reverse →
      LocalRun (j.port k) code (s.set 0 (ImposeBlock.input j cs))
        (s.set 0 (ImposeBlock.output j (D.run j.g))) (D.requests j.g) (A * j.N ^ b)

end GI.Quartic.Table.Lower
