import Isomorphism.Quartic.Graph.Lower.Stages
import Isomorphism.Quartic.Graph.Prepared

/-!
# Executing the prepared series with the original request alphabet

A uniform multiplier pays every loop iteration. The resulting local
bound is linear in the cost of the actual traversal. Reindexing the
questions to the physical port preserves both this cost and the
entire ordered trace.
-/

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) (H : Header r)

def start :=
  j.input H (Node.bot j.image) (j.path j.prepared.path) j.x.action j.x.restricted

def D := Fixed.Quartic.assemble (x := j.image) j.proj j.scope (Fixed.Quartic.baseRates r j.d)
  j.t j.hd j.prepared.z j.prepared.path j.x.action (task j.x).low_eq.le j.x.restricted

theorem D_eq : j.D = Fixed.Quartic.traverse r j.hd j.x j.prepared := rfl

theorem fit_root : j.Fits (Node.bot j.image) (j.path j.prepared.path) := by
  have fit := j.fit_initial
  revert fit
  generalize j.prepared.path = p
  cases p <;> exact id

theorem size_ok : j.x.degree ≤ j.size ^ 4 :=
  ((j.rows.trans (Power.original j.R j.t 13))).trans (Nat.le_self_pow (by decide) _)

end Case

namespace Stage

variable {deg k : ℕ} {r : Rates} {H : Header r} (P : Stage deg k H) (V : UpperBlock deg k H)

def factor (j : Case r) := P.A * j.M ^ P.b + (15 + V.A * j.N ^ V.b)

theorem full (j : Case r) :
    j.Executes deg k H (P.code V) (P.factor V j) (Node.bot j.image)
      (j.path j.prepared.path)
      (Fixed.Quartic.assemble (x := j.image) j.proj j.scope (Fixed.Quartic.baseRates r j.d)
        j.t j.hd j.prepared.z j.prepared.path) := by
  have ht : j.Executes deg k H (P.code V) (P.factor V j) j.z.base [] j.High :=
    j.top V (P.code V) rfl (Nat.le_add_left _ _)
  have small := j.small
  simp only [Case.High, Case.z] at ht
  simp only [Case.z] at small
  intro n ρ hb c hn hm hc s ready _ _ _ next
  exact P.interval V j (F := P.factor V j) j.prepared.z j.prepared.path small
    (Nat.le_add_right _ _) j.fit_root ht ρ hb c hn hm hc s ready next

theorem run_loop (j : Case r) (s : State) (hs : j.Ready deg s)
    (empty : s.reg (Control.stack deg) = []) :
    LocalRun (j.port k) (Control.program deg (P.code V)) (s.set 0 (j.start H))
      (s.set 0 (j.answer (j.D.run j.g)))
      (j.D.requests j.g) (P.factor V j * (j.D.localCost j.g + 1) + 14) := by
  simp only [Case.D, Case.start]
  exact Control.finish empty
    (P.full V j j.x.action (task j.x).low_eq.le j.x.restricted (j.x.p.positive _) j.size_ok
      (j.x.restricted_small j.hx.2) s hs)

end Stage

end GI.Quartic.Table.Lower
