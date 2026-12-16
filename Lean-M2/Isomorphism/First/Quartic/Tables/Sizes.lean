import Isomorphism.First.Quartic.Tables.Single
import Isomorphism.Quartic.Graph.Lower.Frame
import GIMachine.First.Stage.Price

/-!
# Uniform size bounds for the upper sweep

Bound the internally enlarged packet by the original reserve. The
same polynomial covers every new row table used by the traversal,
including tables with no compatible entries.
-/

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables

def cap (N : ℕ) := ((16+N)^210)^4 + 1

theorem cap_poly : Poly cap :=
  (First.Stage.power (First.Stage.power ((Poly.const 16).add Poly.input) 210) 4).add
    (Poly.const 1)

variable {r : Rates} (H : Header r) (j : Lower.Case r) {n : ℕ}

def inputCap (N : ℕ) := 2 * (H.A * N ^ H.b) + 1 + (cap N)^14

theorem input_poly : Poly (inputCap H) :=
  ((((Poly.const 2).mul ((Poly.const H.A).mul (First.Stage.power Poly.input H.b))).add
    (Poly.const 1)).add (First.Stage.power cap_poly 14))

theorem rows (hn : n ≤ j.size ^ 4) : n+1 ≤ cap j.N := by
  have hs := Fixed.Power.size j.R j.t 13
  rw [Fixed.Power.polynomial,Bound.Monomial.eval,pow_zero,one_mul] at hs
  exact Nat.add_le_add_right
    (hn.trans (Nat.pow_le_pow_left (hs.trans (Nat.pow_le_pow_left j.bound _)) 4)) _

theorem original : j.t.measure j.R ≤ cap j.N :=
  j.bound.trans (((Nat.le_self_pow (by decide : (210 : ℕ) ≠ 0) _).trans
    (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)).trans (Nat.le_succ _))

theorem bits : (Orbits.bits j.w j.h j.hf).length + 2 + j.d ≤ cap j.N := by
  have h : (Orbits.bits j.w j.h j.hf).length + 2 + j.d ≤ 16 + j.N := by
    unfold Lower.Case.N Layers.Quartic.reserve Orbits.bits
    omega
  exact h.trans (((Nat.le_self_pow (by decide : (210 : ℕ) ≠ 0) _).trans
    (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)).trans (Nat.le_succ _))

theorem degree : j.w.p + 1 ≤ cap j.N := by
  have h := j.t.header j.R
  have ht := original j
  omega

theorem square : j.w.p ^ 2 ≤ cap j.N := by
  have h := j.t.header j.R
  have h₁ := j.bound
  have hp : j.w.p ≤ 16+j.N := by omega
  exact ((Nat.pow_le_pow_left hp 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 210))).trans
    ((Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _).trans (Nat.le_succ _))

theorem input (ρ : j.Action n) (c : j.Grid n) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (H.input j.hd j.x ρ c).length ≤ inputCap H j.N := by
  have hl : (H.word j.hd j.x).length ≤ H.A * j.N ^ H.b := H.length j.hd j.x j.hx
  have hu := (j.t.min_measure j.R).trans (original j)
  have he : 16 + (packet j.x.scope.base ρ c).encode.length ≤ cap j.N ^ 14 := by
    apply Size.packet _ hu (degree j) (rows j hn)
    · change (columns _ _).length ≤ _
      rw [columns,List.length_map]
      exact j.x.scope.length.trans (square j)
    intro i y a ha
    change ((c i y).map (GeneratorCoset.project _)) = some a at ha
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
    change (z.generators.map _).length ≤ _
    rw [List.length_map]
    exact ((hc i y z hz).trans (square j)).trans (Nat.le_self_pow (by decide) _)
  rw [Header.input,Header.framed,List.length_append,List.length_append,Codec.nat_length,inputCap]
  exact Nat.add_le_add (by omega) ((Nat.le_add_left _ _).trans he)

end GI.Quartic.Table.Upper
