import Isomorphism.Quartic.Graph.Lower.Physical
import GIMachine.First.Stage.Price

/-!
# The prepared table from a single chief stage and the upper solver

The polynomial covers the exact recorded series, the entry conversion,
every nested call, every stack return and final removal of the loop tag.
The program for all these steps is independent of the runtime degree.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.Stage

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables GI.Tables.Fixed

variable {deg k : ℕ} {r : Rates} (P : Stage deg k (Layers.Quartic.headerSpec r))
    (V : UpperBlock deg k (Layers.Quartic.headerSpec r))

def width (deg : ℕ) (r : Rates) (N : ℕ) :=
  N + (N + First.Quartic.Launch.coefficient deg r * N ^ First.Quartic.Launch.exponent deg r) + 2

def work (r : Rates) (N : ℕ) := (Fixed.Quartic.priceScale r).eval N (16 + N)

def limit (N : ℕ) :=
  let m := width deg r N
  1 + (Case.entry r).A * m ^ (Case.entry r).b +
    ((P.A * m ^ P.b + (15 + V.A * N ^ V.b)) * (work r N + 1) + 14)

theorem limit_poly : Poly (P.limit V) := by
  have hm : Poly (width deg r) :=
    (Poly.input.add (Poly.input.add ((Poly.const _).mul
      (First.Stage.power Poly.input _)))).add (Poly.const _)
  have hw : Poly (work r) := (First.Stage.power Poly.input _).mul
    (First.Stage.power ((Poly.const _).add Poly.input) _)
  have hf := ((Poly.const P.A).mul (First.Stage.power hm P.b)).add
    ((Poly.const 15).add ((Poly.const V.A).mul (First.Stage.power Poly.input V.b)))
  exact ((Poly.const _).add ((Poly.const _).mul (First.Stage.power hm _))).add
    ((hf.mul (hw.add (Poly.const _))).add (Poly.const _))

theorem limit_bound : ∃ A b : ℕ, ∀ n, 0 < n → P.limit V n ≤ A * n ^ b := by
  obtain ⟨a,b,h⟩ := P.limit_poly V
  refine ⟨a * 2 ^ b, b, fun n hn => (h n).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem width_bound (j : Case r) (s : State) (hs : (localPort (deg + 13)).prepared j.d s)
    (ht : s.reg (30 + deg) = Orbits.bits j.w j.h j.hf) : j.M ≤ width deg r j.N := by
  have run := Layers.Quartic.prepare_set j.hd j.x deg r s hs ht
  have h := Driver.register_length run 0
  rw [State.set_here, State.set_here] at h
  have hh : (adjustOutput j.x).length ≤ j.N := by unfold Case.N Layers.Quartic.reserve; omega
  exact Nat.add_le_add_right (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hh _)) _) _

theorem fee_bound (j : Case r) (hm : j.M ≤ width deg r j.N)
    (hd : j.D.localCost j.g ≤ work r j.N) : P.fee V j ≤ P.limit V j.N := by
  have hi : j.initial.length + 1 ≤ width deg r j.N :=
    le_trans (show _ ≤ j.M by unfold Case.M; omega) hm
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hi _)) _) (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) _)
      (Nat.add_le_add_right hd _)) _)

theorem certified : ∃ B : PreparedBlock deg k r, B.code = P.program V := by
  obtain ⟨A,b,bound⟩ := P.limit_bound V
  refine ⟨⟨P.program V, A, b, ?_⟩, rfl⟩
  intro d hd w h hf f hv x hx s hs ht hw
  let j := Case.fromPort hd w h hf f hv x hx
  have scale : requestScale j.d ≤ j.N := by unfold Case.N Layers.Quartic.reserve; omega
  have price : j.D.localCost j.g ≤ work r j.N := by
    apply le_trans (Case.local_cost hd w h hf f hv x hx).le
    exact (visit_within r hd x f hx.2).1.trans
      ((Fixed.Quartic.priceScale r).monotone scale j.bound)
  exact (P.physical V hd w h hf f hv x hx s hs ht hw).mono
    ((P.fee_bound V j (width_bound j s hs ht) price).trans (bound _ j.nonzero))

def prepared : PreparedBlock deg k r := (P.certified V).choose

theorem prepared_code : (P.prepared V).code = P.program V := (P.certified V).choose_spec

end GI.Quartic.Table.Lower.Stage
