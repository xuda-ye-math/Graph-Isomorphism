import Isomorphism.Quartic.Graph.Lower.Frame

/-!
# One control loop for a recorded chief series

The lower endpoint and all remaining upper endpoints are one counted
list. Removing its first element offers the next layer to a recursive
call. At the last endpoint the tag sends the packet straight to the
upper solver. The empty interval therefore needs no special machine.
-/

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) (H : Header r)

abbrev initial := Layers.Quartic.prepared j.x r
abbrev M := j.N + j.initial.length + 2

def endpoints (B : Node j.image) (xs : j.Path) :=
  (Codec.permutation j.image.b).list.list.put (visible B :: xs)

def Fits (B : Node j.image) (xs : j.Path) :=
  (j.endpoints B xs).length ≤ j.initial.length + 2

variable {j} {B U : Node j.image} {xs : j.Path}

theorem Fits.tail (h : j.Fits B (visible U :: xs)) : j.Fits U xs := by
  simp only [Fits, endpoints, Codec.list, List.length_cons, List.length_append,
    Codec.nat_length, List.flatMap_cons] at h ⊢
  omega

variable (j) (B : Node j.image) (xs : j.Path) {n : ℕ} (ρ : j.Action n) (c : j.Grid n)

def layer :=
  H.framed j.hd j.x ++ (Codec.nat.put j.N ++ (Codec.nat.put j.image.b ++
    (j.endpoints B xs ++ (Driver.frame (adjustOutput j.x) ++ (packet j.x.scope.base ρ c).encode))))

def input := match xs with
  | [] => Control.upper (H.input j.hd j.x ρ c)
  | y :: ys => Control.lower (j.layer H B (y :: ys) ρ c)

variable {j B xs} {deg k : ℕ}

def Executes (deg k : ℕ) (H : Header r) (C : Control.Code) (F : ℕ)
    (j : Case r) (B : Node j.image) (xs : j.Path) (D : j.At B) : Prop :=
  ∀ {n : ℕ} (ρ : j.Action n) (hb : j.Gate B ρ) (c : j.Grid n),
    1 ≤ n → n ≤ j.size ^ 4 → SmallCells j.w.p c →
    ∀ s, j.Ready deg s →
      Control.Moves deg C (j.port k) (s.set 0 (j.input H B xs ρ c))
        (s.set 0 (Control.back (j.answer ((D ρ hb c).run j.g)))) ((D ρ hb c).requests j.g)
        (F * ((D ρ hb c).localCost j.g + 1))

variable {H}

private theorem upper_entry {Q : Type} {P : Q → State → State → Prop}
    {s : State} {qs : List Q} {a f : ℕ} {w z : Bits} {b : Block} {C : Control.Code}
    (high : C.high = b) (fee : 15 + a ≤ f) (m : ℕ)
    (run : First.Sweep.LocalRun P b (s.set 0 w) (s.set 0 z) qs a) :
    Control.Moves deg C P (s.set 0 (Control.upper w))
      (s.set 0 (Control.back z)) qs (f * (m + 1)) := by
  subst b
  intro _ _ _ next
  exact First.Listed.Segment.mono
    (Control.upper_run (deg := deg) (c := C) w z run)
    (fee.trans (Nat.le_mul_of_pos_right f (Nat.succ_pos m))) next

theorem top (j : Case r) (U : UpperBlock deg k H) (C : Control.Code) (high : C.high = U.code)
    {F : ℕ} (cost : 15 + U.A * j.N ^ U.b ≤ F) :
    j.Executes deg k H C F j.z.base [] j.High := by
  simp only [Executes, input, High, z, prepared, image, Gate, proj, scope, t, answer, port,
    Action, Grid]
  intro n ρ hb c hn hm hc s hs _ _ _ next
  exact upper_entry (deg := deg) (P := j.port k) high cost _
    (U.run j.d j.hd j.w j.h j.hf j.g j.valid j.x j.hx ρ hb c hn hm hc s hs.1 hs.2.1 hs.2.2) next

theorem fit_initial (j : Case r) :
    j.Fits (Node.bot j.image)
      (match j.prepared.path with
       | .empty _ => []
       | .nonempty p => chain p) := by
  have h : (First.Quartic.series j.prepared.path).length ≤ j.initial.length := by
    simp only [initial, Layers.Quartic.prepared, First.Quartic.description,
      List.length_append, prepared, image]
    omega
  unfold Fits endpoints
  generalize j.prepared.path = p at h ⊢
  cases p with
  | empty _ =>
    change 3 ≤ _
    change 1 ≤ _ at h
    omega
  | nonempty p =>
    simp only [First.Quartic.series, series, Codec.list, List.length_append, Codec.nat_length,
      List.flatMap_cons, List.length_cons, visible, Node.bot, List.map_nil, List.flatMap_nil,
      List.length_nil] at h ⊢
    omega

end Case

end GI.Quartic.Table.Lower
