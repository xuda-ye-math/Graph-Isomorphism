import Isomorphism.Quartic.Graph.Lower.Upper
import GIMachine.First.Quartic.Lower.Control

/-!
# Calls of the lower series

A row call retains its adjusted input, the visible chief endpoints still
to be traversed, and the upper solver's constant header. Its own row
packet can change at each step. The original graph packet and saved
alignment survive on the same registers throughout the calculation.
-/

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

structure Case (r : Rates) where
  d : ℕ
  hd : 5 ≤ d
  w : Graph.Payload
  h : GammaHat d w.baseGroup
  hf : w.FaithfulFirst
  x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10
  hx : x.Valid
  g : Primitive.Affine.Replies w h hf (Fixed.Quartic.innerRates r d)
  valid : ∀ q : (Fixed.Quartic.innerRates r d).Request (base w h hf) (w.firstTable h hf),
    q.val.Good w.p (g q)

namespace Case

variable {r : Rates} (j : Case r)

abbrev R := j.w.firstBase j.h j.hf
abbrev t := j.w.firstTable j.h j.hf
abbrev extended := base j.w j.h j.hf
abbrev image := (task j.x).image
abbrev proj := (task j.x).projection
abbrev scope := Power.scope j.x.scope j.t 13
abbrev prepared := Fixed.Quartic.prepare r j.image
abbrev z := j.prepared.z
abbrev N := Layers.Quartic.reserve j.x
abbrev size := j.t.measure j.extended
abbrev Inner := Fixed.Quartic.innerRates r j.d
abbrev At (B : Node j.image) := Prefix.At (x := j.image) j.proj j.extended j.Inner j.t B
abbrev Grid (n : ℕ) := Cells j.x.acting n
abbrev Action (n : ℕ) := RightAction j.x.acting (Fin n)
abbrev Gate (B : Node j.image) {n : ℕ} (ρ : j.Action n) :=
  B.group.comap j.proj.project ≤ ρ.toPerm.ker
abbrev answer := AdjustedBlock.answer j.x
abbrev port (k : ℕ) := Primitive.Affine.port k j.w j.h j.hf j.g
abbrev Path := List (List (Equiv.Perm (Fin j.image.b)))
abbrev High : j.At j.z.base :=
  Fixed.Quartic.upper (x := j.image) j.proj j.scope (Fixed.Quartic.baseRates r j.d)
    j.t j.hd j.z

def Ready (deg : ℕ) (s : State) : Prop :=
  (localPort (deg + 14)).prepared j.d s ∧
    s.reg (30 + deg) = Orbits.bits j.w j.h j.hf ∧
    s.reg (42 + deg) = (adjustInput j.x).reverse

theorem nonzero : 0 < j.N := by unfold N Layers.Quartic.reserve; omega

theorem rows : j.image.b ≤ j.t.measure j.R := (task j.x).rows

theorem small : Nat.card j.z.base.group ≤ j.t.measure j.R ^ 14 :=
  j.z.toState.small_uniform.trans (Nat.pow_le_pow_left j.rows 14)

theorem enlarged : j.t.measure j.R ^ 14 ≤ j.size := Power.enlarged j.R j.t 13

theorem bound : j.t.measure j.R ≤ 16 + j.N := by
  unfold N Layers.Quartic.reserve Tables.Input.measure R t
  omega

variable {j} {deg : ℕ} {s : State}

theorem Ready.start (hs : (localPort (deg + 13)).prepared j.d s)
    (ht : s.reg (30 + deg) = Orbits.bits j.w j.h j.hf)
    (hw : s.reg (42 + deg) = (adjustInput j.x).reverse) :
    j.Ready deg s ∧ s.reg (Control.stack deg) = [] :=
  ⟨⟨⟨fun i hi => hs.1 i (by omega), hs.2⟩, ht, hw⟩,
    hs.1 _ (.inr (by unfold Control.stack; omega))⟩

theorem Ready.bank (hs : j.Ready deg s) (xs : Bits) :
    j.Ready deg (Control.bank deg s xs) := by
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_, ?_⟩
  · rw [Control.bank, State.set_other _ (show i ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.1.1 i hi
  · change (Control.bank deg s xs).reg 26 = _
    rw [Control.bank, State.set_other _ (show 26 ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.1.2
  · rw [Control.bank, State.set_other _
      (show 30 + deg ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.2.1
  rw [Control.bank, State.set_other _
    (show 42 + deg ≠ Control.stack deg by unfold Control.stack; omega)]
  exact hs.2.2

end Case

end GI.Quartic.Table.Lower
