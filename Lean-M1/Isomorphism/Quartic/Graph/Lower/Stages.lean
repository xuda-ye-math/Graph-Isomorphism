import Isomorphism.Quartic.Graph.Lower.Series

/-!
# Composition of lower chief stages

The controller is a single fixed loop. Induction on the abstract
refinement proves its behavior using just the flat list of endpoints.
At a join the low and high subtrees concatenate their lists exactly.
The same local cost multiplier is used for every recursive call.
-/

namespace GI.Quartic.Table.Lower

open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) {B U : Node j.image}

def descend (T : Prefix B U) (hu : Group.IsSolvable U.group) (D : j.At U) : j.At B :=
  Fixed.Quartic.lower (x := j.image) j.proj j.scope j.t
    ((by decide : 1 ≤ 5).trans j.hd) T hu D

def Short (D : j.At U) := Fixed.Compressed j.t j.g D

theorem short_descend (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (D : j.At U) (hs : j.Short D) : j.Short (j.descend T hu D) :=
  Fixed.Quartic.lower_compact (x := j.image) j.proj j.scope j.t
    ((by decide : 1 ≤ 5).trans j.hd) T hu D j.g hs

def path (p : Fixed.Quartic.Interval j.image U) : j.Path :=
  match p with
  | .empty _ => []
  | .nonempty T => chain T

end Case

structure Stage (deg k : ℕ) {r : Rates} (H : Header r) where
  low : Block
  next : Block
  A : ℕ
  b : ℕ
  run : ∀ (C : Control.Code), C.low = low → C.next = next →
    ∀ (j : Case r) {B U : Node j.image} (h : ChiefStep B.group U.group)
      (hu : Group.IsSolvable U.group), Nat.card U.group ≤ j.t.measure j.R ^ 14 →
    ∀ (xs : j.Path) (D : j.At U) (F : ℕ), A * j.M ^ b ≤ F →
      j.Fits B (visible U :: xs) → j.Short D →
      j.Executes deg k H C F U xs D →
      j.Executes deg k H C F B (visible U :: xs) (j.descend (.one h) hu D)

namespace Stage

variable {deg k : ℕ} {r : Rates} {H : Header r} (P : Stage deg k H) (V : UpperBlock deg k H)

def code : Control.Code := ⟨P.low, V.code, P.next⟩

variable (j : Case r) {B U : Node j.image} {F : ℕ}

theorem series_run (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (hs : Nat.card U.group ≤ j.t.measure j.R ^ 14)
    (xs : j.Path) (D : j.At U) (cost : P.A * j.M ^ P.b ≤ F)
    (fit : j.Fits B (chain T ++ xs)) (short : j.Short D)
    (tail : j.Executes deg k H (P.code V) F U xs D) :
    j.Executes deg k H (P.code V) F B (chain T ++ xs) (j.descend T hu D) := by
  induction T generalizing xs with
  | one h => exact P.run (P.code V) rfl rfl j h hu hs xs D F cost fit short tail
  | @join B W U low high il ih =>
    have hw : Group.IsSolvable W.group :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le)
    rw [chain, List.append_assoc] at fit ⊢
    have rest : j.Fits W (chain high ++ xs) := by
      have advance {B W : Node j.image} (T : Prefix B W) (ys : j.Path) :
          j.Fits B (chain T ++ ys) → j.Fits W ys := by
        clear * - T
        induction T generalizing ys with
        | one _ => exact fun h => h.tail
        | join _ _ hl hh =>
          rw [chain, List.append_assoc]
          exact fun h => hh _ (hl _ h)
      exact advance low _ fit
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact il hw ((Subgroup.card_le_of_le high.strict.le).trans hs) _ (j.descend high hu D)
      fit (j.short_descend high hu D short) (ih hu hs xs D rest short tail)
      ρ hb c hn hm hc s ready next

theorem interval (z : Radical.Done j.image (Fixed.Quartic.exponent j.d))
    (p : Fixed.Quartic.Interval j.image z.base)
    (hs : Nat.card z.base.group ≤ j.t.measure j.R ^ 14) (cost : P.A * j.M ^ P.b ≤ F)
    (fit : j.Fits (Node.bot j.image) (j.path p))
    (top : j.Executes deg k H (P.code V) F z.base []
      (Fixed.Quartic.upper (x := j.image) j.proj j.scope (Fixed.Quartic.baseRates r j.d)
        j.t j.hd z)) :
    j.Executes deg k H (P.code V) F (Node.bot j.image) (j.path p)
      (Fixed.Quartic.assemble (x := j.image) j.proj j.scope (Fixed.Quartic.baseRates r j.d)
        j.t j.hd z p) := by
  cases p with
  | empty h =>
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact top ρ ((Subgroup.comap_mono h).trans hb) c hn hm hc s ready next
  | nonempty T =>
    change j.Fits _ (chain T) at fit
    let D : j.At z.base := Fixed.Quartic.upper (x := j.image) j.proj j.scope
      (Fixed.Quartic.baseRates r j.d) j.t j.hd z
    have short : j.Short D := Fixed.Quartic.upper_compact (x := j.image) j.proj j.scope
      (Fixed.Quartic.baseRates r j.d) j.t j.hd z j.g
    have run : j.Executes deg k H (P.code V) F (Node.bot j.image) (chain T ++ [])
        (j.descend T z.solvable D) :=
      P.series_run V j T z.solvable hs [] D cost
        (by rw [List.append_nil]; exact fit) short top
    rw [List.append_nil] at run
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact run ρ hb c hn hm hc s ready next

end Stage

end GI.Quartic.Table.Lower
