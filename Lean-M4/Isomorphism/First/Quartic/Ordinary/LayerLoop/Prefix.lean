import GIMachine.First.Cap.Log
import GITheory.Bound.Enumeration.Scale
import Isomorphism.First.Quartic.Ordinary.LayerLoop.Wide
import GIMachine.First.Cap.Program
import GIMachine.First.Restrict.Suffix

/-!
# One-time physical construction of the enumeration scale

The startup program computes the degree times the binary ceiling logarithm of d + 2 from register 26.
The unary doubling routine then prepends the scale to the source.
Every later replay sees this same enlarged source, including when an
identical question occurs more than once.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

def padded (x : Source) : Source := {x with v := Codec.nat.put (GI.Enumeration.workScale x.d) ++ x.v}

def paddedOk (ok : Source → Prop) (y : Source) := ∃ x, ok x ∧ y = padded x

theorem NextWide.next {ok : Source → Prop} (h : NextWide ok) : Next (paddedOk ok) := by
  intro α Γ y pre rem hy hs hd hf hv ht
  unfold paddedOk at hy
  choose x hx he using hy
  have heq : y = fun i => padded (x i) := funext he
  subst y
  have hw : Num Γ (fun i => GI.Enumeration.workScale (x i).d) :=
    hv.headField.congr fun _ => field_zero _ _
  have hu : Word Γ (fun i => (x i).v) :=
    (hv.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _
  exact h (x := x) pre rem hx hs hd hf hw hu ht

private def degrees : Formula.Context ℕ := ⟨Unit,fun _ d => Codec.nat.put d⟩

private theorem exponentWord : Word degrees (fun d => Codec.nat.put (GI.Enumeration.degreeExponent d)) := by
  have hd : Word degrees (fun d => Codec.nat.put d) := Word.input degrees ()
  have hn : Num degrees (fun d => d) := hd.headField.congr fun d => by
    simpa only [List.append_nil] using field_zero d []
  exact (hn.mul (First.Cap.log_num (hn.add (Num.const _ 2)))).put

theorem prepend (m : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : Source) (s : State),
      Ports (8+m) s → s.reg 26 = Codec.nat.put x.d →
      RunsTo p (s.set 0 x.v) (s.set 0 x.padded.v) (A * x.wideSize ^ b) := by
  obtain ⟨p,A,b,run⟩ := exponentWord.compile (fun _ => 26) 0 (34+m)
    (fun _ => by omega) (by omega) (fun _ => by decide)
  refine ⟨.seq p First.Cap.power,A+33,max b 2,?_⟩
  intro x s hs hd
  have a := run (s.set 0 x.v) x.d (x.d+1) (fun _ => hd)
    (fun _ => (Codec.nat_length x.d).le)
    (fun i hi => by rw [State.set_other _ (by omega : i ≠ 0)]; exact hs.2 i (by omega))
  rw [State.set_set,State.set_here] at a
  have b' := First.Cap.power_run (GI.Enumeration.degreeExponent x.d) x.v (s.set 0 (Codec.nat.put (GI.Enumeration.degreeExponent x.d) ++ x.v))
    (State.set_here ..) (hs.1 2 (by decide)) (hs.1 3 (by decide)) (hs.1 4 (by decide))
  rw [State.set_set] at b'
  apply (a.seq b').mono
  have hw : 0 < x.wideSize := by unfold wideSize; omega
  have h₁ := First.Cap.scale (A := A) (show x.d+1+1 ≤ x.wideSize by unfold wideSize; omega)
    hw (le_max_left b 2)
  have h₂ := First.Cap.scale (A := 32)
    (show 2^(GI.Enumeration.degreeExponent x.d)+1 ≤ x.wideSize by unfold wideSize GI.Enumeration.workScale; omega) hw (le_max_right b 2)
  have h₃ : 0 < x.wideSize ^ (max b 2) := Nat.pow_pos hw
  rw [Nat.add_mul]
  omega

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
