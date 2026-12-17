import Isomorphism.First.Quartic.Projection.Inflation.Linear.Flow
import GIMachine.First.Layout

/-!
# Calling a charged single-word program inside a formula

The two live fields occupy consecutive temporary registers. A register
permutation places the degree in the program's usual port and isolates
its scratch registers. The visible capacity pays for the call.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build.Port

open GI.RAM GI.RAM.Formula GI.RAM.QuarticProjection
open GI.RAM.QuarticProjection.Inflation.Linear

def names (b : ℕ) : Equiv.Perm ℕ :=
  (First.Layout.names b (b+2)).trans (Equiv.swap (b+57) (b+1))

theorem zero (b : ℕ) : names b 0 = b := by
  change Equiv.swap (b+57) (b+1) (First.Layout.names b (b+2) 0) = _
  rw [First.Layout.zero,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem degree (b : ℕ) : names b 26 = b+1 := by
  change Equiv.swap (b+57) (b+1) (First.Layout.names b (b+2) 26) = _
  rw [First.Layout.small (by omega) (by decide) (by decide),
    show 26+(b+2+29) = b+57 by omega,Equiv.swap_apply_left]

theorem scratch (b i : ℕ) (h : (1 ≤ i ∧ i ≤ 25) ∨ 33+(b+32) ≤ i) :
    b+2 ≤ names b i := by
  change b+2 ≤ Equiv.swap (b+57) (b+1) (First.Layout.names b (b+2) i)
  rcases h with h | h
  · rw [First.Layout.small (by omega) (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega
  · rw [First.Layout.large (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega

theorem invoke {b d : ℕ} {p : Program} {u v : Bits} {n : ℕ}
    (run : ∀ s : State, s.reg 26 = Codec.nat.put d → Clean (b+32) s →
      RunsTo p (s.set 0 u) (s.set 0 v) n)
    (s : State) (free : ∀ i, b ≤ i → s.reg i = []) :
    RunsTo (p.rename (names b)) ((s.set b u).set (b+1) (Codec.nat.put d))
      ((s.set b v).set (b+1) (Codec.nat.put d)) n := by
  let t := s.set (b+1) (Codec.nat.put d)
  have hd : (t.rename (names b).symm).reg 26 = Codec.nat.put d := by
    change t.reg (names b 26) = _
    rw [degree]
    exact State.set_here ..
  have hc : Clean (b+32) (t.rename (names b).symm) := by
    intro i h
    have := scratch b i h
    change (s.set (b+1) _).reg (names b i) = []
    rw [State.set_other _ (by omega : names b i ≠ b+1)]
    exact free _ (by omega)
  have hr := (run _ hd hc).rename (names b)
  rw [First.Layout.push,First.Layout.push,zero] at hr
  rw [State.swap_set _ (by omega : b ≠ b+1),State.swap_set _ (by omega : b ≠ b+1)]
  exact hr

theorem word {α : Type} {Γ : Formula.Context α} {x y : α → Bits} {d c : α → ℕ}
    (f : ∀ k, Flow k d c x y) (hx : Word Γ x) (hd : Num Γ d) (hc : Num Γ c) :
    Word Γ y := by
  suffices h : Word Γ (fun i => (y i).reverse) from
    h.reverse.congr (fun _ => List.reverse_reverse _)
  apply hx.stage₂ hd.put
  intro L
  obtain ⟨_,b,hb,bound⟩ := hc.ones.temp L
  obtain ⟨p,g,hg,run⟩ := f (L.base+32)
  have cost := hg.comp (Poly.input.add hb)
  refine ⟨.seq (.seq (p.rename (names L.base)) (clear (L.base+1))) (transfer L.base L.dst),
    _,((((Poly.const 1).add ((Poly.const 1).add cost)).add
      (((Poly.const 2).mul Poly.input).add (Poly.const 1))).add
      (((Poly.const 5).mul (Poly.input.add cost)).add (Poly.const 1))),?_⟩
  intro s i t a hu he
  have hh := (bound s i t a).2
  rw [ones_length] at hh
  have call := invoke (run i (t+b t) (by omega) (by omega)) s a.free
  have done := call.seq (clear_exec _ _ _ (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ ((a.next (y i)).free (L.base+1) (Nat.le_refl (L.base+1)))] at done
  have len := Driver.register_length call L.base
  rw [State.set_other _ (by omega : L.base ≠ L.base+1),
    State.set_other _ (by omega : L.base ≠ L.base+1),State.set_here,State.set_here] at len
  have move := transfer_exec (s.set L.base (y i)) L.output.ne' _ (State.set_here ..)
  rw [State.set_set,s.set_eq (a.free _ le_rfl),State.set_other _ L.output.ne] at move
  exact (done.seq move.within).mono (by omega)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build.Port
