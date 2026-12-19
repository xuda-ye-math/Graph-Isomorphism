import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
import Isomorphism.First.Quartic.Ordinary.LayerBuild.Port
import Isomorphism.Enumeration.Affine.Descent.Result

/-!
# Small modules use the verified affine descent program

A single call receives the square of the original size, which pays
for all homogeneous generators after restriction. The program's work
capacity is computed from the unary field in the unchanged header.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


variable {k : ℕ} (D : ∀ d, Procedures d k)

def SmallRequest.root (z : SmallRequest k) : Descent.Root k where
  d := z.r.d
  hd := z.r.hd
  N := z.r.s^2
  p := z.r.p
  P := z.r.P
  M := z.r.M
  m := Fintype.card z.r.P
  u := cover z.r.M
  view := view z.r.M z.r.ordered
  x := z.r.x
  h := Frame.Envelope.initial (z.r.h.fits z.small)
  initial := z.r.h.fits z.small

theorem smallProgram (hs : Descent.EnumerationSelects D) (hl : Descent.EnumerationSimple D) :
    SmallProgram (fun d _ => (D d).solver) := by
  intro α Γ f h
  let z := fun i => (f i).root
  obtain ⟨hd,hn,hw,_,hx,_⟩ := Request.read (fun i => (f i).r) h
  have hn' := First.Cap.fixed_power hn 2
  have input : Word Γ (fun i => (z i).input) := hn'.put.append hx.write
  have cost : Num Γ (fun i => (z i).enumerationCap) :=
    First.Cap.fixed_power (hw.mul (First.Cap.fixed_power hn' 26)) (k+5)
  exact Port.word (Descent.root_flow_enumeration D hs hl z) input hd cost

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
