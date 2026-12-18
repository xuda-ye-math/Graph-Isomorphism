import Isomorphism.Quartic.Affine.Short.Provider

/-!
# Audit of the short-domain intersection service

The program computes the canonical tagged result on every ordered
input pair. The cost includes the original input length to allow
arbitrarily redundant generator lists. The domain may be empty.
-/

namespace GI.Verify.QuarticAffineShort

open GI.Faithful GI.FiniteAlgebra.Transport GI.Vector.Affine
open GI.RAM GI.RAM.First GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.Inflation (engine capacity)

theorem program (k i b : ℕ) :
    ∃ (p : Program) (C e : ℕ), ∀ (d N n : ℕ) (s t : GeneratorCoset (Perm n)) (r : State),
      5 ≤ d → 16 ≤ N → n ≤ (Scales.mk (d + Nat.clog 2 N)).P ^ b →
      r.reg 26 = Codec.nat.put d → Clean k r →
      let x := Codec.nat.put n ++ ((Payload.cosetCodec n).put s ++ (Payload.cosetCodec n).put t)
      ∃ z : Option (GeneratorCoset (Perm n)), answers z = s.solutions ∩ t.solutions ∧
        RunsTo p (r.set 0 x) (r.set 0 (Meet.tag z))
          (C * (max (capacity d i N) x.length)^e) := by
  obtain ⟨p,C,e,run⟩ := Descent.intersection_program k i b
  refine ⟨p,C,e,?_⟩
  intro d N n s t r hd hN hn hr hc
  exact ⟨(Short.run s t engine).1,Short.exact _ _ _,run ⟨d,N,hd,hN,n,s,t,hn⟩ r hr hc⟩

universe v

theorem empty {ι : Type v} {d N : ι → ℕ} (i : ℕ)
    (s t : ι → GeneratorCoset (Perm 0)) (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a) :
    Descent.Routine d (fun a => capacity (d a) i (N a))
      (fun a => Codec.nat.put 0 ++ ((Payload.cosetCodec 0).put (s a) ++
        (Payload.cosetCodec 0).put (t a)))
      (fun a => Meet.tag (Short.run (s a) (t a) engine).1) :=
  Descent.short (n := fun _ => 0) i 0 s t hd hN (fun _ => Nat.zero_le _)

#print axioms ShortDomain.swap
#print axioms ShortDomain.swaps
#print axioms ShortDomain.read
#print axioms ShortDomain.shrink
#print axioms ShortDomain.prepare
#print axioms ShortDomain.projected
#print axioms ShortDomain.request
#print axioms ShortDomain.recover
#print axioms ShortDomain.build
#print axioms ShortDomain.price
#print axioms ShortDomain.direct
#print axioms ShortDomain.result
#print axioms ShortDomain.execute
#print axioms ShortDomain.concrete
#print axioms Descent.Intersections.short
#print axioms Descent.intersections
#print axioms Descent.intersection_program
#print axioms Descent.short
#print axioms program
#print axioms empty

end GI.Verify.QuarticAffineShort
