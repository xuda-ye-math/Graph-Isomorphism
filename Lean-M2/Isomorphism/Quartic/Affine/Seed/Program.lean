import Isomorphism.Quartic.Affine.Seed.Result
import Isomorphism.Quartic.Affine.Nonprincipal.Result
import GIMachine.Quartic.Affine.Descent.Bounds

/-!
# A single program for the nonprincipal branch

This uses the actual ordered projected fibers. The polynomial and
the program are uniform over the prime, permutation cover, ambient
dimension, section and input parameter.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open GI.Vector.Affine GI.Quartic.Inflation Nonprincipal
open GI.RAM.QuarticProjection (Clean)

variable {b : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d b)

theorem nonprincipal (i : ℕ) :
    Descent.Routine (fun z : Descent.NonprincipalCase i => z.d) (fun z => z.cap)
      (fun z => z.input) (fun z => Solvable.reply z.u
        ((Semantic.direct i engine H).run z.x z.h z.hn z.hs z.noOrigin).answer) :=
  Semantic.solve (s := Semantic.direct i engine H) (concrete H i)

theorem program (k i : ℕ) :
    ∃ (p : Program) (C e : ℕ), ∀ (z : Descent.NonprincipalCase i) (s : State),
      s.reg 26 = Codec.nat.put z.d → Clean k s →
      RunsTo p (s.set 0 z.input) (s.set 0 (Solvable.reply z.u
        ((Semantic.direct i engine H).run z.x z.h z.hn z.hs z.noOrigin).answer))
        (C * z.cap^e) := by
  obtain ⟨p,f,hf,h⟩ := Descent.Routine.run (nonprincipal H i) k
  obtain ⟨C,e,hce⟩ := GI.RAM.QuarticProjection.Inflation.Walk.priced hf
  refine ⟨p,C,193*e,fun z s hd hs => ?_⟩
  have hc : z.cap ≤ z.cap^193 := Nat.le_self_pow (by decide) _
  rw [pow_mul]
  exact (h z _ hc z.input_bound s hd hs).mono
    (hce _ (((by decide : 1 ≤ 2).trans z.two).trans hc))

end GI.RAM.First.Quartic.Inflation.Affine.Seed
