import Isomorphism.Quartic.Affine.Merged.Result
import Isomorphism.Quartic.Affine.Letters.Result
import Isomorphism.Quartic.Affine.Descent.Routine

/-!
# Independent audit of the ordered letter-cover computation

The single input packet consists of one unary cap, the letter-cover
record, two visible vectors and the affine frame. The machine returns
the ordered compressed reply. The enumerated instance uses the actual right regular
traversal of the finite image.
-/

noncomputable section

namespace GI.Verify.QuarticAffineMerged

open GI.RAM GI.RAM.Formula GI.Faithful GI.Vector.Affine
open GI.RAM.First GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection GI.RAM.QuarticProjection.Inflation.Linear

structure Request where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  x : Job M
  C : M.LetterCover
  v : M.V
  w : M.V
  b : ℕ
  hi : C.index ≤ b
  hf : C.count.factorial ≤ b

attribute [instance] Request.prime Request.finite Request.equal

namespace Request

variable (r : Request)

def input := Codec.nat.put r.b ++
  (Driver.frame (Principal.coverCode r.u r.C) ++
    (Driver.frame (Elimination.row r.M.coords.tests r.v) ++
      (Driver.frame (Elimination.row r.M.coords.tests r.w) ++ packet r.u r.x)))

def output (A : GI.Vector.Affine.Frame.Images) := Solvable.reply r.u (A.merged r.C r.v r.w)

end Request

variable (A : GI.Vector.Affine.Frame.Images) (solve : Merged.Visible A)
include solve

theorem routine :
    Descent.Routine Request.d Request.b Request.input (fun r => r.output A) := by
  intro α e k
  apply Flow.word
  have h := Restrict.input (fun a => (e a).input)
  unfold Request.input at h
  obtain ⟨hb,ht⟩ := Labels.readNat h
  obtain ⟨hc,ht⟩ := Fields.split ht
  obtain ⟨hv,ht⟩ := Fields.split ht
  obtain ⟨hw,hx⟩ := Fields.split ht
  exact Merged.alternative (M := fun a => (e a).M) (u := fun a => (e a).u)
    (C := fun a => (e a).C) (x := fun a => (e a).x) A solve (Data.read hx)
    (fun a => (e a).view) (Principal.Covered.read hc)
    (fun a => (e a).v) (fun a => (e a).w) hv hw hb (fun a => (e a).hi) (fun a => (e a).hf)

theorem uniform (k : ℕ) :
    ∃ (p : Program) (f : ℕ → ℕ), Poly f ∧
      ∀ r : Request, ∀ s : State, s.reg 26 = Codec.nat.put r.d → Clean k s →
        RunsTo p (s.set 0 r.input) (s.set 0 (r.output A)) (f r.input.length) ∧
        GI.FiniteAlgebra.Transport.answers (A.merged r.C r.v r.w) = r.M.projectiveSet r.v r.w ∧
        (∀ z, A.merged r.C r.v r.w = some z → z.generators.length ≤ r.m^2) := by
  obtain ⟨p,f,hf,hr⟩ := Descent.Routine.run (routine A solve) k
  refine ⟨p,f,hf,?_⟩
  intro r s hd hs
  have hb : r.b ≤ r.input.length := by
    rw [Request.input,List.length_append,Codec.nat_length]
    omega
  refine ⟨hr r r.input.length hb le_rfl s hd hs,A.exact r.C r.v r.w,?_⟩
  intro z hz
  simpa only [Nat.card_eq_fintype_card,r.view.size,sq] using Merged.short A r.C r.v r.w hz

omit solve in
theorem enumerated (k : ℕ) :
    ∃ (p : Program) (f : ℕ → ℕ), Poly f ∧
      ∀ r : Request, ∀ s : State, s.reg 26 = Codec.nat.put r.d → Clean k s →
        RunsTo p (s.set 0 r.input) (s.set 0 (r.output Letters.images)) (f r.input.length) ∧
        GI.FiniteAlgebra.Transport.answers (Letters.images.merged r.C r.v r.w) = r.M.projectiveSet r.v r.w ∧
        (∀ z, Letters.images.merged r.C r.v r.w = some z → z.generators.length ≤ r.m^2) :=
  uniform Letters.images Letters.visible k

#print axioms GI.Vector.Affine.Frame.Images.exact
#print axioms GI.Vector.Affine.Frame.Images.original_eq
#print axioms Merged.representatives
#print axioms Merged.lifts_eq
#print axioms Merged.pick
#print axioms Merged.lift
#print axioms Merged.short
#print axioms Merged.merge
#print axioms Merged.alternative
#print axioms Merged.word
#print axioms uniform
#print axioms enumerated

end GI.Verify.QuarticAffineMerged
