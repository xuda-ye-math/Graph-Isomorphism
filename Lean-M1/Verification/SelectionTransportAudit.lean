import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Laws

/-!
# Composition and the identity for transport on simple quotients
-/

namespace GI.Verify.SelectionTransport

open GI.Vector.Affine GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B)

theorem compose (g h : N.G) (i j k : z.family.I)
    (eh : z.π h i = j) (eg : z.π g j = k) (e : z.π (g*h) i = k) :
    z.factorEquivAt (g*h) i k e =
      (z.factorEquivAt h i j eh).trans (z.factorEquivAt g j k eg) :=
  z.factorEquivAt_mul g h i j k eh eg e

theorem identity (i : z.family.I) (e : z.π 1 i = i) :
    z.factorEquivAt 1 i i e = MulEquiv.refl (z.family.T i) :=
  z.factorEquivAt_one i e

#print axioms compose
#print axioms identity
#print axioms Selection.factorEquivAt_stabilizer
#print axioms Selection.factorEquiv_mul
#print axioms Selection.factorEquiv_one

end GI.Verify.SelectionTransport
