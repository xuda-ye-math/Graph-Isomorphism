import Isomorphism.First.Caller.Image.Result

/-!
# Executing the exact first factor with the internal atom search

The caller supplies the threshold in unary. The output is checked
against the chosen prefix factor in its original generator order.
-/

namespace GI.Verification.FirstFinder

open GI.RAM GI.Tables GI.Graph.FirstPlans.Frame.Layers

theorem factor {d a k : ℕ} (r : Rates) (hd : 5 ≤ d)
    (aut : Simple.ExceptionalAut.{0} d a) (x : Fixed.ImageTask d 10)
    (u : State) (hl : First.low u) (hh : First.high k u) :
    let F := ((Fixed.Prefix.engine r hd aut).first.choose x).1
    ∃ l, Executes (finderRoutine.program k)
      (u.set 0 (Codec.nat.put (Fixed.SplitWork.threshold x) ++
        (Codec.nat.put x.b ++ (Codec.permutation x.b).list.put (x.gens.map x.P.subtype))))
      (u.set 0 (Codec.nat.put x.b ++
        (Codec.permutation x.b).list.put (F.gens.map x.P.subtype))) l ∧
      l ≤ finderRoutine.A k * (Fixed.SplitWork.threshold x + 2)^finderRoutine.b :=
  finderRoutine.run k r hd aut x u hl hh

#print axioms factor
#print axioms GI.RAM.First.Atom.finder
#print axioms GI.Graph.FirstPlans.Frame.Layers.finderRoutine
#print axioms GI.Graph.FirstPlans.Frame.Layers.finder_program

end GI.Verification.FirstFinder
