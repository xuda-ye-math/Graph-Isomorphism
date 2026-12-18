import Isomorphism.First.Caller.Image.Factor
import GIMachine.First.Direct.Wide

/-!
# Independent checks of image extraction and first-factor descent

The first execution has no atom premise. The second quantifies explicitly
over an implementation of the specified atom routine. Both conclusions
expand the output packets and expose the final state and execution cost.
The last test checks both comparisons of the direct dispatch.
-/

namespace GI.Verification.FirstImage

open GI.RAM GI.Tables GI.Graph.FirstPlans.Frame.Layers GI.Faithful

variable {d a k s : ℕ} {G : Type} [Group G]

theorem extraction (y : Fixed.Task d a s G) (c : Cells G y.b)
    (u : State) (hl : First.low u) (hh : First.high k u) :
    ∃ l, Executes (imageRoutine.program k)
      (u.set 0 (packet y.base y.action c).encode)
      (u.set 0 (Codec.nat.put y.b ++ (Codec.permutation y.b).list.put
        (compressGenerators (y.base.gens.map y.action.toPerm)))) l ∧
      l ≤ imageRoutine.A * ((packet y.base y.action c).encode.length + 2)^imageRoutine.b := by
  have run := imageRoutine.run k y c u hl hh
  dsimp only [imageData] at run
  rw [image_columns] at run
  exact run

theorem factor (hf : First.Atom.Finder) (r : Rates) (hd : 5 ≤ d)
    (aut : Simple.ExceptionalAut.{0} d a) (x : Fixed.ImageTask d 10)
    (u : State) (hl : First.low u) (hh : First.high k u) :
    let F := ((Fixed.Prefix.engine r hd aut).first.choose x).1
    let C := finderOfAtom hf
    ∃ l, Executes (C.program k)
      (u.set 0 (Codec.nat.put (Fixed.SplitWork.threshold x) ++
        (Codec.nat.put x.b ++ (Codec.permutation x.b).list.put (x.gens.map x.P.subtype))))
      (u.set 0 (Codec.nat.put x.b ++
        (Codec.permutation x.b).list.put (F.gens.map x.P.subtype))) l ∧
      l ≤ C.A k * (Fixed.SplitWork.threshold x + 2)^C.b :=
  (finderOfAtom hf).run k r hd aut x u hl hh

theorem dispatch {R : Numbered d s G} {t : Tables.Input G}
    (x : Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬IsMulCommutative F.U) :
    let j := First.Direct.job x F ha
    j.children.points = List.finRange x.degree ∧ d < j.degree ∧
      limit R t 10 < Nat.card j.action.toPerm.range :=
  ⟨First.Direct.points x F ha,(First.Direct.wide x F ha).long,(First.Direct.wide x F ha).order⟩

#print axioms extraction
#print axioms factor
#print axioms dispatch
#print axioms GI.Graph.FirstPlans.Frame.Layers.image_columns
#print axioms GI.Graph.FirstPlans.Frame.Layers.image_program
#print axioms GI.RAM.First.Image.included_iff
#print axioms GI.RAM.First.Image.normal_map
#print axioms GI.RAM.First.Image.cases_word
#print axioms GI.RAM.First.Image.find_some
#print axioms GI.RAM.First.Image.representatives_eq
#print axioms GI.RAM.First.Image.scan_eq
#print axioms GI.RAM.First.Image.Data.enumeration
#print axioms GI.RAM.First.Image.descent
#print axioms GI.RAM.First.Image.Data.next
#print axioms GI.RAM.First.Image.Data.first
#print axioms GI.RAM.First.Image.Factor.program
#print axioms GI.Graph.FirstPlans.Frame.Layers.finder_program_of_atom
#print axioms GI.RAM.First.Direct.conjugate
#print axioms GI.RAM.First.Direct.cardinality
#print axioms GI.RAM.First.Direct.wide

end GI.Verification.FirstImage
