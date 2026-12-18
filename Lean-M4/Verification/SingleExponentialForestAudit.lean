import Isomorphism.SingleExponential.Auxiliary.Forest.Inspect
import Isomorphism.SingleExponential.Auxiliary.Forest.ShortList
import GITheory.Auxiliary.SingleExponential.Forest.Normalize
import GITheory.Auxiliary.SingleExponential.Forest.Locate
import GIReduce.Auxiliary.SingleExponential.Forest.History
import GIReduce.Auxiliary.SingleExponential.Recursion.Normal
import GIReduce.Auxiliary.SingleExponential.Recursion.Convert
import Lean.Util.CollectAxioms

/-!
# The retained tree and its charge in the exact recursion

Normalization supplies independent small supports, including after a free
subgroup cut. Construction of their displayed maps has its own cost. The
last check uses the actual list of translates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialForest

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion Equiv

section

variable {X : Type} [Fintype X] [DecidableEq X]
variable {T U V : Forest.Tree X} {H K L M : Subgroup (Perm X)}

-- No order bound on H is supplied. This works also for X empty.
private theorem reducedSubgroup (H : Subgroup (Perm X)) :
    ∃ K ≤ H, K.relIndex H ≤ 2 ^ (242 * Fintype.card X) ∧
      (∃ U : Forest.Tree X, U.Normalized K) ∧
      Series K ∧ Group.IsPerfect K ∧ Subgroup.center K = ⊥ := by
  have ha : H ≤ (Tree.star X).aut := by rw [Tree.aut_star]; exact le_top
  obtain ⟨U,K,h,r⟩ := Tree.normalize ha
  have hs := r.choose.reduced.series h.valid
  have hp := (Tree.Path.start ha).paid h
  exact ⟨K,h.group,by simpa only [mul_one] using hp.bound,⟨U,r⟩,hs,hs.perfect,hs.centerless⟩

-- Take the original quotient map, not just another map to a group of
-- the same isomorphism type. Perfection follows from the series.
private theorem locateQuotient (ha : H ≤ T.aut) (hr : T.Reduced H)
    {S : Type} [Group S] [IsSimpleGroup S] (p : H →* S) (hp : Function.Surjective p) :
    ∃ u ∈ T.active H, ∃ e : T.image H u ≃* S,
      Function.Surjective (fun g : T.stab H u => p g.val) ∧
      ∀ g : T.stab H u, e (T.atVertex H u g) = p g.val := by
  let : Finite S := Finite.of_surjective p hp
  let : Group.IsPerfect S := ((hr.series ha).image p hp).perfect
  have hk (g : H) (h : ∀ x ∈ Finset.univ, g.val x = x) : p g = 1 := by
    have he : g = 1 := Subtype.ext (Perm.ext fun x => h x (Finset.mem_univ _))
    rw [he, map_one]
  obtain ⟨u,hu,_,_,e,he⟩ := hr.all.locate ha p hp hk
  refine ⟨u,hu,e,?_,he⟩
  intro s
  obtain ⟨g,hg⟩ := T.atVertex_onto H u (e.symm s)
  exact ⟨g,(he g).symm.trans ((congrArg e hg).trans (e.apply_symm_apply s))⟩

-- The new split can always be found on the retained tree.
example {m : ℕ} (p : T.Path H U K m) (cut : L ≤ K) :
    ∃ V M, T.Path H V M (M.relIndex L * m) ∧ V.Normalized M ∧ M ≤ L ∧
      M.relIndex L * m ≤ 2 ^ (242 * Fintype.card X) :=
  p.normalize L cut

-- The supplied cut K to L is free. The product is paid using the same
-- retained tree U, even if the relative index of that cut is enormous.
example (ha : H ≤ T.aut) (p : T.Step H U K) (cut : L ≤ K) (q : U.Step L V M) :
    M.relIndex L * K.relIndex H ≤ 2 ^ (242 * Fintype.card X) := by
  simpa only [mul_one] using ((((Tree.Path.start ha).paid p).cut cut).paid q).bound

end

section

open GI.RAM.Auxiliary.SingleExponential.Adaptive

variable {q : Instance} (x : Frame history q)

-- The same frame supplies both partitions, including their generator tables.
private theorem transmitted {U : Forest.Tree q.X} (h : U.Normalized (group x)) (e : ℕ) :
    ∃ a : Displayed x, (DomainWire.encode a).length ≤ volume q e ^ 6 ∧
      Nonempty (Normal x.K q.degree) := by
  obtain ⟨a⟩ := Displayed.exists_of_normalized h
  exact ⟨a,DomainWire.size e a,⟨a.normal⟩⟩

example {k : ℕ} (d : Display x (Fin k)) (i : Fin k) :
    k ≤ q.degree ∧ listGroup (d.generators i) = ⊤ ∧
    (d.tables i).map Prod.fst = x.localList ∧
    (d.tables i).map Prod.snd = (d.lifts i).map Prod.fst ∧
    ∀ g, d.restrict i (d.lift i g) = g :=
  ⟨by simpa only [Fintype.card_fin] using d.parts.count, d.generated i, d.table_source i,
    (d.table_target i).trans (d.lift_source i).symm, d.right_inverse i⟩

example (b : Recursion.Split x) (c : ℕ) :
    b.expand.length ≤ 2 ^ (242 * Fintype.card q.X) ∧
    (⋃ y ∈ b.expand, y.solutions) = x.solutions ∧
    ∀ y ∈ b.expand, 4 * b.expand.length * y.size.weight c ≤ x.size.weight c :=
  ⟨b.count.trans b.index,b.union,fun _ hy => b.pay c hy⟩

-- A supplied proper containing coset need not contain a solution.
example (l : List q.G) (z : q.G) (h : listGroup l < x.K)
    (hz : z ∈ RightSet x.K x.z) (he : x.solutions = ∅) :
    (x.cut l z h.le).solutions = ∅ := x.proper_may_reject l z h hz he

end

open GI.RAM.Auxiliary.SingleExponential

section
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (hinj : Function.Injective π)
    (d : GI.Tables.Subset.Domain X) (l : List G) (hl : GI.listGroup l = ⊤)

private theorem shortGenerators :
    (shortGroup π).Normal ∧
    Nat.card {g : G // Short π g} ≤ 2 ^ (10 * Fintype.card X) ∧
    (shortGroup π).index ≤ 2 ^ (242 * Fintype.card X) ∧
    (ShortList.short π hinj d).length ≤ 2 ^ (10 * Fintype.card X) ∧
    (∀ g, g ∈ ShortList.short π hinj d ↔ (π g).support.card ^ 2 ≤ 9 * Fintype.card X) ∧
    GI.listGroup (ShortList.short π hinj d) = shortGroup π ∧
    (ShortList.representatives π hinj d l hl).length ≤ 2 ^ (242 * Fintype.card X) ∧
    (∀ g, ∃ z ∈ ShortList.representatives π hinj d l hl, g * z⁻¹ ∈ shortGroup π) :=
  ⟨inferInstance,short_count π hinj,short_index π hinj,
    ShortList.length_short π hinj d,ShortList.mem_short π hinj d,ShortList.generated_short π hinj d,
    ShortList.length_representatives π hinj d l hl,ShortList.covers π hinj d l hl⟩
end

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``shortGenerators, ``Adaptive.ForestRAM.inspector, ``ShortRAM.short,
      ``ShortRAM.representatives, ``Tree.Finished.short, ``Forest.inspect,
      ``transmitted, ``Display.lift_in, ``Display.lift_out,
      ``GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire.tables,
      ``GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire.read,
      ``locateQuotient, ``Tree.ReducedOn.loss, ``reducedSubgroup, ``Tree.reduce, ``Tree.Path.normalize, ``Tree.Reduced.series, ``Series.iff_chain,
      ``Series.subdirect, ``Tree.Path.bound, ``Forest.split, ``Recursion.Split.cover,
      ``Recursion.Split.pay, ``Frame.spans_perm, ``Frame.proper_may_reject] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms shortGenerators
#print axioms Adaptive.ForestRAM.inspector
#print axioms reducedSubgroup
#print axioms GI.Auxiliary.SingleExponential.Forest.Tree.Path.bound
#print axioms GI.Auxiliary.SingleExponential.Recursion.Split.pay

end GI.Verification.SingleExponentialForest
