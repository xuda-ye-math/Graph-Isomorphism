import GIMachine.Auxiliary.SingleExponential.Central.Family
import GIMachine.Auxiliary.SingleExponential.Central.CutData
import GIReduce.Auxiliary.SingleExponential.Central.Refinement

/-!
# The field-fixed return group of a label

Use the displayed generators of its stabilizer and their first derived
subgroup. Its permutation image labels the cut traversal. The cosets in
the original group index the repeated copies.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

open GI.Service

variable (q : Family) (i : q.I)

abbrev orbit := Sift.orbitReps q.P.ρ i q.l

abbrev stabilizers := Sift.stabilizerList q.P.ρ i q.l

theorem stabilize : listGroup (q.stabilizers i) = q.P.stab i := by
  rw [stabilizers,Sift.stabilizerList_correct,q.top,top_inf_eq]

abbrev subgroup := q.v.restrict (q.P.stab i)
abbrev fixedList := fullList _ _ (q.stabilize i)

abbrev derivedList := (NormalList.derived (q.subgroup i).D.ρ
  (q.subgroup i).D.points (q.fixedList i) 1).map (q.P.stab i).subtype

theorem derived : listGroup (q.derivedList i) = q.P.derived i :=
  (listGroup_map (q.P.stab i).subtype _).trans <|
    congrArg (fun S => Subgroup.map (q.P.stab i).subtype S)
      ((NormalList.derived_correct (q.subgroup i).D.ρ (q.subgroup i).D.points (q.fixedList i)
        (q.subgroup i).D.faithful (q.subgroup i).D.covers
        (fullList_eq _ _ (q.stabilize i)) 1).trans (Subgroup.derivedSeries_one _))

abbrev localGroup := q.P.labels i q.v.act

theorem mapped : listGroup ((q.derivedList i).map q.v.act) = q.localGroup i := by
  rw [listGroup_map,q.derived]

abbrev cuts : CutData where
  n := q.v.n
  K := q.localGroup i
  l := fullList _ _ (q.mapped i)
  top := fullList_eq _ _ _

theorem cutList : (q.cuts i).l.map (q.localGroup i).subtype = (q.derivedList i).map q.v.act :=
  liftList_map _ _ (q.mapped i).le

abbrev testReturn := q.v.D.member (q.derivedList i)

theorem testReturn_iff (g : q.v.G) : q.testReturn i g = true ↔ g ∈ q.P.derived i :=
  (q.v.D.member_iff _ g).trans (by rw [q.derived])

abbrev limit := (2 ^ q.v.n)^2 * q.labels.size

theorem small : (q.P.derived i).index ≤ q.limit :=
  (q.P.derived_width i q.v.act q.v.faithful).trans_eq (by
    rw [Fintype.card_fin,mul_comm 2,limit,q.labels.size_eq,pow_mul])

abbrev packet : GI.Auxiliary.Normalization.Packet (q.P.derived i) q.l.length :=
  GI.Auxiliary.Normalization.Packet.build _ (q.testReturn i) (q.testReturn_iff i)
    q.l q.top q.limit (q.small i)

abbrev Place := Positions.I (q.packet i)
abbrev marking := q.P.marking i q.v.act q.v.faithful (q.packet i) (q.cuts i).atlas
abbrev returns := q.P.loop i q.v.act q.v.faithful

theorem return_label (g : q.localGroup i) :
    q.v.act ((q.returns i).lift g) = g.val :=
  congrArg Subtype.val ((q.P.numbered i q.v.act q.v.faithful).apply_symm_apply g)

end Family
end GI.RAM.Auxiliary.SingleExponential.Lifts
