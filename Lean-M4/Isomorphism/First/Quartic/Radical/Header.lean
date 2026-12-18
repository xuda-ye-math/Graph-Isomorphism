import Isomorphism.First.Quartic.Radical.Prepare
import GIReduce.Table.Quartic.Labels

/-!
# Fixed listed-layer header

The two label dimensions and the parent map precede the paired images
of the adjusted generators in their original order. Every point is
active and all local tests use the listed policy.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Quartic

open GI.RAM GI.Tables GI.Tables.Fixed.Quartic
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Tables.Residual R t 10)

abbrev marks := Labels.marks hd (Fixed.Quartic.prepare r (Fixed.task x).image).z

abbrev points := Copies.points ((marks r hd x).points.comap (Fixed.task x).projection.project)
  (Fixed.Quartic.width d)

abbrev layer := Labels.layer hd (Fixed.Quartic.prepare r (Fixed.task x).image).z
  (Fixed.task x).projection

def header :=
  let n := (Fixed.Quartic.width d + 1) * (marks r hd x).n
  let m := (marks r hd x).m
  Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put m ++
    ((Codec.nat.vector n).put (fun i => ((marks r hd x).layer.parent (Label.Columns.point i)).val) ++
      (Tables.Packet.columnCodec p n).list.put
        (x.scope.base.gens.map (x.scope.base.action.prod (points r hd x).toPerm)))))

def framed := Codec.nat.put (header r hd x).length ++ header r hd x

end GI.Graph.FirstPlans.Frame.Layers.Quartic
