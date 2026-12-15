import GIMachine.First.Affine.Transversal.Job
import Isomorphism.First.Caller.Layer.Interface

/-!
# Input and output words for one abelian chief interval

The output has two headers. The first is the action on the orbits of
the upper subgroup. The second is the conjugation action on the chosen
representatives. Both use the scope's original ambient generators.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine.Transversal

open GI.RAM GI.Faithful GI.Tables

variable {G H : Type} [Group G] [Group H] {d s n : ℕ} {R : Numbered d s G}
    {B U : Subgroup H} [B.Normal] [U.Normal]

def factorList (V : Numbered d s H) (ρ : RightAction H (Fin n)) (gs : List H) :=
  (Tables.Packet.columnCodec s n).list.put (gs.map (V.action.prod ρ.toPerm))

variable (S : Fixed.Scope R H) (A : Fixed.Factor s B U)
    (ρ : RightAction H (Fin n)) (c : Cells H n)

def input (bound : ℕ) :=
  Codec.nat.put bound ++ (Codec.nat.put s ++ (Codec.nat.put n ++
    (factorList S.base ρ A.lower ++ (factorList S.base ρ A.upper ++
      (packet S.base ρ c).encode))))

def output :=
  letI := A.membership S
  let p := A.orbits ρ
  let L := A.lifts S
  Layers.header S.base p.action ++
    ((Codec.nat.vector p.count).put (fun a => (p.child a).val) ++
      (Layers.header S.base L.action ++
        (factorList S.base ρ L.reps ++ (packet S.base ρ c).encode)))

abbrev Job := GI.RAM.First.Affine.Transversal.Job

def job (bound : ℕ) (cap : (A.lifts S).reps.length ≤ bound) : Job :=
  ⟨G,H,d,s,n,R,S,B,U,A,ρ,c,bound,cap⟩

def Job.input (z : Job) := Transversal.input z.S z.A z.ρ z.c z.bound

def Job.output (z : Job) := Transversal.output z.S z.A z.ρ z.c

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine.Transversal
