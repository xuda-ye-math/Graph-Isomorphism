import GIReduce.Abelian.Preliminary.Aggregate.Diagonal

/-!
# Adaptive script for a split preliminary input

The first matching service acts on the aggregate projection. The
single ordinary child sees the residual pair and the diagonal, and
the last question is a center equation on the matched pairs.
-/

namespace GI.Abelian.Preliminary.Aggregate

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P U : Type} [Group H] [Group P] [Group U]

structure Script (S T : GeneratorCoset H) (f : H →* P) (g : H →* U) where
  left : Lifts f (listGroup S.generators)
  right : Lifts f (listGroup T.generators)
  pairs : ∀ p : GeneratorCoset (H × H), Lifts (g.prodMap g) (listGroup p.generators)
  generators : List U
  full : listGroup generators = ⊤

namespace Script

variable {S T : GeneratorCoset H} {f : H →* P} {g : H →* U}
    (d : Script S T f g)

def next (p : Option (GeneratorCoset (H × H))) :
    Query (@Stage.Reply H P (U × U)) (Option (GeneratorCoset H)) :=
  match p with
  | none => .done none
  | some b => .ask (.ordinary (diagonal g d.generators b))
      (fun a => close ((d.pairs b).pullAnswer b.rep a))

def dialogue : Query (@Stage.Reply H P (U × U)) (Option (GeneratorCoset H)) :=
  .ask (.matching ⟨S.project f,T.project f⟩)
    (fun a => d.next (pairAnswer f S T d.left d.right a))

variable (service : ∀ x : Stage H P (U × U), x.Reply)

theorem schedule : Stage.Schedule (d.dialogue.requests service) := by
  let k : Stage H P (U × U) := .matching ⟨S.project f,T.project f⟩
  let a : Option (GeneratorCoset P) := service k
  change Stage.Schedule (k :: (d.next (pairAnswer f S T d.left d.right a)).requests service)
  generalize pairAnswer f S T d.left d.right a = t
  cases t with
  | none => exact .stop _
  | some b =>
    let o : Stage H P (U × U) := .ordinary (diagonal g d.generators b)
    let c : Option (GeneratorCoset (U × U)) := service o
    change Stage.Schedule (k :: o :: (close ((d.pairs b).pullAnswer b.rep c)).requests service)
    generalize (d.pairs b).pullAnswer b.rep c = u
    cases u with
    | none => exact .pair _ _
    | some p => exact .full _ _ p

variable {G W : Type*} [Group G] [Group W] (q : H →* G) (z : H →* W) (Z : Subgroup G)
    (hz : Resolves q z Z) (hs : Separates f g z)
include hz hs

theorem next_exact (p : Option (GeneratorCoset (H × H)))
    (hp : answers p = pairedSet f S.solutions T.solutions)
    (hr : ∀ x ∈ (d.next p).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((d.next p).run service) = q '' S.solutions ∩ q '' T.solutions := by
  cases p with
  | none =>
    rw [paired_empty q z Z hz _ _ (failed f g z hs _ _ hp.symm)]
    exact Set.image_empty _
  | some p =>
    let o : Stage H P (U × U) := .ordinary (diagonal g d.generators p)
    let a : Option (GeneratorCoset (U × U)) := service o
    have ha : (diagonal g d.generators p).Correct a := hr _ List.mem_cons_self
    exact close_exact q z Z service hz _ _ _
      (diagonal_exact f g z hs _ _ p hp (d.pairs p) _ d.full a ha)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

theorem correct (hr : ∀ x ∈ d.dialogue.requests service, Stage.Good q Z x (service x)) :
    q '' answers (d.dialogue.run service) = q '' S.solutions ∩ q '' T.solutions := by
  let a : Option (GeneratorCoset P) := service (.matching ⟨S.project f,T.project f⟩)
  have ha : answers a = (S.project f).solutions ∩ (T.project f).solutions :=
    hr _ List.mem_cons_self
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct] at ha
  exact d.next_exact service q z Z hz hs _
    (pair_exact f S T d.left d.right a ha) (fun x hx => hr x (List.mem_cons_of_mem _ hx))

end Script

end GI.Abelian.Preliminary.Aggregate
