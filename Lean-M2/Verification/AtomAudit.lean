import GIReduce.Table.Fixed.Estimates.Search.Price

/-!
# Independent checks of the quotient atom algorithm

The first example uses the natural action of S₃. Its kernel of sign
is transitive. The routine must pass through the stabilizer before
it can find the nontrivial quotient. The second example uses a pair
of disjoint transpositions and exercises recursion on a proper stable
subset.
-/

namespace GI.AtomAudit
open GI.Service

theorem arbitrary_target {G T X : Type} [Group G] [Group T] [Nontrivial T]
    [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X) (s : List G)
    (hs : listGroup s = ⊤) (f : G →* T) (hf : Function.Surjective f) (t : List G)
    (ht : listGroup t = f.ker) :
    let x := (D.atom s hs f hf t ht).val
    f x ≠ 1 ∧ ∃ A : Subgroup T, A.IsSubnormal ∧ IsSimpleGroup A ∧ f x ∈ A :=
  (D.atom s hs f hf t ht).property

theorem simple_target {G T X : Type} [Group G] [Group T] [IsSimpleGroup T]
    [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X) (s : List G)
    (hs : listGroup s = ⊤) (f : G →* T) (hf : Function.Surjective f) (t : List G)
    (ht : listGroup t = f.ker) :
    let E := D.expose s hs f hf t ht
    Fintype.card E.X ≤ Fintype.card X ∧ E.gens.length ≤ Fintype.card X ^ 2 ∧
      ∃ e : E.A ≃* T, ∀ y, f (E.lift y) = e y := by
  let E := D.expose s hs f hf t ht
  exact ⟨E.degree,E.length,E.simple⟩

theorem search_price (r : Tables.Rates) (d k : ℕ) :
    (Tables.Fixed.AtomSearch.search r d k).Priced
      (Tables.Fixed.supplement r ⟨0,32+r.operation⟩) := Tables.Fixed.AtomSearch.priced r

def H := listGroup [Equiv.swap (0 : Fin 3) 1,Equiv.swap (1 : Fin 3) 2]

def D : Domain H (Fin 3) where
  ρ := RightAction.ofPerm H.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact H.subtype_injective
  points := List.finRange 3
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def gens := fullList H [Equiv.swap (0 : Fin 3) 1,Equiv.swap (1 : Fin 3) 2] rfl
theorem gen : listGroup gens = ⊤ := fullList_eq _ _ _
instance : Nontrivial H := by
  let x : H := ⟨Equiv.swap 0 1,Subgroup.subset_closure (show Equiv.swap 0 1 ∈
    [Equiv.swap (0 : Fin 3) 1,Equiv.swap (1 : Fin 3) 2] by simp)⟩
  exact ⟨x,1,by intro h; have := congrArg (fun a : H => a.val 0) h; simp [x] at this⟩
#guard D.order (D.piece gens gen).gens == 3

def a : H := ⟨Equiv.swap 0 1,Subgroup.subset_closure (show Equiv.swap 0 1 ∈
  [Equiv.swap (0 : Fin 3) 1,Equiv.swap (1 : Fin 3) 2] by simp)⟩
def b : H := ⟨Equiv.swap 1 2,Subgroup.subset_closure (show Equiv.swap 1 2 ∈
  [Equiv.swap (0 : Fin 3) 1,Equiv.swap (1 : Fin 3) 2] by simp)⟩

abbrev A := Subgroup.normalClosure ({a*b} : Set H)

instance : Nontrivial (H ⧸ A) := QuotientGroup.nontrivial_iff.mpr (by
  let f := Equiv.Perm.sign.comp H.subtype
  have hi : A ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff,SetLike.mem_coe,MonoidHom.mem_ker,map_mul]
    simp [f,a,b]
  intro he
  have hs := MonoidHom.mem_ker.mp (hi (show a ∈ A from he.symm ▸ Subgroup.mem_top a))
  simp [f,a] at hs)

def E := D.expose gens gen (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A)
    (D.normal gens [a*b]) ((D.normal_singleton gens gen _).trans (QuotientGroup.ker_mk' _).symm)

#guard E.points.length == 2
#guard D.period E.atom.val == 2


namespace Intransitive

def K := listGroup [Equiv.swap (0 : Fin 4) 1,Equiv.swap (2 : Fin 4) 3]

def F : Domain K (Fin 4) where
  ρ := RightAction.ofPerm K.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact K.subtype_injective
  points := List.finRange 4
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def u := fullList K [Equiv.swap (0 : Fin 4) 1,Equiv.swap (2 : Fin 4) 3] rfl
theorem hu : listGroup u = ⊤ := fullList_eq _ _ _

instance : Nontrivial K := by
  let x : K := ⟨Equiv.swap 0 1,Subgroup.subset_closure (show Equiv.swap 0 1 ∈
    [Equiv.swap (0 : Fin 4) 1,Equiv.swap (2 : Fin 4) 3] by simp)⟩
  exact ⟨x,1,by intro h; have := congrArg (fun a : K => a.val 0) h; simp [x] at this⟩

#guard F.order (F.piece u hu).gens == 2
#guard F.period (F.faithfulAtom u hu).val == 2

end Intransitive


#print axioms arbitrary_target
#print axioms simple_target
#print axioms search_price

end GI.AtomAudit
