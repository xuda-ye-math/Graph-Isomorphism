import GIReduce.Position.Equalizer.Intersect

/-!
# Independent statement for coset intersection

Use only the given wreath embedding and the two generator lists.
A regular domain is constructed from the lists of positions and
local elements. The empty position domain is also admitted.
-/

namespace GI.Verification.EqualizerAudit

open Position Position.Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} [Group G] [Group S] [Fintype X] [Fintype G]
  [DecidableEq S] [DecidableEq X] [DecidableEq G] (w : S →* Wreath G X)
  (hw : Function.Injective w) (d : Tables.Subset.Domain X) (gs : List G) (hg : ∀ g, g ∈ gs)
  (a b : List S) (u v : S)

def problem : Coupling.Pair S := ⟨⟨a,u⟩,⟨b,v⟩⟩

def representation := Domain.regularDomain hw d.points gs d.full hg

theorem intersection :
    let R := representation w hw d gs hg
    let q := problem a b u v
    let out := Equalizer.intersect R d q
    (∀ x : S, x ∈ answers out ↔
       x*u⁻¹ ∈ Subgroup.closure {y | y ∈ a} ∧ x*v⁻¹ ∈ Subgroup.closure {y | y ∈ b}) ∧
    (∀ c, out = some c → c.generators.length ≤ (Fintype.card X * Fintype.card G)^2) ∧
    (Equalizer.run R d q).visits ≤ 2^(6*Fintype.card X) := by
  intro R q out
  refine ⟨?_,?_,Equalizer.visits R d q⟩
  · intro x
    rw [show answers out = q.solutions from Equalizer.intersect_exact R d q hw]
    rfl
  · intro c hc
    have hs := (Equalizer.solve R d q hw).short c hc
    have h := hs.trans (card_le_degree_pow R.action R.injective)
    rw [Nat.card_eq_fintype_card,Fintype.card_prod] at h
    rw [pow_two]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem empty_correct :
    let R := representation w hw d gs hg
    let out := Equalizer.intersect R d (problem a b u v)
    out = none ↔ ¬ ∃ x : S, x*u⁻¹ ∈ listGroup a ∧ x*v⁻¹ ∈ listGroup b := by
  intro R out
  have he (x : S) : x ∈ answers out ↔ x*u⁻¹ ∈ listGroup a ∧ x*v⁻¹ ∈ listGroup b :=
    (intersection w hw d gs hg a b u v).1 x
  constructor
  · rintro h ⟨x,hx⟩
    have hc := (he x).mpr hx
    rw [h] at hc
    exact hc
  · intro h
    cases hx : out with
    | none => rfl
    | some c =>
      apply False.elim
      exact h ⟨c.rep,(he c.rep).mp (by rw [hx]; exact mem_rightSet_self _ _)⟩

#print axioms intersection
#print axioms empty_correct

end GI.Verification.EqualizerAudit
