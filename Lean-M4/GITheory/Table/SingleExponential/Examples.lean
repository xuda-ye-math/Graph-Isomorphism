import GITheory.Bound.SingleExponential.Scale
import GITheory.Table.Fixed.Alternating.Presentation
import GITheory.Group.Simple.Points
import GITheory.Group.Quotient
import GITheory.Bound.Intersection.WreathGenerators

/-!
# Alternating sections beyond every fixed request cutoff

The family acts faithfully on two copies of the natural letters and
two extra points. The last transposition is invisible to both factor
projections. The diagonal test below keeps that transposition and
couples the two visible coordinates.
-/

noncomputable section

namespace GI.SingleExponential.Table.Examples

open GI.Tables.Fixed.Recognition

variable {d a : ℕ}

abbrev A (d : ℕ) := ↥(alternatingGroup (Fin d))
abbrev Twin (d : ℕ) := A d × A d
abbrev Hidden := Equiv.Perm (Fin 2)
abbrev GroupAt (d : ℕ) := Twin d × Hidden

theorem large (hd : 9 ≤ d) (ha : 2 ^ (128*a+5) ≤ d) :
    requestScale d ^ a < Nat.card (A d) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have he := two_mul_nat_card_alternatingGroup (α := Fin d)
  rw [Nat.card_perm,Nat.card_fin] at he
  have hhalf : 2 ^ (128*a+4) ≤ d/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [← Nat.pow_succ]
    exact ha
  have hb : 2 ^ ((128*a+4) * (d-d/2)) ≤ d.factorial := by
    rw [Nat.pow_mul]
    exact (Nat.pow_le_pow_left hhalf _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
        (Nat.factorial_mul_pow_sub_le_factorial (by omega : d/2 ≤ d)))
  have ht : d * 64 * a + 1 < (128*a+4) * (d-d/2) := by
    have hm := Nat.mul_le_mul_left (128*a) (show d ≤ 2 * (d-d/2) by omega)
    have hp : 1 ≤ d-d/2 := by omega
    nlinarith only [hm,hp]
  have hw := Nat.pow_le_pow_left (request_le_work_pow (show 2 ≤ d by omega)) a
  apply Nat.lt_of_mul_lt_mul_left _ (a := 2)
  rw [he]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 hw)
  change 2 * ((2 ^ d) ^ 64) ^ a < _
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 2,← Nat.pow_succ,← Nat.mul_assoc]
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) ht).trans_le hb

def join {G H : Type} [Group G] [Group H] {s t : ℕ}
    (u : G →* Equiv.Perm (Fin s)) (v : H →* Equiv.Perm (Fin t)) :
    G × H →* Equiv.Perm (Fin (s+t)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (u.prodMap v))

theorem join_injective {G H : Type} [Group G] [Group H] {s t : ℕ}
    {u : G →* Equiv.Perm (Fin s)} {v : H →* Equiv.Perm (Fin t)}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective (join u v) := by
  intro x y h
  have he := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective h)
  exact Prod.ext (hu (congrArg Prod.fst he)) (hv (congrArg Prod.snd he))

def action (d : ℕ) : GroupAt d →* Equiv.Perm (Fin (d+d+2)) :=
  join (join (alternatingGroup (Fin d)).subtype (alternatingGroup (Fin d)).subtype)
    (MonoidHom.id _)

theorem faithful (d : ℕ) : Function.Injective (action d) :=
  join_injective (join_injective (Subgroup.subtype_injective _) (Subgroup.subtype_injective _))
    Function.injective_id

def domain (d : ℕ) : Service.Domain (GroupAt d) (Fin (d+d+2)) where
  ρ := RightAction.ofPerm (action d)
  faithful := by rw [RightAction.toPerm_ofPerm]; exact faithful _
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

theorem present {G : Type} [Group G] {s : ℕ} (D : Service.Domain G (Fin s))
    (K : Subgroup G) : ∃ l : List G, listGroup l = K ∧ l.length ≤ s ^ 2 := by
  let : Finite G := Finite.of_injective _ D.faithful
  let := D.faithful.decidableEq
  obtain ⟨l,h,_⟩ := RightAction.exists_short_generators K
  refine ⟨D.reduce (l.map K.subtype),?_,?_⟩
  · rw [D.reduce_eq,listGroup_map,h,Subgroup.map_top,Subgroup.range_subtype]
  simpa only [Fintype.card_fin] using D.reduce_bound (l.map K.subtype)

def gens (K : Subgroup (GroupAt d)) := Classical.choose (present (domain d) K)

theorem generated (K : Subgroup (GroupAt d)) : listGroup (gens K) = K :=
  (Classical.choose_spec (present (domain d) K)).1

theorem short (K : Subgroup (GroupAt d)) : (gens K).length ≤ (d+d+2)^2 :=
  (Classical.choose_spec (present (domain d) K)).2

def visible (d : ℕ) : GroupAt d →* Twin d := MonoidHom.fst _ _
def first (d : ℕ) : GroupAt d →* A d := (MonoidHom.fst _ _).comp (visible d)
def coupled (d : ℕ) := (diagonal (A d)).comap (visible d)

theorem hidden (d : ℕ) :
    ∃ g : GroupAt d, g ≠ 1 ∧ g ∈ (visible d).ker ∧ g ∈ (first d).ker ∧ g ∈ coupled d := by
  obtain ⟨z,hz⟩ := exists_ne (1 : Hidden)
  exact ⟨(1,z),fun h => hz (congrArg Prod.snd h),rfl,rfl,rfl⟩

def exampleSection (hd : 9 ≤ d) : Presentation (d+d+2) d (GroupAt d) (A d) where
  domain := domain d
  project := first d
  onto t := ⟨((t,1),1),rfl⟩
  gens := gens ⊤
  generated := generated _
  short := short _
  low := gens (first d).ker
  kernel := generated _
  short_low := short _
  order := Nat.card (A d)
  exact_order := rfl
  model := ⟨d,hd,le_rfl,⟨MulEquiv.refl _⟩⟩

end GI.SingleExponential.Table.Examples
