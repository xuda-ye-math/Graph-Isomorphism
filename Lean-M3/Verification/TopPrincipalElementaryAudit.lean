import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Extract

/-!
# Independent checks of elementary refinement in a permutation cover

The tests expand the quotient, identify the exact generator
construction, and check the prime and exponent of the resulting
normal section.
-/

namespace GI.Verification.TopPrincipalElementaryAudit

open GI.Vector.Affine GI.Vector.Affine.Frame.Chief Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (B U : N.NormalNode)

theorem prime_scan (g : N.G) (hp : (orderOf (QuotientGroup.mk' B.group g)).Prime) :
    let q := (atomPrime N B g hp).val
    q = orderOf (QuotientGroup.mk' B.group g) ∧ q.Prime ∧
      q ≤ Fintype.card P ∧ g ^ q ∈ B.group := by
  let q := atomPrime N B g hp
  obtain ⟨hq,hle,he⟩ := q.property
  have ho := hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one he)
  refine ⟨(ho.resolve_left hp.ne_one).symm,hq,hle,?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' B.group (g ^ q.val) = 1
  rwa [map_pow]

variable (h : B.group < U.group)
    (ha : IsMulCommutative (U.group.map (QuotientGroup.mk' B.group)))

theorem output :
    let z := (elementary N B U h ha).val
    B.group < z.upper.group ∧ z.upper.group ≤ U.group ∧ z.upper.group.Normal ∧
      listGroup z.upper.gens = z.upper.group ∧ z.upper.gens.length ≤ (Fintype.card P)^2 ∧
      z.q.Prime ∧ z.q ≤ Fintype.card P ∧
      IsMulCommutative (z.upper.group.map (QuotientGroup.mk' B.group)) ∧
      ∀ x ∈ z.upper.group, x ^ z.q ∈ B.group := by
  let z := elementary N B U h ha
  refine ⟨z.val.strict,z.property,z.val.upper.normal,z.val.upper.generated,z.val.upper.short,
    z.val.prime,z.val.small,z.val.comm,?_⟩
  intro x hx
  have he := z.val.powers ⟨_,mem_map_of_mem (QuotientGroup.mk' B.group) hx⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' B.group (x ^ z.val.q) = 1
  rw [map_pow]
  exact congrArg Subtype.val he

theorem construction :
    let a := (B.belowAtom N.domain U h).val.val
    let z := (elementary N B U h ha).val
    z.upper.group = B.group ⊔ normalClosure {a} ∧
      z.upper.gens = N.domain.reduce (B.gens ++ N.domain.normal N.gens [a]) :=
  ⟨rfl,rfl⟩

#print axioms prime_of_atom
#print axioms prime_small
#print axioms member_power
#print axioms atomPrime
#print axioms powers_of_lift
#print axioms elementary
#print axioms prime_scan
#print axioms output
#print axioms construction

end GI.Verification.TopPrincipalElementaryAudit
