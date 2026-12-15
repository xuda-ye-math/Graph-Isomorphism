import GITheory.Group.Classification.Explicit

/-!
# Direct checks of the concrete exceptional models

The field and automorphism estimates are tested against arbitrary
permutation actions. No root-count, long-root, simplicity, or order
hypothesis is added to the individual split and twisted bounds.
We also check the smallest two Wilson fields and the quotient-basis
action of the long element at parameter one.
-/

namespace GI.Verification.ExplicitAudit

open Geck
universe u
variable {I M N : Type*} [Fintype I] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing I ℤ M N} [P.IsReduced] {b : P.Base}
  {T : Type*} [Group T] [Finite T] [Nontrivial T]
  {X : Type*} [Finite X]

omit [Finite T] [Nontrivial T] in
private theorem embedding (p : T →* Equiv.Perm X) (hp : Function.Injective p) :
    EmbedsSym (Nat.card X) T :=
  let e := (Finite.equivFin X).permCongrHom
  ⟨e.toMonoidHom.comp p,e.injective.comp hp⟩

theorem split {F : Type*} [Field F] [Finite F] (h : HasCartan b (CartanMatrix.E 8))
    (q : Geck.group b F →* T) (hq : Function.Surjective q)
    (hc : ∀ x, q x = 1 → ∀ y, y*x = x*y)
    (p : T →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card I ≤ 240 ∧ Nat.card F ≤ 2 * Nat.card X ∧
    Nat.card T ≤ Nat.card X^(2*248^2) := by
  have hi := h.card Code.e8
  obtain ⟨s,_⟩ := h
  let _ : Nonempty I := ⟨(s 0).val⟩
  have hk : q.ker ≤ Subgroup.center (Geck.group b F) :=
    fun x hx => Subgroup.mem_center_iff.mpr (hc x hx)
  have hr : b.support.card = 8 := by simpa using (Fintype.card_congr s).symm
  have hl : (b.support.card + Nat.card I)^2 ≤ 248^2 :=
    Nat.pow_le_pow_left (by omega) _
  have hd := embedding p hp
  exact ⟨hi,hd.field_size (split_power q hk) (by decide),
    ((split_bound q hq hk).mono hl).order hd⟩

theorem triality (h : HasCartan b (CartanMatrix.D 4)) (D : Geck.Diagram b)
    {r m : ℕ} [Fact r.Prime] (hm : 0 < m) (q : D.standard r m 3 →* T)
    (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (D.standard r m 3))
    (p : T →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card I ≤ 24 ∧ r^m ≤ 2 * Nat.card X := by
  have hv := (show TwistedType b 3 from Or.inl ⟨h,rfl⟩).vertex
  obtain ⟨i,hi,hd⟩ := D.fixed_vertex hv.1 hv.2
  exact ⟨h.card Code.d4,(D.standard_degree hm (by decide) hi hd q hq hk (embedding p hp)).1⟩

theorem twist (h : HasCartan b (CartanMatrix.E 6)) (D : Geck.Diagram b)
    {r m : ℕ} [Fact r.Prime] (hm : 0 < m)
    {K : Subgroup (D.standard r m 2)} (hK : commutator (D.standard r m 2) ≤ K)
    (q : K →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center K)
    (p : T →* Equiv.Perm X) (hp : Function.Injective p) :
    Nat.card I ≤ 72 ∧ Nat.card T ≤ Nat.card X^(2*(4*78^2)) := by
  have hv := (show TwistedType b 2 from Or.inr ⟨h,rfl⟩).vertex
  have hi := h.card Code.e6
  have hn : b.support.card + Nat.card I ≤ 78 := by rw [h.rank]; omega
  have hl : 2*(2*(b.support.card + Nat.card I)^2) ≤ 4*78^2 := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  exact ⟨hi,(D.standard_intermediate hm (by decide) hv.1 hv.2 hK q hq hk hl).order
    (embedding p hp)⟩

open Wilson.Point

theorem binary (x : Wilson.Space (ZMod 2)) :
    let t := Wilson.long (RingEquiv.refl (ZMod 2)) 1
    t x bm3 = x bm3 + x m2 + x bm2 + x m3 ∧
    t x az = x az + x ap1 ∧
    t x am1 = x am1 + x z + x ap1 ∧
    (Wilson.short (ZMod 2))^2 ≠ 1 ∧
    (Wilson.rho (ZMod 2) * Wilson.sigma (ZMod 2))^4 ≠ 1 := by
  intro t
  refine ⟨?_,?_,?_,Wilson.short_order.2,Wilson.dihedral.2⟩ <;>
    simp [t,Wilson.long_apply,Wilson.shear]

theorem eight (p : Wilson.standard 1 →* Equiv.Perm X) (hp : Function.Injective p) :
    8 ≤ 2 * Nat.card X ∧ Nat.card (Wilson.standard 1) ≤ (2*Nat.card X)^676 := by
  let e := (Finite.equivFin X).permCongrHom
  exact Wilson.standard_degree (m := 1) ⟨e.toMonoidHom.comp p,e.injective.comp hp⟩

theorem explicit {d : ℕ}
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      Simple.NaturalAlternating S ∨ Simple.ClassicalFamily S ∨ Nat.card S ≤ 2^248 ∨
      Simple.SuzukiFamily.{u,0} S ∨ Simple.SmallRee.{u,0} S ∨ Simple.LargeRee.{u,0} S ∨
      Simple.SplitExceptional.{u,0} S ∨ Simple.DiagramExceptional.{u,0} S) :
    Simple.ExceptionalAut.{u} d (max 17408 ((2*248^2)^2)) :=
  Simple.ExplicitClassification.aut h

end GI.Verification.ExplicitAudit

#print axioms GI.Verification.ExplicitAudit.split
#print axioms GI.Verification.ExplicitAudit.triality
#print axioms GI.Verification.ExplicitAudit.twist
#print axioms GI.Verification.ExplicitAudit.binary
#print axioms GI.Verification.ExplicitAudit.eight
#print axioms GI.Verification.ExplicitAudit.explicit
#print axioms GI.Geck.raise_cube
#print axioms GI.Geck.negative_expansion
