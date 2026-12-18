import GIReduce.Bound.Height.Rows.Size

/-!
# The natural model in recognition order

Conjugation on the displayed sets of triples gives an even permutation
because the simple group is perfect. The number of displayed letters
makes these permutations the whole alternating group. The same letters
then realize every automorphism, including the odd ones.
-/

noncomputable section

namespace GI.Faithful.Rows.Alphabet

open GI.Height Equiv

variable {T : Type} [Group T] [DecidableEq T] [IsSimpleGroup T]
    [Group.IsPerfect T] (a : Alphabet T)

def inner : T →* alternatingGroup a.Index :=
  let p := a.perm.comp (MulAut.conj (G := T))
  p.codRestrict _ fun t => by
    have ht : t ∈ commutator T := by
      rw [Group.IsPerfect.commutator_eq_top]
      exact Subgroup.mem_top _
    have he := MonoidHom.mem_ker.mp
      (Group.Abelianization.commutator_le_ker (Perm.sign.comp p) ht)
    exact Perm.mem_alternatingGroup.mpr he

def naturalEquiv (h : 9 ≤ letters T) : T ≃* alternatingGroup a.Index :=
  MulEquiv.ofBijective a.inner (by
    have : Finite T := Finite.of_injective _ a.inner_injective
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun x y he =>
      a.inner_injective (congrArg Subtype.val he),?_⟩
    obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters T)).2
    change Nat.card T = Nat.card (alternatingGroup (Fin a.points.length))
    rw [a.large_card h]
    exact Nat.card_congr e.toEquiv)

theorem relabel (h : 9 ≤ letters T) (e : MulAut T) (x : T) :
    a.naturalEquiv h (e x) = MulAut.conjNormal (a.perm e) (a.naturalEquiv h x) := by
  have he : MulAut.conj (e x) = e * MulAut.conj x * e⁻¹ := by
    ext y
    change e x * y * (e x)⁻¹ = e (x * e.symm y * x⁻¹)
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change a.perm (MulAut.conj (e x)) = a.perm e * a.perm (MulAut.conj x) * (a.perm e)⁻¹
  rw [he,map_mul,map_mul,map_inv]

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem degree_bound {n : ℕ} (h : 9 ≤ letters T) (p : T →* Equiv.Perm (Fin n))
    (hp : Function.Injective p) : a.points.length ≤ n + 2 := by
  rw [a.large_card h]
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters T)).2
  have ht : 2 * Nat.card T = (letters T).factorial := by
    simpa only [Fintype.card_fin] using GI.Tables.Fixed.Recognition.model_card
      (show 5 ≤ Fintype.card (Fin (letters T)) by rw [Fintype.card_fin]; omega) e
  have hk := Nat.card_le_card_of_injective _ hp
  rw [Nat.card_perm,Nat.card_fin] at hk
  by_contra! hn
  have hl := (Nat.factorial_lt (by omega : 0 < n+2)).mpr hn
  have hu : 2 * n.factorial ≤ (n+2).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_succ _))
  omega

end GI.Faithful.Rows.Alphabet
