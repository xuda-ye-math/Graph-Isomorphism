import GITheory.Auxiliary.SingleExponential.Central.Positions

/-!
# Computing the projection onto a complement

The quotient determines the projection uniquely. On a given element,
multiply by one inverse relabelling per factor, keeping a fixed odd
swap precisely when the original relabelling was odd.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

open GI.Simple

variable {A : Type} [Group A] (L : Layer A)

def project : A →* L.K :=
  L.complement.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' L.N)

theorem project_apply (k : L.K) : L.project k.val = k :=
  L.complement.symm.QuotientMulEquiv.apply_symm_apply k

theorem project_onto : Function.Surjective L.project := fun k => ⟨_,L.project_apply k⟩

theorem corrected (g : A) (σ : L.I → Equiv.Perm (Fin L.n))
    (hσ : ∀ i, L.change g i = MulAut.conjNormal (σ i)) :
    (L.project g).val = g * (L.e.symm (fun i => correction L.distinct (σ i))).val := by
  let z := fun i => correction L.distinct (σ i)
  let n := L.e.symm z
  have hk : g * n.val ∈ L.K := by
    intro i
    rw [map_mul,conjugation_inner,transition_mul,transition_inner,factorPerm_conj,
      Equiv.Perm.one_apply,show L.e n = z from L.e.apply_symm_apply _]
    change L.change g i * MulAut.conj (z i) ∈ _
    rw [hσ]
    exact adjusted L.distinct (σ i)
  let k : L.K := ⟨_,hk⟩
  have he : L.project k.val = L.project g := by
    change L.project (g * n.val) = _
    have hn : L.project n.val = 1 := by
      unfold project
      rw [MonoidHom.comp_apply,show QuotientGroup.mk' L.N n.val = 1 from
        (QuotientGroup.eq_one_iff _).mpr n.property,map_one]
    rw [map_mul,hn,mul_one]
  exact congrArg Subtype.val (he.symm.trans (L.project_apply k))

theorem at_slot (i j : L.I) (x : L.T) :
    L.e (L.slot i x) j = if j = i then x else 1 := by
  have he : L.e (L.slot i x) = Pi.mulSingle (M := fun _ => L.T) i x :=
    L.e.apply_symm_apply _
  rw [he]
  by_cases h : j = i <;> simp [h]

private theorem at_index (z : L.I → L.T) (l : List L.I) (hd : l.Nodup) (i : L.I) :
    L.e (l.map (fun j => L.slot j (z j))).prod i = if i ∈ l then z i else 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hd
    have hs : L.e (L.slot j (z j)) = Pi.mulSingle (M := fun _ => L.T) j (z j) :=
      L.e.apply_symm_apply _
    rw [List.map_cons,List.prod_cons,map_mul,Pi.mul_apply,hs,ih hn]
    by_cases he : i = j
    · subst i
      simp [hne]
    simp [he]

theorem pack (z : L.I → L.T) (l : List L.I) (hd : l.Nodup) (hc : ∀ i, i ∈ l) :
    (l.map (fun i => L.embed i (z i))).prod = (L.e.symm z).val := by
  have he : (l.map (fun i => L.slot i (z i))).prod = L.e.symm z := by
    apply L.e.injective
    rw [L.e.apply_symm_apply]
    funext i
    rw [L.at_index z l hd i,ite_eq_left (hc i)]
  have h := congrArg L.N.subtype he
  rw [map_list_prod,List.map_map] at h
  exact h

end GI.Auxiliary.SingleExponential.Central.Layer
