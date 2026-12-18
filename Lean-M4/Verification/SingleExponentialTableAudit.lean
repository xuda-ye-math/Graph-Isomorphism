import GIReduce.Table.SingleExponential.Checks
import Isomorphism.SingleExponential.Tables.Ambient
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Lean.Util.CollectAxioms

/-!
# The action of a large alternating section on two-element subsets

This example tests a long primitive orbit, the choice of natural
coordinates for its simple section and a nontrivial kernel upstairs.
A separate two-row table tests correlation and the empty reply.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Verification.SingleExponentialTable
open GI.SingleExponential GI.SingleExponential.Table.Examples
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition
open GI.Vector.Homogeneous.Terminal GI.ChiefStep Equiv MulAction

private abbrev Pairs (d : ℕ) := Set.powersetCard (Fin d) 2
variable {d : ℕ}

private theorem card (d : ℕ) : Nat.card (Pairs d) = d.choose 2 := by
  rw [Pairs,Set.powersetCard.card,Nat.card_fin]

private theorem long (hd : 9 ≤ d) : d < d.choose 2 := by
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left d (show 4 ≤ d - 1 by omega)
  omega

private def number (d : ℕ) : Pairs d ≃ Fin (d.choose 2) :=
  Classical.choice (Finite.card_eq.mp (by rw [card,Nat.card_fin]))

private theorem primitive (hd : 9 ≤ d) : IsPreprimitive (A d) (Pairs d) :=
  Set.powersetCard.isPreprimitive_alternatingGroup (by decide)
    (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega)

private def rho (d : ℕ) : A d →* Perm (Fin (d.choose 2)) :=
  (number d).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (A d) (Pairs d))

private def rows (d : ℕ) : RightAction (GroupAt d) (Fin (d.choose 2)) :=
  RightAction.ofPerm ((rho d).comp (first d))

private theorem trans (hd : 9 ≤ d) (i j : Fin (d.choose 2)) :
    ∃ g, (rows d).act i g = j := by
  have := primitive hd
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A d) ((number d).symm i) ((number d).symm j)
  refine ⟨((g⁻¹,1),1),?_⟩
  rw [rows,RightAction.ofPerm_act]
  change (rho d g⁻¹)⁻¹ i = _
  rw [map_inv,inv_inv]
  change number d (g • (number d).symm i) = j
  rw [hg,Equiv.apply_symm_apply]

private theorem onto (d : ℕ) : Function.Surjective (first d) :=
  fun x => ⟨((x,1),1),rfl⟩

private theorem simple (hd : 9 ≤ d) : IsSimpleGroup (A d) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)

private theorem chief (hd : 9 ≤ d) : ChiefStep (first d).ker ⊤ := by
  have := simple hd
  constructor
  · refine lt_top_iff_ne_top.mpr ?_
    intro h
    obtain ⟨a,ha⟩ := exists_ne (1 : A d)
    obtain ⟨g,rfl⟩ := onto d a
    exact ha (MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top g))
  · intro N hn he _
    rcases (hn.map _ (onto d)).eq_bot_or_eq_top with h|h
    · exact Or.inl (le_antisymm ((Subgroup.map_eq_bot_iff _).mp h) he)
    · right
      rw [← Subgroup.comap_map_eq_self he,h,Subgroup.comap_top]

private def equiv (d : ℕ) : sectionGroup (first d).ker ⊤ ≃* A d :=
  let e : sectionGroup (first d).ker ⊤ = ⊤ := by
    rw [sectionGroup,Subgroup.map_top,MonoidHom.range_eq_top.mpr
      (QuotientGroup.mk'_surjective _)]
  ((MulEquiv.subgroupCongr e).trans Subgroup.topEquiv).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto d))

private def factor (hd : 9 ≤ d) : Factor (d+d+2) (first d).ker ⊤ :=
  ⟨gens _,gens _,generated _,generated _,short _,short _,chief hd⟩

private def sectionAt (hd : 9 ≤ d) : Joint.Section d (d+d+2) (GroupAt d) where
  base := base (by omega : 5 ≤ d)
  length := short _
  n := d.choose 2
  B := (first d).ker
  U := ⊤
  factor := factor hd
  nonabelian := by
    have := simple hd
    have : Group.IsPerfect (A d) := GI.Alternating.perfect (by rw [Nat.card_fin];omega)
    exact fun h => Group.IsPerfect.not_isMulCommutative _ ((equiv d).isMulCommutative.mp h)
  source := rows d
  kernel := by
    rw [rows,RightAction.toPerm_ofPerm]
    intro g hg
    exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one])
  a := ⟨0,((factor hd).orbits (rows d)).count_pos (by have := long hd; omega)⟩

private theorem seed_size (hd : 9 ≤ d) (w : (sectionAt hd).Seed) :
    w.order = Nat.card (A d) := by
  have := simple hd
  have : IsSimpleGroup (sectionAt hd).S := (equiv d).isSimpleGroup
  have ht : w.T = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top w.T).resolve_left fun e =>
    w.nontrivial (Subgroup.mem_bot.mp (e ▸ w.inside))
  rw [w.exact_order,ht,Subgroup.card_top]
  exact Nat.card_congr (equiv d).toEquiv

private theorem parent (hd : 9 ≤ d) (i : Fin (sectionAt hd).n) :
    (sectionAt hd).orbits.layer.parent i = (sectionAt hd).a := by
  let x := sectionAt hd
  obtain ⟨g,hg⟩ := trans hd (x.orbits.child x.a) i
  exact (x.orbits.child_iff _ _).mpr ⟨g,Subgroup.mem_top g,hg⟩

private theorem degree (hd : 9 ≤ d) : (sectionAt hd).degree = d.choose 2 := by
  let x := sectionAt hd
  change (x.orbits.layer.children x.a).points.length = x.n
  have e : (x.orbits.layer.children x.a).points = List.finRange x.n := by
    exact List.filter_eq_self.mpr fun a _ => decide_eq_true (parent hd a)
  rw [e,List.length_finRange]


private theorem faithful (hd : 9 ≤ d) : Function.Injective (rho d) := by
  have := simple hd
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.Normal.eq_bot_or_eq_top (rho d).ker).resolve_right
  intro h
  have := long hd
  let i : Fin (d.choose 2) := ⟨0,by omega⟩
  let j : Fin (d.choose 2) := ⟨1,by omega⟩
  obtain ⟨g,hg⟩ := trans hd i j
  have he : rho d (first d g) = 1 :=
    MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top _)
  rw [rows,RightAction.ofPerm_act,MonoidHom.comp_apply,he,inv_one,Perm.one_apply] at hg
  exact Nat.zero_ne_one (congrArg Fin.val hg)

private theorem image_size (hd : 9 ≤ d) :
    Nat.card (A d) ≤ Nat.card (sectionAt hd).action.toPerm.range := by
  let x := sectionAt hd
  let lift : A d → x.acting := fun g =>
    ⟨((g,1),1),x.inside_parent (Subgroup.mem_top _)⟩
  apply Nat.card_le_card_of_injective (fun g => x.action.toPerm.rangeRestrict (lift g))
  intro a b he
  have eq : x.action.toPerm (lift a) = x.action.toPerm (lift b) := congrArg Subtype.val he
  apply faithful hd
  apply Perm.ext
  intro i
  obtain ⟨k,rfl⟩ := x.orbits.layer.child_index x.a (parent hd i)
  have h := congrArg x.children.atRow (DFunLike.congr_fun eq k)
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,
    x.children.equivariant,x.children.equivariant,RightAction.comap_act,
    RightAction.comap_act] at h
  change (rows d).act (x.children.atRow k) ((a,1),1)⁻¹ =
    (rows d).act (x.children.atRow k) ((b,1),1)⁻¹ at h
  have key (g : A d) (j : Fin (d.choose 2)) :
      (rows d).act j ((g,1),1)⁻¹ = rho d g j := by
    rw [rows,RightAction.ofPerm_act,map_inv,inv_inv]
    rfl
  exact (key a _).symm.trans (h.trans (key b _))

-- Use a size parameter that covers both the ambient presentation and
-- the number of row labels. The exponents are fixed before choosing d.
private theorem wide {k : ℕ} (hd : 9 ≤ d) (hl : 2 ^ (128*(4*(k+1))+5) ≤ d) :
    (sectionAt hd).Wide ((d+2)^3) k := by
  constructor
  · rw [degree]
    exact long hd
  apply lt_of_le_of_lt _ ((large hd hl).trans_le (image_size hd))
  change requestScale d ^ (k+1) * ((d+2)^3)^(k+1) ≤ _
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left (degree_le_request d) 3) (k+1)
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (congrArg (requestScale d ^ ·) (by omega))

private theorem one_component (hd : 9 ≤ d) :
    Factor.ShortPower (sectionAt hd).B (sectionAt hd).U ((d+2)^3) := by
  refine ⟨A d,inferInstance,simple hd,GI.Alternating.perfect
    (by rw [Nat.card_fin]; omega),1,le_rfl,?_,
    ⟨(equiv d).trans (MulEquiv.piUnique (fun _ : Fin 1 => A d)).symm⟩⟩
  have h := Nat.le_pow_clog (by decide : 1 < 2) ((d+2)^3)
  have : 1 < (d+2)^3 := one_lt_pow₀ (by omega) (by decide)
  by_contra! hzero
  rw [show Nat.clog 2 ((d+2)^3) = 0 by omega, pow_zero] at h
  omega


private theorem roomy (hd : 9 ≤ d) :
    16 ≤ (d+2)^3 ∧ d+d+2+1 ≤ (d+2)^3 ∧ (sectionAt hd).n ≤ ((d+2)^3)^4 := by
  have h : d*d ≤ (d+2)^3 := by
    have := Nat.pow_le_pow_right (by omega : 0 < d+2) (by decide : 2 ≤ 3)
    exact le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) this
  have := Nat.mul_le_mul_right d hd
  refine ⟨by omega,by omega,?_⟩
  change d.choose 2 ≤ _
  rw [Nat.choose_two_right]
  have hh := Nat.mul_le_mul_left d (Nat.sub_le d 1)
  exact le_trans (by omega : d * (d-1)/2 ≤ (d+2)^3)
    (Nat.le_self_pow (by decide) _)

private theorem choose_letters (r : Rates) (a k : ℕ)
    (hd : 9 ≤ d) (h : Simple.ExceptionalAut.{0} d a)
    (size : 2 ^ (128 * max (4*(k+1)) (Simple.sparseExponent a 0) + 5) ≤ d) :
    let x := sectionAt hd
    let N := (d+2)^3
    let enough : 5 ≤ d := le_trans (by decide) hd
    IsPreprimitive (A d) (Pairs d) ∧
    (∃ g, g ≠ 1 ∧ g ∈ x.B) ∧
    x.degree = d.choose 2 ∧
    (∃ hw : x.Wide N k,
      (∃ z, ((Joint.OrderLocator.locate r enough h.order).locate x).1 = .letters z) ∧
      (∃ z, ((Joint.OrderLocator.builder r enough h k).build x N hw).1 = some z ∧
        ((Joint.OrderLocator.builder r enough h k).build x N hw).2 ≤
          (Joint.OrderLocator.finalRates r a).localPrice.work.eval (requestScale d) N)) := by
  intro x N enough
  obtain ⟨g,hg,_,hk,_⟩ := hidden d
  have hw : x.Wide N k := wide hd ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 128 (le_max_left _ _)) 5)).trans size)
  refine ⟨primitive hd,⟨g,hg,hk⟩,degree hd,hw,letters_branch r enough h.order x ?_,?_⟩
  · rw [seed_size hd]
    exact large hd ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 128 (le_max_right _ _)) 5)).trans size)
  obtain ⟨hn,hs,ht⟩ := roomy hd
  obtain ⟨z,hz,_,_,hz'⟩ :=
    Joint.OrderLocator.ready (k := k) r enough h x N hw hn hs ht (one_component hd)
  exact ⟨z,hz,hz'⟩

-- No input-dependent cutoff is supplied by the user.
example (h : CFSG) (r : Rates) (k : ℕ) :
    ∃ (d : ℕ) (hd : 9 ≤ d) (_ : (sectionAt hd).Wide ((d+2)^3) k),
      ∃ z, ((Joint.OrderLocator.locate r (le_trans (by decide : 5 ≤ 9) hd)
        h.factors.aut.order).locate (sectionAt hd)).1 = .letters z := by
  let a := max 17408 ((2 * CFSG.rootExponent) ^ 2)
  let t := 2 ^ (128 * max (4*(k+1)) (Simple.sparseExponent a 0) + 5)
  let hd : 9 ≤ t+9 := Nat.le_add_left _ _
  obtain ⟨_,_,_,hw,hl,_⟩ := choose_letters r a k hd h.factors.aut (Nat.le_add_right _ _)
  exact ⟨t+9,hd,hw,hl⟩

section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.TableRAM.Lifted

-- Both the trace and the answer refer to the outer channel with its
-- original generator order. Only the work scale is provided explicitly.
example {α : Type} {Γ : RAM.Formula.Context α} {x : α → Link}
    (degree : Num Γ (fun i => (x i).d)) (scale : Num Γ (fun i => 2 ^ (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (gens : PermList Γ (fun i => (x i).T.gens.map (x i).T.action))
    (sound : ∀ i, (x i).sound) (outside : Link.Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  Link.runAtWork degree scale input gens sound outside

end

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``choose_letters, `GI.Quartic.TableRAM.Lifted.Link.runAtWork,
      `GI.SingleExponential.Table.Examples.beyond,
      `GI.SingleExponential.Table.Examples.all_replies, `GI.SingleExponential.Table.Examples.large_section,
      `GI.SingleExponential.Table.transport_metered, `GI.SingleExponential.Table.provider_metered,
      `GI.Quartic.TableRAM.Lifted.Link.pricedAtRequest,
      `GI.Quartic.TableRAM.Lifted.Link.pricedAtWork] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms choose_letters
#print axioms GI.Quartic.TableRAM.Lifted.Link.runAtWork
#print axioms GI.SingleExponential.Table.Examples.all_replies
#print axioms GI.Quartic.TableRAM.Lifted.Link.pricedAtWork

end GI.Verification.SingleExponentialTable

