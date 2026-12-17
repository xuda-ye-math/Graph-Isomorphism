import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Dimensions
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Letters

/-!
# Two faithful encodings of the position kernel

The base of the wreath product gives one injection. The other
records the restrictions of lifts to the individual vector
summands. Equal records force the ratio to fix the orbit sum
pointwise, and hence give equal elements of the permutation image.
The chosen lifts in this counting argument do not enter the solver.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

def positionImage : (w.orbitAut s O).range →* Equiv.Perm (w.OrbitPosition s O) :=
  (Wreath.projection _ _).comp (w.orbitAut s O).range.subtype

theorem positionKernel_aut :
    Nat.card (w.positionImage s O).ker ≤
      Nat.card (MulAut (w.Reference s O)) ^ w.positionCount s O := by
  let z := fun a : (w.positionImage s O).ker => a.val.val.base
  have hi : Function.Injective z := by
    intro a b he
    exact Subtype.ext (Subtype.ext (Wreath.ext he ((show a.val.val.outer = 1 from a.property).trans
      (show b.val.val.outer = 1 from b.property).symm)))
  rw [w.positionCount_eq,← Nat.card_fun]
  exact Nat.card_le_card_of_injective z hi

theorem positionKernel_fix (g : w.OrbitStab s O) (hg : (w.orbitAut s O g).outer = 1)
    (i : w.OrbitPosition s O) (v : N.V) (hv : v ∈ w.system.piece i.val) :
    N.action.act g.val v ∈ w.system.piece i.val := by
  have he := (w.orbitAut_outer s O g).mp hg i
  change w.system.labels.act i.val g.val = i.val at he
  exact he ▸ w.system.moved i.val g.val v hv

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
include hs hn

theorem positionKernel_detect (g h : w.OrbitStab s O)
    (hf : ∀ i : w.OrbitPosition s O, ∀ v ∈ w.system.piece i.val,
      N.action.act g.val v = N.action.act h.val v) :
    w.orbitAut s O g = w.orbitAut s O h := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,
    w.orbitAut_kernel,← w.orbit_affine_kernel s O hs hn,w.orbit_kernel_iff s O hs hn]
  have he : (w.orbitSystem s).piece O ≤
      LinearMap.ker (N.action.act (g.val*h.val⁻¹) - LinearMap.id) := by
    rw [w.orbit_piece s O hs hn]
    refine iSup₂_le fun i hi v hv => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,
      N.action.act_mul,hf ⟨i,hi⟩ v hv,← N.action.act_mul,mul_inv_cancel,N.action.act_one]
  intro v hv
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he hv))

theorem positionKernel_linear :
    Nat.card (w.positionImage s O).ker ≤
      (p ^ (w.positionDimension ^ 2)) ^ w.positionCount s O := by
  classical
  choose lift hl using fun a : (w.positionImage s O).ker => a.val.property
  have hf (a : (w.positionImage s O).ker) : (w.orbitAut s O (lift a)).outer = 1 := by
    rw [hl]
    exact a.property
  let z (a : (w.positionImage s O).ker) (i : w.OrbitPosition s O) :
      Module.End (ZMod p) (w.system.piece i.val) :=
    (N.action.act (lift a).val).restrict (fun v hv => w.positionKernel_fix s O _ (hf a) i v hv)
  have hi : Function.Injective z := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    rw [← hl,← hl]
    exact w.positionKernel_detect s O hs hn _ _ fun i v hv =>
      congrArg Subtype.val (DFunLike.congr_fun (congrFun he i) (⟨v,hv⟩ : w.system.piece i.val))
  let endFinite (i : w.OrbitPosition s O) : Finite (Module.End (ZMod p) (w.system.piece i.val)) :=
    Finite.of_injective (fun f : Module.End (ZMod p) (w.system.piece i.val) =>
      (f : w.system.piece i.val → w.system.piece i.val)) (fun _ _ h => LinearMap.ext (congrFun h))
  apply (Nat.card_le_card_of_injective z hi).trans
  rw [Nat.card_pi]
  have ht (i : w.OrbitPosition s O) :
      Nat.card (Module.End (ZMod p) (w.system.piece i.val)) = p ^ (w.positionDimension ^ 2) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,Module.finrank_linearMap,
      w.positionDimension_eq,pow_two]
  simp_rw [ht]
  rw [Finset.prod_const,Finset.card_univ,w.positionCount_eq,Nat.card_eq_fintype_card]

end GI.Vector.Affine.Job.Seed
