import GIReduce.Bound.Ordinary.Elementary.Subsource

/-!
# Simultaneous copies of a permutation source

Take independent copies of the additive source and lift every
operator diagonally by conjugation. The permutation degree grows
linearly in the number of copies. Submodules of this product are
covered by the same degree bound.
-/

noncomputable section

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D V W : Type} [Group H] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} (S : Origin H ρ) (I : Type)

def diagonal (ρ : LinearRight (ZMod p) D V) : LinearRight (ZMod p) D (I → V) where
  act g := LinearMap.pi (fun i => (ρ.act g).comp (LinearMap.proj i))
  act_one x := funext fun i => ρ.act_one (x i)
  act_mul g h x := funext fun i => ρ.act_mul g h (x i)

def copyGroup : Subgroup (I → H) where
  carrier := {f | ∀ i, f i ∈ S.A}
  one_mem' _ := S.A.one_mem
  mul_mem' hf hg i := S.A.mul_mem (hf i) (hg i)
  inv_mem' hf i := S.A.inv_mem (hf i)

def entry (f : S.copyGroup I) (i : I) : S.A := ⟨f.val i,f.property i⟩

def copied (f : S.copyGroup I) : I → V := fun i => S.project (S.entry I f i)

theorem copy_realizes {g : D} {u : H} (hu : Realizes H ρ S.A S.project u g) :
    Realizes (I → H) (diagonal I ρ) (S.copyGroup I) (S.copied I) (fun _ => u) g := by
  intro f
  choose a ha hp using fun i => hu (S.entry I f i)
  let y : S.copyGroup I := ⟨fun i => (a i).val,fun i => (a i).property⟩
  exact ⟨y,funext ha,funext hp⟩

def copies : Origin (I → H) (diagonal I ρ) where
  A := S.copyGroup I
  project := S.copied I
  mul f g := funext fun i => S.mul (S.entry I f i) (S.entry I g i)
  onto x := by
    choose a ha using fun i => S.onto (x i)
    exact ⟨⟨fun i => (a i).val,fun i => (a i).property⟩,funext ha⟩
  lift g := by
    obtain ⟨u,h,h'⟩ := S.lift g
    exact ⟨fun _ => u,S.copy_realizes I h,S.copy_realizes I h'⟩

def embedded (σ : LinearRight (ZMod p) D W) (e : W →ₗ[ZMod p] (I → V))
    (hi : Function.Injective e) (he : ∀ (g : D) w i, e (σ.act g w) i = ρ.act g (e w i)) :
    Origin (I → H) σ :=
  (S.copies I).subsource e σ (MonoidHom.id _) hi fun g w => funext fun i => (he g w i).symm

variable {X : Type} (π : H →* Equiv.Perm X)

def copyAction : RightAction (I → H) (I × X) where
  act x f := (x.1,(RightAction.ofPerm π).act x.2 (f x.1))
  act_one _ := Prod.ext rfl ((RightAction.ofPerm π).act_one _)
  act_mul _ _ _ := Prod.ext rfl ((RightAction.ofPerm π).act_mul _ _ _)

theorem copy_faithful (hπ : Function.Injective π) :
    Function.Injective (copyAction I π).toPerm := by
  intro f g h
  funext i
  apply hπ
  rw [← RightAction.toPerm_ofPerm π]
  exact Equiv.ext fun x => congrArg Prod.snd
    (congrArg (fun p : Equiv.Perm (I × X) => p (i,x)) h)

end GI.Vector.Source.Origin
