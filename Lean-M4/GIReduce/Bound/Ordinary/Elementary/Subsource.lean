import GIReduce.Bound.Ordinary.Elementary.Origin

/-!
# A permutation source on a stable subspace

Take the inverse image of the subspace in the additive source.
Each old conjugator normalizes that inverse image. The ambient
permutation degree is unchanged.
-/

noncomputable section

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V W : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} (S : Origin H ρ)
    (e : W →ₗ[ZMod p] V)

def cut : Subgroup H where
  carrier := {g | ∃ a : S.A, a.val = g ∧ S.project a ∈ LinearMap.range e}
  one_mem' := ⟨1,rfl,0,by rw [map_zero,S.identity]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,x,hx⟩ ⟨b,rfl,y,hy⟩
    exact ⟨a*b,rfl,x+y,by rw [map_add,hx,hy,S.mul]⟩
  inv_mem' := by
    rintro _ ⟨a,rfl,x,hx⟩
    exact ⟨a⁻¹,rfl,-x,by rw [map_neg,hx,S.inverse]⟩

theorem cut_le : S.cut e ≤ S.A := by
  rintro _ ⟨a,rfl,_⟩
  exact a.property

theorem cut_value (x : S.cut e) :
    ∃ w, e w = S.project (Subgroup.inclusion (S.cut_le e) x) := by
  obtain ⟨a,ha,w,hw⟩ := x.property
  exact ⟨w,hw.trans (congrArg S.project (Subtype.ext ha))⟩

def read (x : S.cut e) : W := Classical.choose (S.cut_value e x)

theorem read_eq (x : S.cut e) (a : S.A) (ha : a.val = x.val) :
    e (S.read e x) = S.project a :=
  (Classical.choose_spec (S.cut_value e x)).trans
    (congrArg S.project (Subtype.ext ha.symm))

variable (σ : LinearRight (ZMod p) E W) (φ : E →* D)
    (hi : Function.Injective e)
    (he : ∀ (g : E) w, ρ.act (φ g) (e w) = e (σ.act g w))

include hi he in
theorem cut_realizes {g : E} {u : H} (hu : Realizes H ρ S.A S.project u (φ g)) :
    Realizes H σ (S.cut e) (S.read e) u g := by
  intro a
  let x := Subgroup.inclusion (S.cut_le e) a
  obtain ⟨y,hy,hp⟩ := hu x
  have h : e (σ.act g (S.read e a)) = S.project y := by
    rw [← he,S.read_eq e a x rfl,hp]
  let b : S.cut e := ⟨y.val,y,rfl,_,h⟩
  exact ⟨b,hy,hi ((S.read_eq e b y rfl).trans h.symm)⟩

def subsource (hi : Function.Injective e)
    (he : ∀ (g : E) w, ρ.act (φ g) (e w) = e (σ.act g w)) : Origin H σ where
  A := S.cut e
  project := S.read e
  mul x y := by
    apply hi
    let i := Subgroup.inclusion (S.cut_le e)
    rw [S.read_eq e (x*y) (i (x*y)) rfl,map_add,S.read_eq e x (i x) rfl,
      S.read_eq e y (i y) rfl,map_mul,S.mul]
  onto w := by
    obtain ⟨a,ha⟩ := S.onto (e w)
    let b : S.cut e := ⟨a.val,a,rfl,w,ha.symm⟩
    exact ⟨b,hi ((S.read_eq e b a rfl).trans ha)⟩
  lift g := by
    obtain ⟨u,hu,hu'⟩ := S.lift (φ g)
    exact ⟨u,S.cut_realizes e σ φ hi he hu,
      S.cut_realizes e σ φ hi he (by rw [map_inv]; exact hu')⟩

end GI.Vector.Source.Origin
