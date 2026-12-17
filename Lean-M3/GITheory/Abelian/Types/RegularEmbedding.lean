import GITheory.Abelian.Types.RegularChild

/-!
# A small ambient source for the denominator query

Evaluation at u vectors embeds the image algebra in a product of u
copies of the original component. Thus a bound on the degree of a
permutation source can be transferred using at most u copies.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} [Finite V]
    (a : Index ρ H) (hs : Semisimple ρ H)

include hs in
theorem embedding :
    ∃ f : (component a).operators →ₗ[F] (Fin (degree a) → part a),
      Function.Injective f ∧ ∀ (g : H) x i,
        f ((lifted (component a)).act g x) i = (component a).act g (f x i) := by
  obtain ⟨n,hn,e,he⟩ := Types.homogeneous hs a
  let b := Module.finBasis F (simple a)
  let w (i : Fin (degree a)) := e (fun _ => b i)
  let f := LinearMap.pi (fun i => (component a).evaluate (w i))
  refine ⟨f,?_,fun _ _ _ => rfl⟩
  intro T U h
  apply block_injective e he ⟨0,hn⟩
  apply b.ext
  intro i
  exact congrArg (fun v => e.symm v ⟨0,hn⟩) (congrFun h i)

end GI.Abelian.Types.Regular
