import GIMachine.First.Atom.Exposure.Result

/-!
# Independent checks of the bottom-section atom formula

Spell out the faithful permutation routine, the visible generator
list and the target word. The audit only assumes a strict upper node.
-/

namespace GI.Verification.FirstExposureAudit

open GI.RAM GI.RAM.First GI.RAM.First.Atom GI.RAM.Formula GI.Tables.Fixed

theorem immediate (u : Exposure.Data) :
    (∀ x y, (u.D.orbits u.φ u.t u.denominator).r x y ↔ x = y) ∧
    u.D.outside ((u.D.orbits u.φ u.t u.denominator).kernel u.s) u.t = none ∧
    u.D.expose u.s u.generated u.φ u.onto u.t u.denominator =
      (u.D.orbits u.φ u.t u.denominator).exposure u.s u.generated u.φ u.proper
        u.subnormal u.exact_kernel :=
  ⟨u.related,u.outside,u.stops⟩

theorem visible (u : Exposure.Data) :
    u.model.gens.map u.view.act = compressGenerators (u.s.map u.D.ρ.toPerm) ∧
    (∀ a : u.model.A, u.D.ρ.toPerm (u.model.lift a) = u.view.act a) ∧
    u.D.ρ.toPerm (u.D.atom u.s u.generated u.φ u.onto u.t u.denominator).val =
      u.view.act (u.view.D.faithfulAtom u.model.gens u.model.generated).val :=
  ⟨u.generators,u.lift_visible,u.result⟩

theorem expanded
    (routine : ∀ {β : Type} {Δ : Context β} (v : β → Atom.View) [∀ b, Nontrivial (v b).G]
      (s : ∀ b, List (v b).G) (hs : ∀ b, listGroup (s b) = ⊤),
      Num Δ (fun b => (v b).n) →
      Word Δ (fun b => (Codec.permutation (v b).n).list.put ((s b).map (v b).act)) →
      Word Δ (fun b => (Codec.permutation (v b).n).put
        ((v b).act ((v b).D.faithfulAtom (s b) (hs b)).val)))
    {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (U : ∀ a, Node (x a))
    (ht : ∀ a, (Node.bot (x a)).group < (U a).group)
    (hn : Num Γ (fun a => (x a).b))
    (hg : Word Γ (fun a => (Codec.permutation (x a).b).list.put
      ((U a).gens.map (x a).P.subtype))) :
    Word Γ (fun a => (Codec.permutation (x a).b).put
      ((Node.bot (x a)).findAtom (U a) (ht a)).elem.val) :=
  Exposure.strict routine x U ht hn hg

#print axioms Exposure.Data.related
#print axioms Exposure.Data.exact_kernel
#print axioms Exposure.Data.outside
#print axioms Exposure.Data.stops
#print axioms Exposure.Data.ordered
#print axioms Exposure.Data.visible
#print axioms Exposure.Data.generators
#print axioms Exposure.Data.result
#print axioms Exposure.bottom_generators
#print axioms Exposure.bottom_result
#print axioms Exposure.compute
#print axioms Exposure.strict
#print axioms Exposure.finder
#print axioms immediate
#print axioms visible
#print axioms expanded

end GI.Verification.FirstExposureAudit
