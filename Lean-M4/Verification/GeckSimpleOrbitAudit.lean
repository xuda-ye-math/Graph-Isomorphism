import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Squares

/-!
# Audit of the simple orbit formulas

The parameter, both signs, the exact set of fixed products, the
folded Weyl projection and the torus actions are checked together.
-/

namespace GI.Verification.GeckSimpleOrbitAudit

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Finite K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

include h

theorem parameter (g : Rep b K) :
    (g ∈ (⨆ j, ⨆ _ : j ∈ orbit D (source i s), (frame b K j).root) ∧
      ∃ hg : g ∈ group b K, D.twist σ ⟨g,hg⟩ = ⟨g,hg⟩) ↔
    ∃! a : K, (σ ^ (orbit D i.val).card) a = a ∧
      ((List.range (orbit D i.val).card).map
        (fun n => simpleElement ((D.base ^ n) i) s ((σ ^ n) a))).prod = g := by
  rw [← mem_fixedGroup]
  change g ∈ fixedBlock D σ (orb D (source i s)) ↔ _
  rw [mem_fixedBlock_signed h]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val,⟨a.property,ha⟩,fun t ht => ?_⟩
    let y : orbitField D σ i := ⟨t,ht.1⟩
    have he : simpleOrbit D σ i s y = g := ht.2
    exact congrArg Subtype.val (simpleOrbit_injective h D σ i s (he.trans ha.symm))
  rintro ⟨a,⟨ha,he⟩,_⟩
  exact ⟨⟨a,ha⟩,he⟩

theorem reflection :
    ∃ r : monomial b K, r.val ∈ fixedGroup D σ ∧
      r.val ∈ (⨆ O : Orb D, fixedBlock D σ O) ∧
      weylHom b K r = ((List.range (orbit D i.val).card).map
        (fun n => weylGroup.ofIdx P ((D.root ^ n) i.val))).prod := by
  refine ⟨⟨_,orbitWeyl_monomial D K i⟩,orbitWeyl_fixed h D σ i,?_,
    (orbitWeyl_projection D K i).trans (orbitReflection_eq_range _ _)⟩
  exact orbitWeyl_mem h D σ i _ (fun t a =>
    (le_iSup (fixedBlock D σ) (orb D (source i t))) (simpleOrbit_block h D σ i t a))

theorem square_action (c : Coloring b) (u : (orbitField D σ i)ˣ) :
    ∃ d : GI.Geck.Bruhat.diagonal b K, d.val ∈ fixedGroup D σ ∧
      d.val ∈ (⨆ O : Orb D, fixedBlock D σ O) ∧
      ∀ a, d.val * simpleOrbit D σ i s a * d.val⁻¹ =
        simpleOrbit D σ i s (u.val^2 * a) := by
  obtain ⟨d,hd,he⟩ := orbitCharacter_square h D σ i s u
  refine ⟨⟨d.val,d.property.1⟩,d.property.2,hd,fun a => ?_⟩
  have ha := simpleOrbit_conj c D σ i s d a
  rw [he,Units.val_pow_eq_pow_val] at ha
  exact ha

theorem constant_action (c : Coloring b) (u : Kˣ) (hu : σ u.val = u.val) :
    ∃ d : GI.Geck.Bruhat.diagonal b K, d.val ∈ fixedGroup D σ ∧
      d.val ∈ (⨆ O : Orb D, fixedBlock D σ O) ∧
      ∀ j (C : Frame b K j) a, d.val * C.element a * d.val⁻¹ =
        C.element ((u ^ (∑ k ∈ orbit D i.val, P.pairing j k)).val * a) := by
  obtain ⟨d,hd,he⟩ := rootCharacter_orbitTorus_const h D σ i u hu
  refine ⟨⟨d.val,d.property.1⟩,d.property.2,hd,fun j C a => ?_⟩
  have ha := C.conj_element c ⟨d.val,d.property.1⟩ a
  rw [he] at ha
  exact ha

#print axioms orbit_simple_commute
#print axioms simpleOrbit_add
#print axioms simpleOrbit_injective
#print axioms simpleOrbit_fixed
#print axioms simpleOrbit_block
#print axioms mem_fixedBlock_signed
#print axioms mem_fixedBlock_simple
#print axioms mem_fixedBlock_negative
#print axioms orbitWeyl_projection
#print axioms orbitWeyl_fixed
#print axioms orbitTorus_fixedH
#print axioms orbitTorus_roots
#print axioms rootCharacter_orbitTorus_const
#print axioms simpleOrbit_conj
#print axioms orbitCharacter_square
#print axioms parameter
#print axioms reflection
#print axioms square_action
#print axioms constant_action

end GI.Verification.GeckSimpleOrbitAudit
