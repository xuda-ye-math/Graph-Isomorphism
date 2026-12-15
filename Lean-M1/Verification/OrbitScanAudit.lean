import GIReduce.Table.Fixed.Estimates.Orbits.Price

/-!
# Audit of the affine candidate builder

The small test uses the quarter-turn of the plane over the field of
three elements. This action is irreducible. Its orbit of a coordinate
vector lies on the two axes. The scan should find two summands and
six tagged vectors, including two independently tagged zero vectors.
-/

namespace GI.OrbitScanAudit

open GI.Linear GI.Tables.Fixed GI.Tables.Fixed.Represented

abbrev K := ZMod 3
abbrev V := K × K

def turn : V ≃ₗ[K] V where
  toFun v := (-v.2,v.1)
  invFun v := (v.2,-v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp [add_comm]
  map_smul' a v := by simp

def H := listGroup [turn]

def letter : H := ⟨turn,Subgroup.subset_closure (List.mem_singleton_self _)⟩

theorem generated : listGroup [letter] = ⊤ := by
  apply Subgroup.map_injective H.subtype_injective
  rw [← listGroup_map,Subgroup.map_top,Subgroup.subtype_range]
  rfl

def pts : List V := [0,1,2].flatMap fun a => [0,1,2].map fun b => (a,b)

theorem cover : ∀ v, v ∈ pts := by decide

theorem spans : ∀ v : V, v ≠ 0 → ∀ u : V, ∃ a b : K, a • v + b • turn v = u := by decide

theorem irreducible : Irreducible H.subtype := by
  refine ⟨inferInstance,?_⟩
  intro W hw
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  apply Submodule.eq_top_iff'.mpr
  intro u
  obtain ⟨a,b,rfl⟩ := spans v hne u
  exact W.add_mem (W.smul_mem a hv) (W.smul_mem b (hw letter v hv))

def c := Scan.scan [letter] (1,0) pts cover generated irreducible (by decide)

def coords := c.explicit (by decide) pts cover

def rotations : Affine.Chart H H where
  linear := MonoidHom.id _
  shift _ := 0
  cocycle _ _ := by simp
  faithful _ h _ := h

def z := rotations.representation coords (Fin.pos (c.L.number (1,0)))

#guard c.L.n == 2
#guard c.L.number (1,0) == c.L.number (2,0)
#guard c.L.number (1,0) != c.L.number (0,1)
#guard (coords.compute (c.L.number (1,0)) (1,2)).val == (1,0)
#guard (coords.compute (c.L.number (0,1)) (1,2)).val == (0,2)
#guard z.n == 6
#guard (List.finRange z.m).all fun i => z.outer.act i letter != i
#guard (List.finRange z.m).all fun i => (z.layer.children i).points.length == 3

theorem supply {d k u r : ℕ} (hk : 14 + 3*(26+r+u*r) ≤ k+4)
    (h : Simple.SmallPresentations.{0} d (Scales.mk d).P u r)
    (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U) :
    let l := (AffineScan.build x F hf).data
    l.length ≤ x.b ∧ (abelianOrder x.P ≤ x.N ^ (k+4) ∨
      ∃ y ∈ l, y.z.Bounded x.b d (max 2 (26+r+u*r))) :=
  ⟨(AffineScan.build x F hf).length,(AffineScan.build x F hf).complete _ hk
    (h.componentBound (Scales.mk d).P_pos)⟩

end GI.OrbitScanAudit

#print axioms GI.OrbitScanAudit.supply
#print axioms GI.Tables.Fixed.Represented.AffineScan.priced
