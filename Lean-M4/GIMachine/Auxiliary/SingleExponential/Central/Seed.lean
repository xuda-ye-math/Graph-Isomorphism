import GIReduce.Auxiliary.SingleExponential.Central.Alphabet
import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Component
import GITheory.Auxiliary.SingleExponential.Central.Layer
import GIMachine.First.Atom.View

/-!
# Extracting a simple alternating factor

Two normal closures of the faithful atom give a minimal normal subgroup
and one simple direct factor. Both lists keep the original permutation
domain. Recognition uses the second list, in its computed order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Service GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential
open GI.Tables.Fixed GI.MinimalNormal

structure Seed where
  v : First.Atom.View
  [finite : Finite v.G]
  [nontrivial : Nontrivial v.G]
  series : Forest.Series v.G
  s : List v.G
  top : listGroup s = ⊤

attribute [instance] Seed.finite Seed.nontrivial

namespace Seed

variable (u : Seed)

abbrev atom := u.v.D.faithfulAtom u.s u.top

abbrev N := Atoms.hull u.atom.val

abbrev T := Atoms.component u.atom.val

instance perfectN : Group.IsPerfect u.N := (u.series.normal u.N).perfect

theorem minimal : MinimalNormal u.N := Atoms.minimal_hull u.atom.property u.perfectN

instance nontrivialN : Nontrivial u.N := u.N.nontrivial_iff_ne_bot.mpr u.minimal.nontrivial

theorem component : MinimalNormal u.T := Atoms.minimal_component u.atom.property u.perfectN

instance simple : IsSimpleGroup u.T := (Atoms.component_structure u.atom.property u.perfectN).1

instance perfect : Group.IsPerfect u.T := (Atoms.component_structure u.atom.property u.perfectN).2

abbrev upper := u.v.restrict u.N

abbrev localView := u.upper.restrict u.T

abbrev first := u.v.D.normal u.s [u.atom.val]

theorem first_eq : listGroup u.first = u.N := by
  rw [first,u.v.D.normal_eq u.top]
  exact congrArg Subgroup.normalClosure (Set.ext fun _ => List.mem_singleton)

abbrev roots := fullList u.N u.first u.first_eq

theorem full : listGroup u.roots = ⊤ := fullList_eq _ _ _

abbrev second := u.upper.D.normal u.roots [Atoms.element u.atom.val]

theorem second_eq : listGroup u.second = u.T := by
  rw [second,u.upper.D.normal_eq u.full]
  exact congrArg Subgroup.normalClosure (Set.ext fun _ => List.mem_singleton)

abbrev generators := fullList u.T u.second u.second_eq

theorem generated : listGroup u.generators = ⊤ := fullList_eq _ _ _

theorem letters : 1024 ≤ GI.Height.letters u.T := by
  obtain ⟨n,hn,⟨e⟩⟩ := Forest.Series.simple.mp ((u.series.normal u.N).normal u.T)
  rwa [GI.Height.letters_eq (by omega : 5 ≤ n) e]

theorem nine : 9 ≤ GI.Height.letters u.T := (by decide : 9 ≤ 1024).trans u.letters

abbrev alpha := GI.Faithful.Rows.Alphabet.compute u.generators u.generated u.localView.D

abbrev n := u.alpha.points.length

theorem large : 1024 ≤ u.n := u.letters.trans (u.alpha.large_card u.nine).ge

theorem bound : u.n ≤ u.v.n + 2 := u.alpha.degree_bound u.nine u.localView.act u.localView.faithful

abbrev model : u.T ≃* alternatingGroup (Fin u.n) := u.alpha.naturalEquiv u.nine

end Seed

end GI.RAM.Auxiliary.SingleExponential.Layers
