import GIMachine.Auxiliary.SingleExponential.Central.Orbit
import GIMachine.First.Atom.Result
import GIMachine.First.Image.Normal
import GIMachine.First.Affine.Chart.Seed.Stages

/-!
# Finding all simple factors on the permutation tape

Use two successive normal closures of a faithful atom, preserving
generator order. The orbit search compares reached factors with one
subgroup membership test per pair of representatives.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Layers

open Formula First First.Image GI.Service
open GI.Vector.Homogeneous.Split GI.Auxiliary.SingleExponential

open scoped Classical

structure Visible {α : Type} (Γ : Context α) (u : α → Seed) : Prop where
  degree : Num Γ (fun i => (u i).v.n)
  roots : PermList Γ (fun i => (u i).s.map (u i).v.act)

private theorem closure {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (x : ∀ i, (v i).G)
    (hn : Num Γ (fun i => (v i).n)) (hs : PermList Γ (fun i => (s i).map (v i).act))
    (hx : Scan.Table Γ (fun i => (v i).act (x i))) :
    PermList Γ (fun i => ((v i).D.normal (s i) [x i]).map (v i).act) := by
  apply Word.congr (hs.normal ((PermList.empty _).cons hx) hn)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (normal_map (v i).D.ρ (v i).D.faithful (v i).D.points (v i).D.covers
      (v i).act (v i).faithful (v i).size (s i) [x i]).symm

private theorem restrict {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (K : ∀ i, Subgroup (v i).G) (e : ∀ i, listGroup (s i) = K i)
    (hs : PermList Γ (fun i => (s i).map (v i).act)) :
    PermList Γ (fun i => (fullList (K i) (s i) (e i)).map ((v i).restrict (K i)).act) := by
  apply Word.congr hs
  intro i
  change _ = (Codec.permutation _).list.put
    ((liftList (K i) (s i) (e i).le).map ((v i).act ∘ (K i).subtype))
  rw [← List.map_map,liftList_map]

namespace Visible

variable {α β : Type} {Γ : Context α} {Δ : Context β} {u : α → Seed} (h : Visible Γ u)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) : Visible Δ (fun i => u (e i)) :=
  ⟨h.degree.pull e r he,Word.pull h.roots e r he⟩

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => u z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem atom : Scan.Table Γ (fun i => (u i).v.act (u i).atom.val) :=
  Atom.faithful (fun i => (u i).v) (fun i => (u i).s) (fun i => (u i).top) h.degree h.roots

theorem upper : PermList Γ (fun i => (u i).roots.map (u i).upper.act) :=
  restrict (fun i => (u i).v) (fun i => (u i).first) (fun i => (u i).N)
    (fun i => (u i).first_eq) (closure (fun i => (u i).v) (fun i => (u i).s)
      (fun i => (u i).atom.val) h.degree h.roots h.atom)

theorem second : PermList Γ (fun i => (u i).second.map (u i).upper.act) :=
  closure (fun i => (u i).upper) (fun i => (u i).roots)
    (fun i => Atoms.element (u i).atom.val) h.degree h.upper h.atom

theorem generators : PermList Γ (fun i => (u i).generators.map (u i).localView.act) :=
  restrict (fun i => (u i).upper) (fun i => (u i).second) (fun i => (u i).T)
    (fun i => (u i).second_eq) h.second

theorem compare : Affine.Chart.Seed.Matches Γ (fun i => (u i).shift) (fun i => (u i).T)
    (fun i => (u i).v.act) := by
  intro β Δ e r he g y hg hy
  have a := h.pull e r he
  have d := a.degree
  have t := hg.mul (hy.inv d) d
  have c := ((t.inv d).mul a.atom d).mul t d
  apply (a.second.member c d).congr
  intro i
  apply congrArg bit
  apply propext
  let w := u (e i)
  let x := MulAut.conjNormal (g i * (y i)⁻¹)⁻¹ (Atoms.element w.atom.val)
  have hx : w.upper.act x = (w.v.act (g i) * (w.v.act (y i))⁻¹)⁻¹ * w.v.act w.atom.val *
      (w.v.act (g i) * (w.v.act (y i))⁻¹) := by
    change w.v.act x.val = _
    unfold x
    rw [MulAut.conjNormal_apply,inv_inv]
    simp only [map_mul,map_inv,Atoms.element]
  change _ ↔ w.moved (g i) = w.moved (y i)
  rw [w.same,← hx,listGroup_map]
  exact (Subgroup.mem_map_iff_mem (K := listGroup w.second) (x := x) w.upper.faithful).trans
    (by rw [w.second_eq]; exact Iff.rfl)

theorem representatives : PermList Γ (fun i => (u i).reps.map (u i).v.act) := by
  have hc : Num Γ (fun i => (u i).v.n ^ 2) :=
    (h.degree.mul h.degree).congr (fun i => (pow_two _).symm)
  exact Affine.Chart.Seed.stages (fun i => (u i).shift) (fun i => (u i).T)
    (fun i => (u i).v.act) (fun i => (u i).s) h.degree hc h.roots
    (fun i => (u i).covers.1) h.compare

theorem count : Num Γ (fun i => (u i).reps.length) :=
  Atom.Probe.length (fun i => (u i).v) (fun i => (u i).reps) h.representatives

end Visible

end GI.RAM.Auxiliary.SingleExponential.Layers
