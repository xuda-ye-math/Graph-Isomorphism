import GIMachine.First.Quartic.Radical.Mark
import GIMachine.First.Quartic.Radical.Joined
import GIMachine.First.Quartic.Radical.Read

/-!
# Recovering the combined action from the emitted profile

The order of upper endpoints determines the order of columns.
Each endpoint pairs with the common base. Recomputing a seed and its
numbered conjugation action yields the same marking as the table
algorithm. This includes the singleton marking of a solvable group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Profile

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic
open GI.RAM.First.Affine.Single

section Columns

variable {d : ℕ} {x : ImageTask d 10} {B : Node x}
    (l : List (Radical.Column B (exponent d)))

def layers := l.map (fun c => Canonical.marking c.step)

theorem combined : combine (layers l) = Canonical.marks l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change (Canonical.marking c.step).join (combine (layers l)) = _
    rw [ih]
    rfl

def index (j : Fin (layers l).length) : Fin l.length :=
  ⟨j.val,by simpa only [layers,List.length_map] using j.isLt⟩

theorem layer_eq (j : Fin (layers l).length) :
    (layers l).get j = Canonical.marking (l.get (index l j)).step := by
  exact List.getElem_map (l := l) (i := j.val) (h := j.isLt)
    (fun c => Canonical.marking c.step)

end Columns

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ i, ImageTask (d i) 10}
    (hd : ∀ i, 5 ≤ d i)
    (s : ∀ i, Radical.State (x i) (exponent (d i)))
    (h : Affine.Data Γ x) (hp : Word Γ (fun i => Affine.profile (s i)))
    (hP : Num Γ (fun i => GI.Quartic.requestScale (d i)))
    (g : ∀ i, (x i).P) (hg : Scan.Table Γ (fun i => (g i).val))

include hd h hp hP hg

theorem entries : Marked (Γ.bindFin fun i => (layers (s i).columns).length)
    (fun j => (layers (s j.1).columns).get j.2) (fun j => g j.1) := by
  let m := fun i => (layers (s i).columns).length
  let jj := fun j : Σ i, Fin (m i) => index (s j.1).columns j.2
  let c := fun j : Σ i, Fin (m i) => (s j.1).columns.get (jj j)
  let z := fun j : Σ i, Fin (m i) => Affine.Chart.Job.mk _ (hd j.1) (x j.1)
    (s j.1).base (c j).upper (c j).step
  have base := (parts s h.size hp).1.liftFin m
  have top := upper (fun j : Σ i, Fin (m i) => s j.1) (h.size.liftFin m)
    (hp.liftFin m) jj (Num.finIndex Γ m)
  have hx : Affine.Chart.Input (Γ.bindFin m) z :=
    ⟨⟨h.toData.liftFin m,h.degree.liftFin m,h.measure.liftFin m,h.scale.liftFin m⟩,base,top⟩
  have he : (fun j : Σ i, Fin (m i) => (layers (s j.1).columns).get j.2) =
      (fun j => Canonical.marking (z j).step) :=
    funext (fun j => layer_eq (s j.1).columns j.2)
  rw [he]
  exact Chart.marked z hx (hP.liftFin m) (fun j => g j.1) (hg.liftFin m)

theorem markings : Marked Γ (fun i => Canonical.marks (s i).columns) g := by
  have hm : Num Γ (fun i => (layers (s i).columns).length) :=
    (count s h.size hp).congr (fun _ => (List.length_map _).symm)
  have e : (fun i => combine (layers (s i).columns)) =
      (fun i => Canonical.marks (s i).columns) := funext fun _ => combined _
  rw [← e]
  exact Collect.joined (fun i => layers (s i).columns) g hm
    (entries hd s h hp hP g hg) (fun i => by rw [combined,Canonical.active])

end GI.RAM.First.Quartic.Profile
