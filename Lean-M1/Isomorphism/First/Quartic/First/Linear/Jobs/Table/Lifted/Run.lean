import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.One
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.Compress

/-!
# Executing a projected table over the physical presentation

This step uses only compressed active questions. Every output passed
back to the internal program has its original numbered encoding.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

variable {α β : Type} {Γ : Context α} {x : α → Channel}

def Ports (Γ : Context α) (x : α → Channel) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (addr : Γ.Key → Δ.Key),
    (∀ j b, Δ.val (addr j) b = Γ.val j (e b)) →
    ∀ w : ∀ i, (x (e i)).Ask, (∀ i, (x (e i)).reached (w i)) →
      Word Δ (fun i => (x (e i)).question (w i)) →
      Plays Δ (fun i => (x (e i)).script (w i)) (fun i => (x (e i)).response (w i))

theorem handles (port : Ports Γ x) :
    Handles Γ (fun i => (x i).inner.session)
      (fun i => (x i).inner.session.used (x i).inner.plan) := by
  intro β Δ e addr he q active word
  let w := fun i => (x (e i)).visible (q i) (active i)
  have shortened := Rebase.compress (fun i => (x (e i)).R) (fun i => (q i).val)
    (fun i => (x (e i)).ordinary _ (q i) (active i)) word
  have out := port e addr he w (fun i => (x (e i)).exposed (q i) (active i))
    (shortened.congr fun i => ((x (e i)).question_eq (q i) (active i)).symm)
  exact out.congr (fun i => ((x (e i)).script_eq (q i) (active i)).symm)
    (fun i => ((x (e i)).response_eq (q i) (active i)).symm)

theorem run (compute : Computes) (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => workScale (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (sound : ∀ i, (x i).sound) (port : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  (compute (fun i => (x i).inner) degree scale input
    (fun i => (x i).valid (sound i)) (handles port)).congr
      (fun i => (x i).log_eq.symm) (fun i => (x i).answer_eq.symm)

end GI.Quartic.TableRAM.Lifted

