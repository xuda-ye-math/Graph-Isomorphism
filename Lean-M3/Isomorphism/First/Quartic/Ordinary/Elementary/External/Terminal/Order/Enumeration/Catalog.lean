import Isomorphism.First.Enumeration.Mixed.Roster.First
import GIMachine.First.Atom.Probe.Tables

/-!
# Selecting a representative by its partial reading

The list may have repeated images, but the least matching index is
well defined. Read that index directly from the table of test bits.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.FirstToken

open Formula Image GI.Faithful EvaluationRAM.Header

variable {α : Type} {Γ : Context α} {n : α → ℕ} {X Y : α → Type}

theorem representativeTable (D : ∀ i, Catalog (X i) (Y i)) (y : ∀ i, Y i)
    (u : ∀ i, X i → Perm (n i)) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (D i).words.map (u i)))
    (compare : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ j, X (e j), Scan.Table Δ (fun j => u (e j) (g j)) →
        Num Δ (fun j => bit ((D (e j)).token (g j) = some (y (e j))))) :
    Scan.Table Γ (fun i => u i ((D i).representative (y i))) := by
  let s := fun i => (D i).words
  let k := fun i => (s i).length
  have hl := Atom.Probe.count (l := s) (f := u) hs
  have hg := Atom.Probe.entries (l := s) (f := u) hs hn
  have bits := compare (under Γ k) (fun j => (s j.1).get j.2) hg
  have ix := find (l := s) (f := fun i => (D i).token) (t := fun i => some (y i))
    (fun i => (D i).present (y i)) hl bits
  exact Atom.Probe.get (l := s) (f := u) hs hn (i := fun i => (D i).first (y i)) ix

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.FirstToken
