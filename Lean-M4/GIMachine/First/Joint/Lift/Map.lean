import GIMachine.First.Joint.Lift.Cell

/-!
# Mapping a numbered optional coset

A table formula which works after reindexing can be used on each
generator under the list binder, then on the representative. This
covers the projection of a reply from a joint action.
-/

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables
open GI.Faithful (Perm Payload)

variable {α : Type} {Γ : Context α} {s b : α → ℕ}
    {c : ∀ a, Answer (Perm (s a))}

theorem map_word (φ : ∀ a, Perm (s a) → Perm (b a))
    (hφ : ∀ {β : Type} {Δ : Context β} (g : β → α) (p : ∀ i, Perm (s (g i))),
      Num Δ (s ∘ g) → Num Δ (b ∘ g) → Scan.Table Δ p →
        Scan.Table Δ (fun i => φ (g i) (p i)))
    (hs : Num Γ s) (hb : Num Γ b)
    (hc : Word Γ (fun a => (Payload.cosetCodec (s a)).option.put (c a))) :
    Word Γ (fun a => (Payload.cosetCodec (b a)).option.put
      ((c a).map (fun z => ⟨z.generators.map (φ a), φ a z.rep⟩))) := by
  obtain ⟨gens,rep⟩ := read_word hs (unwrap_word hs hc)
  let l := fun a => ((c a).getD ⟨[],1⟩).generators
  let k := fun a => (l a).length
  have each := hφ (@Sigma.fst α (fun a => Fin (k a))) (fun i => (l i.1).get i.2)
    (hs.liftFin k) (hb.liftFin k) (gens.entries hs)
  have mapped := Atom.Probe.mapTables (l := l) φ gens.count each
  have shift := hφ id (fun a => ((c a).getD ⟨[],1⟩).rep) hs hb rep
  have present := (Word.bit Γ true).append (Word.append mapped shift)
  apply (hc.iteTop present (Word.bit Γ false)).congr
  intro a
  dsimp only [l,id]
  cases c a <;> rfl

end GI.RAM.First.Joint.Lift
