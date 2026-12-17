import GIMachine.First.Quartic.Radical.Copies
import GIMachine.First.Quartic.Radical.Request

/-!
# Extracting the adjusted packet after preparation

The prefix is four unary fields followed by the chief series, the
radical base and the list of upper endpoints. Each list is traversed
using its own count. The same procedure handles an empty chief series.
-/

noncomputable section

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Upper

def endpoints {d : ℕ} {x : ImageTask d 10} {U : Node x} :
    Fixed.Quartic.Interval x U → List (List (Faithful.Perm x.b))
  | .empty _ => []
  | .nonempty t => Affine.chain t

theorem series_eq {d : ℕ} {x : ImageTask d 10} {U : Node x}
    (q : Fixed.Quartic.Interval x U) :
    series q = (Codec.permutation x.b).list.list.put (endpoints q) := by
  cases q <;> rfl

theorem single_subst {α β : Type} {Γ : Context α} {u v : β → Bits} (f : α → β)
    (run : Word (Restrict.single u) v) (input : Word Γ (fun a => u (f a))) :
    Word Γ (fun a => v (f a)) :=
  input.letWord (run.pull f (fun _ => none) (fun _ _ => rfl))

namespace Request

variable (r : Rates) {α : Type} {Γ : Context α} (y : α → Request)

theorem after_header (hw : Word Γ (fun i => (y i).output r)) :
    Num Γ (fun i => (y i).x.b) ∧
      Word Γ (fun i => series (Fixed.Quartic.prepare r (y i).x).path ++
        (Affine.profile (Fixed.Quartic.prepare r (y i).x).z.toState ++ (y i).table.encode)) := by
  have part : Word Γ (fun i => Codec.nat.put (y i).x.b ++
      (series (Fixed.Quartic.prepare r (y i).x).path ++
       (Affine.profile (Fixed.Quartic.prepare r (y i).x).z.toState ++ (y i).table.encode))) := by
    apply (hw.afterFields (Num.const _ 3)).congr
    intro i
    rw [output,Restrict.after_succ,Restrict.after_succ,Restrict.after_one,
      description,List.append_assoc,List.append_assoc]
  exact ⟨part.headField.congr (fun _ => field_zero _ _),
    (part.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)⟩

theorem suffix (hw : Word Γ (fun i => (y i).output r)) :
    Word Γ (fun i => Affine.profile (Fixed.Quartic.prepare r (y i).x).z.toState) ∧
      Word Γ (fun i => (y i).table.encode) := by
  let q := fun i => Fixed.Quartic.prepare r (y i).x
  obtain ⟨hb,h⟩ := after_header r y hw
  have rows := after_markers (fun i => endpoints (q i).path) hb
    (w := fun i => Affine.profile (q i).z.toState ++ (y i).table.encode)
    (h.congr (fun _ => congrArg (· ++ _) (series_eq _)))
  have last := skip_word hb (rows.congr (fun _ => List.append_assoc _ _ _))
  have markers : Word Γ (fun i => (Codec.permutation (y i).x.b).list.list.put
      (Affine.markers (q i).z.toState) ++ (y i).table.encode) :=
    last.congr (fun _ => skips _ _ _)
  have packet := after_markers (fun i => Affine.markers (q i).z.toState) hb markers
  exact ⟨(Restrict.before_word rows packet).congr (fun _ => Restrict.before_append _ _), packet⟩

theorem recover (hw : Word Γ (fun i => (y i).output r)) :
    Word Γ (fun i => (y i).input) := by
  have hp : Num Γ (fun i => GI.Quartic.requestScale (y i).d) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have hd : Num Γ (fun i => (y i).d) :=
    (hw.field (Num.const _ 1)).congr (fun _ => by rw [output,field_succ,field_zero])
  have hn : Num Γ (fun i => (y i).x.N) :=
    (hw.field (Num.const _ 2)).congr (fun _ => by rw [output,field_succ,field_succ,field_zero])
  exact hp.put.append (hd.put.append (hn.put.append (suffix r y hw).2))

end Request

end GI.RAM.First.Quartic
