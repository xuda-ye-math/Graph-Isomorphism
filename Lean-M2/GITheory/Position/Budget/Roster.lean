import GITheory.Position.Budget.Table
import GITheory.Position.Batches.Rows

/-!
# Numbered rows and the inducing action on positions

An embedding into the symmetric group on the underlying positions
suffices for the row action, even after restricting to any one orbit.
-/

namespace GI.Position.BudgetTest

open Tables Batches

variable {S X : Type} [Group S] [DecidableEq X] (xs : List X) (t : ℕ)
  (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card X) (hs : xs.Nodup)

def points : List (Eligible X t) :=
  (rows xs t).attachWith (Admissible (Nat.card X) t) (by
    intro r hr
    rw [← hn]
    exact (mem_rows xs t hx r).mp hr)

theorem mem_points (i : Eligible X t) : i ∈ points xs t hx hn := by
  rw [points,List.mem_attachWith,mem_rows _ _ hx,hn]
  exact i.property

def roster (ρ : RightAction S (Eligible X t)) : Roster ρ where
  points := points xs t hx hn
  distinct := by
    apply List.Nodup.of_map Subtype.val
    rw [points,List.attachWith_map_subtype_val]
    exact rows_nodup xs t hs
  closed _ _ _ := mem_points _ _ _ _ _

theorem roster_size (ρ : RightAction S (Eligible X t)) :
    (roster xs t hx hn hs ρ).points.length ≤ 2^rowLog (Nat.card X) t := by
  dsimp only [roster,points]
  rw [List.length_attachWith, ← hn]
  exact rows_length _ _

variable {A T : Type} [Group A] [Group T] (f : S →* Wreath A X)

def positionHom : S × T →* Equiv.Perm X :=
  ((Wreath.projection A X).comp f).comp (MonoidHom.fst _ _)

def underlying : RightAction (positionHom (T := T) f).range (Row X) where
  act i g := (i.1.map (g.val⁻¹).toEmbedding, i.2.1.map (g.val⁻¹).toEmbedding,
    i.2.2.map (g.val⁻¹).toEmbedding)
  act_one i := by
    ext <;> simp <;> rfl
  act_mul i g h := by
    obtain ⟨p,rfl⟩ := (positionHom (T := T) f).rangeRestrict_surjective g
    obtain ⟨q,rfl⟩ := (positionHom (T := T) f).rangeRestrict_surjective h
    rw [← map_mul]
    exact (action f).act_mul i p.1 q.1

def projected : RightAction (positionHom (T := T) f).range (Eligible X t) where
  act r g := ⟨(underlying f).act r.val g,by
    obtain ⟨p,rfl⟩ := (positionHom (T := T) f).rangeRestrict_surjective g
    exact admissible f r.property p.1⟩
  act_one i := Subtype.ext ((underlying _).act_one i.val)
  act_mul i g h := Subtype.ext ((underlying _).act_mul i.val g h)

abbrev firstAction := (eligible f t).comap (MonoidHom.fst S T)

def projectedRows (p : Roster (firstAction (T := T) t f)) : Roster (projected t (T := T) f) :=
  projectRows p _ (positionHom f).rangeRestrict_surjective _ (fun _ _ => rfl)

theorem projected_move (p : Roster (firstAction (T := T) t f)) (i : p.Index) (g : S × T) :
    (projectedRows t f p).action.act i ((positionHom f).rangeRestrict g) = p.action.act i g :=
  projectRows_act p _ _ _ _ i g

def projectedOrbit (p : Roster (firstAction (T := T) t f)) (q : Roster p.action) :
    Roster (projectedRows t f p).action :=
  projectRows q _ (positionHom f).rangeRestrict_surjective _ (projected_move t f p)

theorem projectedOrbit_move (p : Roster (firstAction (T := T) t f)) (q : Roster p.action)
    (i : q.Index) (g : S × T) :
    (projectedOrbit t f p q).action.act i ((positionHom f).rangeRestrict g) = q.action.act i g :=
  projectRows_act q _ _ _ _ i g

end GI.Position.BudgetTest
