import GIReduce.LogSquared.Classical.Selection

/-!
# Row orders from the list of field elements

Prepend one coordinate at each rank. The only input order is the
one on the field, and every tuple occurs once.
-/

namespace GI.LogSquared.Classical.Natural.Sums
variable {F : Type}

def Enumeration.transfer {A B : Type*} (e : Enumeration A) (f : A ≃ B) : Enumeration B where
  items := e.items.map f
  distinct := e.distinct.map f.injective
  full b := List.mem_map.mpr ⟨f.symm b,e.full _,f.apply_symm_apply _⟩

def Enumeration.pair {A B : Type*} (a : Enumeration A) (b : Enumeration B) :
    Enumeration (A × B) where
  items := a.items.product b.items
  distinct := a.distinct.product b.distinct
  full z := List.mem_product.mpr ⟨a.full z.1,b.full z.2⟩

def single : F ≃ (Unit → F) where
  toFun x := fun _ => x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := by funext i; cases i; rfl

def prepend (i : ℕ) : F × (Ix i → F) ≃ (Unit ⊕ Ix i → F) where
  toFun z := Sum.elim (fun _ => z.1) z.2
  invFun f := (f (.inl ()),fun j => f (.inr j))
  left_inv _ := rfl
  right_inv _ := by
    funext j
    cases j with
    | inl u => cases u; rfl
    | inr => rfl

def directions (a : Enumeration F) : (i : ℕ) → Enumeration (Ix i → F)
  | 0 => a.transfer single
  | i+1 => (a.pair (directions a i)).transfer (prepend i)

theorem directions_length [Fintype F] (a : Enumeration F) (i : ℕ) :
    (directions a i).items.length = (Fintype.card F)^(i+1) := by
  classical
  have he : (directions a i).items.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr ((directions a i).full x)
  rw [← List.toFinset_card_of_nodup (directions a i).distinct,he,Finset.card_univ,
    Fintype.card_fun,ix_card]

end GI.LogSquared.Classical.Natural.Sums

