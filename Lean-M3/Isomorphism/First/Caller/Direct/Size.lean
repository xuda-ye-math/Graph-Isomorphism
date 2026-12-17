import Isomorphism.First.Caller.Direct.Labels

/-!
# Input size for the order locator

Each of the two additional lists has at most the square of the
faithful degree many entries, with both permutations attached.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.Tables
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)

theorem list_size (l : List x.acting) (hl : l.length ≤ p^2) :
    (factorList (Fixed.task x) l).length ≤ (span R t)^28 := by
  let M := span R t
  have hn : 16 ≤ M := minimum R t
  have hp : p+1 ≤ M := by have := t.header R; unfold M span; omega
  have hb : (Fixed.task x).b+1 ≤ M := degree x
  have hu : M ≤ M^2 := Nat.le_self_pow (by decide) _
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2*5 ≤ 28))
  rw [Nat.pow_mul]
  apply Size.columns (by omega) (hp.trans hu) (hb.trans hu)
  rw [List.length_map]
  exact hl.trans (Nat.pow_le_pow_left (by omega) _)

theorem labelInput_size (hx : x.Valid) : (labelInput x F).length ≤ (span R t)^29 := by
  have hn := minimum R t
  have hp : p+1 ≤ span R t := by have := t.header R; unfold span; omega
  have hd : d+1 ≤ span R t := by unfold span; omega
  have hb : (Fixed.task x).b+1 ≤ span R t := degree x
  have hu : span R t ≤ (span R t)^28 := Nat.le_self_pow (by decide) _
  have hf := first_size x F
  have ha : (packet (Fixed.task x).base (Fixed.task x).action x.restricted).encode.length+2 ≤
      (span R t)^28 := adjust_size x hx
  have hl := list_size x _ (((Fixed.task x).first F).lower_length)
  have hh := list_size x _ (((Fixed.task x).first F).upper_length)
  have he := Nat.mul_le_mul_left ((span R t)^28) hn
  rw [show 29 = 28+1 from rfl,pow_succ]
  simp only [labelInput,factorOutput,factorInput,List.length_append,Codec.nat_length]
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
