import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Select
import GIReduce.Table.Encoding

/-!
# Structural costs of selecting and using a simple domain

Count two order screens and, on a matching order, transversal
products and tests of the two strong lists for each candidate.
For natural domains the decoder checks a candidate image against
all triples for each letter in both directions. The natural degree
exceeds the exposed permutation degree by at most two.
-/

namespace GI.Abelian.Realize.Delta

open GI.Service GI.Height.Compute GI.Simple GI.Tables GI.Tables.Fixed.Recognition

def screen (m l : ℕ) :=
  (l + m^2) + (m * 20160 + 20160 * (2 + 2 * (2 + (m+8)^2)))

def decoding (m q : ℕ) := 2 * (q * ((m+8)^5 * (m^2+1)))

def supplement (m l q : ℕ) := 2 * screen m l + decoding m q

theorem natural_width {T X : Type} [Group T] [Fintype X] (D : Domain T X)
    (z : Delta T) (hn : NaturalAlternating T) :
    z.degree ≤ Fintype.card X + 2 := by
  obtain ⟨hv,e,_⟩ := z.exact_natural hn
  apply Detect.width D
  simpa only [Fintype.card_fin] using model_card
    (show 5 ≤ Fintype.card (Fin z.degree) by rw [Fintype.card_fin]; omega) e

theorem screen_bound {m l n : ℕ} (hn : 16 ≤ n) (hm : m ≤ n^6) (hl : l ≤ n^12) :
    screen m l ≤ n^23 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn
  have h₈ := (by decide : 8 ≤ 16).trans hn
  have ht := (by decide : 20160 ≤ 16^4).trans (Nat.pow_le_pow_left hn 4)
  have hq := Nat.pow_le_pow_left hm 2
  have hw := Nat.pow_le_pow_left (Size.plus h₂ hm (Size.one h₈)) 2
  rw [← pow_mul] at hw hq
  have hl' := Size.plus h₂ hl hq
  have hs' := Size.mul ht (Size.plus h₂ (Size.one h₂)
    (Size.mul (Size.one h₂) (Size.plus h₂ (Size.one h₂) hw)))
  exact Size.plus h₂ hl' (Size.plus h₂ (Size.mul hm ht) hs')

theorem supplement_bound {m l q n : ℕ} (hn : 16 ≤ n) (hm : m ≤ n^6)
    (hl : l ≤ n^12) (hq : q ≤ n^6) : supplement m l q ≤ n^56 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn
  have h₈ := (by decide : 8 ≤ 16).trans hn
  have h₁ := (by decide : 1 ≤ 16).trans hn
  have ht := Nat.pow_le_pow_left hm 2
  have hw := Nat.pow_le_pow_left (Size.plus h₂ hm (Size.one h₈)) 5
  rw [← pow_mul] at ht hw
  have hd := Size.mul (Size.one h₂) (Size.mul hq (Size.mul hw (Size.plus h₂ ht (Size.one h₁))))
  exact Size.plus h₂ (Size.mul (Size.one h₂) (screen_bound hn hm hl)) hd

private theorem join {n t x y z w : ℕ} (ht : 8 ≤ t) (hn : 2 ≤ n)
    (hx : x ≤ n^25) (hy : y ≤ n^(max (7*t) (7*4) + 1))
    (hz : z ≤ n^(max (7*t) (7*4) + 1)) (hw : w ≤ n^56) :
    (x + (y + z)) + w ≤ n^(max 25 (max (7*t) (7*4) + 1 + 1) + 1) := by
  have hq : 56 ≤ max (7*t) (7*4) + 1 := by omega
  have hh : 25 ≤ max (7*t) (7*4) + 1 := by omega
  rw [show x + (y+z) + w = (x+w)+(y+z) by omega]
  exact Size.up hn (Size.add hn (Size.add hn (Size.up hn hx hh) (Size.up hn hw hq))
    (Size.add hn hy hz)) (by omega)

theorem charged {n x y z w : ℕ} (hn : 2 ≤ n) (hx : x ≤ n^25)
    (hy : y ≤ n^(max (7*cutoff) (7*4) + 1)) (hz : z ≤ n^(max (7*cutoff) (7*4) + 1))
    (hw : w ≤ n^56) :
    (x + (y + z)) + w ≤ n^(max 25 (max (7*cutoff) (7*4) + 1 + 1) + 1) := by
  have hc : 8 ≤ cutoff := by
    unfold cutoff
    have h (m : ℕ) (hm : 3 ≤ m) : 8 ≤ 2^m :=
      (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hm)
    exact h 780 (by decide)
  exact join hc hn hx hy hz hw

end GI.Abelian.Realize.Delta
