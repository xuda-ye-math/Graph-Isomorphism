import Isomorphism.First.Quartic.LowerOps.Next

/-!
# Selecting a raw child reply

Every pair contributes the same number of slots, including a failed
slot for every cursor on an unreachable pair. Individual slots may have
different bit lengths. Skip complete projected cosets, in row-major
order, before reading the selected record.
-/

namespace GI.Quartic.Table.Lower

open GI.Tables GI.RAM GI.RAM.Formula
open GI.RAM.First.Restrict GI.RAM.First.Listed.Merge

variable {r : Rates} {m l : ℕ}

def replies (j : Case r) (raw : Fin m → Fin m → Fin l → Answer j.x.acting) :=
  (Layer.pairs m).flatMap fun ab => (List.finRange l).flatMap fun k =>
    j.answer (raw ab.1 ab.2 k)

private theorem skip_chunk {p n q : ℕ} (f : Fin n → Bits)
    (hf : ∀ i t, (dropCell p)^[q] (f i ++ t) = t) (s : List (Fin n)) (t : Bits) :
    (dropCell p)^[q*s.length] (s.flatMap f ++ t) = t := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.length_cons, Nat.mul_succ, Function.iterate_add_apply, List.flatMap_cons,
      List.append_assoc, hf, ih]

private theorem skip_to {p n q : ℕ} (f : Fin n → Bits)
    (hf : ∀ i t, (dropCell p)^[q] (f i ++ t) = t) (a : Fin n) (t : Bits) :
    ∃ u, (dropCell p)^[q*a.val] ((List.finRange n).flatMap f ++ t) = f a ++ u := by
  let s := List.finRange n
  have ha : a.val < s.length := by simp [s]
  refine ⟨(s.drop (a.val+1)).flatMap f ++ t, ?_⟩
  have d := congrArg (List.flatMap f) (List.take_append_drop a.val s)
  rw [List.flatMap_append, List.drop_eq_getElem_cons ha, List.flatMap_cons,
    show s[a.val] = a by simp [s]] at d
  rw [← show _ = (List.finRange n).flatMap f from d, List.append_assoc, List.append_assoc]
  have h := skip_chunk f hf (s.take a.val) (f a ++ ((s.drop (a.val+1)).flatMap f ++ t))
  rwa [List.length_take_of_le ha.le] at h

theorem reply_eq (j : Case r) (raw : Fin m → Fin m → Fin l → Answer j.x.acting)
    (a b : Fin m) (k : Fin l) :
    entry j.w.p (Codec.nat.put 0 ++ replies j raw)
      (k.val + (l*b.val + l*m*a.val)) = j.answer (raw a b k) := by
  let cell := fun u v t => j.answer (raw u v t)
  let pair := fun u v => (List.finRange l).flatMap (cell u v)
  let row := fun u => (List.finRange m).flatMap (pair u)
  have c (u v i) (t : Bits) : (dropCell j.w.p)^[1] (cell u v i ++ t) = t :=
    skips_cell _ ((raw u v i).map (GeneratorCoset.project j.x.scope.base.action)) t
  have d (u v) (t : Bits) : (dropCell j.w.p)^[l] (pair u v ++ t) = t := by
    simpa only [List.length_finRange, one_mul] using
      skip_chunk _ (c u v) (List.finRange l) t
  have e (u) (t : Bits) : (dropCell j.w.p)^[l*m] (row u ++ t) = t := by
    simpa only [List.length_finRange] using skip_chunk _ (d u) (List.finRange m) t
  have hr : replies j raw = (List.finRange m).flatMap row := by
    simp only [replies, Layer.pairs, List.product, List.flatMap_assoc, List.flatMap_map]
    rfl
  obtain ⟨t₁, h₁⟩ := skip_to _ e a []
  obtain ⟨t₂, h₂⟩ := skip_to _ (d a) b t₁
  obtain ⟨t₃, h₃⟩ := skip_to _ (c a b) k t₂
  rw [List.append_nil] at h₁
  rw [one_mul] at h₃
  rw [entry, vectorSuffix, after_one, hr, Function.iterate_add_apply,
    Function.iterate_add_apply, h₁, h₂, h₃]
  exact record_eq j.x.scope.base (raw a b k) t₃

theorem reply_word {α : Type} {Γ : Context α} {m l : α → ℕ} (j : α → Case r)
    (raw : ∀ i, Fin (m i) → Fin (m i) → Fin (l i) → Answer (j i).x.acting)
    {a b : ∀ i, Fin (m i)} {k : ∀ i, Fin (l i)}
    (hp : Num Γ (fun i => (j i).w.p)) (hm : Num Γ m) (hl : Num Γ l)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hk : Num Γ (fun i => (k i).val))
    (hw : Word Γ (fun i => replies (j i) (raw i))) :
    Word Γ (fun i => (j i).answer (raw i (a i) (b i) (k i))) :=
  (entry_word hp ((Num.const Γ 0).put.append hw)
    (hk.add ((hl.mul hb).add ((hl.mul hm).mul ha)))).congr (fun i =>
      reply_eq (j i) (raw i) (a i) (b i) (k i))

end GI.Quartic.Table.Lower
