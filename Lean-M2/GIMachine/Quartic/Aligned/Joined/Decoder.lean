import GIMachine.Quartic.Aligned.Joined.Translate

/-!
# A uniform bounded program for diagonal restoration

Only the framed dimension, the paired representative and the common
answer are inputs. The same piece of code handles all hidden groups.
The price bound uses only the compressor guarantee for the child.
-/

namespace GI.RAM.QuarticJoined.Diagonal

open First GI.Faithful GI.Faithful.Linked

variable {t : ℕ}

theorem encode_length (w : Answer (Perm t)) (hw : Tables.Compact t w) :
    (encode w).length ≤ cosetBound t + 1 := by
  cases w with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some z =>
    change (true :: (Payload.cosetCodec t).put z).length ≤ _
    rw [List.length_cons]
    exact Nat.succ_le_succ (Payload.coset_length _ (hw _ rfl))

theorem input_bound (b : Perm (t+t)) (w : Answer (Perm t)) (hw : Tables.Compact t w) :
    (input b w).length + 1 ≤ (t+2)^5 := by
  rw [input,List.length_append,List.length_append,Driver.frame_length,
    Driver.frame_length,Codec.nat_length]
  have h : 2*(t+1)+1+(2*Payload.permBound (t+t)+1+(cosetBound t+1))+1 ≤ (t+2)^5 := by
    unfold cosetBound Payload.listBound Payload.permBound
    apply (Nat.le_add_right _ (t^5+9*t^4+38*t^3+69*t^2+68*t+22)).trans
    exact le_of_eq (by ring)
  apply le_trans _ h
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Codec.permutation_length_le _)) _)
    (encode_length _ hw)) _) _

structure Decoder where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k t (b : Perm (t+t)) (z : Answer (Perm t)), Tables.Compact t z →
    ∀ s, high k s → RunsTo (code k) (s.set 0 (input b z))
      (s.set 0 (encode (transform b z))) (factor*(t+2)^power)

theorem decoder_exists : Nonempty Decoder := by
  let I := Σ n : ℕ, Perm (n+n) × Answer (Perm n)
  let u := fun i : I => input i.2.1 i.2.2
  have h := transform_word (n := fun i : I => i.1)
    (b := fun i => i.2.1) (fun i => i.2.2) (Restrict.input u)
  obtain ⟨P,A,b,hP⟩ := Restrict.single_program h
  refine ⟨P,A,5*b,fun k t x z hz s hs => (hP k ⟨t,x,z⟩ s hs).mono ?_⟩
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_bound x z hz) _)

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) (u : Perm n) (p : A.Packet B u)

theorem Decoder.realize (D : Decoder) (K : ℕ) (w : Answer p.C.group)
    (hw : Tables.Compact (s+n) w) (v : State) (hv : high K v) :
    RunsTo (D.code K) (v.set 0 (source A B u p w))
      (v.set 0 (reply (A.covers B) (A.restorePair B p.value u p.inside w)))
      (D.factor*(s+n+2)^D.power) := by
  rw [← restore_exact A B u p w]
  apply D.run _ _ _ _ _ v hv
  intro z he
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [GeneratorCoset.project,List.length_map]
  exact hw b hb

end GI.RAM.QuarticJoined.Diagonal
