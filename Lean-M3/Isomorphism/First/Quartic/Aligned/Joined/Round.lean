import Isomorphism.First.Quartic.Aligned.Joined.Loop
import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Fixed

/-!
# Two tests, compression and the strict rank decision

The right test is evaluated for every result of the left test.
The preparation routine receives two compressed replies. Its output
contains the candidate states and their measured ranks. Selection
then uses one fixed RAM program at all ranks and all input sizes.
The charge and wire bound apply on every compact reply. Semantic
equality is only required on the actual valid subtraces.
-/

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n K a e : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) (u : Perm n)
    {j v : Internal d} {R : Frame j} {F : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules} {E X : Type*}
    (D : Bus K E X (R.Request c)) (root : Bits) (P : Pipeline) (router : Router)
    [DecidableEq Q]
    (initial : Trial F a (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)
    (f : R.ShortAnswers c) (cost : ℕ)

def leftWord (z : A.Packet B u) (l : Answer (A.Product B)) :=
  Driver.frame (packet root A B u z) ++ reply (A.covers B) l

def rightWord (z : A.Packet B u) (l r : Answer (A.Product B)) :=
  Driver.frame (leftWord A B u root z l) ++ reply (A.covers B) r

def Preparation : Prop :=
  ∀ z l r, Tables.Compact ((s+n)+(s+n)) l → Tables.Compact ((s+n)+(s+n)) r →
    ∃ word : Bits, word.length ≤ 373*(root.length+s+n+2)^5 ∧
      (∀ b, First.high K b →
        RunsTo P.prepare (b.set 0 (rightWord A B u root z l r)) (b.set 0 word) cost) ∧
      (ValidShort f ((first z).solve ord scope U T) →
       ValidShort f ((second z).solve ord scope U T) →
       ((first z).solve ord scope U T).run f = l →
       ((second z).solve ord scope U T).run f = r →
       Choice.decideRanks word = Choice.decideRanks ((data root A B u).ranks z l r))

structure Checks : Prop where
  left : ∀ z, ValidShort f ((first z).solve ord scope U T) →
    D.Runs P.first (packet root A B u z)
      (leftWord A B u root z (((first z).solve ord scope U T).run f))
      (((first z).solve ord scope U T).requests f) cost
  right : ∀ z l, Tables.Compact ((s+n)+(s+n)) l →
    ValidShort f ((second z).solve ord scope U T) →
    D.Runs P.second (leftWord A B u root z l)
      (rightWord A B u root z l (((second z).solve ord scope U T).run f))
      (((second z).solve ord scope U T).requests f) cost
  prepare : Preparation (K := K) A B u root P first second ord scope U T f cost

def selectCost (s n : ℕ) :=
  router.factor * (373*(root.length+s+n+2)^5+1)^router.power

def roundCost (s n : ℕ) := 5 + 3*cost + selectCost root router s n

theorem prepare_exact [Finite Q]
    (run : ∀ z l r, Tables.Compact ((s+n)+(s+n)) l → Tables.Compact ((s+n)+(s+n)) r →
      ∀ b, First.high K b →
      RunsTo P.prepare (b.set 0 (rightWord A B u root z l r))
        (b.set 0 ((data root A B u).ranks z l r)) cost) :
    Preparation (K := K) A B u root P first second ord scope U T f cost :=
  fun z l r hl hr => ⟨_,ranks_bound root A B u z l r,run z l r hl hr,fun _ _ _ _ => rfl⟩

variable {A B u D P first second ord scope U T f cost}

theorem Checks.run
    (checks : Checks A B u D root P first second ord scope U T f cost)
    (z : A.Packet B u)
    (hf : ValidShort f (Iteration.round A B u first second ord scope U T fee z)) :
    let test := Iteration.round A B u first second ord scope U T fee z
    let W := data root A B u
    D.Runs (P.round router K) (true :: W.packet z) (W.tagged (test.run f)) (test.requests f)
      (roundCost root router cost s n) := by
  let l := ((first z).solve ord scope U T).run f
  let b := ((second z).solve ord scope U T).run f
  let W := data root A B u
  simp only [ValidShort,Iteration.round,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hl := checks.left z (fun i hi => hf i (List.mem_append_left _ hi))
  have hs := (first z).short ord scope U T f
  have hr := checks.right z l hs (fun i hi => hf i (List.mem_append_right _ hi))
  obtain ⟨word,len,prep,same⟩ := checks.prepare z l b hs ((second z).short ord scope U T f)
  have hp := D.basic prep
  have hv := D.basic (fun s h => router.run K word s h)
  have eq := same (fun i hi => hf i (List.mem_append_left _ hi))
    (fun i hi => hf i (List.mem_append_right _ hi)) rfl rfl
  rw [eq,Wire.decide_turn] at hv
  have H := (D.pop true (W.packet z)).seq (hl.seq (hr.seq (hp.seq hv)))
  simp only [List.append_nil,List.nil_append] at H
  simp only [Iteration.round,Query.run,Query.run_bind,Query.requests,Query.requests_bind,List.append_nil]
  apply H.le
  have hc := Nat.mul_le_mul_left router.factor (Nat.pow_le_pow_left
    (Nat.add_le_add_right len 1) router.power)
  unfold roundCost selectCost
  dsimp only [W] at *
  omega

end GI.Quartic.Joined
