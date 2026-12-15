import Isomorphism.First.Alternative.Register.Whole

/-!
# Register construction and pointwise lookup

Check the literal register codec and what the actual paired
sifter returns. For the trivial top the constructor takes the
original payload. The terminal constructor takes the partition
and its shortened base generators.
-/

namespace GI.Verification.RegisterAudit

open GI.Faithful GI.Faithful.Ordinary GI.RAM GI.RAM.FrameTable

variable {d : ℕ} {j : Internal d}

def expected (F : Frame j) :=
  ((((Codec.permutation j.degree).pair (Codec.permutation j.degree)).list).vector F.m).put
    fun a => (F.register.installed.entries a).map fun z => (z.1.val.val,z.2.val.val)

theorem whole_word (q : Internal d) :
    RunsIn Single.program q.payload.encode (expected (whole q))
      (4206*q.payload.encode.length^3) := Single.external q

theorem whole_block (q : Internal d) (s : State)
    (hs : ∀ i, 1 ≤ i → i ≤ 15 → s.reg i = []) (hi : s.reg 0 = q.payload.encode) :
    RunsTo Single.preserving s (s.set 1 (expected (whole q)))
      (4250*q.payload.encode.length^3) :=
  Single.preserves q s (fun i h k => hs i h (by omega)) (hs 15 (by decide) le_rfl) hi

theorem terminal_packet {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) :
    let c := (Codec.permutation x.degree).list
    let labels := (Codec.nat.vector x.degree).put (fun z => (t.cell z).val)
    let ps := (t.shorten t.allGens).map t.extended.subtype
    let word := Codec.nat.put t.m ++ (Codec.nat.put x.degree ++
      (Driver.frame labels ++ Driver.frame (c.put ps ++ c.put [])))
    t.frame.normalized = t.frame ∧
      (∀ a g, t.frame.register.installed.lift a g = t.isolateLift a g) ∧
      RunsIn FrameTable.program word (expected t.frame) (t.promote.measure^23) := by
  have hl : owners t.cell =
      (Codec.nat.vector x.degree).put (fun z => (t.cell z).val) := by
    simp only [owners,fields,List.flatMap_cons,Codec.vector,Codec.via,Codec.list,List.length_ofFn]
  dsimp only
  rw [← hl]
  exact terminal_register t

theorem installed_lookup (F : Frame j)
    (h : ∀ a (g : F.kernel) z, (F.lift a g).val.val z =
      if F.owner z = a then g.val.val z else z)
    (a : Fin F.m) (g : F.kernel) (w : Bits) (N : ℕ) (s : State)
    (hi : s.reg 0 = (Codec.permutation j.degree).put g.val.val ++ w)
    (hw : (s.reg 0).length ≤ N) (hn : j.degree+1 ≤ N) (hm : F.m+1 ≤ N)
    (hl : (owners F.owner).length ≤ N)
    (he : ∀ i, (1 ≤ i ∧ i ≤ 7) ∨ i = 10 → s.reg i = [])
    (ho : s.reg 8 = owners F.owner) (ha : s.reg 9 = Codec.nat.put a.val)
    (hc : s.reg 11 = ones j.degree) :
    F.register.installed.lift a g = F.lift a g ∧
      RunsTo (emit clipped) s
        (s.set 1 ((Codec.permutation j.degree).put (F.register.installed.lift a g).val.val))
        (200*N^2) := by
  refine ⟨exact_lift F h a g, lift_run F h a g w s ?_ hw hi⟩
  refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,ho,ha,hc,hn,hm,hl⟩ <;> exact he _ (by decide)

#print axioms whole_register_lift
#print axioms terminal_register_lift
#print axioms exact_lift
#print axioms clipped_entry
#print axioms represents
#print axioms FrameTable.run
#print axioms FrameTable.external
#print axioms request_length
#print axioms run_internal
#print axioms lift_run
#print axioms whole_register
#print axioms terminal_register
#print axioms whole_word
#print axioms whole_block
#print axioms terminal_packet
#print axioms installed_lookup

end GI.Verification.RegisterAudit
