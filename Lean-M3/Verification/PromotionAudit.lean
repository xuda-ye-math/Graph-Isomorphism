import Isomorphism.First.Alternative.Promotion.Word

/-!
# Independent terminal promotion checks

The input contains only the slot count, owner labels, original
kernel generators and original payload. The output includes the
exact register installed by the structural solver. Both generator
orders and the arbitrary denominator entries of the input matter.
-/

noncomputable section
namespace GI.Verification.PromotionAudit

open GI.Faithful GI.RAM GI.RAM.FrameTable
open GI.RAM.FrameTable.Promotion

variable {d : ℕ} (x : Faithful.Input d) (hd : 5 ≤ d) (h : 1 < x.degree)

def labels (n m : ℕ) (cell : Fin n → Fin m) :=
  Codec.nat.put m ++ (Codec.nat.vector n).put (fun z => (cell z).val)

theorem labels_eq {n m : ℕ} (cell : Fin n → Fin m) : labels n m cell = key cell := by
  simp only [labels,key,owners,fields,Codec.vector,Codec.via,Codec.list,
    List.length_ofFn,List.flatMap_cons]

def register (t : Terminal x cutMonomial) :=
  let c := Codec.permutation x.degree
  ((c.pair c).list.vector t.m).put fun i =>
    (t.frame.register.installed.entries i).map fun z => (z.1.val.val,z.2.val.val)

theorem local_block (k : ℕ) (s : State)
    (he : ∀ i, i ≤ 24 ∨ 26+k ≤ i → s.reg i = []) :
    let t := terminal hd x h
    let base := s.set 20 (labels x.degree t.m t.cell)
    let gens := (Codec.permutation x.degree).list.put (t.gens.map x.cover.group.subtype)
    t.frame.normalized = t.frame ∧
      RunsTo (Promotion.program k) ((base.set 21 gens).set 0 x.payload.encode)
        ((base.set 0 t.promote.payload.encode).set 1 (register x t))
        (factor k*(x.degree+2)^3840) := by
  let t := terminal hd x h
  have hs : Ports k s := ⟨fun i hi => he i (.inl hi),fun i hi => he i (.inr hi)⟩
  dsimp only
  rw [labels_eq, ← (show exponent = 3840 by decide)]
  exact ⟨terminal_normalized t, terminal_run t k s hs⟩

theorem public_block :
    let t := terminal hd x h
    let hdr := Driver.frame (labels x.degree t.m t.cell)
    let gs := (Codec.permutation x.degree).list.put (t.gens.map x.cover.group.subtype)
    RunsIn (.seq (word 0) (move 0 1)) (hdr ++ (Driver.frame gs ++ x.payload.encode))
      (hdr ++ (Driver.frame (register x t) ++ t.promote.payload.encode))
      ((factor 0+360)*(x.degree+2)^3840) := by
  dsimp only
  rw [labels_eq, ← (show exponent = 3840 by decide)]
  exact external_run (terminal hd x h)

theorem recovery (r : (terminal hd x h).promote.Reply)
    (hr : (terminal hd x h).promote.Good r) :
    x.Good ((terminal hd x h).recover r) ∧
      x.encodeReply ((terminal hd x h).recover r) = (terminal hd x h).promote.encodeReply r :=
  ⟨(terminal hd x h).recover_good r hr, recover_word _ r hr⟩

#print axioms columns
#print axioms kernel_eq
#print axioms ambient_eq
#print axioms recover_run
#print axioms flatten_run
#print axioms assemble_run
#print axioms expand_run
#print axioms split_run
#print axioms shrink_run
#print axioms promote_run
#print axioms complete_run
#print axioms terminal_exact
#print axioms word_run
#print axioms external_run
#print axioms local_block
#print axioms public_block
#print axioms recovery

end GI.Verification.PromotionAudit
