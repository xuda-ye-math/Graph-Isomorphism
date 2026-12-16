import Isomorphism.First.Caller.Direct.Size

/-!
# Calling the order locator while preserving the factor packet

The original adjusted packet and both factor lists are saved in
place. The degree prefix is copied from the service register. The
resulting label word is attached before the same saved operand.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.Tables

variable {deg d a : ℕ} {r : Rates} {aut : AutFamily a}
    (L : Labeler r aut)

def enter (deg : ℕ) :=
  Program.seq (copy 0 1 2) (.seq (copy 26 1 2)
    (.seq (First.relocate 1 (slot deg) (L.program (slot deg+30))) First.Cap.attach))

def enterFee (deg N : ℕ) := 30 + 23*N^29 + 11*(L.A (slot deg+30)*N^L.b)

variable (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst)
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (F : Fixed.First (Fixed.task x).image) (ha : ¬ IsMulCommutative F.U)

def operand :=
  labelWord x F ha (labels r hd (aut d hd) x F ha) ++ factorOutput (Fixed.task x) F x.restricted

theorem enter_run (hx : x.Valid) (s : State) (hs : (localPort (deg+13)).prepared d s)
    {N : ℕ} (hN : span (w.firstBase h hf) (w.firstTable h hf) + setup r hd (aut d hd) x F ha ≤ N) :
    RunsTo (enter L deg) (s.set 0 (factorOutput (Fixed.task x) F x.restricted))
      (s.set 0 (operand (r := r) (aut := aut) hd w h hf x F ha)) (enterFee L deg N) := by
  let u := factorOutput (Fixed.task x) F x.restricted
  let t := s.set 0 u
  let v := labelWord x F ha (labels r hd (aut d hd) x F ha)
  have h₁ : t.reg 1 = [] := hs.1 1 (.inl (by decide))
  have h₂ : t.reg 2 = [] := hs.1 2 (.inl (by decide))
  have h₀ : t.reg 0 = u := State.set_here ..
  have hc := (copy_exec t (show 0 ≠ 1 by decide) (show 0 ≠ 2 by decide)
    (by decide) h₂).within
  rw [h₀,h₁,List.append_nil] at hc
  have hd' : (t.set 1 u).reg 26 = Codec.nat.put d := hs.2
  have hb := (copy_exec (t.set 1 u) (show 26 ≠ 1 by decide) (show 26 ≠ 2 by decide)
    (by decide) h₂).within
  rw [hd',State.set_here,State.set_set,Codec.nat_length] at hb
  have he (i : ℕ) (hi : slot deg ≤ i) : (t.set 1 (labelInput x F)).reg i = [] := by
    unfold slot at hi
    rw [State.set_other _ (show i ≠ 1 by omega),show t = _ from rfl,
      State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr hi)
  have hl := (First.relocate_run 1 (slot deg) _ (labelInput x F) v _
    (fun y _ hh => L.run _ hd w h hf x hx F ha y hh)
    (t.set 1 (labelInput x F)) (State.set_here ..) he (by unfold slot; omega)).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN L.b))
  rw [State.set_set] at hl
  have hg := Driver.register_length hl 1
  rw [State.set_here,State.set_here] at hg
  have ht := First.Cap.attach_run t v h₁ h₂
  rw [h₀,show t = s.set 0 u from rfl,State.set_set] at ht
  refine (hc.seq (hb.seq (hl.seq ht))).mono ?_
  have hi := (labelInput_size x F hx).trans
    (Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans hN) _)
  have hi' : (labelInput x F).length = d+1+u.length := by
    rw [labelInput,List.length_append,Codec.nat_length]
  rw [enterFee]
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
