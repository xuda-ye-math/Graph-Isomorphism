import GIMachine.Window.LogSquared.Visible

/-!
# Full-window checks independent of the inherited-decomposition provider

The premise is intentionally visible. In particular, verification of these
checks does not verify the external string solver.
-/

set_option autoImplicit false

namespace GI.Verification.InheritedString
open Faithful Faithful.Window Faithful.Window.HJ RAM.Stacks

theorem full {P : Lang.Program} {f : ℕ} (h : Strings P f) (ports : Ports) :
    ∃ (code : RAM.Program) (a b : ℕ), ∀ q : Faithful.Window.Task,
      ∀ s : List (Perm q.n), Cited.gens s = Subgroup.closure {g | g ∈ q.gens} →
      s.length ≤ q.n^2 →
      ∃ r : q.Reply,
        (∀ g, g ∈ (GeneratorCoset.interpret r).solutions ↔
          g * q.shift ∈ listGroup q.gens ∧ ∀ i, q.mark i = q.mark (g i)) ∧
        (∀ z, r = some z → z.generators.length ≤ q.n^2) ∧
        ∀ st, ports.ready st →
          RAM.RunsTo code (st.set ports.input (ask q s)) (st.set ports.output (respond q r))
            (2^(a * Nat.clog 2 (q.n+2)^2)*(q.n+2)^b) := by
  obtain ⟨code,a,b,hp⟩ := h.install ports
  refine ⟨code,a,b,fun q s he hl => ?_⟩
  obtain ⟨r,hr,hsize,hc⟩ := hp q s ⟨he,hl⟩
  refine ⟨r,fun g => ?_,hsize,hc⟩
  rw [q.to_right hr,mem_rightSet,inv_inv]
  rfl

/-- Expand the stand-alone charge, including both words, independently of
the prepared block. Only the encoded presentation reaches the machine. -/
theorem external_io {P : Lang.Program} {f : ℕ} (h : Strings P f) (t : ℕ) :
    ∃ (code : RAM.Program) (a b : ℕ), ∀ d N (x : Faithful.Input d),
      x.degree ≤ ((d+2)*(Nat.clog 2 (N+2)+1))^t →
      ∃ r : Option (GeneratorCoset (RAM.Window.Table x.degree)),
        (GeneratorCoset.interpret r).solutions = x.payload.lifts ∧
        (∀ z, r = some z → z.generators.length ≤ x.degree^2) ∧
        ∃ c s, RAM.Halts ⟨[code],RAM.State.initial x.payload.encode⟩ c s ∧
          s.reg 1 = (Payload.cosetCodec x.degree).option.put r ∧
          x.payload.encode.length + c + (s.reg 1).length ≤
            2^(a * Nat.clog 2 (d+2)^2)*(N+2)^b := by
  obtain ⟨code,a,b,run⟩ := RAM.LogSquaredWindow.visible h t
  refine ⟨code,a,b,fun d N x hx => ?_⟩
  obtain ⟨r,hr,hl,c,s,hc,ho,hb⟩ := run d N x hx
  exact ⟨r,hr,hl,c,s,hc,ho,by rw [ho]; exact hb⟩

theorem tiny (q : Faithful.Window.Task) (h : q.n ≤ 1) :
    directList q = [] ∧ Prepared q [] := by
  have he : directList q = [] := ite_eq_left (by omega)
  have : Subsingleton (Fin q.n) := ⟨fun i j => Fin.ext (by omega)⟩
  refine ⟨he,⟨?_,Nat.zero_le _⟩⟩
  apply le_antisymm <;> intro g _ <;> rw [Subsingleton.elim g 1] <;> exact Subgroup.one_mem _

#print GI.Faithful.Window.HJ.Strings
#print GI.Faithful.Window.HJ.Solved
#print GI.Faithful.Window.HJ.Packet
#print axioms GI.Faithful.Window.HJ.Strings.directPacket
#print axioms GI.Faithful.Window.HJ.requestWord
#print axioms GI.Faithful.Window.HJ.responseWord
#print axioms GI.RAM.LogSquaredWindow.installed
#print axioms GI.RAM.LogSquaredWindow.visible
#print axioms external_io
#print axioms full
#print axioms tiny
#print axioms GI.Faithful.Window.HJ.Strings.square
#print axioms GI.Faithful.Window.HJ.success_iff
#print axioms GI.Faithful.Window.HJ.sift
#print axioms GI.Faithful.Window.HJ.search_price
#print axioms GI.Machine.ValueEntry.wrapper
#print axioms GI.RAM.Inherited.machine_block
#print axioms GI.Faithful.Window.HJ.message_bound

end GI.Verification.InheritedString
