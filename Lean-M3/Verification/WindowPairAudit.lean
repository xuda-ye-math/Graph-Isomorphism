import GIMachine.WindowInput.Paired

/-!
# Independent check of the square-action bit program

Expand each active coordinate directly, including the order of the
generator lists, the two inverse shifts and the diagonal test. Require
the exact remaining input and the retained degree in register 25.
-/

namespace GI.Verification.WindowPairAudit

open GI.RAM GI.Faithful

theorem packet {d : ℕ} (x : Input d) (w : Bits) (s : State)
    (h : s.reg 0 = x.payload.encode ++ w) (he : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = []) :
    let n := x.degree
    let product := fun a b : Perm n => finProdFinEquiv.permCongr (Equiv.prodCongr a b)
    let rows := x.left.generators.map (fun g => product g.val 1) ++
      x.right.generators.map (fun g => product 1 g.val)
    let shift := product x.left.rep.val⁻¹ x.right.rep.val⁻¹
    let marks := List.ofFn fun i : Fin (n*n) =>
      decide ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2)
    let bits := Codec.nat.put (n*n) ++ ((Codec.permutation (n*n)).list.put rows ++
      ((Codec.permutation (n*n)).put shift ++ marks))
    ∃ t, Halts ⟨[WindowInput.paired],s⟩ t
      (((s.set 0 w).set 1 bits).set 25 (List.replicate n true)) ∧
      t ≤ 1600*(n+1)^6 := by
  obtain ⟨t,e,le⟩ := WindowInput.paired_cost x w s h he
  rw [WindowInput.Pair.projected,WindowInput.Pair.pairedBits,WindowInput.Pair.suffixBits,
    WindowInput.Pair.marked_grid (@GI.Faithful.Window.diagonal x.degree)
      GI.Faithful.Window.diagonal_pair,WindowInput.Pair.generators,
    WindowInput.Pair.visible,WindowInput.Pair.visible,List.map_map,List.map_map] at e
  exact ⟨t,e.halts,le⟩

#print axioms GI.RAM.WindowInput.Pair.grid_run
#print axioms GI.RAM.WindowInput.Pair.emit_run
#print axioms GI.RAM.WindowInput.Pair.original
#print axioms GI.RAM.WindowInput.Pair.projected
#print axioms GI.RAM.WindowInput.paired_run
#print axioms packet

end GI.Verification.WindowPairAudit
