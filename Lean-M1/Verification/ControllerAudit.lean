import Isomorphism.Controller.Components

/-!
# Independent caller checks

Check that a choice of wire numbering requires no equivariance of
the service, that both component matrices are computed by one finite
program, and that only the remaining comparisons are parameters.
-/

namespace GI.Verification.ControllerAudit

open GI.Graph GI.RAM GI.RAM.GraphControl

variable {d n : ℕ}

/-- The list received by the caller is exactly the projection of a
generating list of the abstract stabilizer in the chosen coordinates. -/
theorem actual_call (q : Request d) (e : Numbering q) (ctx : Interface)
    (f : StringSolver d) (hf : Compressed f) (s : State)
    (ready : ctx.prepared d s) (wire : s.reg ctx.slot = e.payload.encode) :
    ∃ (t : Request d) (r : Reply q),
      (∀ w, Fits w t ↔ Fits w q) ∧
      t.payload = e.payload ∧
      r.elems.length ≤ Nat.card q.P * Nat.card q.P ∧
      r.elems.length = (f t).elems.length ∧
      Block.Eval (ctx.port f) .call s
        (s.set ctx.slot ((Payload.pairCodec (Nat.card q.P) (Nat.card q.X)).list.put
          (r.elems.map fun g => e.paired g.val))) 0 [t] :=
  ⟨e.request, e.decode (f e.request), fun _ => e.request_fits, e.request_payload,
    e.solve_short hf, e.decode_length _, e.call ctx s ready wire⟩

theorem two_matrices :
    ∃ p : Program, ∀ {n deg : ℕ}, 22 ≤ deg → ∀ (G H : SimpleGraph (Fin n)) (r t : Rows n),
      Presents r G → Presents t H →
      ∃ u c, Executes p
        ((State.initial (encodeInput r t)).set deg (Codec.nat.put (max 5 (actualDegree r t))))
        u c ∧ c ≤ 512*(n+2)^8 ∧
        u.reg deg = Codec.nat.put (max 5 (actualDegree r t)) ∧
        u.reg 7 = ones n ∧ u.reg 14 = (Codec.rows n).put r ++ (Codec.rows n).put t ∧
        u.reg 15 = (Codec.rows n).put t ∧
        (u.reg 20).length = n*n ∧ (u.reg 21).length = n*n ∧
        ∀ i j : Fin n,
          (((u.reg 20).drop (i.val*n+j.val)).headD false = true ↔
            G.connectedComponentMk i = G.connectedComponentMk j) ∧
          (((u.reg 21).drop (i.val*n+j.val)).headD false = true ↔
            H.connectedComponentMk i = H.connectedComponentMk j) := by
  refine ⟨components, ?_⟩
  intro n deg hd G H r t hr ht
  obtain ⟨c, ex, cost⟩ := components_run hd hr ht
  refine ⟨tables deg r t,c,ex,cost,?_,rfl,rfl,rfl,componentMatrix_length r,
    componentMatrix_length t, fun i j => ⟨componentMatrix_iff hr i j,componentMatrix_iff ht i j⟩⟩
  simp [tables,loaded,internalDegree,show deg ≠ 21 by omega,show deg ≠ 20 by omega,
    show deg ≠ 15 by omega,show deg ≠ 14 by omega,show deg ≠ 7 by omega]

theorem caller {ctx : Interface} {body : Block} {A k : ℕ}
    (hd : 22 ≤ ctx.degree)
    (remaining : ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
      0 < n → Presents r G → Presents t H → 0 < actualDegree r t →
      ∀ (f : StringSolver (internalDegree r t)), Compressed f →
        ∃ final work qs answer,
          Block.Eval (ctx.port f) body (tables ctx.degree r t) final work qs ∧
          Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
          qs.length ≤ pairCount G H ∧
          (∀ q ∈ qs, ∃ i j : Index G H, Nat.card (carrier i) = Nat.card (carrier j) ∧
            ∀ a, Fits (rootScore (piece i) (piece j) a) q) ∧
          work ≤ A * (n+2)^k) :
    ∃ code : Block, ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
      0 < n → Presents r G → Presents t H →
      ∀ (f : StringSolver (internalDegree r t)), Compressed f →
      ∃ final work qs answer,
        Block.Eval (ctx.port f) code (State.initial (encodeInput r t)) final work qs ∧
        Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
        qs.length ≤ 12*n^2 ∧ (∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12) ∧
        (encodeInput r t).length + work + (final.reg 1).length ≤ (769+A)*(n+2)^max 8 k := by
  let h : Controller.OnComponents ctx body A k := remaining
  let c := Controller.ofComponents hd h
  refine ⟨c.code, ?_⟩
  intro n G H r t hn hr ht f hf
  obtain ⟨hG,hH⟩ := (actualDegree_le_iff hr ht _).mp le_rfl
  obtain ⟨final,work,qs,exec,code,trace,price⟩ := c.simulate G H r t hn hr ht hG hH f hf
  obtain ⟨a,ok,out⟩ := code.exact (flags_of_string f G H hG hH)
  obtain ⟨count,width⟩ := trace.bounds hf
  have hp : c.A = 769+A ∧ c.k = max 8 k := Controller.ofComponents_prices hd h
  rw [hp.1,hp.2] at price
  exact ⟨final,work,qs,a,exec,ok,out,count,width,price⟩

#print axioms actual_call
#print axioms two_matrices
#print axioms caller
#print axioms GI.Graph.Numberings.graph_dominated
#print axioms GI.Graph.rooted_width_iff

end GI.Verification.ControllerAudit
