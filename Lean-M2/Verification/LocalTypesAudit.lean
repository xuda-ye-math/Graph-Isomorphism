import GIReduce.Abelian.Types.Principal
import GIReduce.Abelian.Types.PrincipalClip
import GITheory.Abelian.Types.Prices
import GITheory.Abelian.Types.PrincipalMoves
import GITheory.Abelian.Types.RowsMoves
import GITheory.Abelian.Types.RegularEmbedding
import GIReduce.Abelian.Types.Finish
import GIReduce.Abelian.Types.RowsInput
import GIReduce.Abelian.Types.Supporters

/-!
# Local types and principal homogeneous children

The support calculation allows nonsplit source subquotients. The child
kernel acts faithfully on its simple model even though the permutation
cover can have a nontrivial kernel. Local answers are pulled back to the
cover before shifting. The projected table and the copied permutation
domains restore the correlations through one optional intersection.
-/

namespace GI.Verification.LocalTypesAudit

open GI.FiniteAlgebra GI.Abelian.Types GI.FiniteAlgebra.Solvable Module

section Types

variable {F G V M I : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V]
    [AddCommGroup M] [Module F M] [Finite M] [Fintype I]
    (ρ : LinearRight F G V) (σ : LinearRight F G M) (H : Subgroup G) [H.Normal]
    (hs : ρ.Simple)

omit [Nontrivial V] [Finite M] [Fintype I] in
theorem homogeneous_child (a : Index ρ H) (h : ρ.Simple) :
    Function.Surjective (read a) ∧
    (localLinear a).Simple ∧
    Nonempty ((read a).ker ≃* (component a).left.range) ∧
    ∃ t : (read a).ker →* (simple a ≃ₗ[F] simple a),
      Function.Injective t ∧ Linear.Irreducible t ∧
      ∃ n : ℕ, 0 < n ∧ ∃ e : (Fin n → simple a) ≃ₗ[F] part a,
        ∀ (k : (read a).ker) x,
          e (fun i => t k⁻¹ (x i)) = (localLinear a).act k.val (e x) :=
  ⟨read_surjective a,joint_simple a h,kernel_iso a,child a (Vector.Affine.semisimple_normal h H)⟩

include hs in
theorem count_support (L : Layer σ ρ H I) (w : ℕ) :
    (∀ a b : Index ρ H, ∃ q : G ⧸ H, (topAction ρ H).act a q = b) ∧
    ∃ z u j : ℕ, z = Nat.card (Index ρ H) ∧ 0 < z ∧ 0 < u ∧ 0 < j ∧
      (∀ a : Index ρ H, finrank F (simple a) = u ∧
        Nat.card {i // Occurs σ (L.piece i) a} = j ∧
        ∀ i, Occurs σ (L.piece i) a → u ≤ finrank F (L.piece i)) ∧
      z * u ≤ finrank F V ∧ u * w ≤ (finrank F V * w) / z ∧
      j * z * u * w ≤ ∑ i, finrank F (L.piece i) * w := by
  have := finite_index ρ H
  have := nonempty ρ H
  obtain ⟨a⟩ := nonempty ρ H
  refine ⟨top_transitive H hs,_,_,_,rfl,Nat.card_pos,degree_pos a,L.support_pos a,
    fun b => ⟨degree_eq hs b a,L.support_card hs b a,?_⟩,mass hs a,mass_div hs a w,
    L.weighted hs a w⟩
  exact fun i h => (degree_eq hs a b).le.trans h.bound

omit [Nontrivial V] [Finite M] [Fintype I] in
theorem local_section (L : Layer σ ρ H I) (a : Index ρ H) (i : I)
    (hi : Occurs σ (L.piece i) a) {X : Type*} [Group X] (π : H →* X)
    (hk : ∀ g ∈ π.ker, ∀ x ∈ L.piece i, σ.act g.val x = x)
    (h : ρ.Simple) :
    IsSection X (component a).left.range ∧
      Nonempty ((component a).left.range ≃* (model a).left.range) ∧
      Linear.Irreducible (model a).left.range.subtype ∧
      ∀ b : Index ρ H, Nonempty ((component a).left.range ≃* (component b).left.range) :=
  ⟨hi.image_section (Vector.Affine.semisimple_normal h H) π hk,
    image_equiv (Vector.Affine.semisimple_normal h H) a,irreducible a,image_iso h a⟩

omit [Nontrivial V] in
theorem support_scan [DecidableEq F] (s : List G) [(listGroup s).Normal]
    (L : Layer σ ρ (listGroup s) I) (c : Coordinates F M) (d : Coordinates F V)
    (X : L.Rows) (a : Index ρ (listGroup s)) (w : ℕ) (h : ρ.Simple) :
    (∀ i, i ∈ L.supporters c d X a ↔
      ∃ A ≤ L.piece i, Vector.Affine.StableOn σ (listGroup s) A ∧
        ∃ f : M →ₗ[F] V, Respects σ ρ (listGroup s) A f ∧ A.map f = simple a) ∧
    (∀ i, (killed σ ρ s c d (X.xs i)).length ≤
      c.gens.length * c.tests.length + d.gens.length * d.tests.length + 1) ∧
    0 < (L.supporters c d X a).card ∧
      (L.supporters c d X a).card * Nat.card (Index ρ (listGroup s)) * degree a * w ≤
        ∑ i, finrank F (L.piece i) * w :=
  ⟨L.mem_supporters c d X (Vector.Affine.semisimple_normal h _) a,
    fun i => (killed_lengths σ ρ s c d (X.xs i)).2,L.count_weight c d X h a w⟩

end Types

section Algorithm

open GI.Vector.Affine GI.Vector.Affine.Frame.Types GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (A : Service N s hs hn) (x y : N.V)

theorem local_matrix
    (h : ∀ a b, answers (response N s hs hn A x y a b) =
      (send a) ⁻¹' {g | (localLinear a).act g (column a x) =
        column a (N.action.act (align N s hs hn a b)⁻¹ y)}) :
    Fintype.card (Row N s hs hn × Row N s hs hn) = Nat.card (Labels N s) ^ 2 ∧
    (∀ a, listGroup (generators N s hs hn a) = ⊤ ∧
      (generators N s hs hn a).length ≤ Fintype.card P ^ 2 ∧
      (roster N s hs hn).length * (frame N s hs hn a).dimension ≤ N.dimension) ∧
    Matches (rowAction N s hs hn) (Tables.entries (entry N s hs hn A x y)) =
      {g | N.action.act g x = y} := by
  refine ⟨pair_count N s hs hn,fun a => ⟨generated N s hs hn a,short N s hs hn a,
    frame_rank N s hs hn a⟩,?_⟩
  exact solutions N s hs hn A x y
    (fun a b => correct_of_joint N s hs hn A x y a b (h a b))

theorem any_reply (i j : Row N s hs hn) {u : GeneratorCoset N.G}
    (hu : entry N s hs hn A x y i j = some u) :
    u.generators.length ≤ Nat.card P * Nat.card P :=
  entry_short N s hs hn A x y i j hu

end Algorithm

section Restoration

open GI.Vector.Affine

variable {F G Q V M I X : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] [Finite V] [AddCommGroup M] [Module F M]
    {H : Subgroup G} [H.Normal] (p : Projection H Q) (ρ : LinearRight F G V)

theorem independent_kernel (x : V) :
    Function.Surjective (p.top ρ) ∧
    Function.Bijective (p.coordinates ρ) ∧
    (∀ a : Index ρ H, Function.Surjective ((p.coordinate ρ a).comp (p.diagonal ρ))) ∧
    ∀ z : (p.top ρ).ker, (p.linear ρ).act z.val x = x ↔
      ∀ a, (p.coordinates ρ z a).val (column a x) = column a x :=
  ⟨p.top_onto ρ,⟨p.coordinates_injective ρ,p.coordinates_surjective ρ⟩,
    p.diagonal_onto ρ,fun z => p.fixed_iff ρ z x⟩

theorem copies_restore (x y : V) :
    Matches (p.labels ρ) (p.projected ρ x y) = p.top ρ '' p.seek ρ x y ∧
    (p.original ρ) ⁻¹' ((↑(p.original ρ).range : Set _) ∩ p.seek ρ x y) =
      {g | ρ.act g x = y} :=
  ⟨(p.projection_eq ρ x y).symm,p.restoration ρ x y⟩

theorem copied_domains {σ : LinearRight F G M} [Fintype I] [Finite M] [Finite X]
    [Fintype (Index ρ H)] {L : Layer σ ρ H I} (D : L.LocalPoints X)
    (h : ρ.Simple) (a : Index ρ H) (s w : ℕ) (hsize : ∀ i, Nat.card (D.Old i) ≤ s)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u) :
    Nat.card (D.Site a) ≤ Nat.card (L.Support a) * s ∧
    Nat.card D.Carrier * degree a * w ≤ (∑ i, finrank F (L.piece i) * w) * s ∧
    (D.direct p (semisimple_normal h H) u a).toPerm.ker ≤ (send a).ker ∧
    (D.present p (semisimple_normal h H) u).ker ≤ (p.denote ρ).ker :=
  ⟨D.site_bound a s hsize,D.weighted_width h a s w hsize,
    D.direct_kernel p _ u a hu,D.kills_denotation p _ u hu⟩

omit [H.Normal] in
theorem general_rows [DecidableEq I] (S : p.Rows I) (L : p.Recovery)
    (M : I → I → Option (GeneratorCoset G)) (rows : List I) (t : Option (GeneratorCoset Q))
    (h : S.Exact M) (hr : ∀ i, i ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = Matches S.action S.projected) :
    (GeneratorCoset.interpret (S.answer L M rows t)).solutions =
      {z | ∀ i, S.atRow z i ∈ S.table i (S.action.act i (S.outer z))} ∧
    S.together ⁻¹' S.solutions = Matches (S.action.comap p.π) S.table :=
  ⟨S.answer_eq L M rows t h hr ht,S.preimage⟩

end Restoration

section Principal

open GI.Vector.Affine GI.Vector.Affine.Frame.Types GI.FiniteAlgebra.Transport

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (A : Service N s hs hn) (x y : N.V) {Q : Type} [Group Q]
    (D : Projection (listGroup s) Q) (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)
    (t : Tables.Answer Q) (C : D.Chart N.action) (R : Intersection C.width)

theorem principal (h : ∀ a b, Frame.Types.Correct N s hs hn A x y a b)
    (ht : answers t = (topInput N s hs hn A x y D h).solutions)
    (hR : ∀ b, constraint N s hs hn A x y D u hu t C = some b →
      answers (R (original N s D C) b) = (original N s D C).solutions ∩ b.solutions) :
    answers (finish N s hs hn A x y D u hu t C R) = {g | N.action.act g x = y} ∧
    ∀ r, finish N s hs hn A x y D u hu t C R = some r →
      r.generators.length ≤ Nat.card P * Nat.card P :=
  ⟨finish_exact N s hs hn A x y D u hu t C R h ht hR,
    finish_short N s hs hn A x y D u hu t C R⟩

end Principal

section Adaptive

open GI.Vector.Affine GI.Vector.Affine.Frame.Types GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q)
    (C : D.Chart N.action) (R : GI.Faithful.Numbered d m Q)
    (x y : N.V) (f : Replies N s D C)

theorem adaptive_budget :
    let l := (Frame.Types.principal N s hs hn D C R x y).requests f
    l.countP Ticket.vector ≤ Nat.card (Labels N s) ^ 2 ∧
    l.countP Ticket.top ≤ 1 ∧ l.countP Ticket.new ≤ 1 := by
  have h := principal_budget N s hs hn D C R x y f
  exact ⟨h.homogeneous,h.available,h.preliminary⟩

theorem adaptive_restore (h : Before N s hs hn D C f
    (Frame.Types.principal N s hs hn D C R x y))
    (hr : ∀ v, Ticket.preliminary v ∈ (Frame.Types.principal N s hs hn D C R x y).requests f →
      Ticket.Ready hs hn D C v → Ticket.Answered hs hn D C v (f (.preliminary v))) :
    (∀ v, Ticket.preliminary v ∈ (Frame.Types.principal N s hs hn D C R x y).requests f →
      Ticket.Ready hs hn D C v) ∧
    answers ((Frame.Types.principal N s hs hn D C R x y).run f).data =
      {g | N.action.act g x = y} :=
  ⟨principal_ready N s hs hn D C R x y f h,principal_exact N s hs hn D C R x y f h hr⟩

end Adaptive

#print axioms adaptive_budget
#print axioms adaptive_restore
#print axioms Regular.principal
#print axioms Regular.embedding
#print axioms GI.Vector.Affine.Frame.Types.allRows_eq
#print axioms Projection.clips
#print axioms Projection.Rows.Factors.clips
#print axioms Projection.moves
#print axioms Projection.Rows.Factors.moves
#print axioms image_admissible
#print axioms total_price
#print axioms independent_kernel
#print axioms copies_restore
#print axioms copied_domains
#print axioms general_rows
#print axioms principal
#print axioms homogeneous_child
#print axioms count_support
#print axioms local_section
#print axioms support_scan
#print axioms local_matrix
#print axioms any_reply

end GI.Verification.LocalTypesAudit
