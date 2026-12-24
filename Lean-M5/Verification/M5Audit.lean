module

public import Integration.LogSquared.Exports
public import Verification.M5Controls

/-!
# End-to-end audit without an algorithmic premise

Use a common triple for the direct and recounted graph runs. The other
service programs are independent of the two input graphs.
-/
set_option autoImplicit false

namespace GI.Verification.M5
open GI.LogSquared

public theorem checked (h : Classification) :
    ∃ (p : RAM.Program) (a b : ℕ),
      Literal p a b ∧
      Recount.Recounted p a b ∧
      Recount.Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2)*(n+2)^b) := by
  obtain ⟨p,a,b,hp,_,count,rc⟩ := log_squared_recount_of_cfsg (classification_iff.mp h)
  exact ⟨p,a,b,literal_iff.mp hp,count,rc⟩

open GI.LogSquared.Wide.Wire.LeafPlay GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation

/-- Keep the contracts used by a client in one place. Each field is checked
against the corresponding theorem below by the kernel. -/
public structure Signatures : Prop where
  graph : CFSG → ∃ p a b, FullBound p a b ∧ Measured p a b
  receipts : CFSG → ∃ p a b, FullBound p a b ∧ Measured p a b ∧
    Recount.Recounted p a b ∧
    Recount.Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2)*(n+2)^b)
  bounds : CFSG → ∃ p a b, FullBound p a b ∧ Measured p a b ∧
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits), 2 ≤ n → 1 ≤ d →
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers p G H w (d^(2*a*Nat.log 2 d) * n^(8*a+2*b))) ∧
    (∀ (C : ℝ) (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
      2 ≤ n → (d : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) →
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers p G H w (n^(⌈C^2⌉₊*(2*a) + (8*a+2*b)))) ∧
    (∀ (C : ℝ) (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
      Real.logb 2 ((d:ℝ)+2) ≤ C * Real.sqrt (Real.logb 2 ((n:ℝ)+2)) →
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers p G H w ((n+2)^(⌈C^2⌉₊*(2*a) + (8*a+2*b)))) ∧
    (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits), GraphEncoding G H w →
      FullAnswers p G H w (2^((a+b)*(Nat.clog 2 (n+2))^2)))
  classification : Classification ↔ CFSG
  contract : ∀ {p a b}, FullBound p a b ↔ Literal p a b
  literal : Classification → ∃ p a b, Literal p a b ∧ Recount.Recounted p a b ∧
    Recount.Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2)*(n+2)^b)
  empty : ∀ {p a b}, FullBound p a b → ∀ (G H : SimpleGraph (Fin 0)) (d : ℕ),
    FullAnswers p G H (encodeInput (n := 0) (fun _ => []) (fun _ => []))
      (LogSquaredBudget a b 0 d)
  edgeless : ∀ {p a b}, FullBound p a b → ∀ n,
    let w := encodeInput (n := n) (fun _ => []) (fun _ => [])
    ∃ (u : Equiv.Perm (Fin n)) (s t : List (Equiv.Perm (Fin n))),
      RAM.RunsIn p w ((Codec.fullReply n).put (some u,s,t)) (LogSquaredBudget a b n 0) ∧
      Subgroup.closure {g | g ∈ s} = ⊤ ∧ Subgroup.closure {g | g ∈ t} = ⊤
  failure : ∀ {n p a b} {G H : SimpleGraph (Fin n)},
    FullBound p a b → ¬ Nonempty (G ≃g H) → ∀ {w d},
    DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
    ∃ s t, GeneratesAut G s ∧ GeneratesAut H t ∧
      RAM.RunsIn p w ((Codec.fullReply n).put (none,s,t)) (LogSquaredBudget a b n d)
  stable : ∀ {n p a b} {G H : SimpleGraph (Fin n)}, FullBound p a b → ∀ {w d e},
    DegreeBound G d → DegreeBound H d → DegreeBound G e → DegreeBound H e →
    GraphEncoding G H w → ∃! z : FullReply n, FullCorrect G H z ∧
      RAM.RunsIn p w ((Codec.fullReply n).put z) (LogSquaredBudget a b n d) ∧
      RAM.RunsIn p w ((Codec.fullReply n).put z) (LogSquaredBudget a b n e)
  copies : ∀ {z : FullReply 4}, FullCorrect matching ⊥ z →
    z.1 = none ∧ exchange ∈ Subgroup.closure {g | g ∈ z.2.1} ∧
      Equiv.swap (0 : Fin 4) 1 ∈ Subgroup.closure {g | g ∈ z.2.1} ∧
      Subgroup.closure {g | g ∈ z.2.2} = ⊤
  rigidity : ∀ {n} {G : SimpleGraph (Fin n)} {z : FullReply n}, FullCorrect G G z →
    (∀ σ : Equiv.Perm (Fin n), (∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)) → σ = 1) →
    z.1 = some 1 ∧ Subgroup.closure {g | g ∈ z.2.1} = ⊥ ∧
      Subgroup.closure {g | g ∈ z.2.2} = ⊥
  proper : ∀ {z : FullReply 4},
    (∀ g ∈ z.2.1, ∀ i, (g i).val / 2 = i.val / 2) → ¬ FullCorrect matching ⊥ z
  noSuffix : ∀ {n} (x : FullReply n) {t : Bits}, t ≠ [] →
    (Codec.fullReply n).decode ((Codec.fullReply n).put x ++ t) = none
  noOmission : ∀ {n} (u : Option (Equiv.Perm (Fin n))) (l : List (Equiv.Perm (Fin n))),
    (Codec.fullReply n).decode
      ((Codec.answer n).put u ++ (Codec.permutation n).list.put l) = none
  charge : ∀ {p : RAM.Program} {w y : Bits} {L : ℕ}, RAM.RunsIn p w y L →
    w.length + y.length < L
  actions : CFSG → Explicit.Uniform
  rows : ∀ h : CFSG, Explicit.Uniform ∧ ∀ k, Programs h native_covers native_polar k
  vectors : CFSG → ∀ k, VectorTransport k
  allPairs : CFSG → ∀ k, AllVectors k
  tensorProgram : ∃ (P : RAM.Program) (b : ℕ), ∀ x : Root, x.TensorSpec ∧
    RAM.RunsIn P x.packet x.tensorOutput ((x.packet.length+2)^b)
  dimensions : ∀ x : Root, (∏ a, x.width a) * (∏ j, x.otherWidth j) = x.delta
  source : ∀ (x : Root) {H V I : Type} [Group H] [AddCommGroup V] [Module (ZMod x.p) V]
    [Fintype I] {b : ℕ}, CFSG → ∀ π : H →* Equiv.Perm (Fin b), Function.Injective π →
    ∀ (A : Subgroup H) [hn : A.Normal] (f : A → V), (∀ u v, f (u*v) = f u + f v) →
    Function.Surjective f → ∀ ρ : FiniteAlgebra.LinearRight (ZMod x.p) H V,
    (∀ (u : A) (g : H), f ⟨g⁻¹ * u.val * g,hn.conj_mem' _ u.property g⟩ = ρ.act g (f u)) →
    Vector.Source.Copies I ρ x.N.action →
      (∏ i : x.chief.activeSlots, Simple.minIndex (x.chief.movingType i) ≤ b ^ Root.sourceExponent) ∧
      ∑ i : x.chief.activeSlots, Real.logb 2 (Simple.minIndex (x.chief.movingType i)) ≤
        (Root.sourceExponent : ℝ) * Real.logb 2 (b + 2 : ℝ)
  descent : ∃ (P : RAM.Program) (b : ℕ), ∀ x : Root,
    RAM.RunsIn P x.packet x.reply ((x.packet.length+2)^b) ∧
    x.last.embed.range.index ≤ x.N.dimension ∧
    x.rank * x.delta = x.last.child.dimension ∧
    x.last.child.dimension ≤ x.N.dimension ∧
    (∏ i, x.width i) ≤ x.delta ∧
    (∀ i, Nat.card (x.chief.movingType i) ∣ Nat.card x.N.action.left.range) ∧
    ∀ k (h : x.Slots k),
      x.output = RAM.Driver.frame (Affine.Principal.projection x.last) ++ (x.leaf h).body
  chief : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m)),
    ∃ (k : ℕ) (s : ℕ → List c.group), QuotientChief.Correct c k s ∧
      RAM.RunsIn p (QuotientChief.input c) (QuotientChief.reply c k s)
        (((QuotientChief.input c).length+2)^b)
  factors : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m))
    (P : QuotientChief.Piece c), ∃ l : List (List P.group), P.Complete l ∧
      RAM.RunsIn p P.request (P.answer l) ((P.request.length+2)^b)
  movement : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m))
    (P : QuotientChief.Piece c) (g : c.group), P.Complete P.blocks ∧
      (∀ i : P.Index, listGroup (P.row (P.block i) g) =
        listGroup (P.block (P.movement.act i g))) ∧
      RAM.RunsIn p (P.actionInput g) (P.actionOutput g) (((P.actionInput g).length+2)^b)
  projections : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m))
    (P : QuotientChief.Piece c) (i j : P.Index) (s : List P.group),
      (∀ k g, P.coordinates (P.keep i j g) k =
        if k = i ∨ k = j then P.coordinates g k else 1) ∧
      ∃ t : List P.group, listGroup t = ((P.image s).map (P.keep i j)).comap P.projection ∧
        RAM.RunsIn p (P.pairInput i j s) (P.label t) (((P.pairInput i j s).length+2)^b)
  factorsAgree : ∀ {m : ℕ} {c : GI.Cover (Fin m)} (P : QuotientChief.Piece c) (j : P.Index),
    (P.projectionAt j).range = P.image (P.block j)
  abelian : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m))
    (A : QuotientChief.Abelian c) (g : c.group) (x : A.group),
      A.prime.Prime ∧ A.prime ≤ m ∧ A.rank ≤ m^2 ∧
      (∀ i, A.vector (A.basisRep i) = A.basis i) ∧
      (∀ j, (A.orbitRow g j).toMul.val =
        (c.project g)⁻¹ * c.project (A.basisRep j).val * c.project g) ∧
      RAM.RunsIn p (A.request g x) (A.output g x) (((A.request g x).length+2)^b)
  homomorphisms : ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : GI.Cover (Fin m)) (d : GI.Cover (Fin k))
      (F : QuotientChief.Morphism c d) (y : d.group) (s : List d.group),
      listGroup F.kernel = F.map.ker.comap c.project ∧
      listGroup F.image = F.map.range.comap d.project ∧
      (d.project y ∈ F.map.range → F.map (c.project (F.lift y)) = d.project y) ∧
      ((∀ g ∈ s, d.project g ∈ F.map.range) →
        listGroup (F.pull s) = ((listGroup (s.map d.project)).comap F.map).comap c.project) ∧
      RAM.RunsIn p (F.request y s) (F.output y s) (((F.request y s).length+2)^b)
  factorLifts : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m)) (P : QuotientChief.Piece c)
      (i j : P.Index) (s : List P.group),
      (∀ g, P.projection (P.liftPair i j g) = P.keep i j (P.projection g)) ∧
      listGroup P.lowList = P.projection.ker ∧
      RAM.RunsIn p (P.pairInput i j s) (P.label (s.map (P.liftPair i j) ++ P.lowList))
        (((P.pairInput i j s).length+2)^b)
  groupOrder : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m)),
      RAM.RunsIn p (QuotientChief.input c) (RAM.Quartic.Binary.code (Nat.card c.denote))
        (((QuotientChief.input c).length+2)^b)
  permutation : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Equiv.Perm (Fin m))) (x : List (Fin m)) (g : Equiv.Perm (Fin m)),
      listGroup (compressGenerators s) = listGroup s ∧ (compressGenerators s).length ≤ m^2 ∧
      (∀ y, y ∈ listGroup (compressGenerators (QuotientChief.Calculus.fixed s x)) ↔
        y ∈ listGroup s ∧ ∀ i ∈ x, y i = i) ∧
      (compressGenerators (QuotientChief.Calculus.fixed s x)).length ≤ m^2 ∧
      RAM.RunsIn p (QuotientChief.Calculus.input s x g) (QuotientChief.Calculus.reply s x g) (((QuotientChief.Calculus.input s x g).length+2)^b)
  pointTransport : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Equiv.Perm (Fin m))) (x y : Fin m),
      (QuotientChief.Calculus.representatives s x).length ≤ m ∧
      (∀ r ∈ QuotientChief.Calculus.representatives s x, r ∈ listGroup s) ∧
      (∀ g ∈ listGroup s, ∃ r ∈ QuotientChief.Calculus.representatives s x, r x = g x) ∧
      (∀ g, g ∈ listGroup s ∧ g x = y ↔
        ∃ r ∈ QuotientChief.Calculus.hits s x y, r⁻¹ * g ∈ listGroup (compressGenerators (QuotientChief.Calculus.fixed s [x]))) ∧
      RAM.RunsIn p (QuotientChief.Calculus.ask s x y) (QuotientChief.Calculus.answer s x y) (((QuotientChief.Calculus.ask s x y).length+2)^b)
  factorRequest : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : GI.Cover (Fin m)) (j : Fin (QuotientChief.length c)),
      (∀ h, QuotientChief.Dispatch.packet c j = (QuotientChief.Dispatch.elementary c j h).packet) ∧
      (∀ h, QuotientChief.Dispatch.packet c j = (QuotientChief.Dispatch.product c j h).request) ∧
      RAM.RunsIn p (QuotientChief.Dispatch.request c j) (QuotientChief.Dispatch.response c j) (((QuotientChief.Dispatch.request c j).length+2)^b)
  pointImage : ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
    (F : QuotientChief.Morphism c d) (x : c.group),
    ∃ y : d.group, d.project y = F.map (c.project x) ∧
      RAM.RunsIn p (F.atInput x) ((Codec.permutation k).put (d.group.subtype y))
        (((F.atInput x).length+2)^b)
  membership : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Equiv.Perm (Fin m)))
    (g : Equiv.Perm (Fin m)), ∃ w : List StraightLine.Instruction,
      StraightLine.LegalProgram s.length w ∧
      (g ∈ listGroup s → ∃ t, StraightLine.run s w = t ++ [g]) ∧
      RAM.RunsIn p (StraightLine.input s g) (StraightLine.reply s g w)
        (((StraightLine.input s g).length+2)^b)
  detectLetters : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m))
    [IsSimpleGroup c.denote] [Group.IsPerfect c.denote],
    RAM.RunsIn p (QuotientChief.input c)
      (Codec.nat.put (RAM.First.Image.bit (Simple.NaturalAlternating c.denote)))
      (((QuotientChief.input c).length+2)^b)
  naturalLetters : ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
    [IsSimpleGroup c.denote] [Group.IsPerfect c.denote]
    (a : Alphabet.Arrow c d) (s : Simple.NaturalAlternating c.denote),
    (Alphabet.Seven.chosen c s).count = Simple.minIndex c.denote ∧
    (Alphabet.Seven.transport a s).altCongrHom =
      ((Alphabet.Seven.chosen c s).ident.symm.trans a.iso).trans
        (Alphabet.Seven.chosen d (Alphabet.Seven.target a s)).ident ∧
    RAM.RunsIn p a.F.input (Alphabet.table (Alphabet.Seven.transport a s))
      ((a.F.input.length+2)^b)
  alphabetSize : CFSG → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] (t : ℕ), EmbedsSym t T → ¬ Simple.NaturalAlternating T →
    Simple.minIndex T ≤ t ∧
    Nat.card (MulAut T) ≤ (Scales.mk (Simple.minIndex T)).P ^ Alphabet.Elements.cost ∧
    Nat.card T ≤ (Scales.mk t).P ^ Alphabet.Elements.cost
  elementLetters : CFSG → ∃ (p : RAM.Program) (a b : ℕ),
    ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (f : Alphabet.Arrow c d) (t : ℕ) [IsSimpleGroup c.denote] [Group.IsPerfect c.denote],
      EmbedsSym t c.denote → ¬ Simple.NaturalAlternating c.denote →
      (∀ j, Alphabet.Elements.index d (Alphabet.Elements.transport f j) =
        f.F.map (Alphabet.Elements.index c j)) ∧
      RAM.RunsIn p (CoreRAM.header t f.F.input) (Alphabet.Elements.reply f)
        (LogSquaredBudget a b (CoreRAM.header t f.F.input).length t)
  moduleTest : ∃ (p : RAM.Program) (b : ℕ), ∀ x : ModuleTest.Action,
    ∃ w : Bits, x.Valid w ∧ RAM.RunsIn p x.input w ((x.input.length+2)^b)
  simpleSubmodule : ∃ (p : RAM.Program) (b : ℕ), ∀ x : ModuleTest.Action,
    Nontrivial x.V → ∃ w : Bits, x.Found w ∧ RAM.RunsIn p x.input w ((x.input.length+2)^b)
  shortLine : ∃ (p : RAM.Program) (b : ℕ), ∀ z : ShortDual.SlotInput,
    z.request.length ≤ z.measure^14 ∧
    ∃ (s : Fin (z.j+1)) (φ : Module.Dual z.F z.V), z.Correct s φ ∧
      RAM.RunsIn p z.request (z.reply s φ) ((z.request.length+2)^b)
  innerAction : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m))
      [IsSimpleGroup c.denote] (F : QuotientChief.Morphism c c),
      (InnerRAM.inner F ↔ ∃ x, InnerRAM.Implements F x) ∧
      (InnerRAM.inner F → InnerRAM.Implements F (c.project (InnerRAM.representative F))) ∧
      RAM.RunsIn p F.input (InnerRAM.answer F) ((F.input.length+2)^b)
  minimalNormals : ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)),
    ∃ l : List (List c.group), MinimalRAM.Full c l (MinimalRAM.Nonabelian c) ∧
      (RadicalFree c.denote → MinimalRAM.Full c l (MinimalRAM.IsMinimal c)) ∧
      RAM.RunsIn p (QuotientChief.input c) (MinimalRAM.answer c l)
        (((QuotientChief.input c).length+2)^b)
  sylowLift : ∀ {A Q : Type} [Group A] [Finite A] [Group Q] [IsMulCommutative Q]
    {p : ℕ} [Fact p.Prime] (q : A →* Q), Function.Surjective q → IsPGroup p Q →
    ∀ u : MulAut A, ∃ P : Sylow p A, (P : Subgroup A).map q = ⊤ ∧
      ∃ a : A, (∀ x : A, x ∈ P ↔ u (a⁻¹ * x * a) ∈ P) ∧
        ∀ x : A, q (u (a⁻¹ * x * a)) = q (u x)
  order : ∀ {α : Type} [Fintype α] [DecidableEq α] (P : Subgroup (Equiv.Perm α)),
    2 ≤ Nat.card α → MulAction.IsMultiplyPretransitive P α 2 →
    ¬ alternatingGroup α ≤ P →
    Nat.card P ≤ 2^(14 * (Nat.log 2 (Nat.card α))^2)

public theorem signatures : Signatures where
  graph := log_squared_full_joint_of_cfsg
  receipts := log_squared_recount_of_cfsg
  classification := classification_iff
  contract := @literal_iff
  literal := checked
  empty := @order_zero
  edgeless := @zero_degree
  failure := @negative
  actions := log_squared_explicit_of_cfsg
  rows := log_squared_services_of_cfsg
  vectors := log_squared_vectors_of_cfsg
  allPairs := log_squared_all_vectors_of_cfsg
  tensorProgram := Root.tensorProgram
  dimensions := Root.exactProduct
  source := @Root.section_indices
  descent := reach
  chief := QuotientChief.uniform
  factors := QuotientChief.Piece.uniform
  movement := QuotientChief.Piece.induced
  projections := QuotientChief.Piece.projections
  factorsAgree := @QuotientChief.Piece.lands
  abelian := QuotientChief.Abelian.uniform
  homomorphisms := QuotientChief.Morphism.uniform
  factorLifts := QuotientChief.Piece.aligned
  groupOrder := QuotientChief.Orders.uniform
  permutation := QuotientChief.Calculus.uniform
  pointTransport := QuotientChief.Calculus.transport
  factorRequest := QuotientChief.Dispatch.uniform
  pointImage := QuotientChief.Morphism.forward_program
  membership := StraightLine.uniform
  detectLetters := Alphabet.Seven.selector
  naturalLetters := Alphabet.Seven.uniform
  alphabetSize := fun h _ _ _ _ _ _ e v => Alphabet.Elements.order h e (Alphabet.remaining v)
  elementLetters := by
    intro h
    obtain ⟨p,a,b,go⟩ := Alphabet.Elements.uniform h
    exact ⟨p,a,b,fun m k c d f t _ _ e v => go m k c d f t e (Alphabet.remaining v)⟩
  moduleTest := ModuleTest.Action.uniform
  simpleSubmodule := ModuleTest.Positive.uniform
  shortLine := ShortDual.uniform
  innerAction := InnerRAM.uniform
  minimalNormals := MinimalRAM.uniform
  sylowLift := @QuotientChief.sylow_lift
  stable := @degree_independent
  copies := @repeated_components
  bounds := log_squared_ranges_of_cfsg
  rigidity := @rigid
  proper := @insufficient
  noSuffix := @trailing
  noOmission := @missing_list
  charge := @strict_charge
  order := @double_order

#print axioms GI.Verification.M5.signatures
#print axioms GI.log_squared_full_joint_of_cfsg
#print axioms GI.log_squared_recount_of_cfsg
#print axioms GI.log_squared_ranges_of_cfsg
#print axioms GI.LogSquared.advertised_cost
#print axioms GI.LogSquared.window_cost
#print axioms GI.log_squared_explicit_of_cfsg
#print axioms GI.log_squared_services_of_cfsg
#print axioms GI.LogSquared.QuotientChief.uniform
#print axioms GI.LogSquared.QuotientChief.Piece.uniform
#print axioms GI.LogSquared.QuotientChief.Piece.induced
#print axioms GI.LogSquared.QuotientChief.Piece.projections
#print axioms GI.LogSquared.QuotientChief.Piece.lands
#print axioms GI.LogSquared.QuotientChief.Abelian.uniform
#print axioms GI.LogSquared.QuotientChief.Abelian.values_formula
#print axioms GI.LogSquared.QuotientChief.Abelian.matrix_formula
#print axioms GI.LogSquared.QuotientChief.Morphism.uniform
#print axioms GI.LogSquared.QuotientChief.Piece.aligned
#print axioms GI.LogSquared.QuotientChief.Orders.uniform
#print axioms GI.LogSquared.QuotientChief.Calculus.uniform
#print axioms GI.LogSquared.QuotientChief.Calculus.transport
#print axioms GI.LogSquared.QuotientChief.Dispatch.uniform
#print axioms GI.LogSquared.QuotientChief.Morphism.forward_program
#print axioms GI.LogSquared.StraightLine.uniform
#print axioms GI.LogSquared.Alphabet.Seven.selector
#print axioms GI.LogSquared.Alphabet.Seven.uniform
#print axioms GI.LogSquared.Alphabet.Seven.bounded
#print axioms GI.LogSquared.Alphabet.Elements.order
#print axioms GI.LogSquared.Alphabet.Elements.uniform
#print axioms GI.LogSquared.Alphabet.remaining
#print axioms GI.LogSquared.Alphabet.NaturalModel.identity
#print axioms GI.LogSquared.Alphabet.NaturalModel.composition
#print axioms GI.LogSquared.Alphabet.Elements.identity
#print axioms GI.LogSquared.Alphabet.Elements.composition
#print axioms GI.LogSquared.ModuleTest.Action.uniform
#print axioms GI.LogSquared.ModuleTest.Positive.uniform
#print axioms GI.LogSquared.ModuleTest.Action.short
#print axioms GI.LogSquared.ShortDual.SlotInput.correct
#print axioms GI.LogSquared.ShortDual.SlotInput.rows_iff
#print axioms GI.LogSquared.ShortDual.SlotInput.minimum
#print axioms GI.LogSquared.ShortDual.SlotInput.short
#print axioms GI.LogSquared.ShortDual.uniform
#print axioms GI.LogSquared.InnerRAM.uniform
#print axioms GI.LogSquared.MinimalRAM.uniform
#print axioms GI.LogSquared.QuotientChief.sylow_lift
#print axioms GI.LogSquared.StraightLine.replace
#print axioms GI.LogSquared.StraightLine.Evaluate.result
#print axioms GI.log_squared_vectors_of_cfsg
#print axioms GI.log_squared_all_vectors_of_cfsg
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.survey
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.tensorProgram
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.exactProduct
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.Root.liftedBasis
#print axioms GI.LogSquared.Wide.Wire.LeafPlay.reach
#print axioms GI.LogSquared.double_order
#print axioms GI.Verification.M5.classification_iff
#print axioms GI.Verification.M5.literal_iff
#print axioms GI.Verification.M5.order_zero
#print axioms GI.Verification.M5.zero_degree
#print axioms GI.Verification.M5.negative
#print axioms GI.Verification.M5.degree_independent
#print axioms GI.Verification.M5.repeated_components
#print axioms GI.Verification.M5.rigid
#print axioms GI.Verification.M5.singleton
#print axioms GI.Verification.M5.insufficient
#print axioms GI.Verification.M5.trailing
#print axioms GI.Verification.M5.missing_list
#print axioms GI.Verification.M5.strict_charge
#print axioms GI.Verification.M5.memory_charge
#print axioms GI.Verification.M5.checked

end GI.Verification.M5
