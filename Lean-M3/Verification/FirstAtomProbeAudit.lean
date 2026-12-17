import GIMachine.First.Atom.Probe.Search
import GIMachine.First.Restrict.Single

/-!
# Uniform programs and answer checks for the primitive probe

Index the formula by pairs of admissible input and output words.
Only the input word is available in the register context. Compiling
once over all such pairs puts the code and polynomial outside the
quantifiers over groups, degrees, numberings and generating lists.
-/

noncomputable section

namespace GI.Verification.FirstAtomProbe

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Atom

def Uniform (R : Bits → Bits → Prop) : Prop :=
  ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (i o : Bits), R i o →
    ∀ st : State, high k st →
      RunsTo (P k) (st.set 0 i) (st.set 0 o) (A*(i.length+1)^b)

theorem uniform (R : Bits → Bits → Prop)
    (h : ∀ {α : Type} (i o : α → Bits), (∀ a, R (i a) (o a)) →
      Word (Restrict.single i) o) : Uniform R := by
  let J := {w : Bits × Bits // R w.1 w.2}
  obtain ⟨P,A,b,run⟩ := Restrict.single_program
    (h (fun a : J => a.val.1) (fun a => a.val.2) (fun a => a.property))
  exact ⟨P,A,b,fun k i o hw => run k ⟨(i,o),hw⟩⟩

def centralRequest (v : View) (s : List v.G) (u : v.G) :=
  Codec.nat.put v.n ++ (Codec.permutation v.n).list.put ((u :: s).map v.act)

def centralResponse (v : View) (s : List v.G) (u : v.G) :=
  (Codec.permutation v.n).list.put
    ((Probe.pack (v := v) (v.D.centralize s u)).map v.act)

def Central (i o : Bits) : Prop :=
  ∃ (v : View) (s : List v.G) (u : v.G),
    i = centralRequest v s u ∧ o = centralResponse v s u

theorem central_program : Uniform Central := by
  apply uniform
  intro α i o h
  choose v s u hi ho using h
  let z := fun a => some (s a,u a)
  let Γ := Restrict.single i
  have raw := Restrict.input i
  have hn : Num Γ (fun a => (v a).n) :=
    raw.headField.congr fun a => by rw [hi,centralRequest,field_zero]
  have hz : Probe.Saved Γ v z :=
    (raw.afterFields (Num.const _ 1)).congr fun a => by
      rw [hi,centralRequest,Restrict.after_one]
      rfl
  apply Word.congr (Probe.centralizeSaved v s u hn
    (Probe.tail v z hn hz) (Probe.current v z hn hz))
  exact fun a => (ho a).symm

def request (v : View) (s : List v.G) (x y : v.X) :=
  Codec.nat.put v.n ++ (Codec.nat.put (v.e x).val ++ (Codec.nat.put (v.e y).val ++
    (Codec.permutation v.n).list.put (s.map v.act)))

def response (v : View) (s : List v.G) (x y : v.X) :=
  (Codec.permutation v.n).list.put ((v.D.probe s x y).toList.map v.act)

def Search (i o : Bits) : Prop :=
  ∃ (v : View) (s : List v.G) (x y : v.X), listGroup s = ⊤ ∧ v.D.ρ.Primitive ∧
    i = request v s x y ∧ o = response v s x y

theorem probe_program : Uniform Search := by
  apply uniform
  intro α i o h
  choose v s x y ht hp hi ho using h
  let Γ := Restrict.single i
  have raw := Restrict.input i
  have hn : Num Γ (fun a => (v a).n) :=
    raw.headField.congr fun a => by rw [hi,request,field_zero]
  have hx : Num Γ (fun a => ((v a).e (x a)).val) :=
    (raw.field (Num.const _ 1)).congr fun a => by rw [hi,request,field_succ,field_zero]
  have hy : Num Γ (fun a => ((v a).e (y a)).val) :=
    (raw.field (Num.const _ 2)).congr fun a => by
      rw [hi,request,field_succ,field_succ,field_zero]
  have hs : Image.PermList Γ (fun a => (s a).map (v a).act) :=
    (raw.afterFields (Num.const _ 3)).congr fun a => by
      rw [hi,request,Restrict.after_succ,Restrict.after_succ,Restrict.after_one]
  apply Word.congr (Probe.probe v s x y ht hp hn hs hx hy)
  exact fun a => (ho a).symm

theorem central_certificate (v : View) (s : List v.G) (u : v.G) :
    (centralResponse v s u = (Codec.permutation v.n).list.put [] ∧
      ∀ g : v.G, g * u⁻¹ ∈ listGroup s → g ∉ Subgroup.centralizer (listGroup s : Set v.G)) ∨
    ∃ (t : List v.G) (r : v.G),
      centralResponse v s u = (Codec.permutation v.n).list.put ((r :: t).map v.act) ∧
      ∀ g : v.G, g * r⁻¹ ∈ listGroup t ↔ g * u⁻¹ ∈ listGroup s ∧
        g ∈ Subgroup.centralizer (listGroup s : Set v.G) := by
  cases he : v.D.centralize s u with
  | none =>
    left
    refine ⟨by rw [centralResponse,he]; rfl,?_⟩
    intro g hg hc
    have h := (v.D.centralize_iff s u g).mpr ⟨hg,hc⟩
    rw [he] at h
    exact h
  | some p =>
    obtain ⟨t,r⟩ := p
    right
    refine ⟨t,r,by rw [centralResponse,he]; rfl,?_⟩
    intro g
    have h := v.D.centralize_iff s u g
    rw [he] at h
    exact h

theorem candidates (v : View) (s : List v.G) (x y : v.X)
    (ht : listGroup s = ⊤) (hp : v.D.ρ.Primitive) :
    ((v.D.centralList s x y).map v.act).length ≤ v.n ^ 5 ∧
      ∀ g : v.G, v.act g ∈ (v.D.centralList s x y).map v.act ↔
        g ∈ Subgroup.centralizer (Service.pair v.D.ρ x y : Set v.G) := by
  constructor
  · rw [List.length_map,← v.size]
    exact v.D.centralList_length s x y ht hp
  intro g
  rw [List.mem_map, ← v.D.centralList_iff s x y ht hp g]
  constructor
  · rintro ⟨h,hh,he⟩
    exact v.faithful he ▸ hh
  · exact fun h => ⟨g,h,rfl⟩

theorem certificate (v : View) (s : List v.G) (x y : v.X)
    (ht : listGroup s = ⊤) (hp : v.D.ρ.Primitive) (hxy : x ≠ y) :
    (response v s x y = (Codec.permutation v.n).list.put [] ∧ Service.Dense v.D.ρ) ∨
    ∃ g : v.G, response v s x y = (Codec.permutation v.n).list.put [v.act g] ∧
      v.act g ≠ 1 ∧ MinimalNormal (Subgroup.normalClosure {g}) := by
  cases he : v.D.probe s x y with
  | none =>
    exact Or.inl ⟨by rw [response,he]; rfl,v.D.probe_none s x y ht hp hxy he⟩
  | some g =>
    right
    refine ⟨g,by rw [response,he]; rfl,?_,v.D.probe_some s x y ht hp he⟩
    rw [Service.Domain.probe] at he
    have h := List.find?_some he
    rw [decide_eq_true_eq] at h
    exact fun hg => h.1 ((map_eq_one_iff v.act v.faithful).mp hg)

#print axioms Probe.prune_eq
#print axioms Probe.orbitOf
#print axioms Probe.orbit
#print axioms Probe.representative
#print axioms Probe.stabilizer
#print axioms Probe.fix
#print axioms Probe.fold
#print axioms Probe.requests
#print axioms Probe.seek_eq
#print axioms Probe.seek
#print axioms Probe.trials
#print axioms Probe.join
#print axioms Probe.visit_eq
#print axioms Probe.centralizeSaved
#print axioms Probe.centralize
#print axioms Probe.subgroup_size
#print axioms Probe.unpack
#print axioms Probe.centralList
#print axioms Probe.probe
#print axioms uniform
#print axioms central_program
#print axioms probe_program
#print axioms central_certificate
#print axioms candidates
#print axioms certificate

end GI.Verification.FirstAtomProbe
