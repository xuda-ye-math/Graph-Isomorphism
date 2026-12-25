module

public import GITheory.FPT.Classification
public import Isomorphism.LogSquared.Receipt
public import Integration.LogSquared.Exports
import all Integration.LogSquared.Main
import all Integration.LogSquared.Exports
import Lean

/-!
# Global audit of graph isomorphism and the exported services

The classification is a parameter. Expand it and the machine contract
independently, then obtain both cost accounts for the same program.
-/

@[expose] public section

set_option autoImplicit false
namespace GI.Verification.GlobalAudit
open GI.Simple

def Classification : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    ClassicalFamily T ∨ SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T ∨
    (∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group))

theorem classification_iff : Classification ↔ GI.CFSG := Iff.rfl

def Literal (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
    (∀ i, (G.neighborSet i).ncard ≤ d) → (∀ i, (H.neighborSet i).ncard ≤ d) →
    (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
    (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
    let w := encodeInput r s
    let L := 2 ^ (a * (Nat.clog 2 (d+2))^2) * (n+2)^b
    ∃ (c : ℕ) (t : RAM.State) (z : FullReply n),
      RAM.run L ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ = some (c,t) ∧
      w.length + c + (t.reg 1).length ≤ L ∧
      t.reg 1 = (Codec.fullReply n).put z ∧
      (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
      (∀ σ, z.1 = some σ → ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) ∧
      z.2.1.length ≤ (n+1)^2 ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∈ Subgroup.closure {g | g ∈ z.2.1} ↔
        ∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)) ∧
      z.2.2.length ≤ (n+1)^2 ∧
      (∀ σ : Equiv.Perm (Fin n), σ ∈ Subgroup.closure {g | g ∈ z.2.2} ↔
        ∀ i j, H.Adj i j ↔ H.Adj (σ i) (σ j))

variable {n : ℕ} {p : RAM.Program} {a b : ℕ}
    {G H : SimpleGraph (Fin n)} {z : FullReply n}

theorem witness (h : FullCorrect G H z) :
    (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
    (∀ σ, z.1 = some σ → ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
  have hit := h.1
  cases e : z.1 with
  | none =>
    rw [e] at hit
    exact ⟨⟨fun _ => hit,fun _ => rfl⟩,fun _ e => nomatch e⟩
  | some σ =>
    rw [e] at hit
    refine ⟨⟨(fun h => nomatch h),fun h => (h ⟨isoOfCorrect hit⟩).elim⟩,?_⟩
    rintro τ e
    cases e
    exact hit

theorem literal_iff : FullBound p a b ↔ Literal p a b := by
  constructor
  · intro bound n d G H r s dg dh hr hs
    obtain ⟨z,hz,c,t,run,out,charge⟩ :=
      bound n d G H _ dg dh ⟨r,s,hr,hs,rfl⟩
    rw [← out] at charge
    exact ⟨c,t,z,run.run_eq (LogSquaredBudget a b n d) (by omega),charge,out,(witness hz).1,(witness hz).2,
      hz.2.1.1,hz.2.1.2,hz.2.2⟩
  rintro run n d G H w dg dh ⟨r,s,hr,hs,rfl⟩
  obtain ⟨c,t,z,steps,charge,out,miss,hit,gl,gg,hl,hg⟩ := run n d G H r s dg dh hr hs
  have answer : Correct G H z.1 := by
    cases e : z.1 with
    | none => exact miss.mp e
    | some σ => exact hit σ e
  exact ⟨z,⟨answer,⟨gl,gg⟩,hl,hg⟩,c,t,RAM.halts_of_run _ steps,out,by rwa [← out]⟩

end GI.Verification.GlobalAudit

namespace GI.Verification.GlobalAudit
open GI.LogSquared

public theorem checked (h : Classification) :
    ∃ (p : RAM.Program) (a b : ℕ),
      Literal p a b ∧
      Recount.Recounted p a b ∧
      Recount.Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2)*(n+2)^b) := by
  obtain ⟨p,a,b,hp,_,count,rc⟩ := log_squared_recount_of_cfsg (classification_iff.mp h)
  exact ⟨p,a,b,literal_iff.mp hp,count,rc⟩

end GI.Verification.GlobalAudit

end

#print GI.CFSG
#print GI.Verification.GlobalAudit.Literal
#print GI.LogSquared.Recount.Receipt
#check GI.log_squared_full_joint_of_cfsg
#check GI.Verification.GlobalAudit.checked

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let roots := [
    ``GI.log_squared_full_joint_of_cfsg,
    ``GI.log_squared_recount_of_cfsg,
    ``GI.log_squared_ranges_of_cfsg,
    ``GI.log_squared_explicit_of_cfsg,
    ``GI.log_squared_services_of_cfsg,
    ``GI.log_squared_vectors_of_cfsg,
    ``GI.log_squared_all_vectors_of_cfsg,
    ``GI.Verification.GlobalAudit.checked]
  for root in roots do
    let some (.thmInfo _) := (← getEnv).find? root
      | throwError "Expected a theorem at {root}"
    let axs ← collectAxioms root
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {root}"
    logInfo m!"{root} depends on axioms {axs.toList}"
  logInfo m!"Global axiom audit passed for {roots.length} theorems."
