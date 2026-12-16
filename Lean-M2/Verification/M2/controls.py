#!/usr/bin/env python3
"""Check one literal specification and independent mutations of the M2 statement.

From the built Lean project, run
GI_GIB=8 Verification/guard lake env python3 -B Verification/M2/controls.py
A rejection concerns the type of the existing proof, not the truth of a variant.
"""
import re
import subprocess

# Deliberately independent of the theorem source, including the order of quantifiers.
SPEC = """import Isomorphism.Quartic.OfCFSG
set_option autoImplicit false
open GI GI.QuarticEvaluator
namespace M2Control

def Expected : Prop :=
  GI.CFSG →
  ∃ (p : RAM.Program) (a b : ℕ),
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (2 ^ (a * d ^ 4) * (n + 2) ^ b)) ∧
    (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
      (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
      (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
      let w := wire r s
      let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
      let limit := 2 ^ (a * d ^ 4) * (n + 2) ^ b
      ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
          some (c, final) ∧
        w.length + c + (final.reg 1).length ≤ limit ∧
        ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
            ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
          ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
            ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)))

theorem holds : Expected := GI.quartic_joint_of_cfsg
end M2Control
"""

CASES = [
    ("extra premise", "GI.CFSG →", "GI.CFSG → False →"),
    ("abstract power", "input (2 ^ (a * d ^ 4)", "input (2 ^ (a * d ^ 3)"),
    ("interpreter power", "limit := 2 ^ (a * d ^ 4)", "limit := 2 ^ (a * d ^ 3)"),
    ("second degree ignored", "(s i).length", "(r i).length"),
    ("wrong program", "⟨[p],", "⟨[RAM.Program.skip],"),
    ("wrong input register", "if i = 0", "if i = 2"),
    ("short fuel", "RAM.run limit", "RAM.run (limit - 1)"),
    ("unpriced input", "w.length + c +", "c +"),
    ("unpriced transitions", "w.length + c +", "w.length +"),
    ("unpriced output", " + (final.reg 1).length", ""),
    ("wrong output register", "final.reg 1 = true", "final.reg 2 = true"),
    ("negative polarity", "¬ (∀ i j,", "(∀ i j,"),
    ("wrong positive target", "∧\n            ∀ i j, G.Adj i j ↔ H.Adj",
     "∧\n            ∀ i j, G.Adj i j ↔ G.Adj"),
    ("swapped answer bits", "[false] ∧ ∀ σ", "[true] ∧ ∀ σ"),
]


def check(name, source, positive=False):
    if positive:
        source += "#check M2Control.holds\n"
    # Lean counts mapped imports toward -M. The guard cgroup caps actual memory use.
    run = subprocess.run(
        ["lean", "-j1", "-M", "8600", "-DwarningAsError=true", "--stdin"],
        input=source, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=100)
    log = run.stdout
    errors = [line for line in log.splitlines() if "error:" in line]
    if positive:
        ok = run.returncode == 0 and not errors and "M2Control.holds" in log
    else:
        ok = (run.returncode == 1 and len(errors) == 1
              and re.search(r"error:\s*type mismatch\b", errors[0], re.I)
              and "quartic_joint_of_cfsg" in log and "expected" in log.lower())
    if not ok:
        raise SystemExit(f"Unexpected result for {name} (exit {run.returncode})\n{log}")
    print("ACCEPT" if positive else "REJECT (type mismatch)", name, flush=True)


def main():
    check("GI.quartic_joint_of_cfsg", SPEC, positive=True)
    for name, old, new in CASES:
        if SPEC.count(old) != 1 or old == new:
            raise ValueError(f"Ambiguous or ineffective mutation for {name}")
        trial = SPEC.replace(old, new)
        if name == "swapped answer bits":
            trial = trial.replace("= true :: labels", "= false :: labels")
        check(name, trial)
    print(f"Positive control passed. All {len(CASES)} incompatible specifications were rejected.")


if __name__ == "__main__":
    main()
