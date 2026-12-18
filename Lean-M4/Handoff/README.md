# Evidence for the M4 source checkpoint

The base is the source cut from 18 December 2026 at 18:51:16 UTC. The five library roots were refreshed to include every local module in the cut. The proof outline, cross-references and optional skill use paths relative to the package. No build cache, model output, user account or private workstation configuration is needed to interpret the source.

| Evidence | Meaning |
| --- | --- |
| [Run summary](Checks/Run.txt) and [roots](Checks/Roots.log) | The five roots passed together with warnings treated as errors. This run reused existing Lake objects. |
| [Checkpoint output](Checks/Checkpoint.log) | The complete target is a proposition. The proved reduction still depends on the arguments shown in the type of `frontier`. Its axiom check allows `propext`, `Classical.choice` and `Quot.sound`. |
| [Audit outputs](Checks) | The twelve single-exponential audits, [inventory](Checks/Inventory.log) and [M3 catalogue audit](Checks/EnumerationJointCatalogueAudit.log) passed. The inventory totals include prior milestones. |
| [Outline links](Checks/Coverage.log) and [premises](Checks/Premises.log) | Structural checks on the tables. These counts do not measure mathematical completion. |
| [Ordinary experiment](ordinary-files.tsv) | The reconstruction script checked the bytes of all 551 changes. The experiment is outside the base checks. |

Run `sha256sum -c --quiet Handoff/SHA256SUMS` from the package root to verify an unedited copy. Run [Handoff/check](check) again to create new local reports under `.lake`. It does not replace the frozen reports. The reports cover the selected checks. A complete clean build and an independent audit of a final CFSG-only theorem remain future work.

## Optional skill

The bundled [Lean skill](../Skills/lean/SKILL.md) can be read directly by a collaborator or linked into their own skill collection. Its guard locates the root relative to the script. The offline `doctor` and `verify` modes passed on this snapshot using a degree-zero budget identity. Both made zero remote calls. No agy account is provided. The `prove` mode can send an approved brief and goal names to a model. Use it only after obtaining permission for that data and account. The [runner notes](../Skills/lean/references/runner.md) document Linux requirements and fallback behavior.

## A short prompt for the next session

> Work in Lean-M4. Read Checkpoint.lean and RESUME-M4.md first. Keep the public conclusion and the exact classification premise fixed. For the independent table task, read Handoff/SmallTable.md and GIMachine/Auxiliary/SingleExponential/Components/Service.lean. Report the types you prove, any remaining arguments, the modules you change, and the results of guarded Lean checks. Leave the optional ordinary patch isolated. Do not infer completion of M4 from a passing checkpoint.
