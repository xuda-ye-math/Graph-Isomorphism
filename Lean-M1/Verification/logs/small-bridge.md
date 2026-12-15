# Cyclic, alternating and sporadic alternatives

This note records an earlier comparison with the AxiomMath catalog. For M1, the [classification hypothesis](../../GITheory/FPT/Classification.lean) uses the sporadic presentations from [Tau Ceti](../../External/tau-ceti/README.md). The [M1 proof](../../GITheory/FPT/Sporadic.lean) bounds the orders by taking a maximum over the fixed list of presentations. It needs no numerical order assumption from the table below.

## Upstream scope

The [pinned exhaustiveness theorem](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Milestones/CFSG_exhaustiveness.lean#L3927-L3932) takes a group in `Type` with `Finite` and `IsSimpleGroup` instances. It concludes [`CFSG.Blueprint.Catalog`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/Catalog.lean#L132-L135). Those are the physical source lines corresponding to the web reader's 119–122. The local `GI.Simple.ExplicitClassification` additionally assumes `Group.IsPerfect`.

* The first disjunct supplies a prime natural number `p` and an isomorphism from the group to `Multiplicative (ZMod p)`. Commutativity contradicts nontrivial perfectness.
* The second supplies a natural number `n ≥ 5` and an isomorphism to `alternatingGroup (Fin n)`. From seven onward this is the local natural alternating alternative. Degrees five and six give order at most 360.
* After the classical and exceptional disjuncts, [`SporadicRep`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L183-L184) supplies a name and a nonempty isomorphism from the group to the corresponding [`Carrier`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L152-L181). Each order needs separate evidence. The five [Mathieu closures](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L29-L47) and [first Janko matrix model](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L49-L51) already fit the required cap by their ambient sizes.
* [`NativeCatalog`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeCatalog.lean#L10-L13) uses the different [`nativeCarrier` selector](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadicReps.lean#L9-L16). This comparison uses the ordinary catalog throughout.

## Order evidence

Each link points to the cardinality declaration at the same revision. The Held row uses the first projection. The two largest orders use the [factorizations in `Open.MonsterDefs`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Open/MonsterDefs.lean#L10-L13). For the Monster first apply `Nat.card_congr` to [`CFSG.Sporadic.Bridge.Y443.commutatorMulEquiv`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Bridge/Y443Relabel.lean#L98-L103) from the [catalog commutator](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L148-L150) to the relabeled presentation used in the order theorem.

| Carrier tag | Order | Upstream declaration |
| --- | ---: | --- |
| `M11` | 7920 | [`CFSG.Sporadic.Mathieu.card_M11`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Mathieu/M11.lean#L37) |
| `M12` | 95040 | [`CFSG.Sporadic.Mathieu.card_M12`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Mathieu/M12.lean#L39) |
| `M22` | 443520 | [`CFSG.Sporadic.Mathieu.card_M22`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Mathieu/M22.lean#L40) |
| `M23` | 10200960 | [`CFSG.GH74.card_nativeM23`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/GH74/Orders/Sporadic.lean#L24-L25) |
| `M24` | 244823040 | [`CFSG.Sporadic.Mathieu.card_M24`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Mathieu/M24.lean#L42) |
| `J1` | 175560 | [`CFSG.Sporadic.J1.card_J1`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/J1.lean#L14) |
| `J2` | 604800 | [`CFSG.Sporadic.J2.card_J2`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/J2.lean#L14) |
| `J3` | 50232960 | [`CFSG.Sporadic.J3.card_J3`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/J3.lean#L29) |
| `J4` | 86775571046077562880 | [`CFSG.Sporadic.J4.card_J4`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/J4.lean#L25-L26) |
| `Co1` | 4157776806543360000 | [`CFSG.Sporadic.Co1.card_Co1`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Co1.lean#L24-L25) |
| `Co2` | 42305421312000 | [`CFSG.Sporadic.Co2.card_Co2`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Co2.lean#L22) |
| `Co3` | 495766656000 | [`CFSG.Sporadic.Co3.card_Co3`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Co3.lean#L22) |
| `Fi22` | 64561751654400 | [`CFSG.Sporadic.Fi22.card_Fi22`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Fi22/Simple.lean#L528-L529) |
| `Fi23` | 4089470473293004800 | [`CFSG.Sporadic.Fi23.card_Fi23`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Fi23/Simple.lean#L507-L508) |
| `Fi24Prime` | 1255205709190661721292800 | [`CFSG.Sporadic.Fi24.card_Fi24prime`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Fi24/Simple.lean#L438-L439) |
| `HS` | 44352000 | [`CFSG.Sporadic.HS.card_HS`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/HS.lean#L22) |
| `McL` | 898128000 | [`CFSG.Sporadic.McL.card_McL`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/McL/Simple.lean#L457) |
| `He` | 4030387200 | [`CFSG.Sporadic.He.fam_he_order.1`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/He.lean#L17) |
| `Ru` | 145926144000 | [`CFSG.Sporadic.Ru.card_Ru`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Ru.lean#L22) |
| `Suz` | 448345497600 | [`CFSG.Sporadic.Suz.card_Suz`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Suz/Simple.lean#L438) |
| `ONan` | 460815505920 | [`CFSG.Sporadic.ON.card_ON`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/ON.lean#L11-L12) |
| `HN` | 273030912000000 | [`CFSG.Sporadic.HN.card_HN`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/HN.lean#L23) |
| `Ly` | 51765179004000000 | [`CFSG.Sporadic.Ly.card_Ly`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Ly.lean#L19-L20) |
| `Th` | 90745943887872000 | [`CFSG.Sporadic.Th.card_nativeTh_kernel`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Sporadic/Th/Certificate.lean#L16-L17) |
| `B` | 4154781481226426191177580544000000 | [`CFSG.Monster.Existence.card_nativeB`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Monster/Existence/BabyOrder.lean#L37-L38) |
| `M` | 808017424794512875886459904961710757005754368000000000 | [`CFSG.Milestones.fam_m_finiteness`](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Milestones/FAM_M_finiteness.lean#L13-L14) |

## What the local kernel checked

Import `GITheory.Group.Classification.Bridge.Small.Ambient`. In `GI.Simple.SmallBridge`, `no_cyclic`, `alternating` and `dispatch` handle the first two alternatives. The independent `mathieu` and `janko_one` estimates work for any generators in these ambient models. The list `orders` has 26 distinct entries in carrier order. `baby_value` and `monster_value` verify the two factorizations. `order_lt` checks every entry is below 2^180. `order_le` implies the required cap of 2^248.

`indexed_card` and `indexed_small` take the named-carrier isomorphism and the explicit premise `∀ s, Nat.card (H s) ∈ orders`. The required instance with upstream `Carrier` remains to be checked in a common build. Its 26 cases correspond to the table above. `GI.Simple.ExplicitClassification.of_remaining` removes the elementary alternatives and these orders from the local target while retaining the remaining classification premise.

The pinned [upstream toolchain](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/lean-toolchain) is Lean 4.36.0. The original comparison used Lean 4.34.1 and checked upstream declarations against the source text. The [M1 toolchain](../../lean-toolchain) pins Lean 4.37.0. The [local audit](../SmallBridgeAudit.lean) checks the arithmetic and the precise hypotheses needed to transfer the orders to a family of carriers. No proof terms from the AxiomMath catalog are imported here.
