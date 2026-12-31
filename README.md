# Project INDRA (`v0.1.0`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![Lean Action CI](https://github.com/Phago000/Project-INDRA/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Phago000/Project-INDRA/actions/workflows/lean_action_ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25824585.svg)](https://doi.org/10.5281/zenodo.25824585)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-INDRA/blob/main/colab/Project_INDRA_Independent_Verify.ipynb)

**Marked Aczel Hypersets (`ZFAU`), Rieger–Bernays Axiom Separation, Counter-Free Modal Expansion, Coalgebraic Phase-Gap Dynamics, and Barwise's Three Views of Common Knowledge in Lean 4.**

- **Toolchain**: `leanprover/lean4:v4.37.0` / `mathlib4` `v4.37.0` (`module` system + `weak.linter.mathlibStandardSet = true`, `relaxedAutoImplicit = false`)
- **Scale & Speed**: `18` `.lean` files (`6,720` LOC), cold clean rebuild in `~15s` (`0` errors, `0` warnings)
- **Foundations**: **Zero large-cardinal assumptions, zero custom axioms, zero `sorry`/`admit`/`unsafe`/`partial`/`native_decide`**
- **Audit Status**: **`128 / 128`** flagship declarations verified via `lake env lean Indra/Audit.lean` strictly within Lean's standard classical whitelist `{propext, Classical.choice, Quot.sound}` (`6` zero-axiom constructive theorems, `31` nonempty choice-free subset theorems, `91` standard classical theorems); passed independent multi-round red-team and blind TCB `SEAL` audits.

---

## Overview & Module Architecture

Project INDRA is a self-contained, universe-polymorphic Lean 4 formalization bridging non-well-founded set theory, set-theoretic model separation, modal coalgebra, bidirectional optic dynamics, and epistemic common knowledge directly with Mathlib's `ZFSet.{u}` and `Order.FixedPoints`.

> *Philosophical & conceptual background (Indra's Net, Leibniz's Monadology, Yogācāra, Rosen's `(M, R)` systems, and historical narrative triggers) is intentionally kept separate from the mathematical library in [docs/MOTIVATION.md](docs/MOTIVATION.md).*

| Layer | Files | Key Formalized Results |
| :--- | :--- | :--- |
| **`M0` — ZFAU Core & `ZFSet` Bridge** | `Indra/Hyperset/{Graph,Bisim,SolutionLemma,ZFAU,WFEmbed}.lean` | Universe-polymorphic `MarkedGraph.{u} A` and `Hyperset.{u} A : Type (u + 1)` with `MemStep` atomicity; coinduction (`bisim_eq`); full **ZFAU** axioms (extensionality, pairing, union, separation, powerset with `IsSet` subset guard, replacement, von Neumann `omega`, Zermelo transversal AC & Foundation-free Kuratowski choice function); Aczel's flat `SolutionLemma` (existence & uniqueness with arbitrary `Type u`-indexed parameters) & `afa_unique_decoration`; order/membership isomorphism **`PureWFPart.{u} A ≃∈ ZFSet.{u}`** (`pureWFPartEquivZFSet`) and `wfPartPEmptyEquivZFSet`. |
| **`M1` — Collapse Dichotomy & 3-Universe Triad** | `Indra/Mirror/{CollapseDichotomy,ZFCMinusModel,RiegerBernays}.lean` | Reachable-subgraph `↔` collapse characterizations (`eq_quineAtom_iff` to `Ω = {Ω}`, `eq_uniformQuine_iff` to `Ω_{u₀} = {u₀, Ω_{u₀}}`) vs distinct-atom mutual-inclusion nets (`distinct_atom_mutual_net`). Uniform `ZFCMinusModel` interface (`ZFC \ {Foundation}` in Aczel's 1988 sense) separating: **(1)** `(ZFSet, ∈)` (`Foundation`, 0 Quine atoms), **(2)** `(Hyperset PEmpty, Mem)` (`AFA`, unique Quine atom), and **(3)** Rieger–Bernays `(ZFSet, rbMem)` via `S α := V_{ω + 1 + α}` (`¬Foundation ∧ ¬AFA`, proper class of distinct Quine atoms, `foundation_afa_nonafa_triad`). |
| **`M2` — Hilbert-Hotel Nullification & Modal Expansion** | `Indra/Expansion/{HilbertCollapse,ModalLogic,Fumigation}.lean` | Graph covering p-morphism nullification (`covering_nullification`) with three concrete inflating instances (`copyProduct`, acyclic infinite DAG `hilbertShift`, path `unravelingTree`). Explicit Hennessy–Milner modal logic (`HMLFormula`) with bisimulation invariance (`satGraph_bisim_invariant`). Counter-free 2-atom mutual-inclusion spiral `indraSpiral` (`A_{n+1} = {uA, A_n, M_{n+1}}`, `M_{n+1} = {uM, M_n, A_{n+1}}`): non-well-founded at every stage, collapses at stage 0 if `uA = uM` (`indraSpiral_collapse_of_eq`), and satisfies exact modal depth `(depthFormula uA k).sat (A n) ↔ k ≤ n` (`indraSpiral_all_distinct`). |
| **`M3` — Dynamics, Ultrametric Contraction & Severing** | `Indra/Dynamics/{LawvereRosen,PhaseGapOptic,SeveringWF}.lean` | Zero-axiom `lawvere_fixed_point`, `lawvere_self_closure_obstruction`, `passive_container_stagnation`, `lens_zero_phase_gap_impossible`, and `halfBeatOrbit_strict_step`. Faithful Rosen `(M, R)` results (`rosen_eval_not_injective` for finite/infinite spaces, `rosen_finite_card_obstruction`, non-constant restricted closure `rosen_restricted_closure_exists`). Ultrametric equivalence (`BisimUpTo` refl/symm/trans), **ultrametric separation on hereditarily image-finite hypersets** (`bisimUpTo_eq_of_hImageFinite`), **pairwise Banach contraction** (`indraSpiralStep_pairwise_contraction`), global attractivity of `saturatedPair` (`saturated_global_attractor`), contrasted with the cycle-free `FinDepthState` lens orbit (`halfBeatOrbit_no_cycle`). Finite-graph severing characterizations (`root_sever_isWF_iff`, `global_sever_isWF_iff`, `global_sever_pure_lands_in_zfSet_iff`) and exact global entanglement **`minFAS(spiralGraph n) = n + 1`** vs 2-edge root-local contrast. |
| **`M4` — Barwise (1988) Common Knowledge** | `Indra/Epistemic/{SituationFrame,BarwiseCommonKnowledge}.lean` | Situation-augmented neighborhood frames (`SitFrame` with `[Nonempty I]`) unifying Iterate (`CK_iter`), Fixed-Point (`CK_fix` via `OrderHom.gfp`), and Shared-Environment (`CK_shared`). Full 2-agent **S4 topological interior** strict separation (`s4CounterFrame` on `Option ℕ`, closure ordinal `ω + 1`, `CK_fix = ∅ ⊊ {none} = CK_iter`) and **S5 opaque-situation** separation (`CK_shared ⊊ CK_fix`). Non-circular 3-way equivalences for reflexive Kripke frames (`kripke_three_views_equiv`) and finite transparent frames (`finite_transparent_three_views_equiv`). Canonical Aczel hyperset Kripke frame (`aczelSitFrame`) proving `aczelCommonSit` satisfies all 3 views (`aczelCommonSit_all_three_views`), every finite truncation `aczelTruncSit n` satisfies exact iterated depth `k ≤ n` (`aczelTruncSit_iter_iff`, failing all 3 views), and exact syntax-to-frame equivalence (`aczelSitFrame_hml_semantic_bridge`). |
| **`M5` — Root & Independent Audit** | `Indra.lean`, `Indra/Audit.lean` | Clean public root (excluding `Indra.Audit` to keep downstream imports quiet) + standalone `128`-theorem `#print axioms` audit script. |

---

## Claim Boundaries & Disclosures

1. **Standard Classical Axioms**: Every audited theorem (`128/128`) depends strictly on `{propext, Classical.choice, Quot.sound}`: `6` depend on `0` axioms, `31` depend on nonempty choice-free subsets (`6` `[propext]`, `3` `[Quot.sound]`, `22` `[propext, Quot.sound]`), and `91` depend on `[propext, Classical.choice, Quot.sound]`. Described as *zero custom axioms, zero large-cardinal assumptions, zero admitted proofs* — **not** *choice-free*.
2. **Aczel `ZFC⁻` Convention**: Following Aczel (*Non-Well-Founded Sets*, CSLI 1988), `ZFC⁻` denotes `ZFC \ {Foundation}` (retaining PowerSet, Replacement, and Choice — not the Gitman–Hamkins–Johnstone "ZFC minus PowerSet" convention).
3. **Higher-Order Schemata**: Separation and Replacement in `ZFCMinusModel` use Mathlib's higher-order predicate/function formulation (`P : U → Prop`, `f : U → U`), which strictly implies all first-order schema instances.
4. **Rieger–Bernays vs Full BAFA**: `M1` proves semantic separation between `ZFC⁻ + Foundation` (0 Quine atoms), `ZFC⁻ + AFA` (unique Quine atom), and `ZFC⁻ + ¬Foundation + ¬AFA` with a proper class of distinct Quine atoms (`S α := V_{ω + 1 + α}`); it does **not** claim that the Rieger–Bernays permutation model satisfies Boffa's full superuniversality axiom (BAFA), which is deferred to `v0.2.0`.
5. **`WFPart A` vs `PureWFPart A ≃∈ ZFSet`**: Severing a finite `MarkedGraph` along an edge cut `F` lands the root decoration in `WFPart.{u} A` (well-founded ZFCU) **iff** the `MemStep`-reachable subgraph of `g.sever F` is acyclic (`root_sever_isWF_iff`), lands every vertex in `WFPart.{u} A` **iff** `F` is a feedback arc set for `g.MemStep` (`global_sever_isWF_iff`), and lands every vertex in `PureWFPart.{u} A ≃∈ ZFSet.{u}` when `g` is additionally pure (`∀ v, g.label v = none`, `global_sever_pure_lands_in_zfSet_iff`).
6. **Step Index & `BisimUpTo` Ultrametric Domain**: `M2`/`M3` use an explicit inductive step index `n : ℕ` as a productive guard (clock-free Winskel prime event structures are deferred to `v0.2.0`). `BisimUpTo` induces a genuine separated ultrametric (`refl`, `symm`, `trans`, and separation `bisimUpTo_eq_of_hImageFinite`) on the hereditarily image-finite subspace `HImageFinite` (containing `saturatedPair` and every `indraSpiral n`), while remaining a pseudometric on arbitrary infinite-branching hypersets; `indraSpiralStep_pairwise_contraction` holds across all set pairs.
7. **Barwise Separation Domain**: `kripke_three_views_equiv` proves three-way equivalence `(CK_iter ↔ CK_fix) ∧ (CK_fix ↔ CK_shared)` for all **reflexive Kripke frames with nonempty agent set** (`[Nonempty I]`, `∀ i w, R i w w`), and `finite_transparent_three_views_equiv` proves it for all finite situation-complete monotone veridical frames with `[Nonempty I]`; strict separation `CK_fix ⊊ CK_iter` occurs in non-`ω`-cocontinuous S4 topological/neighborhood frames (`s4CounterFrame`, closure ordinal `ω + 1`), matching Barwise (1988).
8. **Benign Engineering Disclosures**: `Indra/Dynamics/LawvereRosen.lean:74` uses a single local `set_option linter.unusedFintypeInType false in` on `rosen_finite_card_obstruction` solely to keep `[Fintype A] [Fintype B]` warning-free under `mathlibStandardSet` (no effect on soundness or heartbeats).

---

## Reproducing Locally

```bash
# 1. Fetch prebuilt Mathlib v4.37.0 oleans
lake exe cache get

# 2. Build the entire Indra library (0 errors, 0 warnings, ~15s cold)
lake build Indra

# 3. Run the standalone 128-theorem kernel axiom audit
lake env lean Indra/Audit.lean
```

To reproduce the full check on a clean Linux x86_64 VM without installing Lean locally, open [colab/Project_INDRA_Independent_Verify.ipynb](colab/Project_INDRA_Independent_Verify.ipynb) in Google Colab (verifies `21/21` source/config SHA-256s, runs the static scan across all `18` `.lean` files, executes a 0-warning `lake build Indra`, and checks `Indra/Audit.lean` `128/128` 0-DIFF).

## License & Citation

Released under the [Apache License 2.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
