# Project INDRA (`v0.2.0`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![Lean Action CI](https://github.com/Phago000/Project-INDRA/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Phago000/Project-INDRA/actions/workflows/lean_action_ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25828273.svg)](https://doi.org/10.5281/zenodo.25828273)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-INDRA/blob/main/colab/Project_INDRA_Independent_Verify.ipynb)

**Marked Aczel Hypersets (`ZFAU`), Four-Universe Anti-Foundation Separation (`Foundation` / `AFA` / `Rieger–Bernays` / Full `BAFA`), Winskel Prime Event Structure Representation, Coalgebraic Phase-Gap & Coupled Feedback Dynamics, and Barwise's Three Views of Common Knowledge in Lean 4.**

- **Toolchain**: `leanprover/lean4:v4.37.0` / `mathlib4` `v4.37.0` (`module` system + `weak.linter.mathlibStandardSet = true`, `relaxedAutoImplicit = false`)
- **Scale & Speed**: **`23` `.lean` files (`11,590` LOC)** = frozen `v0.1.0` core (`18` files, `6,720` LOC) + additive `v0.2.0` extensions (`5` files, `4,870` LOC); `0` errors, `0` warnings; `21/21` `v0.1.0` core source/config files byte-for-byte unchanged
- **Foundations**: **Zero large-cardinal assumptions, zero custom axioms, zero `sorry`/`admit`/`unsafe`/`partial`/`native_decide`**
- **Audit Status**: **`204 / 204`** flagship declarations verified strictly within Lean's standard classical whitelist `{propext, Classical.choice, Quot.sound}`:
  - `Indra/Audit.lean` (`v0.1.0` core): **`128 / 128`** (`6` zero-axiom, `31` nonempty choice-free subsets, `91` standard classical; normalized SHA-256 `C9B6B6142EAA51F0FB166BB3FE2DEF88F90330FBE64596D7BC1F281482A00321`)
  - `Indra/AuditExtensions.lean` (`v0.2.0` extensions): **`76 / 76`** (`6` zero-axiom, `7` nonempty choice-free subsets, `63` standard classical; normalized SHA-256 `AF91DAF67F1BC499894443167B67BEC3DB1F7EDCFDAB8317A87EBB9C65BDF8D4`, `0` `set_option` overrides)
  - Both `v0.1.0` and `v0.2.0` passed independent multi-round red-team and blind TCB **`SEAL`** audits.

---

## Overview & Module Architecture

Project INDRA is a self-contained, universe-polymorphic Lean 4 formalization bridging non-well-founded set theory (`ZFAU` / `AFA` / `Rieger–Bernays` / full `BAFA`), Winskel concurrency & domain theory, modal coalgebra, Petri-net & Lyapunov feedback dynamics, and epistemic common knowledge directly with Mathlib's `ZFSet.{u}` and `Order.FixedPoints`.

> *Philosophical & conceptual background (Indra's Net, Leibniz's Monadology, Yogācāra, Rosen's `(M, R)` systems, Whitehead process causality, Wu Xing generating/controlling feedback, and historical narrative triggers) is intentionally kept separate from the mathematical library in [docs/MOTIVATION.md](docs/MOTIVATION.md).*

### Frozen Core (`v0.1.0`, `import Indra` — `18` files, `6,720` LOC, DOI `10.5281/zenodo.25824585`)

| Layer | Files | Key Formalized Results |
| :--- | :--- | :--- |
| **`M0` — ZFAU Core & `ZFSet` Bridge** | `Indra/Hyperset/{Graph,Bisim,SolutionLemma,ZFAU,WFEmbed}.lean` | Universe-polymorphic `MarkedGraph.{u} A` and `Hyperset.{u} A : Type (u + 1)` with `MemStep` atomicity; coinduction (`bisim_eq`); full **ZFAU** axioms (extensionality, pairing, union, separation, powerset with `IsSet` subset guard, replacement, von Neumann `omega`, Zermelo transversal AC & Foundation-free Kuratowski choice function); Aczel's flat `SolutionLemma` (existence & uniqueness with arbitrary `Type u`-indexed parameters) & `afa_unique_decoration`; order/membership isomorphism **`PureWFPart.{u} A ≃∈ ZFSet.{u}`** (`pureWFPartEquivZFSet`) and `wfPartPEmptyEquivZFSet`. |
| **`M1` — Collapse Dichotomy & 3-Universe Triad** | `Indra/Mirror/{CollapseDichotomy,ZFCMinusModel,RiegerBernays}.lean` | Reachable-subgraph `↔` collapse characterizations (`eq_quineAtom_iff` to `Ω = {Ω}`, `eq_uniformQuine_iff` to `Ω_{u₀} = {u₀, Ω_{u₀}}`) vs distinct-atom mutual-inclusion nets (`distinct_atom_mutual_net`). Uniform `ZFCMinusModel` interface (`ZFC \ {Foundation}` in Aczel's 1988 sense) separating `(ZFSet, ∈)` (`Foundation`), `(Hyperset PEmpty, Mem)` (`AFA`), and Rieger–Bernays `(ZFSet, rbMem)` via `S α := V_{ω + 1 + α}` (`¬Foundation ∧ ¬AFA`, proper class of distinct Quine atoms, `foundation_afa_nonafa_triad`). |
| **`M2` — Hilbert-Hotel Nullification & Modal Expansion** | `Indra/Expansion/{HilbertCollapse,ModalLogic,Fumigation}.lean` | Graph covering p-morphism nullification (`covering_nullification`) with three concrete inflating instances (`copyProduct`, acyclic infinite DAG `hilbertShift`, path `unravelingTree`). Explicit Hennessy–Milner modal logic (`HMLFormula`) with bisimulation invariance (`satGraph_bisim_invariant`). Counter-free 2-atom mutual-inclusion spiral `indraSpiral`: non-well-founded at every stage, collapses at stage 0 if `uA = uM` (`indraSpiral_collapse_of_eq`), and satisfies exact modal depth `(depthFormula uA k).sat (A n) ↔ k ≤ n` (`indraSpiral_all_distinct`). |
| **`M3` — Dynamics, Ultrametric Contraction & Severing** | `Indra/Dynamics/{LawvereRosen,PhaseGapOptic,SeveringWF}.lean` | Zero-axiom `lawvere_fixed_point`, `lawvere_self_closure_obstruction`, `passive_container_stagnation`, `lens_zero_phase_gap_impossible`, and `halfBeatOrbit_strict_step`. Faithful Rosen `(M, R)` results (`rosen_eval_not_injective`, `rosen_finite_card_obstruction`, `rosen_restricted_closure_exists`). Ultrametric equivalence (`BisimUpTo`), separation on `HImageFinite` (`bisimUpTo_eq_of_hImageFinite`), pairwise Banach contraction (`indraSpiralStep_pairwise_contraction`), global attractivity of `saturatedPair` (`saturated_global_attractor`), contrasted with the non-repeating `FinDepthState` lens orbit (`halfBeatOrbit_no_cycle`). Finite-graph severing characterizations (`root_sever_isWF_iff`, `global_sever_isWF_iff`, `global_sever_pure_lands_in_zfSet_iff`) and exact global entanglement **`minFAS(spiralGraph n) = n + 1`** vs 2-edge root-local contrast. |
| **`M4` — Barwise (1988) Common Knowledge** | `Indra/Epistemic/{SituationFrame,BarwiseCommonKnowledge}.lean` | Situation-augmented neighborhood frames (`SitFrame` with `[Nonempty I]`) unifying Iterate (`CK_iter`), Fixed-Point (`CK_fix` via `OrderHom.gfp`), and Shared-Environment (`CK_shared`). Full 2-agent **S4 topological interior** separation (`s4CounterFrame`, closure ordinal `ω + 1`, `CK_fix = ∅ ⊊ {none} = CK_iter`) and **S5 opaque-situation** separation (`CK_shared ⊊ CK_fix`). Non-circular 3-way equivalences for reflexive Kripke frames (`kripke_three_views_equiv`) and finite transparent frames (`finite_transparent_three_views_equiv`). Canonical Aczel hyperset Kripke frame (`aczelSitFrame`) with `aczelCommonSit_all_three_views`, `aczelTruncSit_iter_iff`, and `aczelSitFrame_hml_semantic_bridge`. |
| **`M5` — Core Root & Audit** | `Indra.lean`, `Indra/Audit.lean` | Quiet public root + standalone `128`-theorem `#print axioms` audit script. |

### Additive Extensions (`v0.2.0`, `import Indra.Extensions` — `5` files, `4,870` LOC, DOI `10.5281/zenodo.25828273`)

| Layer | Files | Key Formalized Results |
| :--- | :--- | :--- |
| **`E1` — Full `BAFA` Model & 4-Universe Tetrad** | `Indra/Extensions/FullBoffaModel.lean` (`1,941` LOC) | General bijection permutation model **`permModel_zfcMinus`** (all 9 `ZFC⁻` axioms for any `e : ZFSet.{u} ≃ ZFSet.{u}` without rank-fixity or involution assumptions). Ordinal-indexed transfinite Rieger–Bernays sweep constructing `(ZFSet.{u}, boffaMem)` certifying **full Boffa superuniversality (`boffa_satisfiesBAFA`)** with zero large cardinals. Minimal-hypothesis `BAFA` consequences (`not_foundation_of_bafa`, `not_afa_of_bafa`, `hasPureTwoCycle_of_bafa`, `properClass_quineAtoms_of_bafa` with explicit `Small.{u}` guard). Separation of `M1`'s `rbMem` from `BAFA` via `rbMem_no_pureTwoCycle` (`rbMem_not_bafa`), culminating in the **Four-Universe Separation Tetrad** (`foundation_afa_rb_bafa_tetrad`: `Foundation` / `AFA` / `Rieger–Bernays` / `BAFA`). |
| **`E2` — Winskel Prime Event Structures & Representation** | `Indra/Extensions/PrimeEventNet.lean` (`1,734` LOC) | Winskel (1986) `PrimeEventStructure`, coherent finitary `PrimeAlgebraicDomain`, and complete **Winskel Representation Theorem** (`configDomain`, `configDomain_isCompletePrime_iff`, `domainToES`, order isomorphism **`winskel_domain_representation : Config (domainToES dom) ≃o D`**, and event-structure isomorphism **`winskel_eventStructure_representation : EventStructureIso ES (domainToES (configDomain ES))`**). 1-bounded-skew concurrent causal spiral `spiralEventNet` (`spiralEventNet_concurrent`, `spiralEventNet_finConfig_classification`, `spiralEventNet_concurrency_diamond`), maximal-`IsConfig` conflict branching (`branchingEventNet_maximal_configs`), exact `M2` recovery (`configEvent_recovers_indraSpiral`), conditional global injectivity (`configHyp_injective` for `uA ≠ uM`), and literal frozen `MarkedGraph.sever` / `Dynamics.global_sever_isWF_iff` bridge (`causalGraph_isWF`). |
| **`E3` — General Petri / Lyapunov / Circulant & 5-Phase Dynamics** | `Indra/Extensions/FiveElementDamping.lean` (`1,049` LOC) | Arithmetic (`five_unique_dual_hamiltonian_complete`, `five_unique_dual_hamiltonian_edges`) and **finite-graph uniqueness (`five_unique_dual_cycle_tournament`)** proving `n = 5` is the unique order `3 ≤ n` admitting an exact off-diagonal partition by two fixed-point-free maps (`fivePhase_K5_tournament_decomposition`). General Murata Petri-net P-invariant conservation, boundedness, and `Set.Finite` reachability (`petri_pInvariant_conserved`, `petri_pInvariant_bounded`, `petri_pInvariant_finite_reachability`) plus transitive cyclic-successor L4 liveness criterion (`petri_live_iff_of_cyclic_successor`), instantiated on dual-advance `fivePhaseNet` (`fivePhaseNet_live_iff`, `fivePhaseNet_deadlock_adjacent`). General discrete Lyapunov vs. `PutGetLens` incompatibility (`lyapunov_unique_fix_and_decay`, `lyapunov_incompatible_with_lens_no_fix`) and general `ZMod n` circulant mass-balance bifurcation (`circulant_mass_step`, `circulant_runaway_of_supercritical`, `circulant_negativity_of_overdamped`). Uniform-drive `(3/5, 1/2, 1/10)` 3-regime bifurcation (`β ∈ {0, 1/5, 3/2}`), exact `99/100` SOS Lyapunov contraction (`fiveStep_lyapunov_contraction`, `fiveStep_global_exponential_convergence`) paired with a kernel-certified `ℓ¹`-expansion witness on `T_bal` (`fiveStep_beats_l1_triangle_bound`: `13/10 > 1`), conservative period-10 dual shift `coupledAct`, and the 3-pole dissipative / conservative / aperiodic lens trichotomy (`fivePhase_dissipative_conservative_lens_trichotomy`). |
| **`E4` — Extensions Root & Audit** | `Indra/Extensions.lean`, `Indra/AuditExtensions.lean` | Quiet public additive root + standalone `76`-theorem `#print axioms` audit script. |

---

## Claim Boundaries & Disclosures

### Core (`v0.1.0`, `M0`–`M5`)
1. **Standard Classical Axioms (`v0.1.0` + `v0.2.0`)**: Every audited declaration (`128/128` in `Audit.lean` + `76/76` in `AuditExtensions.lean` = `204/204`) depends strictly on `{propext, Classical.choice, Quot.sound}` (`12` zero-axiom constructive, `38` nonempty choice-free subsets, `154` full classical; `0` non-whitelist). Described as *zero custom axioms, zero large-cardinal assumptions, zero admitted proofs* — **not** *choice-free*.
2. **Aczel `ZFC⁻` & Higher-Order Schemata**: `ZFC⁻` denotes `ZFC \ {Foundation}` per Aczel (1988); Separation and Replacement in `ZFCMinusModel` use Mathlib's higher-order predicate/function formulation, strictly implying all first-order instances.
3. **`WFPart A` vs `PureWFPart A ≃∈ ZFSet`**: Severing `g` along `F` lands the root in `WFPart.{u} A` iff the `MemStep`-reachable subgraph of `g.sever F` is acyclic (`root_sever_isWF_iff`), lands every vertex in `WFPart.{u} A` iff `F` is a feedback arc set (`global_sever_isWF_iff`), and lands every vertex in `PureWFPart.{u} A ≃∈ ZFSet.{u}` when `g` is pure.
4. **`BisimUpTo` Ultrametric & Barwise Equivalence Domains**: `BisimUpTo` is a separated ultrametric on `HImageFinite` (pseudometric on arbitrary infinite-branching hypersets); `kripke_three_views_equiv` requires reflexive Kripke frames with `[Nonempty I]`, and `finite_transparent_three_views_equiv` requires finite situation-complete monotone veridical frames with `[Nonempty I]`.
5. **Core Linter Note**: `Indra/Dynamics/LawvereRosen.lean:74` uses a single local `set_option linter.unusedFintypeInType false in` solely for `[Fintype A] [Fintype B]` linter hygiene; all `5` `v0.2.0` files contain `0` `set_option` overrides.

### Extensions (`v0.2.0`, `E1`–`E4`)
6. **`BAFA` Formulation & `Small.{u}` Bound (`E1`)**: `SatisfiesBAFA` formalizes Aczel (1988, Ch. 5) / Boffa (1972) superuniversality over `Type u`-small extensional graphs (matching `SatisfiesAFA`'s child-directed convention). `properClass_quineAtoms_of_bafa` explicitly requires `∀ u, Small.{u} {x : U // E x u}` because `SatisfiesBAFA.{u}` alone does not exclude larger-cardinality structures in `Type (u + 1)`.
7. **Winskel Representation, Concurrent Spiral & Symmetric Severing (`E2`)**: `winskel_domain_representation` and `winskel_eventStructure_representation` prove Winskel's (1986) object-level representation equivalence (functorial morphism equivalence is outside scope). `spiralEventNet` is a 1-bounded-skew concurrent partial order on `Bool × ℕ`; `configGraph` uses explicit track-partitioned `SameTrackCover` alongside `Concurrent` and track atoms; `configHyp_injective` is conditional on `uA ≠ uM`; `causalGraph` severs symmetric `concurrentEdges` (size `2(n + 1)` on `balancedConfig n`, not minimum FAS).
8. **Petri P-Invariants, Affine Lyapunov, Period-10 vs. Minimal Period & Non-Repetition (`E3`)**: `IsPInvariant` uses nonnegative integer weights `w : P → ℕ`; `petri_live_iff_of_cyclic_successor` requires `[Nonempty T]` and a transitive successor-enabling map. Layer 3 proves 3-regime bifurcation for `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` as `β ∈ {0, 1/5, 3/2}` and certifies `ℓ¹` expansion (`13/10 > 1`) of `T_bal` on `eqState + e₀`. In `fivePhase_dissipative_conservative_lens_trichotomy`, `coupledAct` has universal period `10` (every minimal period divides `10`, e.g., `(const 1, const 0)` has minimal period `2` and non-constant `(x, x(· - 3))` has minimal period `5`) with an explicit witness `w = (e₀, 0)` of exact minimal period `10`; and `Dynamics.halfBeatOrbit_no_cycle` proves aperiodic non-repetition (`∀ k < n, orbit n ≠ orbit k`), which does not by itself entail metric unboundedness.

---

## Reproducing Locally

```bash
# 1. Fetch prebuilt Mathlib v4.37.0 oleans
lake exe cache get

# 2. Build both the frozen v0.1.0 core and v0.2.0 extensions (0 errors, 0 warnings)
lake build Indra Indra.Extensions

# 3. Run both standalone kernel axiom audits (128/128 core + 76/76 extensions)
lake env lean Indra/Audit.lean
lake env lean Indra/AuditExtensions.lean
```

## License & Citation

Released under the [Apache License 2.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
