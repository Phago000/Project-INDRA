# Project INDRA — Philosophical Lineage, Narrative Triggers, and Worldbuilding Mapping

> This document records the philosophical archetypes, comparative-metaphysics inspirations, and narrative stress-test samples that motivated the mathematical architecture of **Project INDRA (`v0.1.0`)**. All `.lean` source files and public theorem names in `Indra/` remain 100% standard mathematical logic, set theory, coalgebra, and epistemic logic.

---

## 1. Three-Axis Conceptual Architecture

| Architectural Axis | Philosophical / Systems Archetype | Formal Mathematical Realization (`v0.1.0`) |
| :--- | :--- | :--- |
| **Horizontal Axis (`M0`–`M1`)** | **Huayan *Indra's Net*** × **Leibniz's *Monadology* §§7–9** | Marked Aczel non-well-founded sets (`ZFAU`), bisimulation quotient `Hyperset.{u} A`, reachable-subgraph collapse dichotomy (`Ω` / `Ω_{u₀}` vs distinct urelement anchors), and the 3-universe Foundation / AFA / Rieger–Bernays separation (*Quidditas* vs *Haecceitas*). |
| **Vertical Axis (`M2`)** | **Yogācāra *Ālayavijñāna*** ("seed generates manifestation, manifestation perfumes seed") | Graph-covering Hilbert-hotel nullification (`copyProduct`, acyclic `hilbertShift`, `unravelingTree` all equal the original hyperset) vs counter-free 2-atom mutual-inclusion spiral with exact Hennessy–Milner modal depth (`A_n ⊨ ψ_k ↔ k ≤ n`). |
| **Feedback & Epistemic Axis (`M3`–`M4`)** | **Robert Rosen `(M, R)` Closure** × **Hofstadter *Strange Loops*** × **Yogācāra Cessation (還滅門)** × **Barwise Situation Consensus** | Lawvere fixed-point & `PutGetLens` zero-phase-gap obstructions, faithful Rosen `(M, R)` obstructions & restricted closure, `BisimUpTo` ultrametric contraction vs cycle-free `FinDepthState` half-beat resonance, feedback-arc-set severing (`minFAS = n + 1`), and Barwise (1988) three views of common knowledge (`aczelSitFrame` semantic bridge). |

---

## 2. Diagnostic Mapping of the 9 Archived Narrative Stress-Test Samples

Project INDRA originated by auditing nine wild natural-language passages depicting mutual containment (`O ∈ M ∧ M ∈ O`), infinite time subdivision, homogeneous consensus dissolution, static container traps, and Hilbert-hotel scaling, identifying four structural failure modes (**illegal circularity in well-founded ZFC**, **Hilbert-hotel zero-growth duplication**, **hidden global discrete meta-time**, and **static container deadlocks forcing paradox-ignoring explosion**):

| Sample | Original Motif / Failure Mode | Formal Module & Theorem (`v0.1.0`) |
| :--- | :--- | :--- |
| **Sample 1** | Recursive physical time slicing (`0.1s` infinite subdivisions) | `M2` `HilbertCollapse` baseline (cardinality replication yields zero structural growth) |
| **Sample 2** | Mutual containment loop ($O \in M \land M \in O$) | `M0` `Hyperset` (`ZFAU` + Aczel `SolutionLemma` legitimizing circular membership) |
| **Sample 3** | Three-way past/present/future branching cycle | Deferred to `v0.2.0` (`WhiteheadEventNet` — Winskel prime event structures) |
| **Sample 4** | Dynamic floor insertion + full-network cross-layering | `M2` `Fumigation` (strictly increasing Hennessy–Milner modal depth & `M3` `minFAS = n + 1`) |
| **Sample 5** | Homogeneous dissolution ("all entities share identical authority — one is all") | `M1` `CollapseDichotomy` (`eq_quineAtom_iff` & `eq_uniformQuine_iff`: shared atom `u₀` still collapses the entire network to `Ω_{u₀}`) |
| **Sample 6** | Automatic dual emergence + "macro always exceeds sum of agents" prison | `M3` `PhaseGapOptic` (`passive_container_stagnation` vs `halfBeatOrbit_no_cycle`; coupled damping deferred to `v0.2.0`) |
| **Sample 7** | Cascading action/retaliation + off-field spectator consensus resonance | `M1` `distinct_atom_mutual_net` + `M4` `BarwiseCommonKnowledge` (`aczelSitFrame_hml_semantic_bridge`) |
| **Sample 8** | Claiming timelessness while relying on hidden `t → t + 1` beats | Explicit step-index boundary disclosure (`README.md` §Claim Boundary #6) + guarded half-beat phase gap |
| **Sample 9** | Hilbert-hotel plaza superposition invariance + ignoring paradoxes (explosion) | `M2` `HilbertCollapse` (duplication equals identity) + `M3` `LawvereRosen` (proving static diagonal contradiction instead of allowing explosion) |

---

## 3. Orthogonal Positioning vs the Completed Formalization Trilogy

- **Completed Trilogy (`Project-KETHER v0.2.0`, `Project-SeventhDay v0.1.1`, `Project-Chora v0.1.1`)**: Vertical ascent through large cardinals (Totally Indescribable `TI`), pure-`{∈}` and higher-order syntax encodings, diagonal truth jumps, and formal large-number domination.
- **Project INDRA (`v0.1.0`)**: Completely orthogonal — **zero large-cardinal assumptions**, compact pure-semantic Lean 4 library (`6,720` LOC, `~15s` rebuild) targeting reusable gaps in the Lean 4 / Mathlib4 ecosystem (`ZFAU` hypersets, Rieger–Bernays axiom separation, Hennessy–Milner ultrametric contraction, and Barwise 1988 common knowledge).

## 4. Planned `v0.2.0` Extensions (Out of `v0.1.0` Scope)

1. `Indra/Extensions/FiveElementDamping.lean` — Coupled positive/negative feedback control (Wu Xing / Petri net liveness & discrete Lyapunov attractors).
2. `Indra/Extensions/WhiteheadEventNet.lean` — Winskel prime event structures replacing the explicit `n : ℕ` guard with clock-free well-founded causal partial orders.
3. `Indra/Extensions/FullBoffaModel.lean` — Full Boffa Anti-Foundation Axiom (`BAFA`) superuniversal model.
