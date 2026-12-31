# Project INDRA (`v0.1.0`) — Formal Mathematical & Lean 4 Architecture Specification (FROZEN)

- **Status**: **FROZEN (`v0.1.0` Implementation Baseline)** — Passed 3-round independent zero-trust Neon Red-Team Audit (**Round-3 Verdict: `GO`, 0 P0, 0 P1**; final blind TCB seal audit reserved for Astra 6.3 upon completion of `M5`)
- **Date**: 2026-12-31
- **Toolchain**: Lean `v4.37.0` + Mathlib4 `v4.37.0` (`module` system + `weak.linter.mathlibStandardSet = true`)
- **Axiom Whitelist**: Strictly `{propext, Classical.choice, Quot.sound}` — **zero large-cardinal assumptions**, zero `sorry`, zero `admit`, zero `unsafe`, zero `partial`, zero `native_decide`, zero custom `axiom`.
- **Terminology Convention (Aczel 1988)**: Throughout this specification, **`ZFC⁻`** follows Peter Aczel (*Non-Well-Founded Sets*, CSLI 1988) and denotes **`ZFC \ {Foundation}`** (retaining Extensionality, Empty, Pairing, Union, Separation, PowerSet, Replacement, Infinity, and Choice — **not** the Gitman–Hamkins–Johnstone "ZFC minus PowerSet" convention).
- **Decoupled Presentation Policy**:
  - **Codebase (`Indra/**`) & `README.md`**: 100% standard mathematical logic / set theory / coalgebra / epistemic logic terminology.
  - **Philosophical & Worldbuilding Lineage (`docs/MOTIVATION.md`)**: Preserves Indra's Net, Leibniz's Monadology, Yogācāra, Rosen `(M, R)`, Whitehead, Wu Xing, and PCTS / original 9 narrative samples separately from the formal Lean declarations.

---

## §0. Round-1 Red-Team Remediation Log

| ID | Round-1 Finding | Resolution Locked in Revision 2 |
| :--- | :--- | :--- |
| **P0-1** | `V_{α·2}` parity fallacy (`(ω+1)*2 = ω*2+1` is odd, colliding with `{V_{ω*2}}`). | Replaced by **`S(α) := V_{ω + 1 + α}`** (no ordinal multiplication). Since $V_0 \neq V_1$ and $V_0, V_1 \in S(\alpha)$, no $S(\alpha)$ is a singleton; inverse uses `⋃₀ x` (`ZFSet.sUnion_singleton`). Exact `∈_π` witnesses locked for all 9 `ZFC⁻` axioms (`union_π`, `powerset_π` use `ZFSet.image pi`). |
| **P0-2** | `indraSpiralStep` has saturated fixed point `x* = {uA, x*, y*}, y* = {uM, x*, y*}` on full `Hyperset A × Hyperset A`. | Restricted lens action to the `act`-invariant subtype **`FinDepthState uA uM`** (strictly shifting modal depth `n ↦ n + 1`, genuinely fixed-point-free), AND added the saturated `ω`-attractor `(x*, y*)` explicitly as a contrast theorem (`saturated_fixed_point_exists`). |
| **P0-3** | `FeedbackArcSeveringWF` conflated root-local disconnection (`{(r,a)}` or 2 edges `{(A_n,M_n),(A_n,A_{n-1})}`) with global Feedback Arc Set, and risked raw `edge` vs `MemStep` leakage on atom vertices. | Split cleanly into: **(3C-1)** root-local `Acc Mem (mk (g.sever F))` ↔ acyclicity of `g.sever F`'s `MemStep`-reachable subgraph; **(3C-2)** global `(∀ v, Acc Mem (mk ((g.sever F).shift v)))` ↔ `IsFeedbackArcSet g.MemStep F` (cycle-hitting on `MemStep`); **(3C-3)** exact global `minFAS(spiralGraph n) = n + 1` plus explicit 2-edge root-local contrast theorem. |
| **P0-4** | Claimed severing the 2-atom spiral lands in `ZFSet`, contradicting presence of urelements `uA, uM`. | Split cleanly in `M0`: **`WFPart.{u} A := {x // Acc Mem x}`** (well-founded ZFCU) vs **`PureWFPart.{u} A := {x // Acc Mem x ∧ IsPure x} ≃∈ ZFSet.{u}`** (pure well-founded sets, with `WFPart.{u} Empty ≃∈ ZFSet.{u}` as corollary). Severing `spiralGraph n` lands in `WFPart.{u} A`; severing pure graphs lands in `PureWFPart.{u} A ≃∈ ZFSet.{u}`. |
| **P1-1** | PowerSet urelement edge case (`atom a ⊆ ∅` vacuity); missing AC and explicit `afa_unique_decoration` in `M0`. | Locked `Subset y x := IsSet y ∧ ∀ z, Mem z y → Mem z x` and `mem_powerset_iff`; added both Zermelo Transversal AC and Kuratowski Choice Function plus `afa_unique_decoration` to `M0`. |
| **P1-2** | Need uniform `ZFCMinusModel` interface across all 3 universes and reachable-subgraph `↔` for collapse dichotomy. | Defined single uniform `ZFCMinusModel (U : Type (u+1)) (E : U → U → Prop)` + `SatisfiesFoundation E` + `SatisfiesAFA E` + `IsQuineAtom E` instantiated identically on all 3 models; upgraded `CollapseDichotomy` to reachable-subgraph `↔` characterizations. |
| **P1-3** | Hilbert-Hotel covering anti-tautology + "Zermelo chain" critique of `indraSpiral`. | Defined genuine p-morphism `GraphCovering` + 3 concrete inflating instances (copy-product, acyclic Hilbert shift, unraveling tree); added `indraSpiral_collapse_of_eq`, `indraSpiral_not_wf`, dual `M_n` depth, `A_n ≠ M_k`, and explicit `HMLFormula A` with bisimulation invariance. |
| **P1-4** | Naive cardinality claim for Rosen `(M, R)` fails on infinite sets. | Replaced with faithful Rosen/Louie theorems: `rosen_eval_not_injective` (all finite/infinite `[Nonempty A] [Nontrivial B]`), `rosen_finite_card_obstruction`, `lawvere_self_closure_obstruction`, and positive witness `rosen_restricted_closure_exists`. |
| **P1-5** | `CK_shared` tautology trap (`∃ S ⊆ P ∩ E S` = `gfp F_P`) & weak-axiom counterexample risk. | Adopted situation-augmented neighborhood frame `(W, K, Sit, ext)` with **full 2-agent S4 topological counterexample** on `Option ℕ` (`CK_fix ⊊ CK_iter`, obeying T + 4 + finite C), opaque-situation separation (`CK_shared ⊊ CK_fix`), and non-circular 3-way equivalence on Kripke & finite transparent frames. |
| **P2-1..4** | `ZFC⁻` terminology, higher-order schemata, constructive graph ops, audit isolation. | Disclosed Aczel `ZFC⁻` convention and Mathlib higher-order Separation/Replacement schemata in §2; kept graph ops constructive where free; isolated `Indra/Audit.lean` from `Indra.lean`. |
| **R2 P1-A** | `SitFrame`: `E X ⊆ X` and `F_P^[n+1] univ = E^[n] P` fail when `IsEmpty I` (`⋂ i : Empty = univ ⊈ ∅`). | Required `[Nonempty I]` on `SitFrame` (and explicitly noted empty-agent degeneracy). |
| **R2 P1-B** | Lean 4 `↔`/`∧` precedence & right-associative chaining bug in `kripke_three_views_equiv` and `finite_transparent_three_views_equiv`. | Locked BOTH signatures explicitly to `(CK_iter w P ↔ CK_fix w P) ∧ (CK_fix w P ↔ CK_shared w P)`. |
| **R2 P2-1..5** | Formal `AczelCommonSituation` theorem, `IsEmpty V` routing for `SatisfiesAFA`, `[Nontrivial I]` + `¬ IsWF`, explicit `hne` on `halfBeatOrbit_no_cycle`, `ZFSet.range` / `Definable₁` note. | Locked explicit `HMLFormula` theorem + finite truncations `s_n` for `AczelCommonSituation`; routed `SatisfiesAFA` via `FlatSystem Empty V`; added `[Nontrivial I]` & `¬ IsWF (x i)`; added `hne : uA ≠ uM` on `halfBeatOrbit_no_cycle` & non-constant section on Rosen; noted `ZFSet.range` / `Classical.allZFSetDefinable` for `∈_π`. |

---

## §1. Core Architecture & Exact Formal Deliverables (`M0` – `M5`)

### `M0` · `Indra/Hyperset/` — ZFAU Universe, Aczel Solution Lemma & Mathlib `ZFSet` Bridge

**Files:**
- `Indra/Hyperset/Graph.lean`
- `Indra/Hyperset/Bisim.lean`
- `Indra/Hyperset/ZFAU.lean`
- `Indra/Hyperset/SolutionLemma.lean`
- `Indra/Hyperset/WFEmbed.lean`

**Core Definitions:**
1. `MarkedGraph.{u} (A : Type u) : Type (u + 1)` with fields `Node : Type u`, `edge : Node → Node → Prop`, `label : Node → Option A`, `root : Node`.
2. `MemStep g v w : Prop := g.label v = none ∧ g.edge v w` (strictly enforces atomicity: urelements have zero outgoing `MemStep` transitions).
3. `Reachable g v : Prop := Relation.ReflTransGen g.MemStep g.root v`.
4. `Hyperset.{u} (A : Type u) : Type (u + 1) := Quotient (MarkedGraph.setoid A)`.
5. `IsSet : Hyperset.{u} A → Prop`, `atom : A → Hyperset.{u} A`, `Mem : Hyperset.{u} A → Hyperset.{u} A → Prop`, `Subset y x : Prop := IsSet y ∧ ∀ z, Mem z y → Mem z x`.

**Mandatory Theorems (`M0`):**
- **Coinduction & Core ZFAU**:
  - `isSet_or_exists_atom : ∀ x : Hyperset.{u} A, IsSet x ∨ ∃ a, x = atom a`
  - `not_isSet_atom`, `atom_injective`, `atom_ne_of_isSet`, `not_mem_atom`
  - `bisim_eq` (hyperset-level coinduction principle, axioms `[propext, Quot.sound]`)
  - `ext_set` (`IsSet x → IsSet y → (∀ z, Mem z x ↔ Mem z y) → x = y`)
- **Constructive Set Operations** (all defined via `MemStep`, never leaking raw `edge` from atom vertices):
  - `empty : Hyperset.{u} A` (`IsSet empty ∧ ∀ z, ¬ Mem z empty`)
  - `pair x y`, `sUnion x` (`Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y`), `sep x P`, `powerset x` (`Mem y (powerset x) ↔ Subset y x`, using `Set {w : g.Node // g.MemStep g.root w} : Type u`), `omega : Hyperset.{u} A` (von Neumann `ℕ` graph over `Option (ULift.{u} ℕ)`).
- **Replacement & Choice**:
  - `repl (x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A)` (`IsSet (repl x f) ∧ ∀ z, Mem z (repl x f) ↔ ∃ y, Mem y x ∧ f y = z`, via `Quotient.out` on `{w // g.MemStep g.root w}`).
  - `choice_transversal` (Zermelo pairwise-disjoint transversal AC) & `choice_function` (internal Kuratowski-pair choice function).
- **Aczel AFA & Solution Lemma**:
  - `IsDecoration (g : MarkedGraph.{u} A) (d : g.Node → Hyperset.{u} A) : Prop`:
    `(∀ v a, g.label v = some a → d v = atom a) ∧ (∀ v, g.label v = none → IsSet (d v) ∧ ∀ z, Mem z (d v) ↔ ∃ w, g.edge v w ∧ z = d w)`.
  - `afa_unique_decoration : ∀ g : MarkedGraph.{u} A, ∃! d : g.Node → Hyperset.{u} A, IsDecoration g d`.
  - `solution_exists` & `solution_unique` for `FlatSystem.{u} A I` (arbitrary `I : Type u` and `Type u`-indexed hyperset parameters).
- **Well-Founded & Pure Well-Founded Embedding (`WFEmbed.lean`)**:
  - `IsWF (x : Hyperset.{u} A) : Prop := Acc Mem x`.
  - `WFPart.{u} (A : Type u) : Type (u + 1) := {x : Hyperset.{u} A // IsWF x}`.
  - `IsPure (x : Hyperset.{u} A) : Prop := ∀ y, Relation.ReflTransGen (flip Mem) x y → IsSet y` (every member in the reflexive-transitive closure of `x` is a set, no urelements).
  - `PureWFPart.{u} (A : Type u) : Type (u + 1) := {x : Hyperset.{u} A // IsWF x ∧ IsPure x}`.
  - `zfToHyp : ZFSet.{u} → Hyperset.{u} A` (via structural recursion on `PSet.{u}` descending to `ZFSet.{u}` quotient; image lands in `PureWFPart.{u} A`).
  - `hypToZF (x : Hyperset.{u} A) (hx : IsWF x) : ZFSet.{u}` (via `Acc.rec` + `ZFSet.range` using `small_mem : Small.{u} {y : Hyperset.{u} A // Mem y x}` proved from `{w : g.Node // g.MemStep g.root w} : Type u`).
  - **`pureWFPart_equiv_zfSet`**: Order/membership-preserving equivalence `PureWFPart.{u} A ≃ ZFSet.{u}` satisfying `∀ x y, Mem x.1 y.1 ↔ e x ∈ e y` (with `wfPart_empty_equiv_zfSet : WFPart.{u} Empty ≃ ZFSet.{u}` as immediate corollary).
  - `isWF_iff_no_descending_chain : IsWF x ↔ ¬ ∃ f : ℕ → Hyperset.{u} A, f 0 = x ∧ ∀ n, Mem (f (n + 1)) (f n)`.

---

### `M1` · `Indra/Mirror/` — Indra Collapse Dichotomy & 3-Universe Axiom Separation Triad

**Files:**
- `Indra/Mirror/CollapseDichotomy.lean`
- `Indra/Mirror/ZFCMinusModel.lean`
- `Indra/Mirror/RiegerBernays.lean`

**Core Deliverables:**
1. **Theorem 1A — `IndraCollapseDichotomy` (Reachable-Subgraph `↔` Characterizations)**:
   - `quineAtom : Hyperset.{u} A` (`Ω = {Ω}`), `uniformQuine (u₀ : A) : Hyperset.{u} A` (`Ω_{u₀} = {u₀, Ω_{u₀}}`).
   - **`eq_quineAtom_iff`**:
     `mk g = quineAtom ↔ ∀ v, Reachable g v → g.label v = none ∧ ∃ w, g.edge v w`.
   - **`eq_uniformQuine_iff`**:
     `mk g = uniformQuine u₀ ↔ g.label g.root = none ∧ ∀ v, Reachable g v → (g.label v = none ∧ (∀ w, g.edge v w → g.label w = none ∨ g.label w = some u₀) ∧ (∃ w, g.edge v w ∧ g.label w = some u₀) ∧ (∃ w, g.edge v w ∧ g.label w = none)) ∨ g.label v = some u₀`.
   - **`distinct_atom_mutual_net`**: For any index type `I : Type u` with `[Nontrivial I]` and injective anchor map `anchor : I → A`, the unique solution to `x_i = {atom (anchor i)} ∪ {x_j | j ≠ i}` satisfies:
     `∀ i, ¬ IsWF (x i)` AND `∀ i j, i ≠ j → Mem (x j) (x i) ∧ x i ≠ x j ∧ Mem (atom (anchor i)) (x i) ∧ ¬ Mem (atom (anchor i)) (x j)`.
   - Concrete non-vacuous witnesses for all three regimes (global corollaries retained).

2. **Uniform `ZFCMinusModel` Interface (`ZFCMinusModel.lean`)**:
   - Single uniform predicate `ZFCMinusModel (U : Type (u + 1)) (E : U → U → Prop)` stating all 9 axioms of Aczel's `ZFC⁻ = ZFC \ {Foundation}` purely in terms of `E`:
     1. `ext` (Extensionality)
     2. `empty` (Empty Set)
     3. `pair` (Pairing)
     4. `union` (Union)
     5. `sep` (Higher-Order Separation: `∀ x (P : U → Prop), ∃ y, ∀ z, E z y ↔ E z x ∧ P z`)
     6. `powerset` (PowerSet)
     7. `repl` (Higher-Order Replacement: `∀ x (f : U → U), ∃ y, ∀ z, E z y ↔ ∃ w, E w x ∧ f w = z`)
     8. `infinity` (Inductive Set)
     9. `choice` (Zermelo Pairwise-Disjoint Transversal AC + internal Kuratowski Choice Function)
   - Uniform axiom predicates purely in terms of `E`:
     - `SatisfiesFoundation E : Prop := ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x`
     - `SatisfiesAFA E : Prop := ∀ (V : Type u) (R : V → V → Prop), ∃! d : V → U, ∀ v z, E z (d v) ↔ ∃ w, R v w ∧ z = d w` (for `Hyperset Empty`, proved for arbitrary `V : Type u`—including `IsEmpty V`—by routing directly through `FlatSystem Empty V` which has no `root` requirement).
     - `IsQuineAtom E (q : U) : Prop := ∀ z, E z q ↔ z = q`
     - `HasProperClassOfQuineAtoms E : Prop := ∀ u : U, ∃ q : U, IsQuineAtom E q ∧ ¬ E q u`.

3. **Theorem 1B — `FoundationAFANonAFATriad` (`RiegerBernays.lean`)**:
   - Define `S (α : Ordinal.{u}) : ZFSet.{u} := ZFSet.vonNeumann (Ordinal.omega0 + 1 + α)`.
   - Prove `S_injective` (`ZFSet.vonNeumann_injective` + `add_left_cancel`), `S_ne_singleton : ∀ α β, S α ≠ {S β}` (via `ZFSet.vonNeumann 0 ∈ S α`, `ZFSet.vonNeumann 1 ∈ S α`, `ZFSet.vonNeumann 0 ≠ ZFSet.vonNeumann 1`), and `rank_S_gt_omega : Ordinal.omega0 < (S α).rank`.
   - Define `pi : ZFSet.{u} → ZFSet.{u}`:
     ```lean
     open Classical in
     noncomputable def pi (x : ZFSet.{u}) : ZFSet.{u} :=
       if ∃ α : Ordinal.{u}, x = S α then {x}
       else if ∃ α : Ordinal.{u}, x = {S α} then ⋃₀ x
       else x
     ```
   - Prove `pi_involutive`, `pi_injective`, `pi_eq_self_of_rank_le_omega`, and `rbMem x y := x ∈ pi y`.
   - Prove all 9 `ZFCMinusModel` axioms for `rbMem` using exact witnesses (`union_π x := pi (⋃₀ (ZFSet.image pi (pi x)))`, `powerset_π x := pi (ZFSet.image pi (ZFSet.powerset (pi x)))`—implemented cleanly via `Classical.allZFSetDefinable` or `ZFSet.range` + `ZFSet.small_coe`—and `I := ZFSet.omega`).
   - **Master Triad Theorem (`foundation_afa_nonafa_triad`)**:
     1. **`(ZFSet.{u}, (· ∈ ·))`**: `ZFCMinusModel ∧ SatisfiesFoundation ∧ ¬ ∃ q, IsQuineAtom (· ∈ ·) q` (0 Quine atoms).
     2. **`(Hyperset.{u} Empty, Mem)`**: `ZFCMinusModel ∧ SatisfiesAFA ∧ ¬ SatisfiesFoundation ∧ ∃! q, IsQuineAtom Mem q` (unique Quine atom).
     3. **`(ZFSet.{u}, rbMem)`**: `ZFCMinusModel ∧ ¬ SatisfiesFoundation ∧ ¬ SatisfiesAFA ∧ HasProperClassOfQuineAtoms rbMem` (proper class of pairwise-distinct Quine atoms `S α`, witnessing `c₀ ≠ c₁` explicitly via `S 0 ≠ S 1`).

---

### `M2` · `Indra/Expansion/` — Hilbert-Hotel Nullification & Counter-Free Modal Expansion

**Files:**
- `Indra/Expansion/HilbertCollapse.lean`
- `Indra/Expansion/ModalLogic.lean`
- `Indra/Expansion/Fumigation.lean`

**Core Deliverables:**
1. **Theorem 2A — `HilbertHotelNullification` (`HilbertCollapse.lean`)**:
   - Define genuine graph p-morphism / covering fibration `GraphCovering (g₁ g₂ : MarkedGraph.{u} A) (f : g₁.Node → g₂.Node) : Prop`:
     - `f g₁.root = g₂.root`
     - `∀ v, g₁.label v = g₂.label (f v)`
     - `∀ v w, g₁.MemStep v w → g₂.MemStep (f v) (f w)`
     - `∀ v w₂, g₂.MemStep (f v) w₂ → ∃ w₁, g₁.MemStep v w₁ ∧ f w₁ = w₂` (path-lifting).
   - **`covering_nullification`**: `GraphCovering g₁ g₂ f → mk g₁ = mk g₂` (proved directly by showing `R v₁ v₂ := f v₁ = v₂` is a bisimulation).
   - **Three Concrete Cardinality-Inflating / Topology-Stretching Instances**:
     1. **`copyProduct_nullification`**: For any inhabited `K : Type u` (e.g., `ULift.{u} ℕ` or `ULift.{u} (Fin N)`), duplicating every node `K`-fold (`Node := g.Node × K`, `(v, k) → (w, k')` iff `g.edge v w`) equals `mk g`.
     2. **`acyclicHilbertShift_nullification`**: Infinite acyclic layered shift `Node := g.Node × ULift.{u} ℕ` with `(v, n) → (w, n + 1)` iff `g.edge v w` is an **infinite DAG** yet satisfies `mk (hilbertShift g) = mk g`!
     3. **`unravelingTree_nullification`**: The infinite path-unraveling tree `{p : List g.Node // IsMemWalk g p}` (staying in `Type u`) equals `mk g`.

2. **Theorem 2B — `CounterFreeModalExpansion` (`ModalLogic.lean` + `Fumigation.lean`)**:
   - Explicit Hennessy-Milner modal logic syntax `HMLFormula (A : Type u)`:
     `inductive HMLFormula (A : Type u) | top | atom (a : A) | neg (φ) | and (φ ψ) | diamond (φ)`
     with standard semantics `HMLFormula.sat : HMLFormula A → Hyperset.{u} A → Prop` and bisimulation-invariance lemma (`sat` is well-defined on `Hyperset` and invariant under `Bisim` at graph level).
   - Define the separating formula family `depthFormula (u : A) : ℕ → HMLFormula A`:
     `depthFormula u 0 := .diamond (.atom u)`,
     `depthFormula u (k + 1) := .and (.diamond (.atom u)) (.diamond (depthFormula u k))`.
   - Counter-free 2-atom spiral `indraSpiral (uA uM : A) : ℕ → Hyperset.{u} A × Hyperset.{u} A` built purely via `M0` `solution_exists`:
     - `A_0 = {uA, M_0}`, `M_0 = {uM, A_0}`;
     - `A_{n+1} = {uA, A_n, M_{n+1}}`, `M_{n+1} = {uM, M_n, A_{n+1}}`.
   - **Load-Bearing Anti-Triviality Theorems**:
     1. **`indraSpiral_mutual_mem`**: `∀ n, Mem (M n) (A n) ∧ Mem (A n) (M n)`.
     2. **`indraSpiral_not_wf`**: `∀ n, ¬ IsWF (A n) ∧ ¬ IsWF (M n)` (strictly outside Zermelo well-founded chains!).
     3. **`indraSpiral_collapse_of_eq`**: `uA = uM → ∀ n, indraSpiral uA uM n = (uniformQuine uA, uniformQuine uA)` (proves distinct atoms `uA ≠ uM` are mathematically **necessary**—otherwise the entire spiral collapses at stage 0!).
     4. **`indraSpiral_modalDepth_iff`** & **`indraSpiral_macro_modalDepth_iff`**: For `uA ≠ uM`,
        `(depthFormula uA k).sat (A n) ↔ k ≤ n` AND `(depthFormula uM k).sat (M n) ↔ k ≤ n`.
     5. **`indraSpiral_all_distinct`**: For `uA ≠ uM`:
        - `∀ k < n, A n ≠ A k ∧ M n ≠ M k`,
        - `∀ n k, A n ≠ M k`.

---

### `M3` · `Indra/Dynamics/` — Lawvere/Lens/Rosen Obstructions, Phase-Gap Spiral & Feedback Arc Severing

**Files:**
- `Indra/Dynamics/LawvereRosen.lean`
- `Indra/Dynamics/PhaseGapOptic.lean`
- `Indra/Dynamics/SeveringWF.lean`

**Core Deliverables:**
1. **Theorem 3A — `LawvereRosenAndLensObstruction` (`LawvereRosen.lean` + `PhaseGapOptic.lean`)**:
   - **`lawvere_fixed_point`**: `(∃ f : α → α → β, Function.Surjective f) → ∀ g : β → β, ∃ b, g b = b` (0 axioms).
   - **`lawvere_self_closure_obstruction`**: If `∃ δ : β → β, ∀ b, δ b ≠ b`, then `¬ ∃ f : α → α → β, Function.Surjective f`.
   - **Faithful Non-Strawman Rosen `(M, R)` Closure Results**:
     - **`rosen_eval_not_injective`**: For ALL `[Nonempty A] [Nontrivial B]` (finite OR infinite!) and any `b₀ : B`, the Rosen evaluation map `eval b₀ : (B → (A → B)) → (A → B)` (`Φ ↦ Φ b₀`) is **NOT injective** (hence no global replication inverse `β = eval_{b₀}⁻¹` exists on the unrestricted repair space `B → (A → B)`).
     - **`rosen_finite_card_obstruction`**: For `[Fintype A] [Fintype B] [Nonempty A] [Nontrivial B]`, `¬ ∃ β : (A → B) → (B → (A → B)), Function.Surjective β` (via `Fintype.card` inequality `|B|^|A| < (|B|^|A|)^|B|`).
     - **`rosen_restricted_closure_exists`**: Concrete positive witness exhibiting a non-trivial restricted repair family `R_sub ⊆ (B → (A → B))` (using a non-constant `b`-dependent section when `B` is nontrivial) on which `eval b₀` IS bijective (resolving Rosen's obstruction via restriction rather than strawmanning).
   - **`lens_zero_phase_gap_impossible`**: Under `PutGetLens M A` (`get (put m a) = a`) and `∀ a, act a ≠ a`, `¬ ∃ m : M, m = L.put m (act (L.get m))` (0 axioms).

2. **Theorem 3B — `HalfBeatResonanceSpiral` (`PhaseGapOptic.lean`)**:
   - **Degenerate Passive Container**: If `put m a = m`, then `halfBeatOrbit L act m₀ n = m₀` for all `n`.
   - **Saturated `ω`-Attractor Contrast (`saturated_fixed_point_exists`)**: On full `Hyperset.{u} A × Hyperset.{u} A`, the unique solution to `x* = {uA, x*, y*}, y* = {uM, x*, y*}` IS a genuine fixed point of `indraSpiralStep uA uM (some ·)` satisfying `∀ k, (depthFormula uA k).sat x*`.
   - **Finite-Depth Non-Stagnating Invariant Subtype (`FinDepthState uA uM`)**:
     ```lean
     def FinDepthState {A : Type u} (uA uM : A) :=
       { p : Hyperset.{u} A × Hyperset.{u} A //
         IsSet p.1 ∧ IsSet p.2 ∧ ¬ Mem (atom uA) p.2 ∧ ¬ Mem (atom uM) p.1 ∧
         ∃ n : ℕ, (∀ k, (depthFormula uA k).sat p.1 ↔ k ≤ n) ∧
                  (∀ k, (depthFormula uM k).sat p.2 ↔ k ≤ n) }
     ```
     - Prove `finDepthStep : FinDepthState uA uM → FinDepthState uA uM` (wrapping `indraSpiralStep uA uM (some ·)`) strictly increments the exact modal depth `n ↦ n + 1` (note `uA ≠ uM` follows from `p.property`), hence satisfies **`∀ s, finDepthStep s ≠ s`**!
     - Instantiate `PutGetLens` on `M := FinDepthState uA uM × E` (macro state carrying environment `E` + refracted state) with `act := finDepthStep`:
       - Zero-phase-gap equation has **no solution** (`lens_zero_phase_gap_impossible`),
       - Given `hne : uA ≠ uM`, the half-beat orbit starting at `indraSpiral uA uM 0` (which belongs to `FinDepthState uA uM` by `hne`) exists uniquely and is **strictly pairwise distinct across all `k < n`** (`halfBeatOrbit_no_cycle`, never stagnates and never enters a finite cycle!).

3. **Theorem 3C — `FeedbackArcSeveringWF` (`SeveringWF.lean`)**:
   - Edge deletion on a `MarkedGraph`: `g.sever (F : Set (g.Node × g.Node))` restricts `edge v w` to `g.edge v w ∧ (v, w) ∉ F`.
   - **`isFeedbackArcSet`**: `IsFeedbackArcSet (R : V → V → Prop) (F : Set (V × V)) : Prop := ∀ v, ¬ Relation.TransGen (fun x y => R x y ∧ (x, y) ∉ F) v v`, proved equivalent to hitting every non-empty closed `R`-walk (`isFeedbackArcSet_iff_hits_cycles`).
   - **Theorem 3C-1 (Root-Local Severing Characterization, `[Finite g.Node]`)**:
     `IsWF (mk (g.sever F)) ↔ ¬ ∃ v, Reachable (g.sever F) v ∧ Relation.TransGen (g.sever F).MemStep v v`.
   - **Theorem 3C-2 (Global Feedback Arc Set Severing Characterization, `[Finite g.Node]`)**:
     `(∀ v : g.Node, IsWF (mk ((g.sever F).shift v))) ↔ IsFeedbackArcSet g.MemStep F`.
     - Corollary for pure finite graphs (`∀ v, g.label v = none`): global severing lands every vertex inside **`PureWFPart.{u} A ≃∈ ZFSet.{u}`** iff `F` is a feedback arc set of `g.MemStep`.
   - **Theorem 3C-3 (Exact Global Entanglement `minFAS = n + 1` of the 2-Atom Spiral + Root-Local 2-Edge Contrast)**:
     - Explicit finite `MarkedGraph` `spiralGraph uA uM n` (vertices: 2 atoms `uA, uM` + `2*(n+1)` set nodes `A_0..A_n, M_0..M_n`) proved via `solution_unique` to decorate to `(indraSpiral uA uM k).1` and `.2` at every `k ≤ n`.
     - **Lower Bound**: Any finite edge cut `F` with `F.card ≤ n` misses at least one of the `n + 1` pairwise edge-disjoint `MemStep` 2-cycles `A_k ↔ M_k`, leaving `∃ v, ¬ IsWF (mk ((spiralGraph.sever F).shift v))`!
     - **Upper Bound**: `F* := {(M_k, A_k) | k ≤ n}` has `F*.card = n + 1`, and explicit rank `uA, uM ↦ 0`, `M_k ↦ 2k + 1`, `A_k ↦ 2k + 2` strictly decreases along every remaining `MemStep`, proving `∀ v, IsWF (mk ((spiralGraph.sever F*).shift v))` (lands in **`WFPart.{u} A`**, well-founded ZFCU).
     - **Root-Local Contrast (`n ≥ 1`)**: Cutting just 2 edges `{(A_n, M_n), (A_n, A_{n-1})}` makes the root decoration `mk = {atom uA}` well-founded (`∈ WFPart.{u} A`) while lower vertices `A_0` remain non-well-founded (`¬ IsWF`).

---

### `M4` · `Indra/Epistemic/` — Barwise (1988) Three Views of Common Knowledge

**Files:**
- `Indra/Epistemic/SituationFrame.lean`
- `Indra/Epistemic/BarwiseCommonKnowledge.lean`

**Core Framework:**
A **Situation-Augmented Neighborhood Frame** `SitFrame (I W Sit : Type*) [Nonempty I]` consists of:
- A nonempty agent index type `[Nonempty I]` (required so `E X := ⋂ i, K i X` inherits veridicality `E X ⊆ X`; if `IsEmpty I`, `E ∅ = Set.univ ⊈ ∅`).
- For each agent `i : I`, a knowledge operator `K i : Set W → Set W` satisfying:
  - Monotonicity (`X ⊆ Y → K i X ⊆ K i Y`),
  - Necessity (`K i Set.univ = Set.univ`),
  - Veridicality / Truth (`K i X ⊆ X`).
- A situation extension map `ext : Sit → Set W`.
- Derived everyone-knows operator `E X := ⋂ i, K i X` (veridical by `[Nonempty I]`) and monotone step `F_P : Set W →o Set W := fun X => P ∩ E X`.

**Three Views of Common Knowledge (`w : W`, `P : Set W`):**
1. **Iterate View (`CK_iter`)**: `w ∈ ⋂ n : ℕ, E^[n] P` (proved equal to `w ∈ ⋂ n : ℕ, F_P^[n] Set.univ`, with `F_P^[n + 1] Set.univ = E^[n] P` proved via `E_subset : E X ⊆ X` under `[Nonempty I]`).
2. **Fixed-Point View (`CK_fix`)**: `w ∈ OrderHom.gfp F_P` (greatest fixed point of `X ↦ P ∩ E X`).
   - **Aczel Hyperset Situation Bridge (`AczelCommonSituation`)**: Using `M0` `solution_exists`, construct for pairwise distinct atoms `p, a, b : A` (`p ≠ a ∧ p ≠ b ∧ a ≠ b`) the unique circular hyperset solution `s* = {atom p, ka, kb}`, `ka = {atom a, s*}`, `kb = {atom b, s*}`, together with its finite well-founded truncations `s_0 := {atom p}`, `s_{n+1} := {atom p, {atom a, s_n}, {atom b, s_n}}`. Using `M2`'s `HMLFormula A` (`knowFormula i φ := .diamond (.and (.diamond (.atom i)) (.diamond φ))`, `iterKnowFormula p a b 0 := .diamond (.atom p)`, `iterKnowFormula p a b (k + 1) := .and (.diamond (.atom p)) (.and (knowFormula a (iterKnowFormula p a b k)) (knowFormula b (iterKnowFormula p a b k)))`), prove:
     - `aczelCommon_sat_all : ∀ k, (iterKnowFormula p a b k).sat s*` and `¬ IsWF s*`,
     - `aczelTrunc_sat_iff : ∀ n k, (iterKnowFormula p a b k).sat (s_n) ↔ k ≤ n` and `∀ n, IsWF (s_n)` and `∀ n, s* ≠ s_n`.
     Additionally prove for any `SitFrame` that `CK_fix P` satisfies the exact coinductive fixed-point invariant `CK_fix P = P ∩ E (CK_fix P)`.
3. **Shared-Environment View (`CK_shared`)**: `∃ s : Sit, w ∈ ext s ∧ ext s ⊆ P ∧ ext s ⊆ E (ext s)`.

**Mandatory Theorems (`M4`):**
- **Inclusion Hierarchy (Always Holds)**:
  `∀ w P, CK_shared w P → CK_fix w P` AND `∀ w P, CK_fix w P → CK_iter w P`.
- **Theorem 4A — `BarwiseThreeViewsSeparation` (Strict 3-Way Separation `CK_shared ⊊ CK_fix ⊊ CK_iter`)**:
  1. **`ck_fix_ssubset_ck_iter_S4` (Full 2-Agent S4 Topological Frame — Zero Weak-Axiom Cheating!)**:
     - `I := Bool` (`A = false, B = true`), `W := Option ℕ`, `P := {w | w ≠ some 0}`.
     - `K_A`: `some (2m) ↦ {some (2m)}`; `some (2m+1) ↦ {some (2m), some (2m+1)}`; `none ↦ cofinite filter (none ∈ X ∧ ∃ N, ∀ n ≥ N, some n ∈ X)`.
     - `K_B`: `some 0 ↦ {some 0}`; `some (2m+1) ↦ {some (2m+1)}`; `some (2m+2) ↦ {some (2m+1), some (2m+2)}`; `none ↦ cofinite filter`.
     - **Explicitly verify ALL S4 topological interior axioms for BOTH `K_A` and `K_B`**: Monotonicity, Necessity, Truth (**T**), Positive Introspection (**4**: `K i X ⊆ K i (K i X)`), and Finite Conjunctivity (**C**: `K i (X ∩ Y) = K i X ∩ K i Y`).
     - Prove `F_P^[k] Set.univ = {some n | n ≥ k} ∪ {none}` (for `k ≥ 1`), hence `CK_iter P = {none}` and `CK_fix P = ∅` — strict separation at witness `w = none` (closure ordinal $\omega + 1$)!
  2. **`ck_shared_ssubset_ck_fix_S5` (Opaque Private Situations)**:
     - `W := Bool`, global S5 `K_A = K_B` (`w ∈ K X ↔ X = Set.univ`, verified S5 including Negative Introspection!), `P := Set.univ`, `Sit := Bool`, `ext b := {b}`.
     - Prove `CK_fix w Set.univ` holds for all `w` while `¬ CK_shared w Set.univ` for all `w`!
- **Theorem 4B — `BarwiseFiniteConvergence` (Non-Circular 3-Way Equivalence)**:
  1. **Kripke Frames (`kripke_three_views_equiv`, finite OR infinite, `[Nonempty I]`)**: For any reflexive Kripke frame `(W, R : I → W → W → Prop)` with canonical situation structure `Sit := W`, `ext w₀ := {v | Relation.ReflTransGen (fun x y => ∃ i, R i x y) w₀ v}` (purely relational, zero reference to `P` or `CK_fix`!), prove `∀ w P, (CK_iter w P ↔ CK_fix w P) ∧ (CK_fix w P ↔ CK_shared w P)` via `fixedPoints.gfp_eq_sInf_iterate`.
  2. **Finite Monotone Neighborhood Frames (`finite_transparent_three_views_equiv`, `[Nonempty I]`)**: For any `[Finite W]` `SitFrame`, prove antitone-chain stabilization → `ωScottContinuous F_P.dual` → `CK_iter w P ↔ CK_fix w P` via `fixedPoints.gfp_eq_sInf_iterate`; and under structural situation-completeness (`∀ X, X ⊆ E X → ∃ s, ext s = X`), prove full 3-way equivalence `(CK_iter w P ↔ CK_fix w P) ∧ (CK_fix w P ↔ CK_shared w P)`.

---

### `M5` · `Indra/Audit.lean` & Release Verification

- `Indra.lean`: Clean public library root importing `M0`–`M4` (NEVER importing `Audit.lean` or `Prototype/`).
- `Indra/Audit.lean`: Runs `#print axioms` on every public flagship theorem across `M0`–`M4`; verified independently via `lake env lean Indra/Audit.lean`.
- Release hygiene: 0 `sorry`, 0 `admit`, 0 `unsafe`, 0 `partial`, 0 `native_decide`, 0 custom `axiom`, 0 warnings under `weak.linter.mathlibStandardSet = true`, per-file ≤ 200k heartbeats, GitHub CI + Linux Colab cross-OS 0-DIFF verification, final Astra 6.3 blind TCB seal audit.

---

## §2. Claim Boundaries (Mandatory Public Disclosures)

1. **Standard Classical Axioms**: Every theorem depends only on `{propext, Classical.choice, Quot.sound}` (some core theorems use only `[propext, Quot.sound]` or zero axioms). Describe as *zero custom axioms, zero large-cardinal assumptions, zero admitted proofs* — **not** *choice-free*.
2. **Aczel `ZFC⁻` Convention**: Explicitly state that `ZFC⁻` means `ZFC \ {Foundation}` (with PowerSet, Replacement, and Choice), following Aczel (1988).
3. **Higher-Order Schemata**: Explicitly note that Separation and Replacement in `ZFCMinusModel` use Mathlib's higher-order predicate/function formulation (`P : U → Prop`, `f : U → U`), which strictly implies every first-order schema instance.
4. **Rieger-Bernays vs Full BAFA**: `M1` proves semantic separation between `ZFC⁻ + Foundation`, `ZFC⁻ + AFA`, and `ZFC⁻ + ¬Foundation + ¬AFA` with a proper class of Quine atoms; it does **not** claim that the Rieger-Bernays model satisfies Boffa's full superuniversality axiom (BAFA), which is deferred to `v0.2.0`.
5. **Well-Founded ZFCU (`WFPart A`) vs Pure `ZFSet` (`PureWFPart A`)**: Severing a finite `MarkedGraph` along an edge cut `F` lands the root decoration in `WFPart.{u} A` (well-founded sets with urelements) iff the `MemStep`-reachable subgraph of `g.sever F` is acyclic (`root_sever_isWF_iff`), lands every vertex in `WFPart.{u} A` iff `F` is a feedback arc set for `g.MemStep` (`global_sever_isWF_iff`), and lands every vertex in `PureWFPart.{u} A ≃∈ ZFSet.{u}` iff additionally `g` is pure (no reachable urelements, e.g., `∀ v, g.label v = none`, `global_sever_pure_lands_in_zfSet_iff`).
6. **Explicit Step Index vs Clock-Free Causality**: `M2`/`M3` use an explicit inductive step index `n : ℕ` as a productive guard (contrasted with structure-preserving/stagnating clocks); completely eliminating any global total order of time via Winskel prime event structures is deferred to `v0.2.0`.
7. **Barwise Separation Domain**: Explicitly disclose that `kripke_three_views_equiv` proves three-way equivalence `(CK_iter ↔ CK_fix) ∧ (CK_fix ↔ CK_shared)` for all reflexive Kripke frames with nonempty agent set (`[Nonempty I]`, `∀ i w, R i w w`), and `finite_transparent_three_views_equiv` proves it for all finite situation-complete monotone veridical frames with `[Nonempty I]`; strict separation `CK_fix ⊊ CK_iter` occurs in non-$\omega$-cocontinuous S4 topological/neighborhood frames (`s4CounterFrame`, closure ordinal $\omega + 1$), matching Barwise (1988).

---

## §3. Deferred `v0.2.0` Extensions (Strictly Out of `v0.1.0` Scope)

- `Indra/Extensions/FiveElementDamping.lean` (Wu Xing coupled positive/negative feedback, Petri nets, discrete Lyapunov attractors).
- `Indra/Extensions/WhiteheadEventNet.lean` (Winskel prime event structures replacing global step index with well-founded causal partial orders).
- `Indra/Extensions/FullBoffaModel.lean` (full BAFA superuniversal model).

---

## §4. Round-3 Non-Blocking Implementation Guardrails (P2 Notes for Builders)

1. **`M1` (`HasProperClassOfQuineAtoms rbMem`)**: Never attempt `ω + 1 + β > β` (fails at `β = ω^2` by ordinal left absorption); instantiate `α := (pi u).rank` and use `Ordinal.le_add_left : (pi u).rank ≤ (S α).rank` against strict `z ∈ pi u → z.rank < (pi u).rank`.
2. **`M3` (`PhaseGapOptic.lean`)**: Parameterize `halfBeatOrbit` over a bare `RawLens M A` (`get`, `put`) and extend it to `PutGetLens` with `put_get`, so the passive container (`put m a = m`) and active `FinDepthState` lens share the exact same `halfBeatOrbit` definition.
3. **`M3` (`rosen_restricted_closure_exists`)**: For arbitrary `[Nontrivial B]`, use `flip (y : B) := Classical.choose (exists_ne y)` so `σ f b a := if b = b₀ then f a else flip (f a)` is strictly `b`-dependent for every `f : A → B`.
4. **`M4` (`AczelCommonSituation`)**: Keep `p ≠ a ∧ p ≠ b ∧ a ≠ b` in the public signature for semantic hygiene (even though `aczelTrunc_sat_iff` technically only needs `a ≠ b` plus `not_mem_atom` and `atom_ne_of_isSet`).
