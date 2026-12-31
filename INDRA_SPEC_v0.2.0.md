# Project INDRA (`v0.2.0`) — Extensions Formal Specification (FROZEN)

- **Status**: **FROZEN (`v0.2.0` Implementation Baseline)** — Passed 3-round Zero-Memory Astra-Persona Neon High Red-Team Audit (**Round-1 `BLOCK` (3 P0, 4 P1, 5 P2) → Round-2 `GO` (0 P0, 0 P1, 3 P2) → Round-3 `FREEZE GO` (0 P0, 0 P1, 0 P2)**; final blind TCB seal audit reserved for Astra 6.3 upon completion of `E4`)
- **Date**: 2026-12-31
- **Toolchain**: Lean `v4.37.0` + Mathlib4 `v4.37.0` (`module` system + `weak.linter.mathlibStandardSet = true` + `relaxedAutoImplicit = false`)
- **Axiom Whitelist**: Strictly `{propext, Classical.choice, Quot.sound}` — **zero large-cardinal assumptions**, zero `sorry`, zero `admit`, zero `unsafe`, zero `partial`, zero `native_decide`, zero `implemented_by`, zero custom `axiom`, zero `maxHeartbeats` overrides.
- **Frozen-Core Isolation Guarantee (Additive-Only)**:
  - All `18` `.lean` files and `3` Lake/toolchain configs sealed in `v0.1.0` (`10.5281/zenodo.25824585`) remain **byte-for-byte unchanged**.
  - All `v0.2.0` code lives exclusively in additive paths:
    - `Indra/Extensions/FullBoffaModel.lean` (`E1`)
    - `Indra/Extensions/PrimeEventNet.lean` (`E2` — renamed from `WhiteheadEventNet.lean` to uphold Decoupled Presentation Policy)
    - `Indra/Extensions/FiveElementDamping.lean` (`E3`)
    - `Indra/Extensions.lean` (public extensions root importing `E1`–`E3`, excluding audit)
    - `Indra/AuditExtensions.lean` (standalone `#print axioms` audit script for `v0.2.0` flagship theorems)
  - **Build & CI Invocation**: Because frozen `lakefile.toml` fixes `defaultTargets = ["Indra"]`, CI and verification explicitly run `lake build Indra`, `lake build Indra.Extensions`, and `lake env lean Indra/AuditExtensions.lean` (plus `lake env lean Indra/Audit.lean` to certify zero regressions on `v0.1.0`).
- **Decoupled Presentation Policy**:
  - Lean code (`Indra/Extensions/**`): 100% standard mathematical terminology (Boffa superuniversality `BAFA`, Winskel prime event structures, Petri nets, discrete Lyapunov stability, circulant/conservative dynamics).
  - Philosophical & worldbuilding lineage (Whitehead process/occasions, Wu Xing generating/controlling damping, PCTS): documented solely in `docs/MOTIVATION.md`.

---

## §0. Round-1 Astra-Persona Red-Team Remediation Log

| ID | Round-1 Finding | Resolution Locked in Draft v2 |
| :--- | :--- | :--- |
| **P0-1** | `fivePhaseNet` with catalyst `post t = e_{t+1} + e_{t+2}` deadlocks in 6 steps from `(1,1,1,1,1)` at `(0,0,0,4,1)`; `fivePhaseNet_live` was **false**. | Changed to literal dual generating (`+1`) & controlling (`+2`) token advance: `pre t = e_t + e_{t+2}`, `post t = e_{t+1} + e_{t+4}`. Firing `t` always enables `t + 4`, yielding exact iff L4 liveness `Live fivePhaseNet m₀ ↔ ∃ t, Enabled fivePhaseNet m₀ t`, 5-step cyclic T-invariant, and adjacent-only multi-token deadlock `(k, k, 0, 0, 0)`. |
| **P0-2** | `properClass_quineAtoms_of_bafa` is unprovable/independent for arbitrary `ZFCMinusModel (U : Type (u+1)) E` without `Small.{u}` (countermodel `V_λ` with `κ_u < λ < κ_{u+1}`). | Replaced hypothesis with exact minimal `(hsmall : ∀ u : U, Small.{u} {x : U // E x u}) (hbafa : SatisfiesBAFA E)` (dropping redundant `ZFCMinusModel`); direct 15-line proof on `Option (Shrink Q_u)` with identity relation `R v w := v = w`. |
| **P0-3** | Claiming `SameTrackCover` is "the covering relation of `le` restricted to `C`" was **false** (since `(true, 0) < (false, 1)` is also a cover in `balancedConfig 1`), falsifying `configEvent_recovers_indraSpiral`. | Locked explicit `SameTrackCover C e' e` requiring `e'.1 = e.1`, deleted false full-order-cover claim, and disclosed track partitioning in §5 #4. |
| **P1-1** | Unspecified `ZFSet` encoding of Boffa problems, `Set ZFSet` in `PartialBij`, `WellFounded.fix` monotonicity guard, `Ordinal.{u+1}` `wfRank`, `S α ≠ {b}`, and Universe #2 `¬ HasPureTwoCycle`. | Pinned `PartialBij.{u}` with `dom ran : ZFSet.{u}` directly (`supRank p := (p.dom ∪ p.ran).rank`), `V_α^4` problem tuple sweep, monotonicity-guarded `compatUnion` + post-hoc `Monotone boffaStage`, Step A `WellFounded.fix` returning `PartialBij.{u} × ZFSet.{u}` along `Prod.Lex (· < ·) WellOrderingRel` with `wfRank : X_wf → Ordinal.{u+1}`, general `S_ne_any_singleton`, and `¬ HasPureTwoCycle Hyperset.Mem` in Universe #2 of the tetrad. |
| **P1-2** | Underspecified `branchingEventNet` (`IsConfig` vs `FinConfig` maximality), missing `ULift.{u}` on `configGraph`, parallel `causalGraph` copy, binary-only join-primeness. | Pinned `branchingEventNet` on `Option (Bool × ℕ)` with exact `le`/`conflict` and `IsConfig` maximality of `C_spiral` vs `C_stop`; added `ULift.{u}` to `configGraph.Node`; defined `causalGraph uA uM C := (configGraph uA uM C).sever (concurrentEdges C)` via frozen `MarkedGraph.sever`; upgraded `principalCause_join_prime` to arbitrary indexed unions `⋃ i, (F i).1`. |
| **P1-3** | `E3` Layer 3 shifted `s = 0` vs `s₀ = 1/10` across regimes. | Locked `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` **identical** across all 3 regimes, varying ONLY `β ∈ {0, 1/5, 3/2}` (`β = 0` runaway from any `0 ≤ totalMass x₀`; `β = 3/2` immediate negativity from any `5/4 < totalMass x₀`, incl. `x*`; `β = 1/5` exact `99/100` SOS Lyapunov contraction). |
| **P1-4** | Disconnected framing between Layer 3 (`fiveStep`) and Layer 4 (`coupledAct`). | Framed Layers 3–4 explicitly as a **Dissipative vs. Conservative Dynamical Trichotomy** (any strict Lyapunov contraction has a fixed point and cannot satisfy `lens_zero_phase_gap_impossible`, whereas bounded fixed-point-free `PutGetLens` orbits require the zero-dissipation conservative regime using Layer 1's `(genNext, ctrlNext)` shift); added universal `∀ p, coupledAct^[10] p = p`. |
| **P2-1..5** | Filename policy self-violation, clock-free overclaim, empty-config wording, minimal `E1` hypotheses, Lake CLI wording. | Renamed to `PrimeEventNet.lean`; tightened §2.1 & §5 #4 to "1-bounded-skew concurrent partial order"; unified `configGraph` on all `FinConfig` including `∅`; stated exact minimal hypotheses in §1.5; pinned explicit Lake CLI targets in header. |
| **R2 P2-1** | `sweepChain` needs `IsWellOrder ι r` (specifically trichotomy for `PairwiseCompat`); `boffa_satisfiesBAFA` needs `IsValidProblem.mono` transferring validity from `p_<α` to `p_<q`. | Locked `[IsWellOrder ι r]` explicitly on `sweepChain` and added `IsValidProblem.mono : p₁ ≤ p₂ → IsValidProblem p₁ q → IsValidProblem p₂ q` in §1.4. |
| **R2 P2-2** | `spiralEventNet_finConfig_trichotomy` classifies into 4 cases (`emptyConfig` + 3 nonempty families). | Renamed to `spiralEventNet_finConfig_classification` and pinned the exact 2×2 `(◇◇uA, ◇◇uM)` + modal-depth separation table for `configHyp_injective`. |
| **R2 P2-3** | `fivePhase_dissipative_conservative_lens_trichotomy` mentioned the 3rd pole (unbounded `M3` `FinDepthState` spiral) only in prose. | Packaged all 3 poles directly into the theorem's conclusion (dissipative fixed-point / conservative bounded period-10 fixed-point-free `PutGetLens` / unbounded `M3` `halfBeatOrbit_no_cycle` spiral). |

---

## §1. `E1` · `Indra/Extensions/FullBoffaModel.lean` — Full Boffa Anti-Foundation Axiom (`BAFA`) & Four-Universe Separation Tetrad

### 1.1 Mathematical Target & Uniform Interface
Extends `M1` (`Indra/Mirror/ZFCMinusModel.lean`, `Indra/Mirror/RiegerBernays.lean`) from a 3-universe separation triad to a **4-universe separation tetrad** over the exact frozen `ZFCMinusModel` interface:
1. `(ZFSet.{u}, (· ∈ ·))`: `ZFC⁻ + Foundation` (`¬AFA`, `¬BAFA`, `¬HasPureTwoCycle`, 0 Quine atoms)
2. `(Hyperset.{u} PEmpty, Hyperset.Mem)`: `ZFC⁻ + AFA` (`¬Foundation`, `¬BAFA`, `¬HasPureTwoCycle`, unique Quine atom)
3. `(ZFSet.{u}, rbMem)`: `ZFC⁻ + ¬Foundation + ¬AFA + ¬BAFA` (proper class of Quine atoms, `¬HasPureTwoCycle`)
4. `(ZFSet.{u}, boffaMem)`: `ZFC⁻ + BAFA` (`¬Foundation`, `¬AFA`, proper class of Quine atoms, `HasPureTwoCycle`)

### 1.2 Exact Definitions
Using the child-directed graph convention matching frozen `SatisfiesAFA` (`R v w` means "`w` is a child/member of `v`"):
- `IsExtensionalGraph {V : Type u} (R : V → V → Prop) : Prop := ∀ v₁ v₂ : V, (∀ w, R v₁ w ↔ R v₂ w) → v₁ = v₂`
- `IsClosedSubgraph {V : Type u} (R : V → V → Prop) (T : Set V) : Prop := ∀ v ∈ T, ∀ w, R v w → w ∈ T`
- **`SatisfiesBAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop`** (Aczel 1988 Ch. 5 / Boffa 1972 Superuniversality):
  ```lean
  def SatisfiesBAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
    ∀ (V : Type u) (R : V → V → Prop),
      IsExtensionalGraph R →
      ∀ (T : Set V), IsClosedSubgraph R T →
      ∀ (h : T → U), Function.Injective h →
        (∀ t : T, ∀ z : U, E z (h t) ↔ ∃ (w : V) (hw : w ∈ T), R t.1 w ∧ z = h ⟨w, hw⟩) →
      ∃ d : V → U,
        Function.Injective d ∧
        (∀ t : T, d t.1 = h t) ∧
        (∀ v : V, ∀ z : U, E z (d v) ↔ ∃ w : V, R v w ∧ z = d w)
  ```
- `HasPureTwoCycle {U : Type (u + 1)} (E : U → U → Prop) : Prop := ∃ a b : U, a ≠ b ∧ (∀ z, E z a ↔ z = b) ∧ (∀ z, E z b ↔ z = a)`

### 1.3 General Permutation-Model `ZFC⁻` Theorem
- **`permModel_zfcMinus (e : ZFSet.{u} ≃ ZFSet.{u}) : ZFCMinusModel ZFSet.{u} (fun x y => x ∈ e y)`**:
  Proves all 9 axioms of Aczel's `ZFC⁻` for **any** bijection `e : ZFSet.{u} ≃ ZFSet.{u}` without rank-fixity or involution assumptions (`infinity` via `natE 0 := e.symm ∅`, `natE (n+1) := e.symm (insert (natE n) (e (natE n)))`, `I := e.symm (ZFSet.range (fun n : ULift.{u} ℕ => natE n.down))`, Choice via frozen `ZFCMinusModel.mkOfZF`).

### 1.4 Transfinite Construction of `boffaEquiv : ZFSet.{u} ≃ ZFSet.{u}`
1. **Set-Backed Partial Bijections (`PartialBij.{u}`)**:
   ```lean
   structure PartialBij.{u} where
     dom : ZFSet.{u}
     ran : ZFSet.{u}
     toEquiv : ↥dom ≃ ↥ran
   ```
   - Ordering `p ≤ q`: `p.dom ⊆ q.dom ∧ ∀ x (hx : x ∈ p.dom), (q.toEquiv ⟨x, hsub hx⟩).1 = (p.toEquiv ⟨x, hx⟩).1` (which automatically implies `p.ran ⊆ q.ran` and inverse agreement on `p.ran`).
   - Strictly bounding rank: `supRank p := (p.dom ∪ p.ran).rank` (every `x ∈ p.dom ∪ p.ran` satisfies `x.rank < supRank p` via `ZFSet.rank_lt_of_mem`, so `ZFSet.vonNeumann (supRank p + 1)` is guaranteed outside `p.dom ∪ p.ran`).
   - **Compatibility-Guarded `Small.{u}` Union (`compatUnion`)**: Given any `ι : Type u` (or `[Small.{u} ι]`) and `f : ι → PartialBij.{u}`, define `PairwiseCompat f` (`∀ i j x, x ∈ (f i).dom → x ∈ (f j).dom → (f i) x = (f j) x` and symmetrically for inverses). Define `compatUnion f` via `Classical.dec`: if `PairwiseCompat f`, assemble `dom := ZFSet.iUnion (fun i => (f i).dom)` (via `ZFSet.sUnion (ZFSet.range ...)`) and `ran := ZFSet.iUnion (fun i => (f i).ran)` with glued equivalence; otherwise return `emptyPartialBij`. Prove `le_compatUnion` and `compatUnion_spec` whenever `PairwiseCompat f` holds (in particular for monotone chains along any well-order).
2. **Exact `ZFSet` Problem Encoding (`V_α^4`)**:
   A raw encoded problem is a 4-tuple `q = (X, E_set, T_set, h_set) : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}`, decoding:
   - Graph nodes `↥X`, relation `decR X E_set v w := ZFSet.pair v.1 w.1 ∈ E_set`,
   - Subgraph `decT X T_set := {v : ↥X | v.1 ∈ T_set}`,
   - Valid `p`-compatible problem predicate `IsValidProblem p q`:
     `T_set ⊆ X`, `IsExtensionalGraph (decR X E_set)`, `IsClosedSubgraph (decR X E_set) (decT X T_set)`, and `h_set` is the Kuratowski graph of an injective function `h : decT X T_set → ↥p.dom` satisfying exact `p`-decoration:
     `∀ t : decT X T_set, (p.toEquiv (h t)).1 = ZFSet.range (fun w : {w : decT X T_set // decR X E_set t.1 w.1} => (h w.1).1)`.
   - Notice that `(↥V_α) × (↥V_α) × (↥V_α) × (↥V_α)` is `Small.{u}` automatically by `ZFSet.small_coe` and `Small.prod`!
   - Include monotonicity lemma `IsValidProblem.mono : p₁ ≤ p₂ → IsValidProblem p₁ q → IsValidProblem p₂ q` so validity at `p_<α` transfers cleanly to `p_<q` when `sweepChain` reaches `q`.
3. **Single-Problem Boffa Extension (`extendBoffa p q : PartialBij.{u}`)**:
   If `¬ IsValidProblem p q`, return `p`. Otherwise:
   - Define `X_wf : Set ↥X` inductively (`v ∈ T → v ∈ X_wf`; `(∀ w, decR v w → w ∈ X_wf) → v ∈ X_wf`), and `X_ill := (X_wf)ᶜ`.
   - **Step A (`X_wf \ T`)**:
     - Define `wfRank : {v : ↥X // v ∈ X_wf} → Ordinal.{u + 1}` by `Acc.rec` on the well-founded restriction of `flip decR` to `X_wf \ T` (`0` on `T`, `⨆ (w : {w // decR v w}), Order.succ (wfRank w)` on `X_wf \ T`).
     - Linearize `W := {v : ↥X // v ∈ X_wf ∧ v ∉ T}` with the total well-order `prec := Prod.Lex (· < ·) WellOrderingRel` via `(wfRank v, v)` (note `W` is `Small.{u}` as a subtype of `↥X`). Notice `decR v w → w ∈ W → prec w v`.
     - Run a single `WellFounded.fix` along `prec` returning `PartialBij.{u} × ZFSet.{u}` at each `v ∈ W`:
       - Form `p_<v` as `compatUnion` of `p` and all earlier `(f w hw).1` (proved a monotone chain by `WellFounded.induction` on `prec`).
       - For every `w` with `decR v w`, obtain `d w` (from `h w` if `w ∈ T`, or `(f w hw).2` if `w ∈ W`), and set `S_v := ZFSet.range (fun w : {w : ↥X // decR v w} => d w)`.
       - If `h_ran : S_v ∈ p_<v.ran`, return `(p_<v, (p_<v.toEquiv.symm ⟨S_v, h_ran⟩).1)`.
       - Otherwise, let `u := ZFSet.vonNeumann (supRank p_<v + 1)` (`u ∉ p_<v.dom`, `S_v ∉ p_<v.ran`), extend `p_<v` by `(u, S_v)` to `p_v`, and return `(p_v, u)`.
     - Let `p_A` be `compatUnion` of `p` and all `stepA v`. Prove by `WellFounded.induction` on `max (wfRank v₁) (wfRank v₂)` that `d_A` is injective on `X_wf`, extends `h` on `T`, maps `X_wf` into `p_A.dom`, and satisfies `p_A (d_A v) = {d_A w | decR v w}` for all `v ∈ X_wf`.
   - **Step B (`X_ill`)**:
     - Let `λ := supRank p_A + 2`. Since `X_ill` is `Small.{u}`, choose an injection `ordIdx : X_ill ↪ Ordinal.{u}` (via `Shrink.{u} X_ill` and `WellOrderingRel` order-type into `Ordinal.{u}`) and define `d_ill v := ZFSet.vonNeumann (λ + ordIdx v)` for `v ∈ X_ill`.
     - Combine `d : ↥X → ZFSet.{u}` (`d_A` on `X_wf`, `d_ill` on `X_ill`).
     - Prove: every `v ∈ X_ill` has some `w ∈ X_ill` with `decR v w`, so `S_v := ZFSet.range (fun w : {w // decR v w} => d w)` satisfies `λ < S_v.rank`, hence `S_v ∉ p_A.ran`, `d_ill v ∉ p_A.dom`, `d` is injective on all of `↥X`, and `S_{v₁} ≠ S_{v₂}` for distinct `v₁, v₂ ∈ X_ill` (by `IsExtensionalGraph`).
     - Form `p_B` extending `p_A` by the bijection `d_ill v ↦ S_v` for `v ∈ X_ill`.
   - Certify `p ≤ extendBoffa p q` unconditionally, and when `IsValidProblem p q`, certify existence of injective `d : ↥X → ↥(extendBoffa p q).dom` extending `h` with exact `(extendBoffa p q)`-decoration!
4. **Ordinal-Indexed Transfinite Sweep (`boffaStage : Ordinal.{u} → PartialBij.{u}`)**:
   - Define `sweepChain` (requiring `[Small.{u} ι]` and `[IsWellOrder ι r]` so `{j | r j i}` is a pairwise-comparable chain satisfying `PairwiseCompat`, with base `p₀` and monotone step `step : PartialBij.{u} → ι → PartialBij.{u}`) via `WellFounded.fix` + `compatUnion`, and prove afterward by `WellFounded.induction` that the sweep is monotone and every `i : ι` has `step p_<i i ≤ sweepChain`.
   - Define `boffaStage : Ordinal.{u} → PartialBij.{u}` by `WellFounded.fix` on `Ordinal.{u}`:
     1. Let `p_<α := compatUnion (fun β : Set.Iio α => boffaStage β.1)`.
     2. Sweep `extendBoffa` across all `q ∈ (↥V_α)^4` (using `WellOrderingRel` on this `Small.{u}` set) to get `p_1`.
     3. Sweep `forthStep` (`x ↦ if x ∈ p.dom then p else insert x (vonNeumann (supRank p + 1))`) across `↥V_α` to get `p_2`, then `backStep` (`y ↦ if y ∈ p.ran then p else insert (vonNeumann (supRank p + 1)) y`) across `↥V_α` to get `boffaStage α`.
   - Prove `Monotone boffaStage` by `Ordinal.induction` (so `PairwiseCompat` holds at every stage!).
   - Define `boffaEquiv : ZFSet.{u} ≃ ZFSet.{u}` using `boffaStage (x.rank + 1)` for `toFun x` and `boffaStage (y.rank + 1)` for `invFun y`, and `boffaMem x y := x ∈ boffaEquiv y`.
5. **Proof of `boffa_satisfiesBAFA`**:
   - Given any `(V : Type u, R, T, h)` satisfying the BAFA hypotheses for `boffaMem`:
   - Embed `V ↪ ZFSet.{u}` via `v ↦ ZFSet.vonNeumann (ordIdx v)` (`X : ZFSet.{u}` = range of this injection), transporting `R, T, h` to `(X, E_set, T_set, h_set)`.
   - Since `T` is `Type u`-small, let `β_t := (h t).rank + 1` (so `h t ∈ (boffaStage β_t).dom`), and pick `α : Ordinal.{u}` strictly above `⨆ t : T, (β_t + 1)` and `max (max X.rank E_set.rank) (max T_set.rank h_set.rank) + 1`.
   - At stage `α`, `q = (X, E_set, T_set, h_set) ∈ (↥V_α)^4` and `IsValidProblem p_<α q` holds (by `boffaStage_sub_boffaEquiv`), so `extendBoffa` runs on `q` during stage `α` and produces the exact injective `boffaMem`-decoration `d` extending `h`!

### 1.5 Mandatory Theorems (`E1`) — Exact Minimal Hypotheses
- `permModel_zfcMinus (e : ZFSet.{u} ≃ ZFSet.{u}) : ZFCMinusModel ZFSet.{u} (fun x y => x ∈ e y)`
- `boffa_zfcMinus : ZFCMinusModel ZFSet.{u} (boffaMem.{u})`
- `boffa_satisfiesBAFA : SatisfiesBAFA (boffaMem.{u})`
- **General `BAFA` consequences (minimal hypotheses — no redundant `ZFCMinusModel`)**:
  - `not_foundation_of_bafa : SatisfiesBAFA E → ¬ SatisfiesFoundation E`
  - `not_afa_of_bafa : SatisfiesBAFA E → ¬ SatisfiesAFA E`
  - `hasPureTwoCycle_of_bafa : SatisfiesBAFA E → HasPureTwoCycle E`
  - `properClass_quineAtoms_of_bafa (hsmall : ∀ u : U, Small.{u} {x : U // E x u}) (hbafa : SatisfiesBAFA E) : HasProperClassOfQuineAtoms E`
- **Separation of `M1` Models from `BAFA`**:
  - `hyperset_no_pureTwoCycle : ¬ HasPureTwoCycle (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop)`
  - `S_ne_any_singleton (α : Ordinal.{u}) (b : ZFSet.{u}) : Mirror.S α ≠ {b}`
  - `rbMem_no_pureTwoCycle : ¬ HasPureTwoCycle (Mirror.rbMem.{u})`
  - `rbMem_not_bafa : ¬ SatisfiesBAFA (Mirror.rbMem.{u})`
- **Master Four-Universe Separation Tetrad (`foundation_afa_rb_bafa_tetrad`)**:
  1. `(ZFSet.{u}, (· ∈ ·))`: `ZFCMinusModel ∧ SatisfiesFoundation ∧ ¬ SatisfiesAFA ∧ ¬ SatisfiesBAFA ∧ ¬ HasPureTwoCycle ∧ ¬ ∃ q, IsQuineAtom`
  2. `(Hyperset.{u} PEmpty, Hyperset.Mem)`: `ZFCMinusModel ∧ ¬ SatisfiesFoundation ∧ SatisfiesAFA ∧ ¬ SatisfiesBAFA ∧ ¬ HasPureTwoCycle ∧ ∃! q, IsQuineAtom`
  3. `(ZFSet.{u}, rbMem)`: `ZFCMinusModel ∧ ¬ SatisfiesFoundation ∧ ¬ SatisfiesAFA ∧ ¬ SatisfiesBAFA ∧ ¬ HasPureTwoCycle ∧ HasProperClassOfQuineAtoms`
  4. `(ZFSet.{u}, boffaMem)`: `ZFCMinusModel ∧ ¬ SatisfiesFoundation ∧ ¬ SatisfiesAFA ∧ SatisfiesBAFA ∧ HasPureTwoCycle ∧ HasProperClassOfQuineAtoms`

---

## §2. `E2` · `Indra/Extensions/PrimeEventNet.lean` — Winskel Prime Event Structures & Concurrent Causal Spiral

### 2.1 Mathematical Target
Directly advances `v0.1.0` Claim Boundary #6 by formalizing Winskel (1986) **Prime Event Structures** and replacing the global total order `ℕ` of `M2`/`M3` with a **1-bounded-skew (barrier-synchronized) concurrent causal partial order** `spiralEventNet` admitting genuine concurrent events and asynchronous half-beat diamonds, together with an explicit conflict-branching structure `branchingEventNet` and an exact injective semantic bridge into `M0` (`Hyperset`), `M2` (`HMLFormula`, `indraSpiral`), and `M3` (`MarkedGraph.sever`, `WFPart`).

### 2.2 Exact Definitions
- **`PrimeEventStructure (E : Type u)`** (Winskel 1986):
  - `le : E → E → Prop` (`le_refl`, `le_trans`, `le_antisymm`)
  - `conflict : E → E → Prop` (`conflict_irrefl`, `conflict_symm`)
  - `finite_causes : ∀ e : E, {d : E | le d e}.Finite`
  - `conflict_hereditary : ∀ e₁ e₂ e₃, conflict e₁ e₂ → le e₂ e₃ → conflict e₁ e₃`
- `Concurrent ES e₁ e₂ : Prop := ¬ ES.le e₁ e₂ ∧ ¬ ES.le e₂ e₁ ∧ ¬ ES.conflict e₁ e₂`
- `IsConfig ES (C : Set E) : Prop := (∀ e ∈ C, ∀ d, ES.le d e → d ∈ C) ∧ (∀ e₁ ∈ C, ∀ e₂ ∈ C, ¬ ES.conflict e₁ e₂)`
- `FinConfig ES : Type u := {C : Set E // IsConfig ES C ∧ C.Finite}`
- `principalCause ES (e : E) : Set E := {d : E | ES.le d e}`
- `ConfigStep ES (C C' : FinConfig ES) (e : E) : Prop := e ∉ C.1 ∧ C'.1 = insert e C.1`
- `Enabled ES (C : FinConfig ES) (e : E) : Prop := e ∉ C.1 ∧ (∀ d, ES.le d e → d ≠ e → d ∈ C.1) ∧ (∀ c ∈ C.1, ¬ ES.conflict c e)`

### 2.3 Concrete Concurrent Spiral & Conflict-Branching Event Structures
1. **`spiralEventNet : PrimeEventStructure (Bool × ℕ)`**:
   - `le (b₁, k) (b₂, n) := (b₁ = b₂ ∧ k ≤ n) ∨ (b₁ ≠ b₂ ∧ k < n)`
   - `conflict _ _ := False`
   - `spiralEventNet_concurrent : ∀ n, Concurrent spiralEventNet (false, n) (true, n)`
   - Named configurations: `emptyConfig`, `balancedConfig n := {(false, k) | k ≤ n} ∪ {(true, k) | k ≤ n}`, `agentAheadConfig n := {(false, k) | k ≤ n} ∪ {(true, k) | k < n}`, `macroAheadConfig n := {(false, k) | k < n} ∪ {(true, k) | k ≤ n}`.
   - **Exact Classification of `FinConfig spiralEventNet`**: Every finite configuration of `spiralEventNet` is uniquely one of `emptyConfig`, `balancedConfig n`, `agentAheadConfig n`, or `macroAheadConfig n`!
   - **Concurrency Diamond (`spiralEventNet_concurrency_diamond`)**: From `emptyConfig` (at `n = 0`) and `balancedConfig n` (for `n + 1`), both `(false, m)` and `(true, m)` are simultaneously enabled, yielding two distinct asynchronous half-beat configurations that reconverge at `balancedConfig m`.
2. **`branchingEventNet : PrimeEventStructure (Option (Bool × ℕ))`** (Pinned Exact Construction):
   - `le`:
     - `le (some e₁) (some e₂) := spiralEventNet.le e₁ e₂`
     - `le (some (_, k)) none := k = 0`
     - `le none none := True`
     - `le none (some _) := False`
   - `conflict`:
     - `conflict none (some (_, k)) := 1 ≤ k`
     - `conflict (some (_, k)) none := 1 ≤ k`
     - `conflict _ _ := False` otherwise.
   - Verified partial order, finite causes (`↓none = {some (false, 0), some (true, 0), none}`), irreflexive/symmetric hereditary conflict.
   - **Maximal `IsConfig` Divergence (`branchingEventNet_maximal_configs`)**:
     - `C_spiral := Set.range some` and `C_stop := {some (false, 0), some (true, 0), none}` both satisfy `IsConfig branchingEventNet`, share the common initial past `{some (false, 0), some (true, 0)}`, are **distinct maximal elements of `{C // IsConfig branchingEventNet C}`** (neither admits any strict `IsConfig` superset), and `C_spiral ∪ C_stop` is **not** a configuration (conflicting at `none # some (false, 1)`).

### 2.4 Uniform Causal-Graph Hyperset Semantics & Literal `M0`/`M2`/`M3` Bridge
Define the **same-track covering relation** inside any `C : FinConfig spiralEventNet`:
```lean
def SameTrackCover (C : FinConfig spiralEventNet) (e' e : Bool × ℕ) : Prop :=
  e' ∈ C.1 ∧ e ∈ C.1 ∧ e'.1 = e.1 ∧ spiralEventNet.le e' e ∧ e' ≠ e ∧
    ¬ ∃ m ∈ C.1, m.1 = e.1 ∧ spiralEventNet.le e' m ∧ e' ≠ m ∧ spiralEventNet.le m e ∧ m ≠ e
```
Define `IsMaxIn (C : FinConfig spiralEventNet) (e : Bool × ℕ) : Prop := e ∈ C.1 ∧ ∀ e' ∈ C.1, spiralEventNet.le e e' → e' = e`.

For ANY `C : FinConfig spiralEventNet` (uniformly including `C = ∅`) and `uA uM : A`, define the `ULift.{u}`-lifted `MarkedGraph.{u} A` `configGraph uA uM C`:
- `Node := ULift.{u} (Option (Bool ⊕ {e : Bool × ℕ // e ∈ C.1}))`:
  - `⟨none⟩`: root set node (`label := none`), with edges to `⟨some (Sum.inr e)⟩` iff `IsMaxIn C e.1` (for `C = ∅`, root has 0 outgoing edges, giving `Hyperset.empty`!).
  - `⟨some (Sum.inl false)⟩`: atom node `label := some uA`; `⟨some (Sum.inl true)⟩`: atom node `label := some uM`.
  - `⟨some (Sum.inr e)⟩`: set node (`label := none`), with outgoing edges to:
    1. Its track atom `⟨some (Sum.inl e.1.1)⟩`,
    2. `⟨some (Sum.inr e')⟩` iff `SameTrackCover C e'.1 e.1`,
    3. `⟨some (Sum.inr e*)⟩` iff `Concurrent spiralEventNet e.1 e*.1`.
- `configHyp uA uM C : Hyperset.{u} A := Hyperset.mk (configGraph uA uM C)`.
- **Literal `M3` Severing Bridge**: Define `concurrentEdges uA uM C : Set ((configGraph uA uM C).Node × (configGraph uA uM C).Node)` to be the set of edges `(⟨some (Sum.inr e₁)⟩, ⟨some (Sum.inr e₂)⟩)` with `Concurrent spiralEventNet e₁.1 e₂.1`, and define:
  `causalGraph uA uM C := (configGraph uA uM C).sever (concurrentEdges uA uM C)`
  using frozen `Indra.MarkedGraph.sever` directly!

### 2.5 Mandatory Theorems (`E2`)
- **General Winskel Event Structure Theorems**:
  - `principalCause_isConfig`, `principalCause_mem_finConfig`
  - `principalCause_complete_join_prime`: for any family `F : ι → FinConfig ES`, `principalCause ES e ⊆ ⋃ i, (F i).1 → ∃ i, principalCause ES e ⊆ (F i).1`
  - `configStep_iff_enabled : (∃ C', ConfigStep ES C C' e) ↔ Enabled ES C e`
  - `conflict_excludes_future_cone : ES.conflict e₁ e₂ → e₁ ∈ C.1 → ∀ e₃, ES.le e₂ e₃ → e₃ ∉ C.1`
- **Concurrent Spiral & Branching Theorems**:
  - `spiralEventNet_concurrent`, `spiralEventNet_not_linear`, `spiralEventNet_finConfig_classification` (exhaustive 4-case classification of `FinConfig spiralEventNet`: `emptyConfig` plus the 3 nonempty families `balancedConfig n`, `agentAheadConfig n`, `macroAheadConfig n`)
  - `spiralEventNet_concurrency_diamond`
  - `branchingEventNet_maximal_configs` (`C_spiral` and `C_stop` maximal in `IsConfig`, incompatible union)
- **Exact `M0` / `M2` / `M3` Semantic Bridge**:
  - `configEvent_recovers_indraSpiral`: for `C = balancedConfig n`, shifting `configGraph uA uM C` to `(false, n)` and `(true, n)` yields **exact equality** with `(Expansion.indraSpiral uA uM n).1` and `.2`!
  - `configHyp_injective`: for `uA ≠ uM`, `Function.Injective (configHyp uA uM)` across ALL `FinConfig spiralEventNet` (cleanly separated into 4 disjoint quadrants by `(◇◇uA, ◇◇uM)` — `(F,F)` empty, `(T,F)` `agentAheadConfig n`, `(F,T)` `macroAheadConfig n`, `(T,T)` `balancedConfig n` — and within each infinite family by exact modal depth `◇(depthFormula uA k)` / `◇(depthFormula uM k)`!).
  - `balanced_configHyp_not_wf : ∀ n, ¬ Hyperset.IsWF (configHyp uA uM (balancedConfig n))`
  - `causalGraph_isWF : ∀ C : FinConfig spiralEventNet, ∀ v, Hyperset.IsWF (Hyperset.mk ((causalGraph uA uM C).shift v))` (proving `concurrentEdges` is a global feedback arc set for `configGraph`'s `MemStep`, landing every vertex in `Hyperset.WFPart.{u} A` via frozen `M3` `global_sever_isWF_iff`!).

### 2.6 Route-2 Upgrade — Winskel (1986) Full Representation Theorem (`PrimeEventStructure ⇔ Coherent Finitary Prime Algebraic Domain`)
- Rename `Indra.Extensions.Enabled` → `PrimeEventStructure.Enabled` (dot-notation, eliminating namespace clash with `PetriNet.Enabled`).
- Define `Config ES := {C : Set E // IsConfig ES C}` (ordered by `⊆`), `PrimeAlgebraicDomain (D : Type u)` (partial order with coherent completeness `sup` on `PairwiseCompat` sets, complete join-primes `IsCompletePrime`, prime algebraicity `x = sup (primesBelow x)`, and finitary finite-causes-below-prime), and `EventStructureIso ES₁ ES₂` (bijection preserving `le` and `conflict` in both directions).
- **Mandatory Representation Theorems**:
  - `configDomain (ES : PrimeEventStructure E) : PrimeAlgebraicDomain (Config ES)`
  - `configDomain_isCompletePrime_iff : (configDomain ES).IsCompletePrime C ↔ ∃ e : E, C.1 = principalCause ES e`
  - `domainToES (D : Type u) [PartialOrder D] (dom : PrimeAlgebraicDomain D) : PrimeEventStructure {p : D // dom.IsCompletePrime p}`
  - **`winskel_domain_representation`**: Order isomorphism `Config (domainToES dom) ≃o D`!
  - **`winskel_eventStructure_representation`**: Event-structure isomorphism `EventStructureIso ES (domainToES (configDomain ES))`!

---

## §3. `E3` · `Indra/Extensions/FiveElementDamping.lean` — Five-Phase Dual-Cycle Topology, L4-Live Coupled Petri Net, Uniform-Drive 3-Regime Lyapunov Stabilization & Conservative Bounded Lens Trichotomy

### 3.1 Mathematical Target
Establishes a complete **4-layer five-phase dynamical hierarchy** connecting `K₅` combinatorics, exact L4-live Petri net concurrency, uniform-drive discrete Lyapunov stabilization, and a dissipative-vs-conservative trichotomy bridging directly into `M3`'s frozen `PutGetLens`.

### 3.2 Exact Definitions & Constructions
1. **Layer 1 — `Fin 5` Generating & Controlling Dual-Cycle Topology**:
   - `genNext (i : Fin 5) : Fin 5 := i + 1`, `ctrlNext (i : Fin 5) : Fin 5 := i + 2`.
   - `fivePhase_hamiltonian_cycles`: both have exact minimal period `5` and transitive orbit covering `Fin 5`.
   - `fivePhase_K5_tournament_decomposition`: for every `i ≠ j : Fin 5`, **exactly one** of `genNext i = j`, `genNext j = i`, `ctrlNext i = j`, `ctrlNext j = i` holds.
2. **Layer 2 — Coupled Dual-Advance Five-Phase Petri Net (`fivePhaseNet`)**:
   - Standard `PetriNet (P T : Type*)` (`pre post : T → P → ℕ`, `Marking P := P → ℕ`, `Enabled`, `fire`, `Reachable`, `Live N m₀ := ∀ m, Reachable N m₀ m → ∀ t, ∃ m', Reachable N m m' ∧ Enabled N m' t`).
   - **Coupled Dual-Advance Net (`fivePhaseNet : PetriNet (Fin 5) (Fin 5)`)**:
     - `pre t p := (if p = t then 1 else 0) + (if p = t + 2 then 1 else 0)`
     - `post t p := (if p = t + 1 then 1 else 0) + (if p = t + 4 then 1 else 0)`
     *(Literally couples both cycles: the token at `t` advances `+1` along `genNext` to `t + 1`, while the controlling token at `t + 2` advances `+2` along `ctrlNext` to `t + 4`!)*
   - **Key Invariant**: Because `(t + 4) + 2 = t + 1 (mod 5)`, firing `t` ALWAYS produces a marking enabling `t + 4`; firing the 5-step sequence `t, t+4, t+3, t+2, t+1` enables every transition in `Fin 5` and returns identically to the starting marking!
   - **Unregulated Generating Net (`unregulatedGenNet`)**: `pre t p := if p = t then 1 else 0`, `post t p := (if p = t then 1 else 0) + (if p = t + 1 then 1 else 0)` (pure positive feedback without conservation).
3. **Layer 3 — Uniform-Drive 3-Regime Coupled Dynamical System (`Fin 5 → ℝ`) & Discrete Lyapunov Stabilization**:
   - `fiveStep (γ α β s : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) : ℝ := γ * x i + α * x (i - 1) - β * x (i - 2) + s`.
   - `totalMass x := ∑ i : Fin 5, x i`, `lyapEnergy x* x := ∑ i : Fin 5, (x i - x* i)^2`, `eqState : Fin 5 → ℝ := fun _ => 1`.
   - **Strictly Identical Drive Parameters `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` Across All 3 Regimes — Varying ONLY `β`**:
     - **Regime 1 — Uncontrolled Generating Runaway (`β = 0`)**:
       `totalMass (T_gen x) = (11/10) * totalMass x + 1/2`. For EVERY `x₀` with `0 ≤ totalMass x₀` (including `x₀ = 0` and `x₀ = eqState`), `totalMass (T_gen^[n] x₀)` diverges strictly to `+∞` (`∀ M, ∃ n, M < totalMass (T_gen^[n] x₀)`).
     - **Regime 2 — Over-Damped Positivity Breakdown (`β = 3/2`)**:
       `totalMass (T_over x) = -(2/5) * totalMass x + 1/2`. For EVERY `x₀` with `5/4 < totalMass x₀` — in particular from `eqState` (`totalMass = 5`) — a single step yields `totalMass (T_over x₀) < 0` and `∃ i, T_over x₀ i < 0` (at `eqState`, `∀ i, T_over eqState i = -3/10 < 0`).
     - **Regime 3 — Balanced Coupled Stabilization (`β = 1/5`)**:
       - `eqState = fun _ => 1` is the **unique** fixed point of `T_bal` (strictly positive in all 5 phases).
       - **Exact Sum-of-Squares Discrete Lyapunov Contraction**:
         `∀ x, lyapEnergy eqState (T_bal x) ≤ (99 / 100) * lyapEnergy eqState x`
         via the verified exact identity `(99/100) V(y) - V(M y) = (1/10) ∑ (y_i - y_{i-1} + y_{i-2})^2 + (1/50) ∑ (y_i + y_{i-2})^2 ≥ 0`.
       - **Global Exponential Convergence**: `∀ x₀ n, lyapEnergy eqState (T_bal^[n] x₀) ≤ (99/100)^n * lyapEnergy eqState x₀` and `Filter.Tendsto (fun n => T_bal^[n] x₀) Filter.atTop (nhds eqState)`.
4. **Layer 4 — Dissipative vs. Conservative Dynamical Trichotomy & Bounded `M3` `PutGetLens` Bridge**:
   - **No-Lens-Obstruction for Dissipative Contractions**: Because `T_bal` has a unique fixed point `eqState`, `T_bal` admits a zero-phase-gap lens fixed point `(eqState, e)` — proving that a **bounded, fixed-point-free `PutGetLens` orbit requires moving from the dissipative contraction regime to the zero-dissipation conservative regime**.
   - **Conservative Dual-Cycle Operator (`coupledAct`)**: Built directly from Layer 1's `(genNext, ctrlNext)` dual shifts on `CoupledPhasePair := (Fin 5 → ℝ) × (Fin 5 → ℝ)`:
     `coupledAct (x, y) := (fun i => y (i - 1), fun i => x (i - 2))`
     with conserved energy `pairEnergy (x, y) := ∑ i, (x i)^2 + ∑ i, (y i)^2`, restricted to the invariant subtype `NonUniformCoupledPair := {p // ¬ ∃ c, p.1 = fun _ => c ∧ p.2 = fun _ => c}`.
   - Prove:
     - `coupledAct_no_fix` on `NonUniformCoupledPair` (using `gcd(3, 5) = 1`),
     - `coupledAct_energy_conserved : ∀ p n, pairEnergy (coupledAct^[n] p) = pairEnergy p`,
     - `coupledAct_period_ten_universal : ∀ p : CoupledPhasePair, coupledAct^[10] p = p`,
     - `coupledAct_exact_minimal_period_ten` on witness `(e₀, 0)` (`∀ k, 0 < k → k < 10 → coupledAct^[k] w ≠ w`),
     - **`fivePhase_dissipative_conservative_lens_trichotomy`**: Packages all 3 dynamical poles explicitly in one unified theorem (for any environment `e : E` and distinct atoms `uA ≠ uM : A`):
       1. **Dissipative pole (`T_bal`)**: has a zero-phase-gap `PutGetLens` fixed point `(eqState, e)` with global Lyapunov contraction `lyapEnergy eqState (T_bal^[n] x₀) ≤ (99/100)^n * lyapEnergy eqState x₀`;
       2. **Conservative bounded pole (`coupledActSub`)**: has **NO** zero-phase-gap `PutGetLens` fixed point (`lens_zero_phase_gap_impossible`), strictly conserves `pairEnergy` forever, and has exact minimal period 10;
       3. **Unbounded `M3` hyperset spiral pole (`finDepthStep`)**: has **NO** zero-phase-gap `PutGetLens` fixed point and strictly no finite cycle (`Dynamics.halfBeatOrbit_no_cycle hne E e`).

### 3.3 Mandatory Theorems (`E3`)
- **Route-2 General Theory Upgrades (with `Fin 5` as canonical instantiation)**:
  - `five_unique_dual_hamiltonian_complete`: for `3 ≤ n`, `n * (n - 1) = 4 * n ↔ n = 5` (and `n * (n - 1) / 2 = 2 * n ↔ n = 5`), proving `n = 5` is the unique order where two edge-disjoint Hamiltonian cycles partition `K_n`!
  - General Murata Petri-net structural theory (renaming `Enabled` → `PetriNet.Enabled`): `IsPInvariant`, `petri_pInvariant_conserved`, `petri_pInvariant_bounded`, `petri_pInvariant_finite_reachability` (`{m | Reachable N m₀ m}.Finite`), and general cyclic-successor L4 liveness `petri_live_iff_of_cyclic_successor`.
  - General discrete Lyapunov vs. `PutGetLens` incompatibility (`lyapunov_unique_fix_and_decay`, `lyapunov_incompatible_with_lens_no_fix`).
  - General `ZMod n` (`[NeZero n]`) circulant mass-balance bifurcation (`circulantStep`, `circulant_mass_step`, `circulant_runaway_of_supercritical`, `circulant_negativity_of_overdamped`) + explicit `fiveStep_beats_l1_triangle_bound` (`|3/5| + |1/2| + |-(1/5)| = 13/10 > 1`, showing `T_bal` contracts via genuine phase cancellation beyond triangle-inequality bounds!).
- **Flagship `Fin 5` Instantiations**:
  - `fivePhase_hamiltonian_cycles`, `fivePhase_K5_tournament_decomposition`
  - `fivePhaseNet_token_conservation`, `fivePhaseNet_bounded`, `fivePhaseNet_finite_reachability`, `fivePhaseNet_cyclic_T_invariant`, `fivePhaseNet_live_iff`, `fivePhaseNet_live_of_all_pos`, `fivePhaseNet_deadlock_single_token`, `fivePhaseNet_deadlock_adjacent`, `unregulatedGenNet_unbounded`
  - `fiveStep_uncontrolled_runaway`, `fiveStep_overdamped_negativity`, `fiveStep_balanced_unique_fix`, `fiveStep_lyapunov_contraction`, `fiveStep_global_exponential_convergence`
  - `coupledAct_no_fix`, `coupledAct_energy_conserved`, `coupledAct_period_ten_universal`, `coupledAct_exact_minimal_period_ten`, `fivePhase_dissipative_conservative_lens_trichotomy`

---

## §4. `E4` · `Indra/Extensions.lean` & `Indra/AuditExtensions.lean`

- `Indra/Extensions.lean`: Quiet public additive root importing `FullBoffaModel`, `PrimeEventNet`, and `FiveElementDamping` (excluding `AuditExtensions`).
- `Indra/AuditExtensions.lean`: Standalone `#print axioms` verification for all public flagship theorems across `E1`–`E3`.

---

## §5. Claim Boundaries (Mandatory Public Disclosures)

1. **Standard Classical Axioms**: Strictly `{propext, Classical.choice, Quot.sound}`; zero custom axioms, zero large cardinals, zero `sorry` — not claimed choice-free.
2. **Aczel `ZFC⁻` & Higher-Order Schemata**: Inherits `v0.1.0` conventions (`ZFC⁻ = ZFC \ {Foundation}`, Mathlib higher-order Separation/Replacement).
3. **`FullBoffaModel` (`BAFA`) Formulation & `Small.{u}` Bound**: `SatisfiesBAFA` uses Boffa's superuniversality formulation over `Type u`-small extensional graphs; `properClass_quineAtoms_of_bafa` explicitly requires `∀ u, Small.{u} {x // E x u}` (since `SatisfiesBAFA.{u}` alone does not preclude larger-cardinality models in `Type (u + 1)`).
4. **Concurrent Causal Spiral Scope (`E2`)**: `spiralEventNet` replaces the global total order `ℕ` with a 1-bounded-skew (barrier-synchronized) concurrent partial order (`Concurrent (false, n) (true, n)`), using `Bool × ℕ` as event identifiers; `configGraph` uses `SameTrackCover` (track-partitioned immediate predecessor) alongside `Concurrent` and track atoms to recover `M2`'s `indraSpiral` exactly.
5. **Five-Phase Dynamics Scope (`E3`)**: Layer 3 proves 3-regime bifurcation for the exact uniform-drive affine family `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` as `β` varies across `{0, 1/5, 3/2}`; Layer 4 explicitly separates the dissipative contraction (`T_bal`, unique fixed point) from the zero-dissipation conservative dual-cycle shift (`coupledAct`, period 10, fixed-point-free on `NonUniformCoupledPair`) that satisfies `M3`'s `lens_zero_phase_gap_impossible`.

---

## §6. Builder Implementation Notes (Verified Mathlib `v4.37.0` APIs & Guards)

1. **Module & Linter Header (All `v0.2.0` Files)**:
   - Use Lean `v4.37.0` `module` header + `public import ...` + `@[expose] public section` matching frozen `Indra/**`.
   - Respect `lakefile.toml` options (`relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`), `0` warnings, `100%` UTF-8 LF, per-file ≤ 200k heartbeats. **Never modify any frozen `v0.1.0` file.**
2. **`E1` (`Indra/Extensions/FullBoffaModel.lean`) Verified APIs & Guards**:
   - **ZFC & Von Neumann**: `ZFSet.small_coe`, `ZFSet.iUnion`, `ZFSet.mem_iUnion`, `ZFSet.range`, `ZFSet.pair`, `ZFSet.pair_inj`, `ZFSet.rank_lt_of_mem`, `ZFSet.mem_vonNeumann`, `ZFSet.rank_vonNeumann`, `ZFSet.vonNeumann_injective`.
   - **Ordinals & Well-Orders**: `Ordinal.small_Iio`, `Ordinal.le_iSup`, `Ordinal.lt_iSup_add_one`, `Ordinal.typein`, `Ordinal.typein_injective`, `WellFounded.rank`, `WellFounded.rank_lt_of_rel`, `Function.Injective.isWellOrder`, `Prod.Lex` `IsWellOrder` instance.
   - **Empty-Index Guard (`compatUnionWithBase`)**: Define `compatUnionWithBase p₀ f := compatUnion (Option.elim' p₀ f)` over `Option ι` for BOTH Step A (`p_<v`, `p_A`) and `sweepChain` so empty index sets (`V_0 = ∅`, empty `W`, minimal `v ∈ W`) preserve `p₀` rather than returning `emptyPartialBij`.
   - **General Bijection Powerset Guard (`permModel_zfcMinus`)**: Use `e.symm (ZFSet.range fun w : (e x).powerset => e.symm w.val)` (must be `e.symm w.val`, not `e w.val`, since `e` need not be involutive).
   - **Universe Separation Guard**: `relXwf (w v : {v : ↥X // v ∈ X_wf}) := v.1 ∉ T ∧ decR v.1 w.1` gives `WellFounded.rank relXwf : ... → Ordinal.{u + 1}` for Step A's `WellFounded.fix`; in Step B use `Ordinal.typein WellOrderingRel (equivShrink X_ill v) : Ordinal.{u}` so `λ + ordIdx v : Ordinal.{u}` feeds `ZFSet.vonNeumann`.
3. **`E2` (`Indra/Extensions/PrimeEventNet.lean`) Verified APIs & Guards**:
   - **`Finite` Node Instance**: Derive `haveI : Finite {e : Bool × ℕ // e ∈ C.1} := C.2.2.to_subtype` before invoking frozen `Dynamics.global_sever_isWF_iff`.
   - **`causalGraph_isWF` Rank**: Assign `WithTop ℕ` rank (`atom ↦ 0`, `event (_, k) ↦ k + 1`, `root ↦ ⊤`), which strictly decreases along every remaining `MemStep` of `(configGraph uA uM C).sever (concurrentEdges uA uM C)` and directly yields `IsFeedbackArcSet`.
   - **`indraSpiral` Recovery**: Reuse the `Hyperset.solution_unique` induction pattern over `k ≤ n` from frozen `Indra/Dynamics/SeveringWF.lean`.
4. **`E3` (`Indra/Extensions/FiveElementDamping.lean`) Verified APIs & Guards**:
   - **Lyapunov SOS Proof**: Expand `Fin 5` sums with `Fin.sum_univ_five` and close the exact algebraic identity directly with `ring` (fast, zero `nlinarith` heartbeat pressure).
   - **`Filter.Tendsto` Proof**: `rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop]` combined with `(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (lyapEnergy eqState x₀)` to bound `|x_i - 1|^2 ≤ lyapEnergy < ε^2` without needing `Real.sqrt`.
   - **Universe Polymorphism on Trichotomy**: Quantify `{A : Type u} {uA uM : A} (hne : uA ≠ uM) {E : Type v} (e : E)` so frozen `Dynamics.halfBeatOrbit_no_cycle hne E e` plugs in directly with zero universe specialization.
5. **Local & CI Verification Commands**:
   - `lake build Indra`
   - `lake build Indra.Extensions`
   - `lake env lean Indra/Audit.lean`
   - `lake env lean Indra/AuditExtensions.lean`
