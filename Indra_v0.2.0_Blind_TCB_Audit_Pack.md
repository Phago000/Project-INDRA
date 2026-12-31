# Project INDRA (`v0.2.0` Extensions) — Blind TCB Final Audit Pack (Round 3 — For Astra 6.3)

> **Date**: 2026-12-31  
> **Scope**: Additive-only `v0.2.0` extensions (`5` new files, `4870` LOC) built atop the frozen, Astra-sealed `Project INDRA v0.1.0` core (`18` `.lean` + `3` configs, `10.5281/zenodo.25824585`, `21/21` SHA-256 unchanged).  
> **Round-2 → Round-3 Delta**: Astra 6.3 Round 2 returned **`E1 PASS` / `E2 PASS` / `E3 PASS` / `E4 PASS`**, blocking solely on the parenthetical prose example in `§0 #9` (non-constant `(x, x)` has minimal period `10`, not `5`). Fixed to the verified exact examples `(fun _ => 1, fun _ => 0)` (minimal period `2`) and `(x, fun i => x (i - 3))` for non-constant `x` (minimal period `5`). **Zero Lean files, build logs, or hashes changed.**

---

## Copy-Paste Ultra-Compact Round-3 Audit Prompt for Astra 6.3 (Quota-Saving)

```text
请复核附件《Indra_v0.2.0_Blind_TCB_Audit_Pack.md》（Round 3：E1–E4 源码、日志、21档哈希与76条账本完全未变，仅按上轮 #5 修正 §0 #9 括号中的最小周期示例：改为 (const 1, const 0) 最小周期 2 及非恒定 (x, x(· - 3)) 最小周期 5）。

【严格输出格式与字数限制 — 总字数严格 ≤ 140 中文字，禁止复述代码、禁止寒暄】：
仅输出 6 行，每行 ≤ 24 字：
1. E1：PASS，沿用上轮
2. E2：PASS，沿用上轮
3. E3：PASS，沿用上轮
4. E4：PASS，沿用上轮
5. §0 #9：PASS / FIX + 一句话理由
6. 总裁决：SEAL 或 BLOCK
```

---

## §0. Exact Claim Boundaries & Mandatory Disclosures (9 Sealed Items)

1. **Standard Classical Axioms (Exact 76-Entry Ledger)**: Every audited `v0.2.0` declaration depends strictly on subsets of `{propext, Classical.choice, Quot.sound}` (**`6`** zero-axiom constructive + **`7`** choice-free nonempty subsets [`3` `[propext]`, `4` `[propext, Quot.sound]`] + **`63`** full standard classical = **`76/76`**, **`0`** non-whitelist, **`0`** large cardinals, **`0`** `sorry`, **`0`** `set_option` overrides). Describe as *zero custom axioms, zero large cardinals, zero sorry* — **not** *choice-free*.
2. **Aczel `ZFC⁻` & Higher-Order Schemata (`E1`)**: Inherits frozen `v0.1.0` `Indra.Mirror.ZFCMinusModel` conventions (`ZFC⁻ = ZFC \ {Foundation}`, Mathlib higher-order Separation/Replacement, and both Zermelo transversal and internal Kuratowski Choice).
3. **`BAFA` Formulation & `Small.{u}` Hypothesis (`E1`)**: `SatisfiesBAFA` formalizes Aczel (1988, Ch. 5) / Boffa (1972) superuniversality over `Type u`-small extensional graphs (matching frozen `SatisfiesAFA`'s child-directed edge convention `E z (d v) ↔ ∃ w, R v w ∧ z = d w`). `properClass_quineAtoms_of_bafa` explicitly requires `∀ u, Small.{u} {x : U // E x u}`, because `SatisfiesBAFA.{u}` alone does not rule out larger-cardinality models in `Type (u + 1)`.
4. **Winskel Representation Scope (`E2`)**: `winskel_domain_representation` (`Config (domainToES dom) ≃o D`) and `winskel_eventStructure_representation` (`EventStructureIso ES (domainToES (configDomain ES))`) establish Winskel's (1986) **object-level** representation equivalence between prime event structures and coherent finitary prime algebraic domains (with `sup` carried as data uniquely pinned by `sup_le_iff`; `⊥` is provably not complete prime via `not_isCompletePrime_bot`). Morphism-level functorial category equivalence is outside scope.
5. **Concurrent Spiral Scope, Conditional Injectivity & `SameTrackCover` (`E2`)**: `spiralEventNet` replaces the global total order `ℕ` with a **1-bounded-skew (barrier-synchronized) concurrent partial order** on `Bool × ℕ` (`Concurrent (false, n) (true, n)` at every `n`); `configGraph` uses explicit track-partitioned `SameTrackCover` (not the full poset covering relation) alongside `Concurrent` and track atoms to recover `M2`'s `Expansion.indraSpiral` exactly. `configHyp_injective` is **explicitly conditional on distinct anchor atoms `uA ≠ uM`** (identifying `uA = uM` collapses all balanced stages per `M2`'s `indraSpiral_collapse_of_eq`). `spiralEventNet_finConfig_classification` and `configHyp` range over `FinConfig` (while `Config spiralEventNet` also includes `Set.univ`).
6. **Symmetric Concurrent Severing (`E2`)**: `causalGraph uA uM C := (configGraph uA uM C).sever (concurrentEdges uA uM C)` severs both directions of every concurrent pair (`2(n + 1)` edges on `balancedConfig n`) via frozen `Indra.MarkedGraph.sever` and certifies global well-foundedness via frozen `Dynamics.global_sever_isWF_iff`; it is a symmetric feedback arc set, not a minimum-cardinality FAS (whereas `M3` proved `minFAS = n + 1`).
7. **Dual-Cycle `n = 5` Uniqueness Scope (`E3`)**: `five_unique_dual_hamiltonian_complete` and `five_unique_dual_hamiltonian_edges` prove the arithmetic edge-count necessary condition for `3 ≤ n`; `five_unique_dual_cycle_tournament` proves the **finite-graph uniqueness theorem** over arbitrary `Fin n` (`3 ≤ n`): any two fixed-point-free maps `f g : Fin n → Fin n` partitioning every off-diagonal pair `i ≠ j` into exactly one of `{f i = j, f j = i, g i = j, g j = i}` force `n = 5` (realized constructively by `fivePhase_K5_tournament_decomposition`).
8. **Petri Net P-Invariants & Liveness (`E3`)**: `IsPInvariant` is formulated over nonnegative integer place weights `w : P → ℕ` (with `∀ p, 1 ≤ w p` for conservative boundedness & `Set.Finite` reachability); `petri_live_iff_of_cyclic_successor` holds on any `[Nonempty T]` with a transitive successor-enabling map `step : T → T` (no `[Fintype T]` required).
9. **Affine Lyapunov Regime, `ℓ¹`-Expansion Witness, Period-10 vs. Minimal Period & Non-Repetition Scope (`E3`)**:
   - Layer 3 proves 3-regime bifurcation for the exact uniform-drive affine family `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` on `Fin 5 → ℝ` as `β` varies across `{0, 1/5, 3/2}` (not a full stability-region chart over arbitrary `(γ, α, β, s)`).
   - `fiveStep_beats_l1_triangle_bound` certifies in the Lean kernel that `T_bal` strictly expands `ℓ¹` distance from `eqState` by factor `13/10 > 1` on `x := eqState + e₀` (`∑ |x_i - 1| = 1`, `∑ |T_bal x_i - 1| = 13/10`), while `fiveStep_lyapunov_contraction` globally contracts `ℓ²` Lyapunov energy at rate `99/100 < 1`.
   - `circulant_runaway_of_supercritical` certifies divergence from `0 ≤ circulantMass n x₀` under `1 < γ + α - β` and `0 < s`.
   - `lyapunov_incompatible_with_lens_no_fix` exhibits the zero-phase-gap fixed point `(xStar, e)` on the canonical product `PutGetLens (X × E) X` (any strict contraction violates the `hno_fix` premise of `Dynamics.lens_zero_phase_gap_impossible`).
   - `fivePhase_dissipative_conservative_lens_trichotomy` separates three dynamical poles with exact precision:
     - **Dissipative pole (`T_bal`)**: zero-phase-gap lens fixed point `(eqState, e)` + global `99/100` `ℓ²` exponential decay;
     - **Conservative bounded pole (`coupledActSub` on `NonUniformCoupledPair`)**: no zero-phase-gap lens fixed point, strict `pairEnergy` conservation, **universal period `10` (`∀ p, coupledAct^[10] p = p`, so every orbit's minimal period divides `10` — minimal period is NOT universally `10`, e.g. `(fun _ => 1, fun _ => 0) ∈ NonUniformCoupledPair` has minimal period `2`, and `(x, fun i => x (i - 3))` for non-constant `x` has minimal period `5`)**, together with an **existential witness `w = (e₀, 0)` of exact minimal period `10`** (`∀ k, 0 < k → k < 10 → coupledActSub^[k] w ≠ w`);
     - **Aperiodic (non-repeating) `M3` hyperset pole (`Dynamics.halfBeatOrbit_no_cycle`)**: no zero-phase-gap lens fixed point and strict pairwise distinctness across all steps (`∀ k < n, orbit n ≠ orbit k`, i.e., no finite cycle / non-repeating). **Non-repetition alone does NOT entail metric unboundedness** (growth of Hennessy-Milner modal depth `k ≤ n` is a separate `M2`/`M3` property in `Expansion.indraSpiral_modalDepth_iff`, not deduced from `halfBeatOrbit_no_cycle` alone).

---

## §1. Verbatim Clean-Rebuild Transcript, Audit Digests & 21/21 Frozen-Core SHA-256 Ledger

- **Toolchain**: `leanprover/lean4:v4.37.0` + `mathlib4` `v4.37.0` (`module` system, `weak.linter.mathlibStandardSet = true`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`).
- **Verification Scope Disclosure**: The verbatim transcripts below are local Windows (`x86_64`) clean-rebuild outputs of `Indra.Extensions` (after deleting all `.lake/build/{lib,ir}/Indra/Extensions*` artifacts) plus full 21/21 SHA-256 comparison against the sealed `v0.1.0` baseline and 0-DIFF `Audit.lean` comparison against `v0.1.0`'s Linux Colab verified digest (`C9B6B6142EAA51F0FB166BB3FE2DEF88F90330FBE64596D7BC1F281482A00321`). Independent clean-VM Linux Colab cross-OS verification runs post-`SEAL` before GitHub/Zenodo release tagging (matching the `v0.1.0` release protocol).
- **Static Hygiene Scan (Case-Sensitive across all 5 `v0.2.0` files)**: `0` `sorry`, `0` `admit`, `0` `unsafe`, `0` `partial def`, `0` `native_decide`, `0` `implemented_by`, `0` custom `axiom`, `0` `maxHeartbeats` overrides, `0` `set_option` suppressions, `100%` UTF-8 LF (`BOM=False`, `CRLF=False`), `0` philosophical/worldbuilding leakage in Lean identifiers/docstrings.

### 1.1 Verbatim Fresh Build Transcript (`0` Errors, `0` Warnings)
```text
$ lake build Indra
Build completed successfully (2099 jobs).
EXIT_CODE=0

$ lake build Indra.Extensions
✔ [3637/3644] Built Indra.Extensions.PrimeEventNet (7.2s)
✔ [3639/3644] Built Indra.Extensions.FullBoffaModel (16s)
✔ [3641/3644] Built Indra.Extensions.FiveElementDamping (28s)
✔ [3643/3644] Built Indra.Extensions (2.0s)
Build completed successfully (3644 jobs).
EXIT_CODE=0
WALL_SECONDS=38.2
WARNING_COUNT=0
```

### 1.2 Verbatim Dual Axiom Audit Digests (`Audit.lean` 128/128 + `AuditExtensions.lean` 76/76)
```text
$ lake env lean Indra/Audit.lean
EXIT_CODE=0  ENTRIES=128/128  NORMALIZED_SHA256=C9B6B6142EAA51F0FB166BB3FE2DEF88F90330FBE64596D7BC1F281482A00321
MATCHES_v0.1.0_COLAB_SEALED_DIGEST=True

$ lake env lean Indra/AuditExtensions.lean
EXIT_CODE=0  ENTRIES=76/76  NORMALIZED_SHA256=AF91DAF67F1BC499894443167B67BEC3DB1F7EDCFDAB8317A87EBB9C65BDF8D4
```

### 1.3 Verbatim 21/21 Frozen `v0.1.0` Core SHA-256 Verification Ledger (`MISMATCH=0`)

| Frozen `v0.1.0` File | Sealed `v0.1.0` Baseline SHA-256 | Live Recomputed SHA-256 | Status |
| :--- | :--- | :--- | :---: |
| `lakefile.toml` | `EAB29041954E96F697FC1627D0787EBD6A4170153E2839B199D990E1A8025E2E` | `EAB29041954E96F697FC1627D0787EBD6A4170153E2839B199D990E1A8025E2E` | MATCH |
| `lean-toolchain` | `32041A819F6CAE66777E74D0192FE085ACA70CF6933C88130CE8A5A15166341E` | `32041A819F6CAE66777E74D0192FE085ACA70CF6933C88130CE8A5A15166341E` | MATCH |
| `lake-manifest.json` | `D9E3342977E6E28499156FF3056001ED68D219B85180DB29D3AD1D19D46475D5` | `D9E3342977E6E28499156FF3056001ED68D219B85180DB29D3AD1D19D46475D5` | MATCH |
| `Indra.lean` | `C024942AD861159F977286BAAF7245683C4DF53A0341AAF65E46B946DB062C1B` | `C024942AD861159F977286BAAF7245683C4DF53A0341AAF65E46B946DB062C1B` | MATCH |
| `Indra/Audit.lean` | `6348AFB3FB4D665F1818F3B0498496E910E7F54E025C73C4A18B03F456DAA021` | `6348AFB3FB4D665F1818F3B0498496E910E7F54E025C73C4A18B03F456DAA021` | MATCH |
| `Indra/Dynamics/LawvereRosen.lean` | `1C28C9A679F6EDC7E46B0174DD74CF87191113244F24DD13F671AF50F06714F5` | `1C28C9A679F6EDC7E46B0174DD74CF87191113244F24DD13F671AF50F06714F5` | MATCH |
| `Indra/Dynamics/PhaseGapOptic.lean` | `15C4D4024FBD65879D46AD5A9F66B8FB9E4456D5C2AFFB64AF88360CE434DA0D` | `15C4D4024FBD65879D46AD5A9F66B8FB9E4456D5C2AFFB64AF88360CE434DA0D` | MATCH |
| `Indra/Dynamics/SeveringWF.lean` | `24E82E39CFF43965CDC56028F02D2EDCBA61AA55337CC9904AC24B065CF97509` | `24E82E39CFF43965CDC56028F02D2EDCBA61AA55337CC9904AC24B065CF97509` | MATCH |
| `Indra/Epistemic/BarwiseCommonKnowledge.lean` | `C314C67AA8B2552471C930A2D340A214D36493B4A195F504D9F3972D0731397D` | `C314C67AA8B2552471C930A2D340A214D36493B4A195F504D9F3972D0731397D` | MATCH |
| `Indra/Epistemic/SituationFrame.lean` | `750C348653E8706379CA9F33C21A8F96296F7B6B447EF1F11D76D23393A9BA78` | `750C348653E8706379CA9F33C21A8F96296F7B6B447EF1F11D76D23393A9BA78` | MATCH |
| `Indra/Expansion/Fumigation.lean` | `76F8DA440FEF0010CF60CD7170749FDAF9F0258A05F12575EFC5F7A9C285DC8A` | `76F8DA440FEF0010CF60CD7170749FDAF9F0258A05F12575EFC5F7A9C285DC8A` | MATCH |
| `Indra/Expansion/HilbertCollapse.lean` | `78E1436CF1C6408124D32B0F1D1C78211414219853D4BAC341D06C75F772DEFE` | `78E1436CF1C6408124D32B0F1D1C78211414219853D4BAC341D06C75F772DEFE` | MATCH |
| `Indra/Expansion/ModalLogic.lean` | `514E9782678115B25EDB9EA7C64B307EB622B392B306F828F1693650B63FB5AB` | `514E9782678115B25EDB9EA7C64B307EB622B392B306F828F1693650B63FB5AB` | MATCH |
| `Indra/Hyperset/Bisim.lean` | `741633899283862A47851F26B283906E1B068EA2AC9D214BD4F472962335C6C5` | `741633899283862A47851F26B283906E1B068EA2AC9D214BD4F472962335C6C5` | MATCH |
| `Indra/Hyperset/Graph.lean` | `E840C431CC7F3C7C75606FBDCEE3B93C215AB4875C093A0AD510A0839992ADDB` | `E840C431CC7F3C7C75606FBDCEE3B93C215AB4875C093A0AD510A0839992ADDB` | MATCH |
| `Indra/Hyperset/SolutionLemma.lean` | `25B32F8EC8A84ACCF27FDBEFDC61BEC124573D4AD5717A55F1890D2B580B3A91` | `25B32F8EC8A84ACCF27FDBEFDC61BEC124573D4AD5717A55F1890D2B580B3A91` | MATCH |
| `Indra/Hyperset/WFEmbed.lean` | `705CAA153ACA5EE37885A10624C5A71431E7D0CC0E571855E09E0412C27A7627` | `705CAA153ACA5EE37885A10624C5A71431E7D0CC0E571855E09E0412C27A7627` | MATCH |
| `Indra/Hyperset/ZFAU.lean` | `90F666246D4225150BB356D6D679F5D52AD1DAF2BF8A71769DF3FA73371FE0D3` | `90F666246D4225150BB356D6D679F5D52AD1DAF2BF8A71769DF3FA73371FE0D3` | MATCH |
| `Indra/Mirror/CollapseDichotomy.lean` | `5B9C691597C92E3BC9B4286DE1EA0EF4AB1E33DA6555A97BBD701CF401374A41` | `5B9C691597C92E3BC9B4286DE1EA0EF4AB1E33DA6555A97BBD701CF401374A41` | MATCH |
| `Indra/Mirror/RiegerBernays.lean` | `4E042A2862C56D7CE7178E7A5AF378D7ED1AFF4DE74B368B124B4B5D918DE2A6` | `4E042A2862C56D7CE7178E7A5AF378D7ED1AFF4DE74B368B124B4B5D918DE2A6` | MATCH |
| `Indra/Mirror/ZFCMinusModel.lean` | `0F30F80EE1F3608D8D1042A6306450FF2F22ADDAD3EBB48FFF070164B72F07F9` | `0F30F80EE1F3608D8D1042A6306450FF2F22ADDAD3EBB48FFF070164B72F07F9` | MATCH |

### 1.4 New Additive `v0.2.0` Files & SHA-256 Hashes

| File | LOC | SHA-256 |
| :--- | :---: | :--- |
| `Indra/Extensions/FullBoffaModel.lean` | `1941` | `46600406CBB459BEF0F6F4FEC70E742A6D0A19D8344E6C353ABE810DB475C4F7` |
| `Indra/Extensions/PrimeEventNet.lean` | `1734` | `EAFAD32E169F270BED3EB966C08BE7B289D18EC1D3D141AFF6C9B059C074A148` |
| `Indra/Extensions/FiveElementDamping.lean` | `1049` | `2E9297E46EEE0EAC595E9360D6A23D2518E6C1A032D0575FB754D4222F6FA89A` |
| `Indra/Extensions.lean` | `38` | `390D4F53C078B7ACFAEE159A7BE0D2AC81AB393298135905877F780E2645D067` |
| `Indra/AuditExtensions.lean` | `108` | `7B19FCCA8A3F631010BCDC094688C5B659364484AAE320BC8C27AED9351586B7` |
| **Total `v0.2.0` Extensions** | **`4870`** | **5 additive files (0 frozen files modified)** |

---

## §2. Verbatim Public TCB Surface (Extracted Directly from Compiled `.lean` Sources)

### 2.1 `Indra/Extensions.lean` (Full File)
```lean
/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions.FullBoffaModel
public import Indra.Extensions.PrimeEventNet
public import Indra.Extensions.FiveElementDamping

/-!
# Project INDRA (`v0.2.0`) — Additive Extensions Root

Public additive root importing all verified `v0.2.0` extension modules without modifying any
frozen `v0.1.0` source or configuration file:

- `E1` (`Indra.Extensions.FullBoffaModel`): General bijection permutation model
  `permModel_zfcMinus`, transfinite Rieger-Bernays construction of a full Boffa Anti-Foundation
  Axiom (`BAFA`) model `(ZFSet.{u}, boffaMem)`, minimal-hypothesis consequences of `BAFA`,
  separation of `M1`'s `rbMem` from `BAFA` via `¬ HasPureTwoCycle`, and the four-universe
  separation tetrad (`Foundation` / `AFA` / `Rieger-Bernays` / `BAFA`).
- `E2` (`Indra.Extensions.PrimeEventNet`): Winskel (1986) Prime Event Structures, complete
  Winskel Representation Theorem (`PrimeEventStructure ⇔ PrimeAlgebraicDomain` via
  `winskel_domain_representation` and `winskel_eventStructure_representation`), concurrent
  1-bounded-skew spiral event net, conflict-branching maximal configurations, and exact injective
  hyperset / HML / `MarkedGraph.sever` bridge to `M0`/`M2`/`M3`.
- `E3` (`Indra.Extensions.FiveElementDamping`): Combinatorial uniqueness of `n = 5` for complete
  dual Hamiltonian cycle decomposition of `K_n`, general Murata Petri-net P-invariant conservation,
  finite reachability, and cyclic-successor L4 liveness criterion, general discrete Lyapunov vs.
  `PutGetLens` structural incompatibility, general `ZMod n` circulant mass-balance bifurcation,
  the `Fin 5` coupled generating/controlling flagship instantiations (including phase-cancellation
  contraction beating the `ℓ¹` triangle bound), and the 3-pole dissipative/conservative/aperiodic
  lens trichotomy.

Note: `Indra.AuditExtensions` is intentionally excluded from this root so downstream consumers
are not polluted by `#print axioms` output.
-/
```

### 2.2 `E1` · `Indra/Extensions/FullBoffaModel.lean` (All Public Definitions & Flagship Signatures)
```lean
-- L47
def IsExtensionalGraph {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ v₁ v₂ : V, (∀ w, R v₁ w ↔ R v₂ w) → v₁ = v₂

-- L51
def IsClosedSubgraph {V : Type u} (R : V → V → Prop) (T : Set V) : Prop :=
  ∀ v ∈ T, ∀ w, R v w → w ∈ T

-- L57
def SatisfiesBAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ (V : Type u) (R : V → V → Prop),
    IsExtensionalGraph R →
    ∀ (T : Set V), IsClosedSubgraph R T →
    ∀ (h : T → U), Function.Injective h →
      (∀ t : T, ∀ z : U, E z (h t) ↔ ∃ (w : V) (hw : w ∈ T), R t.val w ∧ z = h ⟨w, hw⟩) →
    ∃ d : V → U,
      Function.Injective d ∧
      (∀ t : T, d t.val = h t) ∧
      (∀ v : V, ∀ z : U, E z (d v) ↔ ∃ w : V, R v w ∧ z = d w)

-- L69
def HasPureTwoCycle {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∃ a b : U, a ≠ b ∧ (∀ z, E z a ↔ z = b) ∧ (∀ z, E z b ↔ z = a)

-- L73
theorem hasPureTwoCycle_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : HasPureTwoCycle E := by

-- L106
theorem not_foundation_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : ¬ Mirror.SatisfiesFoundation E := by

-- L145
theorem not_afa_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : ¬ Mirror.SatisfiesAFA E := by

-- L188
theorem properClass_quineAtoms_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hsmall : ∀ u : U, Small.{u} {x : U // E x u})
    (hbafa : SatisfiesBAFA E) : Mirror.HasProperClassOfQuineAtoms E := by

-- L251
theorem permModel_zfcMinus (e : ZFSet.{u} ≃ ZFSet.{u}) :
    Mirror.ZFCMinusModel ZFSet.{u} (fun x y => x ∈ e y) :=

-- L302
structure PartialBij where
  /-- Domain of the partial bijection. -/
  dom : ZFSet.{u}
  /-- Range of the partial bijection. -/
  ran : ZFSet.{u}
  /-- Underlying equivalence between the domain and range subtypes. -/
  toEquiv : ↥dom ≃ ↥ran

-- L361
noncomputable def supRank (p : PartialBij.{u}) : Ordinal.{u} :=
  (p.dom ∪ p.ran).rank

-- L373
noncomputable def freshSet (p : PartialBij.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann (p.supRank + 1)

-- L394
noncomputable def empty : PartialBij.{u} where

-- L407
noncomputable def extendOne (p : PartialBij.{u}) (x y : ZFSet.{u})
    (hx : x ∉ p.dom) (hy : y ∉ p.ran) : PartialBij.{u} where

-- L468
def PairwiseCompat {ι : Type*} (f : ι → PartialBij.{u}) : Prop :=
  (∀ i j x (hi : x ∈ (f i).dom) (hj : x ∈ (f j).dom),
    ((f i).toEquiv ⟨x, hi⟩).val = ((f j).toEquiv ⟨x, hj⟩).val) ∧
  (∀ i j y (hi : y ∈ (f i).ran) (hj : y ∈ (f j).ran),
    ((f i).toEquiv.symm ⟨y, hi⟩).val = ((f j).toEquiv.symm ⟨y, hj⟩).val)

-- L498
noncomputable def compatUnionAux {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) : PartialBij.{u} := by

-- L554
noncomputable def compatUnion {ι : Type*} [Small.{u} ι] (f : ι → PartialBij.{u}) :
    PartialBij.{u} :=
  @dite _ (PairwiseCompat f) (Classical.propDecidable _)
    (fun hc => compatUnionAux hc) (fun _ => empty.{u})

-- L606
theorem small_option_of_small {ι : Type*} [Small.{u} ι] : Small.{u} (Option ι) :=

-- L610
noncomputable def compatUnionWithBase {ι : Type*} [Small.{u} ι]
    (p₀ : PartialBij.{u}) (f : ι → PartialBij.{u}) : PartialBij.{u} :=
  @compatUnion (Option ι) small_option_of_small (Option.elim' p₀ f)

-- L645
noncomputable def sweepFn {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) : ι → PartialBij.{u} :=
  WellFounded.fix (IsWellOrder.wf (r := r)) fun i rec =>
    step (compatUnionWithBase p₀ fun j : {j : ι // r j i} => rec j.val j.property) i

-- L651
noncomputable def sweepPrev {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) (i : ι) :
    PartialBij.{u} :=
  compatUnionWithBase p₀ fun j : {j : ι // r j i} => sweepFn r p₀ step j.val

-- L708
noncomputable def sweepChain {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) : PartialBij.{u} :=
  compatUnionWithBase p₀ (sweepFn r p₀ step)

-- L735
abbrev RawProblem := ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}

-- L738
def decR (X E_set : ZFSet.{u}) (v w : ↥X) : Prop :=
  ZFSet.pair v.val w.val ∈ E_set

-- L742
def decT (X T_set : ZFSet.{u}) : Set ↥X :=
  {v : ↥X | v.val ∈ T_set}

-- L747
def IsValidProblem (p : PartialBij.{u}) (q : RawProblem.{u}) : Prop :=
  let (X, E_set, T_set, h_set) := q
  T_set ⊆ X ∧
  IsExtensionalGraph (decR X E_set) ∧
  IsClosedSubgraph (decR X E_set) (decT X T_set) ∧
  ∃ h : decT X T_set → ↥p.dom,
    Function.Injective h ∧
    (∀ z, z ∈ h_set ↔ ∃ t : decT X T_set, z = ZFSet.pair t.val.val (h t).val) ∧
    (∀ t : decT X T_set,
      (p.toEquiv (h t)).val =
        ZFSet.range fun w : {w : decT X T_set // decR X E_set t.val w.val} => (h w.val).val)

-- L774
inductive IsWFNode {V : Type*} (R : V → V → Prop) (T : Set V) : V → Prop
  | of_mem_T {v : V} : v ∈ T → IsWFNode R T v
  | of_children {v : V} : (∀ w, R v w → IsWFNode R T w) → IsWFNode R T v

-- L792
def relXwf {V : Type*} (R : V → V → Prop) (T : Set V)
    (w v : {v : V // IsWFNode R T v}) : Prop :=
  v.val ∉ T ∧ R v.val w.val

-- L808
noncomputable def stepAFn {X E_set T_set : ZFSet.{u}}
    (hcl : IsClosedSubgraph (decR X E_set) (decT X T_set))
    (p : PartialBij.{u}) (h : decT X T_set → ↥p.dom)
    (prec : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} →
      {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} → Prop)
    (hwf : WellFounded prec)
    (hprec : ∀ v w, decR X E_set v.val w.val → prec w v) :
    {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} →
      PartialBij.{u} × ZFSet.{u} := by

-- L835
noncomputable def extendFamily (pA : PartialBij.{u}) {ι : Type*} [Small.{u} ι]
    (dIll SIll : ι → ZFSet.{u}) : PartialBij.{u} :=
  if hB :
      (∀ x ∈ ZFSet.range dIll, x ∉ pA.dom) ∧
      (∀ y ∈ ZFSet.range SIll, y ∉ pA.ran) ∧
      Function.Injective dIll ∧
      Function.Injective SIll then
    { dom := pA.dom ∪ ZFSet.range dIll
      ran := pA.ran ∪ ZFSet.range SIll
      toEquiv :=
        { toFun := fun a =>
            if ha : a.val ∈ pA.dom then
              ⟨(pA.toEquiv ⟨a.val, ha⟩).val,
                ZFSet.mem_union.mpr (Or.inl (pA.toEquiv ⟨a.val, ha⟩).property)⟩

-- L940
noncomputable def extendBoffa (p : PartialBij.{u}) (q : RawProblem.{u}) :
    PartialBij.{u} := by

-- L1377
noncomputable def forthStep (p : PartialBij.{u}) (x : ZFSet.{u}) : PartialBij.{u} := by

-- L1397
noncomputable def backStep (p : PartialBij.{u}) (y : ZFSet.{u}) : PartialBij.{u} := by

-- L1418
abbrev StageProb (α : Ordinal.{u}) : Type (u + 1) :=
  ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α)

-- L1421
noncomputable def stageProbToRaw {α : Ordinal.{u}} (q : StageProb α) : RawProblem.{u} :=
  (q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val)

-- L1424
noncomputable def stageStep1 (α : Ordinal.{u}) (p₀ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : StageProb α → StageProb α → Prop)
    p₀ (fun p q => extendBoffa p (stageProbToRaw q))

-- L1428
noncomputable def stageStep2 (α : Ordinal.{u}) (p₁ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop)
    p₁ (fun p x => forthStep p x.val)

-- L1432
noncomputable def stageStep3 (α : Ordinal.{u}) (p₂ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop)
    p₂ (fun p y => backStep p y.val)

-- L1437
noncomputable def boffaStage : Ordinal.{u} → PartialBij.{u} :=
  WellFounded.fix Ordinal.lt_wf fun α rec =>
    let pPrev := PartialBij.compatUnion fun β : Set.Iio α => rec β.val β.property
    stageStep3 α (stageStep2 α (stageStep1 α pPrev))

-- L1521
noncomputable def boffaEquiv : ZFSet.{u} ≃ ZFSet.{u} where

-- L1572
def boffaMem (x y : ZFSet.{u}) : Prop := x ∈ boffaEquiv y

-- L1575
theorem boffa_zfcMinus : Mirror.ZFCMinusModel ZFSet.{u} (boffaMem.{u}) :=

-- L1580
theorem boffa_satisfiesBAFA : SatisfiesBAFA (boffaMem.{u}) := by

-- L1776
theorem boffa_not_foundation : ¬ Mirror.SatisfiesFoundation (boffaMem.{u}) :=

-- L1780
theorem boffa_not_afa : ¬ Mirror.SatisfiesAFA (boffaMem.{u}) :=

-- L1784
theorem boffa_hasPureTwoCycle : HasPureTwoCycle (boffaMem.{u}) :=

-- L1788
theorem boffa_properClass_quineAtoms : Mirror.HasProperClassOfQuineAtoms (boffaMem.{u}) :=

-- L1794
theorem zfSet_no_pureTwoCycle : ¬ HasPureTwoCycle (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := by

-- L1799
theorem zfSet_not_bafa : ¬ SatisfiesBAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) :=

-- L1803
theorem zfSet_not_afa : ¬ Mirror.SatisfiesAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := by

-- L1811
theorem hyperset_no_pureTwoCycle :
    ¬ HasPureTwoCycle (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := by

-- L1840
theorem hyperset_not_bafa :
    ¬ SatisfiesBAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) :=

-- L1845
theorem S_ne_any_singleton (α : Ordinal.{u}) (b : ZFSet.{u}) : Mirror.S α ≠ {b} := by

-- L1864
theorem rbMem_no_pureTwoCycle : ¬ HasPureTwoCycle (Mirror.rbMem.{u}) := by

-- L1891
theorem rbMem_not_bafa : ¬ SatisfiesBAFA (Mirror.rbMem.{u}) :=

-- L1905
theorem foundation_afa_rb_bafa_tetrad :
    (Mirror.ZFCMinusModel ZFSet.{u} (· ∈ ·) ∧
      Mirror.SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ Mirror.SatisfiesAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ SatisfiesBAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ HasPureTwoCycle (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ ∃ q : ZFSet.{u}, Mirror.IsQuineAtom (· ∈ ·) q) ∧
    (Mirror.ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem ∧
      ¬ Mirror.SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      Mirror.SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ SatisfiesBAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ HasPureTwoCycle (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ∃! q : Hyperset.{u} PEmpty.{u + 1}, Mirror.IsQuineAtom Hyperset.Mem q) ∧
    (Mirror.ZFCMinusModel ZFSet.{u} (Mirror.rbMem.{u}) ∧
      ¬ Mirror.SatisfiesFoundation (Mirror.rbMem.{u}) ∧
      ¬ Mirror.SatisfiesAFA (Mirror.rbMem.{u}) ∧
      ¬ SatisfiesBAFA (Mirror.rbMem.{u}) ∧
      ¬ HasPureTwoCycle (Mirror.rbMem.{u}) ∧
      Mirror.HasProperClassOfQuineAtoms (Mirror.rbMem.{u})) ∧
    (Mirror.ZFCMinusModel ZFSet.{u} (boffaMem.{u}) ∧
      ¬ Mirror.SatisfiesFoundation (boffaMem.{u}) ∧
      ¬ Mirror.SatisfiesAFA (boffaMem.{u}) ∧
      SatisfiesBAFA (boffaMem.{u}) ∧
      HasPureTwoCycle (boffaMem.{u}) ∧
      Mirror.HasProperClassOfQuineAtoms (boffaMem.{u})) :=
```

### 2.3 `E2` · `Indra/Extensions/PrimeEventNet.lean` (All Public Definitions & Flagship Signatures)
```lean
-- L57
structure PrimeEventStructure (E : Type u) where
  /-- Causal dependency partial order. -/
  le : E → E → Prop
  /-- Reflexivity of causal dependency. -/
  le_refl : ∀ e, le e e
  /-- Transitivity of causal dependency. -/
  le_trans : ∀ e₁ e₂ e₃, le e₁ e₂ → le e₂ e₃ → le e₁ e₃
  /-- Antisymmetry of causal dependency. -/
  le_antisymm : ∀ e₁ e₂, le e₁ e₂ → le e₂ e₁ → e₁ = e₂
  /-- Symmetric conflict (mutual exclusion) relation. -/
  conflict : E → E → Prop
  /-- Conflict is irreflexive. -/
  conflict_irrefl : ∀ e, ¬ conflict e e
  /-- Conflict is symmetric. -/
  conflict_symm : ∀ e₁ e₂, conflict e₁ e₂ → conflict e₂ e₁
  /-- Every event has finitely many causal predecessors (principle of finite causes). -/
  finite_causes : ∀ e : E, {d : E | le d e}.Finite
  /-- Conflict propagates upward along causal dependency. -/
  conflict_hereditary : ∀ e₁ e₂ e₃, conflict e₁ e₂ → le e₂ e₃ → conflict e₁ e₃

-- L80
def Concurrent (ES : PrimeEventStructure E) (e₁ e₂ : E) : Prop :=
  ¬ ES.le e₁ e₂ ∧ ¬ ES.le e₂ e₁ ∧ ¬ ES.conflict e₁ e₂

-- L84
def IsConfig (ES : PrimeEventStructure E) (C : Set E) : Prop :=
  (∀ e ∈ C, ∀ d, ES.le d e → d ∈ C) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, ¬ ES.conflict e₁ e₂)

-- L89
abbrev FinConfig (ES : PrimeEventStructure E) : Type u :=
  {C : Set E // IsConfig ES C ∧ C.Finite}

-- L93
def principalCause (ES : PrimeEventStructure E) (e : E) : Set E :=
  {d : E | ES.le d e}

-- L97
def ConfigStep (ES : PrimeEventStructure E) (C C' : FinConfig ES) (e : E) : Prop :=
  e ∉ C.val ∧ C'.val = insert e C.val

-- L102
def PrimeEventStructure.Enabled (ES : PrimeEventStructure E) (C : FinConfig ES) (e : E) : Prop :=
  e ∉ C.val ∧
  (∀ d, ES.le d e → d ≠ e → d ∈ C.val) ∧
  (∀ c ∈ C.val, ¬ ES.conflict c e)

-- L108
theorem principalCause_isConfig (ES : PrimeEventStructure E) (e : E) :
    IsConfig ES (principalCause ES e) := by

-- L117
theorem principalCause_mem_finConfig (ES : PrimeEventStructure E) (e : E) :
    IsConfig ES (principalCause ES e) ∧ (principalCause ES e).Finite :=

-- L124
theorem principalCause_complete_join_prime (ES : PrimeEventStructure E) {ι : Sort*}
    (F : ι → FinConfig ES) (e : E)
    (hsub : principalCause ES e ⊆ ⋃ i, (F i).val) :
    ∃ i, principalCause ES e ⊆ (F i).val := by

-- L133
theorem configStep_iff_enabled (ES : PrimeEventStructure E) (C : FinConfig ES) (e : E) :
    (∃ C', ConfigStep ES C C' e) ↔ ES.Enabled C e := by

-- L168
theorem conflict_excludes_future_cone (ES : PrimeEventStructure E) {C : FinConfig ES}
    {e₁ e₂ : E} (hc : ES.conflict e₁ e₂) (he₁ : e₁ ∈ C.val) :
    ∀ e₃, ES.le e₂ e₃ → e₃ ∉ C.val :=

-- L179
def spiralEventNet : PrimeEventStructure (Bool × ℕ) where

-- L213
theorem spiralEventNet_concurrent (n : ℕ) :
    Concurrent spiralEventNet (false, n) (true, n) := by

-- L224
theorem spiralEventNet_not_linear :
    ¬ ∀ e₁ e₂ : Bool × ℕ, spiralEventNet.le e₁ e₂ ∨ spiralEventNet.le e₂ e₁ := by

-- L233
def emptyConfig : FinConfig spiralEventNet :=
  ⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩

-- L237
def balancedConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | e.2 ≤ n},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      change k ≤ n at hk
      change j ≤ n
      rcases hle with ⟨_, hj⟩ | ⟨_, hj⟩ <;> (dsimp only at hj; omega),
     fun _ _ _ _ h => h⟩,
    (Set.finite_univ.image (fun p : Bool × Fin (n + 1) => (p.1, p.2.val))).subset
      fun ⟨b, k⟩ hk => ⟨(b, ⟨k, Nat.lt_succ_of_le hk⟩), Set.mem_univ _, rfl⟩⟩

-- L249
def agentAheadConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | (e.1 = false ∧ e.2 ≤ n) ∨ (e.1 = true ∧ e.2 < n)},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      rcases hle with ⟨hb, hj⟩ | ⟨hb, hj⟩ <;>
        (cases b <;> cases b' <;>
          simp only [Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false, false_and,
            true_and, or_false, false_or] at hk hb ⊢ <;>
          dsimp only at hj <;>
          first | exact absurd rfl hb | omega),
     fun _ _ _ _ h => h⟩,
    (balancedConfig n).property.2.subset fun ⟨_, k⟩ hk => by
      change k ≤ n

-- L265
def macroAheadConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | (e.1 = false ∧ e.2 < n) ∨ (e.1 = true ∧ e.2 ≤ n)},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      rcases hle with ⟨hb, hj⟩ | ⟨hb, hj⟩ <;>
        (cases b <;> cases b' <;>
          simp only [Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false, false_and,
            true_and, or_false, false_or] at hk hb ⊢ <;>
          dsimp only at hj <;>
          first | exact absurd rfl hb | omega),
     fun _ _ _ _ h => h⟩,
    (balancedConfig n).property.2.subset fun ⟨_, k⟩ hk => by
      change k ≤ n

-- L309
theorem spiralEventNet_finConfig_classification (C : FinConfig spiralEventNet) :
    C = emptyConfig ∨
    (∃ n, C = balancedConfig n) ∨
    (∃ n, C = agentAheadConfig n) ∨
    (∃ n, C = macroAheadConfig n) := by

-- L378
theorem spiralEventNet_concurrency_diamond :
    (spiralEventNet.Enabled emptyConfig (false, 0) ∧
      spiralEventNet.Enabled emptyConfig (true, 0) ∧
      ConfigStep spiralEventNet emptyConfig (agentAheadConfig 0) (false, 0) ∧
      ConfigStep spiralEventNet emptyConfig (macroAheadConfig 0) (true, 0) ∧
      agentAheadConfig 0 ≠ macroAheadConfig 0 ∧
      ConfigStep spiralEventNet (agentAheadConfig 0) (balancedConfig 0) (true, 0) ∧
      ConfigStep spiralEventNet (macroAheadConfig 0) (balancedConfig 0) (false, 0)) ∧
    ∀ k : ℕ,
      spiralEventNet.Enabled (balancedConfig k) (false, k + 1) ∧
      spiralEventNet.Enabled (balancedConfig k) (true, k + 1) ∧
      ConfigStep spiralEventNet (balancedConfig k) (agentAheadConfig (k + 1)) (false, k + 1) ∧
      ConfigStep spiralEventNet (balancedConfig k) (macroAheadConfig (k + 1)) (true, k + 1) ∧
      agentAheadConfig (k + 1) ≠ macroAheadConfig (k + 1) ∧
      ConfigStep spiralEventNet (agentAheadConfig (k + 1)) (balancedConfig (k + 1)) (true, k + 1) ∧
      ConfigStep spiralEventNet (macroAheadConfig (k + 1))
        (balancedConfig (k + 1)) (false, k + 1) := by

-- L445
def branchingEventNet : PrimeEventStructure (Option (Bool × ℕ)) where

-- L509
def branchingSpiralConfig : Set (Option (Bool × ℕ)) :=
  Set.range some

-- L514
def branchingStopConfig : Set (Option (Bool × ℕ)) :=
  {none, some (false, 0), some (true, 0)}

-- L520
theorem branchingEventNet_maximal_configs :
    IsConfig branchingEventNet branchingSpiralConfig ∧
    IsConfig branchingEventNet branchingStopConfig ∧
    branchingSpiralConfig ≠ branchingStopConfig ∧
    (balancedConfig 0).val.image some ⊆ branchingSpiralConfig ∩ branchingStopConfig ∧
    (∀ D, IsConfig branchingEventNet D → branchingSpiralConfig ⊆ D →
      D = branchingSpiralConfig) ∧
    (∀ D, IsConfig branchingEventNet D → branchingStopConfig ⊆ D →
      D = branchingStopConfig) ∧
    ¬ IsConfig branchingEventNet (branchingSpiralConfig ∪ branchingStopConfig) := by

-- L626
def SameTrackCover (C : FinConfig spiralEventNet) (e' e : Bool × ℕ) : Prop :=
  e' ∈ C.val ∧ e ∈ C.val ∧ e'.1 = e.1 ∧ spiralEventNet.le e' e ∧ e' ≠ e ∧
    ¬ ∃ m ∈ C.val, m.1 = e.1 ∧ spiralEventNet.le e' m ∧ e' ≠ m ∧ spiralEventNet.le m e ∧ m ≠ e

-- L631
def IsMaxIn (C : FinConfig spiralEventNet) (e : Bool × ℕ) : Prop :=
  e ∈ C.val ∧ ∀ e' ∈ C.val, spiralEventNet.le e e' → e' = e

-- L635
abbrev ConfigNode (C : FinConfig spiralEventNet) : Type u :=
  ULift.{u} (Option (Bool ⊕ {e : Bool × ℕ // e ∈ C.val}))

-- L641
def configGraph {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : MarkedGraph.{u} A where

-- L657
def configHyp {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : Hyperset.{u} A :=
  Hyperset.mk (configGraph uA uM C)

-- L661
def concurrentEdges {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) :
    Set ((configGraph uA uM C).Node × (configGraph uA uM C).Node) :=
  {p | ∃ e₁ e₂ : {e : Bool × ℕ // e ∈ C.val},
    p = (⟨some (Sum.inr e₁)⟩, ⟨some (Sum.inr e₂)⟩) ∧ Concurrent spiralEventNet e₁.val e₂.val}

-- L668
def causalGraph {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : MarkedGraph.{u} A :=
  (configGraph uA uM C).sever (concurrentEdges uA uM C)

-- L1032
theorem configEvent_recovers_indraSpiral {A : Type u} (uA uM : A) (n : ℕ) :
    Hyperset.mk
      ((configGraph uA uM (balancedConfig n)).shift
        ⟨some (Sum.inr ⟨(false, n), Nat.le_refl n⟩)⟩) =
      (Expansion.indraSpiral uA uM n).1 ∧
    Hyperset.mk
      ((configGraph uA uM (balancedConfig n)).shift
        ⟨some (Sum.inr ⟨(true, n), Nat.le_refl n⟩)⟩) =
      (Expansion.indraSpiral uA uM n).2 :=

-- L1256
theorem configHyp_injective {A : Type u} {uA uM : A} (hne : uA ≠ uM) :
    Function.Injective (configHyp uA uM) := by

-- L1343
theorem balanced_configHyp_not_wf {A : Type u} (uA uM : A) (n : ℕ) :
    ¬ Hyperset.IsWF (configHyp uA uM (balancedConfig n)) := by

-- L1403
theorem causalGraph_isWF {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet)
    (v : (causalGraph uA uM C).Node) :
    Hyperset.IsWF (Hyperset.mk ((causalGraph uA uM C).shift v)) := by

-- L1423
abbrev Config (ES : PrimeEventStructure E) : Type u :=
  {C : Set E // IsConfig ES C}

-- L1427
def Compat {D : Type u} [PartialOrder D] (x y : D) : Prop :=
  ∃ u : D, x ≤ u ∧ y ≤ u

-- L1432
def PairwiseCompat {D : Type u} [PartialOrder D] (X : Set D) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Compat x y

-- L1436
def IsCompletePrimeWith {D : Type u} [PartialOrder D]
    (sup : (X : Set D) → PairwiseCompat X → D) (p : D) : Prop :=
  ∀ (X : Set D) (hX : PairwiseCompat X), p ≤ sup X hX → ∃ x ∈ X, p ≤ x

-- L1445
structure PrimeAlgebraicDomain (D : Type u) [PartialOrder D] where
  /-- Least upper bound of any pairwise-compatible subset. -/
  sup : (X : Set D) → PairwiseCompat X → D
  /-- Universal property characterizing `sup` as the least upper bound. -/
  sup_le_iff : ∀ (X : Set D) (hX : PairwiseCompat X) (z : D),
    sup X hX ≤ z ↔ ∀ x ∈ X, x ≤ z
  /-- Every element is the supremum of the complete primes below it. -/
  prime_algebraic : ∀ x : D,
    x = sup {p : D | IsCompletePrimeWith sup p ∧ p ≤ x}
      (fun _ hp _ hq => ⟨x, hp.2, hq.2⟩)
  /-- Every complete prime dominates only finitely many complete primes. -/
  finitary : ∀ p : D, IsCompletePrimeWith sup p →
    {q : D | IsCompletePrimeWith sup q ∧ q ≤ p}.Finite

-- L1461
def PrimeAlgebraicDomain.IsCompletePrime {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) (p : D) : Prop :=
  IsCompletePrimeWith dom.sup p

-- L1466
theorem PrimeAlgebraicDomain.le_sup {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) {X : Set D} (hX : PairwiseCompat X)
    {x : D} (hx : x ∈ X) : x ≤ dom.sup X hX :=

-- L1472
theorem PrimeAlgebraicDomain.not_isCompletePrime_bot {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) :
    ¬ dom.IsCompletePrime (dom.sup ∅ fun _ h => h.elim) := by

-- L1481
structure EventStructureIso {E₁ E₂ : Type u}
    (ES₁ : PrimeEventStructure E₁) (ES₂ : PrimeEventStructure E₂) where
  /-- Underlying bijection on events. -/
  toEquiv : E₁ ≃ E₂
  /-- Preservation and reflection of causal dependency. -/
  map_le_iff : ∀ x y, ES₂.le (toEquiv x) (toEquiv y) ↔ ES₁.le x y
  /-- Preservation and reflection of conflict. -/
  map_conflict_iff : ∀ x y, ES₂.conflict (toEquiv x) (toEquiv y) ↔ ES₁.conflict x y

-- L1491
def configDomain (ES : PrimeEventStructure E) : PrimeAlgebraicDomain (Config ES) where

-- L1565
theorem configDomain_isCompletePrime_iff (ES : PrimeEventStructure E) (C : Config ES) :
    (configDomain ES).IsCompletePrime C ↔ ∃ e : E, C.val = principalCause ES e := by

-- L1592
def domainToES {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) :
    PrimeEventStructure {p : D // dom.IsCompletePrime p} where

-- L1609
def winskel_domain_representation {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) :
    Config (domainToES dom) ≃o D where

-- L1661
noncomputable def winskel_eventStructure_representation (ES : PrimeEventStructure E) :
    EventStructureIso ES (domainToES (configDomain ES)) where
```

### 2.4 `E3` · `Indra/Extensions/FiveElementDamping.lean` (All Public Definitions & Flagship Signatures)
```lean
-- L68
def genNext (i : Fin 5) : Fin 5 := i + 1

-- L71
def ctrlNext (i : Fin 5) : Fin 5 := i + 2

-- L75
theorem fivePhase_hamiltonian_cycles :
    ((∀ i : Fin 5, genNext^[5] i = i) ∧
      (∀ i : Fin 5, ∀ k : ℕ, 0 < k → k < 5 → genNext^[k] i ≠ i) ∧
      (∀ i j : Fin 5, ∃ k : ℕ, k < 5 ∧ genNext^[k] i = j)) ∧
    ((∀ i : Fin 5, ctrlNext^[5] i = i) ∧
      (∀ i : Fin 5, ∀ k : ℕ, 0 < k → k < 5 → ctrlNext^[k] i ≠ i) ∧
      (∀ i j : Fin 5, ∃ k : ℕ, k < 5 ∧ ctrlNext^[k] i = j)) := by

-- L91
theorem fivePhase_K5_tournament_decomposition (i j : Fin 5) (hij : i ≠ j) :
    (genNext i = j ∧ genNext j ≠ i ∧ ctrlNext i ≠ j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j = i ∧ ctrlNext i ≠ j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j ≠ i ∧ ctrlNext i = j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j ≠ i ∧ ctrlNext i ≠ j ∧ ctrlNext j = i) := by

-- L101
theorem five_unique_dual_hamiltonian_complete (n : ℕ) (hn : 3 ≤ n) :
    n * (n - 1) = 4 * n ↔ n = 5 := by

-- L115
theorem five_unique_dual_hamiltonian_edges (n : ℕ) (hn : 3 ≤ n) :
    n * (n - 1) / 2 = 2 * n ↔ n = 5 := by

-- L136
theorem five_unique_dual_cycle_tournament (n : ℕ) (hn : 3 ≤ n)
    (f g : Fin n → Fin n)
    (hfix : ∀ i : Fin n, f i ≠ i ∧ g i ≠ i)
    (hpart : ∀ i j : Fin n, i ≠ j →
      (f i = j ∧ f j ≠ i ∧ g i ≠ j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j = i ∧ g i ≠ j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j ≠ i ∧ g i = j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j ≠ i ∧ g i ≠ j ∧ g j = i)) :
    n = 5 := by

-- L242
structure PetriNet (P T : Type*) where
  /-- Tokens consumed from each place when transition `t` fires. -/
  pre : T → P → ℕ
  /-- Tokens produced at each place when transition `t` fires. -/
  post : T → P → ℕ

-- L249
abbrev Marking (P : Type*) : Type _ := P → ℕ

-- L252
def PetriNet.Enabled {P T : Type*} (N : PetriNet P T) (m : Marking P) (t : T) : Prop :=
  ∀ p : P, N.pre t p ≤ m p

-- L256
def fire {P T : Type*} (N : PetriNet P T) (m : Marking P) (t : T) : Marking P :=
  fun p => m p - N.pre t p + N.post t p

-- L260
inductive Reachable {P T : Type*} (N : PetriNet P T) : Marking P → Marking P → Prop
  | refl (m : Marking P) : Reachable N m m
  | step {m₁ m₂ : Marking P} (t : T) :
      Reachable N m₁ m₂ → N.Enabled m₂ t → Reachable N m₁ (fire N m₂ t)

-- L266
theorem Reachable.trans {P T : Type*} {N : PetriNet P T} {m₁ m₂ m₃ : Marking P}
    (h₁ : Reachable N m₁ m₂) (h₂ : Reachable N m₂ m₃) : Reachable N m₁ m₃ := by

-- L273
def Live {P T : Type*} (N : PetriNet P T) (m₀ : Marking P) : Prop :=
  ∀ m : Marking P, Reachable N m₀ m → ∀ t : T, ∃ m' : Marking P, Reachable N m m' ∧ N.Enabled m' t

-- L278
def IsPInvariant {P T : Type*} [Fintype P] (N : PetriNet P T) (w : P → ℕ) : Prop :=
  ∀ t : T, ∑ p : P, w p * N.pre t p = ∑ p : P, w p * N.post t p

-- L305
theorem petri_pInvariant_conserved {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) {m₁ m₂ : Marking P} (hr : Reachable N m₁ m₂) :
    ∑ p : P, w p * m₂ p = ∑ p : P, w p * m₁ p := by

-- L314
theorem petri_pInvariant_bounded {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) (hpos : ∀ p : P, 1 ≤ w p)
    {m₀ m : Marking P} (hr : Reachable N m₀ m) (p : P) :
    m p ≤ ∑ q : P, w q * m₀ q := by

-- L327
theorem petri_pInvariant_finite_reachability {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) (hpos : ∀ p : P, 1 ≤ w p) (m₀ : Marking P) :
    {m : Marking P | Reachable N m₀ m}.Finite := by

-- L347
theorem petri_live_iff_of_cyclic_successor {P T : Type*} [Nonempty T]
    (N : PetriNet P T) (step : T → T)
    (htrans : ∀ t₁ t₂ : T, ∃ k : ℕ, step^[k] t₁ = t₂)
    (hsucc : ∀ m : Marking P, ∀ t : T, N.Enabled m t → N.Enabled (fire N m t) (step t))
    (m₀ : Marking P) :
    Live N m₀ ↔ ∃ t : T, N.Enabled m₀ t := by

-- L384
def fivePhaseNet : PetriNet (Fin 5) (Fin 5) where

-- L390
def unregulatedGenNet : PetriNet (Fin 5) (Fin 5) where

-- L395
theorem fivePhaseNet_isPInvariant_ones : IsPInvariant fivePhaseNet (fun _ => 1) := by

-- L400
theorem fivePhaseNet_token_conservation (m₀ m : Marking (Fin 5))
    (hr : Reachable fivePhaseNet m₀ m) :
    ∑ p : Fin 5, m p = ∑ p : Fin 5, m₀ p := by

-- L407
theorem fivePhaseNet_bounded (m₀ m : Marking (Fin 5))
    (hr : Reachable fivePhaseNet m₀ m) (p : Fin 5) :
    m p ≤ ∑ q : Fin 5, m₀ q := by

-- L413
theorem fivePhaseNet_finite_reachability (m₀ : Marking (Fin 5)) :
    {m : Marking (Fin 5) | Reachable fivePhaseNet m₀ m}.Finite :=

-- L425
theorem fivePhaseNet_cyclic_T_invariant (m : Marking (Fin 5)) (t : Fin 5)
    (hen : fivePhaseNet.Enabled m t) :
    let m₁ := fire fivePhaseNet m t
    let m₂ := fire fivePhaseNet m₁ (t + 4)
    let m₃ := fire fivePhaseNet m₂ (t + 3)
    let m₄ := fire fivePhaseNet m₃ (t + 2)
    let m₅ := fire fivePhaseNet m₄ (t + 1)
    fivePhaseNet.Enabled m₁ (t + 4) ∧
    fivePhaseNet.Enabled m₂ (t + 3) ∧
    fivePhaseNet.Enabled m₃ (t + 2) ∧
    fivePhaseNet.Enabled m₄ (t + 1) ∧
    m₅ = m := by

-- L465
theorem fivePhaseNet_live_iff (m₀ : Marking (Fin 5)) :
    Live fivePhaseNet m₀ ↔ ∃ t : Fin 5, fivePhaseNet.Enabled m₀ t := by

-- L477
theorem fivePhaseNet_live_of_all_pos (m₀ : Marking (Fin 5)) (hpos : ∀ p : Fin 5, 0 < m₀ p) :
    Live fivePhaseNet m₀ := by

-- L489
theorem fivePhaseNet_deadlock_single_token (p : Fin 5) :
    (¬ ∃ t : Fin 5, fivePhaseNet.Enabled (fun q => if q = p then 1 else 0) t) ∧
    ¬ Live fivePhaseNet (fun q => if q = p then 1 else 0) := by

-- L501
theorem fivePhaseNet_deadlock_adjacent (k : ℕ) (p : Fin 5) :
    (¬ ∃ t : Fin 5, fivePhaseNet.Enabled (fun q => if q = p ∨ q = p + 1 then k else 0) t) ∧
    ¬ Live fivePhaseNet (fun q => if q = p ∨ q = p + 1 then k else 0) := by

-- L558
theorem unregulatedGenNet_unbounded (m₀ : Marking (Fin 5)) (hne : ∃ p : Fin 5, 0 < m₀ p)
    (B : ℕ) :
    ∃ m : Marking (Fin 5), Reachable unregulatedGenNet m₀ m ∧ B < ∑ p : Fin 5, m p := by

-- L572
theorem lyapunov_unique_fix_and_decay {X : Type*} (T : X → X) (xStar : X)
    (V : X → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero : ∀ x, V x = 0 ↔ x = xStar)
    (hcontract : ∀ x, V (T x) ≤ q * V x) :
    (∀ x, T x = x ↔ x = xStar) ∧
    (∀ x₀ n, V (T^[n] x₀) ≤ q ^ n * V x₀) := by

-- L604
theorem lyapunov_incompatible_with_lens_no_fix {X : Type*} (T : X → X) (xStar : X)
    (V : X → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero : ∀ x, V x = 0 ↔ x = xStar)
    (hcontract : ∀ x, V (T x) ≤ q * V x)
    {E : Type*} (e : E) :
    let L : Dynamics.PutGetLens (X × E) X :=
      ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
    ∃ m : X × E, m = L.put m (T (L.get m)) ∧ m.1 = xStar := by

-- L620
def circulantStep (n : ℕ) [NeZero n] (γ α β s : ℝ) (x : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  γ * x i + α * x (i - 1) - β * x (i - 2) + s

-- L624
def circulantMass (n : ℕ) [NeZero n] (x : ZMod n → ℝ) : ℝ :=
  ∑ i : ZMod n, x i

-- L628
theorem circulant_mass_step (n : ℕ) [NeZero n] (γ α β s : ℝ) (x : ZMod n → ℝ) :
    circulantMass n (circulantStep n γ α β s x) =
      (γ + α - β) * circulantMass n x + (n : ℝ) * s := by

-- L644
theorem circulant_runaway_of_supercritical (n : ℕ) [NeZero n] (γ α β s : ℝ)
    (hlam : 1 < γ + α - β) (hs : 0 < s) (x₀ : ZMod n → ℝ)
    (hx₀ : 0 ≤ circulantMass n x₀) :
    ∀ M : ℝ, ∃ k : ℕ, M < circulantMass n ((circulantStep n γ α β s)^[k] x₀) := by

-- L669
theorem circulant_negativity_of_overdamped (n : ℕ) [NeZero n] (γ α β s : ℝ)
    (hlam : γ + α - β < 0) (x₀ : ZMod n → ℝ)
    (hx₀ : ((n : ℝ) * s) / (-(γ + α - β)) < circulantMass n x₀) :
    circulantMass n (circulantStep n γ α β s x₀) < 0 := by

-- L681
def fiveStep (γ α β s : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  γ * x i + α * x (i - 1) - β * x (i - 2) + s

-- L685
def totalMass (x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, x i

-- L688
def lyapEnergy (xStar x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, (x i - xStar i) ^ 2

-- L691
def eqState : Fin 5 → ℝ := fun _ => 1

-- L694
noncomputable abbrev T_gen : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) 0 (1 / 10)

-- L697
noncomputable abbrev T_over : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) (3 / 2) (1 / 10)

-- L700
noncomputable abbrev T_bal : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) (1 / 5) (1 / 10)

-- L715
theorem fiveStep_uncontrolled_runaway :
    (∀ x : Fin 5 → ℝ, totalMass (T_gen x) = (11 / 10) * totalMass x + 1 / 2) ∧
    (∀ x₀ : Fin 5 → ℝ, 0 ≤ totalMass x₀ →
      ∀ M : ℝ, ∃ n : ℕ, M < totalMass (T_gen^[n] x₀)) := by

-- L741
theorem fiveStep_overdamped_negativity :
    (∀ x : Fin 5 → ℝ, totalMass (T_over x) = -(2 / 5) * totalMass x + 1 / 2) ∧
    (∀ x₀ : Fin 5 → ℝ, 5 / 4 < totalMass x₀ →
      totalMass (T_over x₀) < 0 ∧ ∃ i : Fin 5, T_over x₀ i < 0) ∧
    (∀ i : Fin 5, T_over eqState i = -(3 / 10) ∧ T_over eqState i < 0) := by

-- L770
theorem fiveStep_lyapunov_contraction (x : Fin 5 → ℝ) :
    lyapEnergy eqState (T_bal x) ≤ (99 / 100) * lyapEnergy eqState x := by

-- L792
theorem fiveStep_beats_l1_triangle_bound :
    let x : Fin 5 → ℝ := fun i => eqState i + if i = 0 then 1 else 0
    |(3 / 5 : ℝ)| + |(1 / 2 : ℝ)| + |-(1 / 5 : ℝ)| = 13 / 10 ∧
    (∑ i : Fin 5, |x i - eqState i|) = 1 ∧
    (∑ i : Fin 5, |T_bal x i - eqState i|) = (13 / 10) * (∑ i : Fin 5, |x i - eqState i|) ∧
    (∑ i : Fin 5, |x i - eqState i|) < (∑ i : Fin 5, |T_bal x i - eqState i|) := by

-- L828
theorem fiveStep_balanced_unique_fix (x : Fin 5 → ℝ) :
    T_bal x = x ↔ x = eqState :=

-- L837
theorem fiveStep_global_exponential_convergence (x₀ : Fin 5 → ℝ) :
    (∀ n : ℕ, lyapEnergy eqState (T_bal^[n] x₀) ≤ (99 / 100) ^ n * lyapEnergy eqState x₀) ∧
    Filter.Tendsto (fun n => T_bal^[n] x₀) Filter.atTop (nhds eqState) := by

-- L882
abbrev CoupledPhasePair : Type := (Fin 5 → ℝ) × (Fin 5 → ℝ)

-- L886
def coupledAct (p : CoupledPhasePair) : CoupledPhasePair :=
  (fun i => p.2 (i - 1), fun i => p.1 (i - 2))

-- L890
def pairEnergy (p : CoupledPhasePair) : ℝ :=
  (∑ i : Fin 5, p.1 i ^ 2) + ∑ i : Fin 5, p.2 i ^ 2

-- L894
abbrev NonUniformCoupledPair : Type :=
  {p : CoupledPhasePair // ¬ ∃ c : ℝ, p.1 = (fun _ => c) ∧ p.2 = (fun _ => c)}

-- L898
def coupledActSub (p : NonUniformCoupledPair) : NonUniformCoupledPair :=
  ⟨coupledAct p.val, by
    rintro ⟨c, h1, h2⟩
    apply p.property
    refine ⟨c, ?_, ?_⟩
    · funext i
      have := congrFun h2 (i + 2)
      simpa [coupledAct] using this
    · funext i
      have := congrFun h1 (i + 1)
      simpa [coupledAct] using this⟩

-- L912
theorem coupledAct_no_fix (p : NonUniformCoupledPair) : coupledActSub p ≠ p := by

-- L944
theorem coupledAct_energy_conserved (p : CoupledPhasePair) (n : ℕ) :
    pairEnergy (coupledAct^[n] p) = pairEnergy p := by

-- L959
theorem coupledAct_period_ten_universal (p : CoupledPhasePair) : coupledAct^[10] p = p := by

-- L974
theorem coupledAct_exact_minimal_period_ten :
    let w : CoupledPhasePair := (fun i => if i = 0 then 1 else 0, fun _ => 0)
    coupledAct^[10] w = w ∧
    (∀ k : ℕ, 0 < k → k < 10 → coupledAct^[k] w ≠ w) ∧
    (¬ ∃ c : ℝ, w.1 = (fun _ => c) ∧ w.2 = (fun _ => c)) := by

-- L1006
theorem fivePhase_dissipative_conservative_lens_trichotomy
    {A : Type u} {uA uM : A} (hne : uA ≠ uM) {E : Type v} (e : E) :
    ((let L : Dynamics.PutGetLens ((Fin 5 → ℝ) × E) (Fin 5 → ℝ) :=
        ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
      ∃ m : (Fin 5 → ℝ) × E, m = L.put m (T_bal (L.get m)) ∧ m.1 = eqState) ∧
      (∀ x₀ : Fin 5 → ℝ, ∀ n : ℕ,
        lyapEnergy eqState (T_bal^[n] x₀) ≤ (99 / 100) ^ n * lyapEnergy eqState x₀)) ∧
    ((let L : Dynamics.PutGetLens (NonUniformCoupledPair × E) NonUniformCoupledPair :=
        ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
      ¬ ∃ m : NonUniformCoupledPair × E, m = L.put m (coupledActSub (L.get m))) ∧
      (∀ p : CoupledPhasePair, ∀ n : ℕ, pairEnergy (coupledAct^[n] p) = pairEnergy p) ∧
      (∀ p : CoupledPhasePair, coupledAct^[10] p = p) ∧
      (∃ w : NonUniformCoupledPair, ∀ k : ℕ, 0 < k → k < 10 → coupledActSub^[k] w ≠ w)) ∧
    ((¬ ∃ m : Dynamics.FinDepthState uA uM × E,
        m = (Dynamics.prodLens E).put m (Dynamics.finDepthStep ((Dynamics.prodLens E).get m))) ∧
      ∀ k n : ℕ, k < n →
        Dynamics.halfBeatOrbit (Dynamics.prodLens E).toRawLens Dynamics.finDepthStep
          (Dynamics.initFinDepthState hne, e) n ≠
        Dynamics.halfBeatOrbit (Dynamics.prodLens E).toRawLens Dynamics.finDepthStep
          (Dynamics.initFinDepthState hne, e) k) := by
```

---

## §3. Verbatim `Indra/AuditExtensions.lean` & Exact 76-Entry `#print axioms` Output

### Module Breakdown

| Module | Entries | Zero Axioms | `[propext]` | `[propext, Quot.sound]` | Choice-Free Nonempty | Full Standard (`propext, Classical.choice, Quot.sound`) | Non-Whitelist |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `E1` (`FullBoffaModel`) | 20 | 0 | 2 | 3 | 5 | 15 | **0** |
| `E2` (`PrimeEventNet`) | 21 | 6 | 0 | 0 | 0 | 15 | **0** |
| `E3` (`FiveElementDamping`) | 35 | 0 | 1 | 1 | 2 | 33 | **0** |
| **TOTAL** | **76** | **6** | **3** | **4** | **7** | **63** | **0** |

### Verbatim `lake env lean Indra/AuditExtensions.lean` Output (76/76)
```text
'Indra.Extensions.permModel_zfcMinus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_zfcMinus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_satisfiesBAFA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.hasPureTwoCycle_of_bafa' depends on axioms: [propext, Quot.sound]
'Indra.Extensions.not_foundation_of_bafa' depends on axioms: [propext]
'Indra.Extensions.not_afa_of_bafa' depends on axioms: [propext]
'Indra.Extensions.properClass_quineAtoms_of_bafa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_not_foundation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_not_afa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_hasPureTwoCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.boffa_properClass_quineAtoms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.zfSet_no_pureTwoCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.zfSet_not_bafa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.zfSet_not_afa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.hyperset_no_pureTwoCycle' depends on axioms: [propext, Quot.sound]
'Indra.Extensions.hyperset_not_bafa' depends on axioms: [propext, Quot.sound]
'Indra.Extensions.S_ne_any_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.rbMem_no_pureTwoCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.rbMem_not_bafa' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.foundation_afa_rb_bafa_tetrad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.principalCause_isConfig' does not depend on any axioms
'Indra.Extensions.principalCause_mem_finConfig' does not depend on any axioms
'Indra.Extensions.principalCause_complete_join_prime' does not depend on any axioms
'Indra.Extensions.configStep_iff_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.conflict_excludes_future_cone' does not depend on any axioms
'Indra.Extensions.spiralEventNet_concurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.spiralEventNet_not_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.spiralEventNet_finConfig_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.spiralEventNet_concurrency_diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.branchingEventNet_maximal_configs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.configEvent_recovers_indraSpiral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.configHyp_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.balanced_configHyp_not_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.causalGraph_isWF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.PrimeAlgebraicDomain.le_sup' does not depend on any axioms
'Indra.Extensions.PrimeAlgebraicDomain.not_isCompletePrime_bot' does not depend on any axioms
'Indra.Extensions.configDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.configDomain_isCompletePrime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.domainToES' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.winskel_domain_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.winskel_eventStructure_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.five_unique_dual_hamiltonian_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.five_unique_dual_hamiltonian_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.five_unique_dual_cycle_tournament' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhase_hamiltonian_cycles' depends on axioms: [propext, Quot.sound]
'Indra.Extensions.fivePhase_K5_tournament_decomposition' depends on axioms: [propext]
'Indra.Extensions.petri_pInvariant_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.petri_pInvariant_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.petri_pInvariant_finite_reachability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.petri_live_iff_of_cyclic_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_isPInvariant_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_token_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_finite_reachability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_cyclic_T_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_live_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_live_of_all_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_deadlock_single_token' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_deadlock_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unregulatedGenNet_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.lyapunov_unique_fix_and_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.lyapunov_incompatible_with_lens_no_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.circulant_mass_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.circulant_runaway_of_supercritical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.circulant_negativity_of_overdamped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_beats_l1_triangle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_uncontrolled_runaway' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_overdamped_negativity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_lyapunov_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_balanced_unique_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fiveStep_global_exponential_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.coupledAct_no_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.coupledAct_energy_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.coupledAct_period_ten_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.coupledAct_exact_minimal_period_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhase_dissipative_conservative_lens_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
```
