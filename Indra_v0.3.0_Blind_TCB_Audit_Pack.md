# Project INDRA (`v0.3.0` Synthesis Extensions) — Blind TCB Audit Pack (Round 3 — Final `§0` Alignment for Astra 6.3)

> **Date**: 2027-01-01  
> **Scope**: Strictly additive `v0.3.0` synthesis extensions (`6` new files, `4879` LOC) built atop the frozen, Astra-sealed `Project INDRA v0.1.0 + v0.2.0` base (`23` `.lean` + `3` configs = `26/26` SHA-256 unchanged against published `v0.2.0` `SHA256SUMS.txt`; `v0.1.0` DOI `10.5281/zenodo.25824585`, `v0.2.0` DOI `10.5281/zenodo.25828273`).  
> **Round-2 → Round-3 Delta (`0` `.lean` Code Changes; Items 1–5 Unchanged & Carried Over from R2 `PASS`)**:
> - **All `6` new `.lean` files (`4879` LOC), `26/26` frozen files, build log, and `107`-entry axiom ledger (`311/311` cumulative) are byte-for-byte identical to Round 2** (which received `PASS` on E5, E6, E7, E8, and Build/Isolation/Ledger).
> - **`§0 #2` (`E5`)**: Corrected surge-step growth wording to **at least `2 ^ κ`** (`2 ^ memberCard ... ≤ memberCard ...`).
> - **`§0 #4` (`E7`)**: Explicitly scoped **all three behavioral theorems** — single-step simulation soundness (`unfold_soundness_step`), reachability simulation soundness (`unfold_soundness_reachable`), and marking completeness (`unfold_completeness_reachable`) — to **`[Finite P]` and `IsOneSafe N m₀`** (while `OccurrenceNet` structural soundness requires `[Finite P]`).

---

## Copy-Paste Ultra-Compact Round-3 Audit Prompt for Astra 6.3 (Quota-Saving)

```text
请以零信任红队视角复审附件《Indra_v0.3.0_Blind_TCB_Audit_Pack.md》（Round 3；全部6个新增.lean文件、26档冻结校验、干净重建日志及107条公理账本与上轮100%字节一致，仅按上轮唯一BLOCK项#6修正§0：① §0 #2 明确surge每步基数增长为「至少 2^κ」（2^κ ≤ ...）；② §0 #4 明确单步/可达模拟健全性（unfold_soundness_step / unfold_soundness_reachable）与标志完备性三者均依赖 [Finite P] 与 IsOneSafe N m₀）。

【严格输出格式与字数限制 — 总字数严格 ≤ 200 中文字，禁止复述代码、禁止寒暄】：
仅输出 7 行，每行 ≤ 28 字：
1. E5：PASS（沿用上轮）或 BLOCK
2. E6：PASS（沿用上轮）或 BLOCK
3. E7：PASS（沿用上轮）或 BLOCK
4. E8：PASS（沿用上轮）或 BLOCK
5. 构建、26档对照与107条账本：PASS（沿用上轮）或 BLOCK
6. §0 #2 与 #4 修正核验：PASS / FIX + 一句话理由
7. 总裁决：SEAL 或 BLOCK
```

---

## §0. Exact Claim Boundaries & Mandatory Disclosures (7 Sealed Items)

1. **Standard Classical Axioms (Exact `107`-Entry `v0.3.0` Ledger & `311`-Entry Cumulative Ledger)**: Every audited `v0.3.0` declaration in `Indra/AuditSynthesis.lean` depends strictly on subsets of `{propext, Classical.choice, Quot.sound}` (**`17`** zero-axiom + **`4`** choice-free nonempty subsets [`3` `[propext]`, `1` `[propext, Quot.sound]`] + **`86`** classical [`1` `[Classical.choice]`, `80` `[propext, Classical.choice, Quot.sound]`, `5` `[propext, Classical.choice]`] = **`107/107`**, `0` non-whitelist, `0` large cardinals, `0` `sorry`, `0` `set_option` overrides). Combined with frozen `Indra/Audit.lean` (`128/128`, unchanged SHA-256 `C9B6B614...`) and `Indra/AuditExtensions.lean` (`76/76`, unchanged SHA-256 `AF91DAF6...`), cumulative verified declarations total **`311/311`**. Describe as *zero custom axioms, zero large cardinals, zero sorry* — **not** *choice-free*. In particular, `E6`'s diagrammatic proofs (`ccc_lawvere_fixed_point`, `ccc_lawvere_obstruction`, `cat_lens_zero_phase_gap_impossible`) inherit `[propext, Classical.choice, Quot.sound]` from Mathlib4's `CartesianMonoidalCategory` API and are NOT claimed choice-free.
2. **Transfinite Surge Universe, `HImageFinite`, Tetration, Multi-Agent & Mode-Switch Scope (`E5`)**:
   - `memberCard (x : Hyperset.{u} A) : Cardinal.{u}` is defined via `Small.{u} {y // Mem y x}` and `Shrink.{u}`, staying strictly inside `Cardinal.{u}` without large cardinals or universe bumps; limit stages index `< λ` via Mathlib4 `v4.37.0`'s `Ordinal.ToType` (`Ordinal.ToType.mk` / `Ordinal.ToType.toOrd`).
   - `transfiniteSpiral` uses only the two fixed anchor atoms `uA, uM` (zero ordinal/nat counters in atoms); it preserves `Dynamics.HImageFinite` at every finite `n : ℕ` (`transfiniteSpiral_finite_hImageFinite`), grows at least as fast as `tetration2 n` (`tetration2 0 = 2`, `tetration2 (n + 1) = 2 ^ tetration2 n`, i.e., `2 ↑↑ (n + 1)` in standard Knuth up-arrow notation), breaks `Dynamics.HImageFinite` precisely at `Ordinal.omega0` (`transfiniteSpiral_escapes_hImageFinite`), dominates `Cardinal.beth α` at `Ordinal.omega0 + α` for every `α : Ordinal.{u}`, strictly beats cardinal addition and multiplication by any `κ ≤ memberCard (A α)` at and above `Ordinal.omega0`, and exceeds every `U : Hyperset.{u} A` with no surjection (`transfiniteSpiral_no_ceiling`).
   - `multiAgentTransfiniteNet` works for arbitrary `I : Type u`; `multiAgent_beth_surge` holds even for `IsEmpty I` (since `Macro 0 = {atom uM}` still initiates the powerset tower `1 → ≥2 → ≥4 → ... → ≥ℵ₀` at `ω`), while non-well-foundedness of `Macro α` requires `[Nonempty I]` (not claimed unguarded).
   - `diagonalRuleStep` and `diagonalRuleIter` diagonalize over arbitrary **`Type u`-small** operator families `R : J → Hyperset.{u} A → Hyperset.{u} A` (not `Type (u + 1)` proper-class families).
   - `damping_vs_transfiniteSurge_switch` formalizes explicit bidirectional mode switching on `DualModeState` via `SurgeMode`, involutive `toggleMode`, `dualModeStep`, and `dualModeHyperset`: `damped` mode contracts `phase` via `T_bal` (satisfying `lyapEnergy eqState ... ≤ (99/100)^n * lyapEnergy eqState ...`) with `stage` frozen and fixed point `sStar` at `phase = eqState`; `toggleMode sStar` enters `surge` mode with no fixed point and **at least `2 ^ κ`** member-cardinality growth per step (`2 ^ memberCard (dualModeHyperset uA uM (dualModeStep^[n] (toggleMode sStar))) ≤ memberCard (dualModeHyperset uA uM (dualModeStep^[n + 1] (toggleMode sStar)))`); `toggleMode` from any `surge` state re-freezes `stage` and re-engages the `(99/100)^n` exponential contraction bound.
3. **Categorical Lawvere & Winskel Full Category Equivalence Scope (`E6`)**:
   - Uses Mathlib4 `v4.37.0`'s non-deprecated `[CartesianMonoidalCategory C]` and `[MonoidalClosed C]` (`Mathlib.CategoryTheory.Monoidal.Closed.Cartesian`, `open scoped CategoryTheory.CartesianClosed`).
   - `WeaklyPointSurjective (f : A ⊗ A ⟶ B)` puts the parameter on the **right** factor (`lift (𝟙 A) (toUnit A ≫ a) ≫ f = h`), matching Mathlib4's `MonoidalClosed.uncurry : (Y ⟶ A ⟹ X) → (A ⊗ Y ⟶ X)`. `ccc_lawvere_recovers_type` instantiates `C = Type u` via `TypeCat.ofHom (fun p : α × α => f p.2 p.1)`.
   - `winskelEquivalence : CategoryTheory.Equivalence PESCat.{u} PrimeAlgDomCat.{u}` (and derived `winskelAdjunction`) upgrades `E2`'s object-level representation to a full **category-level equivalence** on **general Winskel partial morphisms** (`PESHom`: cause-covering + conflict/local-injectivity reflection) and **PrimeAlgDomHom** (preserving all pairwise-compatible suprema, binary compatible infima via stability `map_compat_inf`, and `prime_step_subsingleton`).
4. **Occurrence Nets & Engelfriet (1991) 1-Safe Petri Unfolding Scope (`E7`)**:
   - `IsOneSafe N m₀` enforces both `IsOrdinary N` (`∀ t p, pre t p ≤ 1 ∧ post t p ≤ 1`) and 1-boundedness of every reachable marking (`∀ m, Reachable N m₀ m → ∀ p, m p ≤ 1`).
   - `unfoldOccNet` / `unfoldPES` formalize Engelfriet's (1991) canonical branching-process unfolding for arbitrary **`[Finite P]`** nets (`T : Type u` arbitrary; handles empty presets, empty postsets, self-loops, identical-signature transitions, cycles, concurrency, and conflicts), proving `OccurrenceNet` structural soundness under `[Finite P]`, while **all three behavioral correspondence theorems — single-step simulation soundness (`unfold_soundness_step`), reachability simulation soundness (`unfold_soundness_reachable`), and marking completeness (`unfold_completeness_reachable : IsOneSafe N m₀ → ∀ m, Reachable N m₀ m → ∃ C, cutMarking C = m`) — hold under `[Finite P]` and `IsOneSafe N m₀`** (requiring no extra non-empty-preset hypothesis). Explicitly disclosed: under `IsOneSafe N m₀`, any empty-preset transition (`∀ p, pre t p = 0`) must have empty postset (`∀ p, post t p = 0`), so `fire N m t = m` reuses `C` (marking completeness is proved under `[Finite P]` and `IsOneSafe N m₀`, not single-step replay for repeated empty-preset no-ops).
   - `occNetToPES_pesToOccNet_iso` establishes the object-level round-trip `EventStructureIso ES (occNetToPES (pesToOccNet ES))`; categorical coreflection of *all* 1-safe Petri nets with Petri-net morphisms is outside scope.
   - `fivePhaseNet_twoToken_oneSafe_and_live` certifies `IsOneSafe ∧ Live` for `fivePhaseNet` at `m₀ = e₀ + e₂`, constructs the infinite 5-cyclic causal chain `chain : ℕ → ValidEvent` (`0, 4, 3, 2, 1, 0, ...`), and proves exact lifting into `PrimeAlgDomCat`: `(domChain n).val = principalCause X.es (chain n)` AND `(winskelUnitIso.hom.app X).toFun (chain n) = some ⟨domChain n, hp⟩` with `domChain n < domChain (n + 1)`.
5. **Kripke (1975) Strong Kleene `K₃` Truth Scope (`E8`)**:
   - Formalizes Strong Kleene `K₃` over `Code : Type u` with countable existential quantification `existsNat : (ℕ → KFormula Code) → KFormula Code` under the flat information order `infoLe` (`u ≤ f`, `u ≤ t`).
   - `kripkeStageFrom_stabilizes` certifies stabilization from any progressive seed strictly below the **cardinal-successor initial ordinal** `(Order.succ (Cardinal.mk Code)).ord` (e.g., `< ω₁` for `Code = ℕ`, `< n + 1` for finite `|Code| = n`) without large cardinals.
   - `groundedTruth` is the least fixed point, satisfies the exact `K₃` T-schema `groundedTruth M c = evalK3 (groundedTruth M) (M.decode c)`, and agrees with classical `evalBoolClassical` on every `IsTruthFree` formula. Every fixed point assigns `.u` to every Liar code (`liar_undefined_in_every_fixed_point` — paracomplete/gappy, not paraconsistent/dialetheic).
   - `standardModel` (`Code = ℕ`) witnesses 3 distinct fixed points on the Truth-Teller (`3` taking `.u`, `.t`, `.f` while Liar `2` stays `.u`), closure ordinal strictly exceeding `ω` (`stage k 4 = .u` for all `k : ℕ`, `stage ω 4 = .u`, `stage (ω + 1) 4 = .f`), and classical Lawvere/Tarski impossibility vs. `K₃` T-schema recovery.
6. **Frozen `26/26` Base Isolation**: All `26` frozen `v0.1.0` + `v0.2.0` files (`3` configs + `23` `.lean` files) verified live against the untouched published `v0.2.0` `SHA256SUMS.txt` (full log in §1.5).
7. **Documentary Audit Scope vs. Independent Reproduction**: This pack documents the local Windows Lean `v4.37.0` clean rebuild (`exit 0`, `0` warnings), static hygiene scan, live `26/26` `SHA256SUMS.txt` verification, and `311/311` triple kernel axiom outputs; independent clean-VM Linux Colab cross-OS 0-DIFF build reproduction and GitHub Actions CI run follow immediately upon `SEAL`.

---

## §1. Build, Static Hygiene, `26/26` `SHA256SUMS.txt` Verification & `311/311` Triple Axiom Ledger

### 1.1 New `v0.3.0` Additive Files (`6` files, `4879` LOC, `0` warnings, `0` `set_option`, `0` >100-char lines)

| File | LOC | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `Indra/Extensions/TransfiniteSurge.lean` | `1554` | `79851` | `05212129ADA5C4A2712C5548B773BA654CDBB4A6D00EBF305CE2BB8E29703CD9` |
| `Indra/Extensions/WinskelCategory.lean` | `1064` | `51519` | `7CC7CFE39E93D3BAAEF4985848D64C1579B1A4222E5B4B744436ACBD874B2641` |
| `Indra/Extensions/PetriUnfolding.lean` | `1318` | `65522` | `A06C4F3DDD3DC3507D3FB8C3FBF5918DACDC56ABBB59BD1C48C93F1C972B1C8B` |
| `Indra/Extensions/KripkeTruth.lean` | `754` | `32743` | `9F2D5E10B04E8048800347B8BDF29F8B79200C970E1967A7FE8E0D7E571C7604` |
| `Indra/Synthesis.lean` | `45` | `2700` | `2B9C0E162D350833A02C36BD62CF303E0E2B037B56FE7BCC02BB5D23CF34A564` |
| `Indra/AuditSynthesis.lean` | `144` | `7550` | `276401A477CDA06630C1373CFDBC334F06327C6968BD6BE1E1484E62EED07F9B` |

### 1.2 Verbatim Fresh Clean Rebuild Log (`Indra.Synthesis` + all `5` compiled `v0.3.0` units rebuilt from scratch)

```text
$ lake build Indra Indra.Extensions Indra.Synthesis  # clean rebuild of all 5 v0.3.0 targets, wall=13.7s, exit=0
✔ [4034/4043] Built Indra.Extensions.KripkeTruth (3.9s)
✔ [4036/4043] Built Indra.Extensions.WinskelCategory (4.5s)
✔ [4038/4043] Built Indra.Extensions.TransfiniteSurge (4.0s)
✔ [4040/4043] Built Indra.Extensions.PetriUnfolding (3.7s)
✔ [4042/4043] Built Indra.Synthesis (1.9s)
Build completed successfully (4043 jobs).
```

### 1.3 Verbatim Static Hygiene Scan Log (`6/6` New Files)

```text
Indra/Extensions/TransfiniteSurge.lean: 1554 LOC, 79851 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=05212129ADA5C4A2712C5548B773BA654CDBB4A6D00EBF305CE2BB8E29703CD9
Indra/Extensions/WinskelCategory.lean: 1064 LOC, 51519 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=7CC7CFE39E93D3BAAEF4985848D64C1579B1A4222E5B4B744436ACBD874B2641
Indra/Extensions/PetriUnfolding.lean: 1318 LOC, 65522 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=A06C4F3DDD3DC3507D3FB8C3FBF5918DACDC56ABBB59BD1C48C93F1C972B1C8B
Indra/Extensions/KripkeTruth.lean: 754 LOC, 32743 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=9F2D5E10B04E8048800347B8BDF29F8B79200C970E1967A7FE8E0D7E571C7604
Indra/Synthesis.lean: 45 LOC, 2700 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=2B9C0E162D350833A02C36BD62CF303E0E2B037B56FE7BCC02BB5D23CF34A564
Indra/AuditSynthesis.lean: 144 LOC, 7550 B, BOM=False, CRLF=0, >100=0, hits={}, SHA256=276401A477CDA06630C1373CFDBC334F06327C6968BD6BE1E1484E62EED07F9B
TOTAL_V030_LOC=4879 (6 files, 0 warnings, 0 forbidden tokens, 0 set_option, 0 >100)
```

### 1.4 Triple Independent `#print axioms` Digests (`311/311` Total; `v0.1.0` & `v0.2.0` Match Prior Linux Colab Bit-for-Bit)

```text
v0.1.0_Audit (Indra/Audit.lean): total=128, buckets={'[propext, Quot.sound]': 22, '[propext]': 6, '[propext, Classical.choice, Quot.sound]': 91, 'zero': 6, '[Quot.sound]': 3}, SHA256=C9B6B6142EAA51F0FB166BB3FE2DEF88F90330FBE64596D7BC1F281482A00321
v0.2.0_AuditExtensions (Indra/AuditExtensions.lean): total=76, buckets={'[propext, Classical.choice, Quot.sound]': 63, '[propext, Quot.sound]': 4, '[propext]': 3, 'zero': 6}, SHA256=AF91DAF67F1BC499894443167B67BEC3DB1F7EDCFDAB8317A87EBB9C65BDF8D4
v0.3.0_AuditSynthesis (Indra/AuditSynthesis.lean): total=107, buckets={'[propext, Classical.choice, Quot.sound]': 80, 'zero': 17, '[propext]': 3, '[propext, Quot.sound]': 1, '[Classical.choice]': 1, '[propext, Classical.choice]': 5}, SHA256=218F698243CC9D1EBD2C2FE2A6C94594C1E5ADF418C35D6CB443F8830845324F
```

### 1.5 Live `26/26` Verification Against Published `v0.2.0` `SHA256SUMS.txt` (0 Bytes Changed)

```text
# Live SHA-256 verification of all 26 frozen source/config files against published v0.2.0 SHA256SUMS.txt
# Source manifest: SHA256SUMS.txt (SHA-256=48AA76B4C24CB8830DF71E67F976771179BE7CB91DD256B20C0C62DA2ADD7E80, 37 entries from v0.2.0 commit 36eb1a50 / DOI 10.5281/zenodo.25828273)
OK  EAB29041954E96F697FC1627D0787EBD6A4170153E2839B199D990E1A8025E2E  lakefile.toml  (== SHA256SUMS.txt)
OK  32041A819F6CAE66777E74D0192FE085ACA70CF6933C88130CE8A5A15166341E  lean-toolchain  (== SHA256SUMS.txt)
OK  D9E3342977E6E28499156FF3056001ED68D219B85180DB29D3AD1D19D46475D5  lake-manifest.json  (== SHA256SUMS.txt)
OK  C024942AD861159F977286BAAF7245683C4DF53A0341AAF65E46B946DB062C1B  Indra.lean  (== SHA256SUMS.txt)
OK  6348AFB3FB4D665F1818F3B0498496E910E7F54E025C73C4A18B03F456DAA021  Indra/Audit.lean  (== SHA256SUMS.txt)
OK  390D4F53C078B7ACFAEE159A7BE0D2AC81AB393298135905877F780E2645D067  Indra/Extensions.lean  (== SHA256SUMS.txt)
OK  7B19FCCA8A3F631010BCDC094688C5B659364484AAE320BC8C27AED9351586B7  Indra/AuditExtensions.lean  (== SHA256SUMS.txt)
OK  E840C431CC7F3C7C75606FBDCEE3B93C215AB4875C093A0AD510A0839992ADDB  Indra/Hyperset/Graph.lean  (== SHA256SUMS.txt)
OK  741633899283862A47851F26B283906E1B068EA2AC9D214BD4F472962335C6C5  Indra/Hyperset/Bisim.lean  (== SHA256SUMS.txt)
OK  25B32F8EC8A84ACCF27FDBEFDC61BEC124573D4AD5717A55F1890D2B580B3A91  Indra/Hyperset/SolutionLemma.lean  (== SHA256SUMS.txt)
OK  90F666246D4225150BB356D6D679F5D52AD1DAF2BF8A71769DF3FA73371FE0D3  Indra/Hyperset/ZFAU.lean  (== SHA256SUMS.txt)
OK  705CAA153ACA5EE37885A10624C5A71431E7D0CC0E571855E09E0412C27A7627  Indra/Hyperset/WFEmbed.lean  (== SHA256SUMS.txt)
OK  5B9C691597C92E3BC9B4286DE1EA0EF4AB1E33DA6555A97BBD701CF401374A41  Indra/Mirror/CollapseDichotomy.lean  (== SHA256SUMS.txt)
OK  0F30F80EE1F3608D8D1042A6306450FF2F22ADDAD3EBB48FFF070164B72F07F9  Indra/Mirror/ZFCMinusModel.lean  (== SHA256SUMS.txt)
OK  4E042A2862C56D7CE7178E7A5AF378D7ED1AFF4DE74B368B124B4B5D918DE2A6  Indra/Mirror/RiegerBernays.lean  (== SHA256SUMS.txt)
OK  78E1436CF1C6408124D32B0F1D1C78211414219853D4BAC341D06C75F772DEFE  Indra/Expansion/HilbertCollapse.lean  (== SHA256SUMS.txt)
OK  514E9782678115B25EDB9EA7C64B307EB622B392B306F828F1693650B63FB5AB  Indra/Expansion/ModalLogic.lean  (== SHA256SUMS.txt)
OK  76F8DA440FEF0010CF60CD7170749FDAF9F0258A05F12575EFC5F7A9C285DC8A  Indra/Expansion/Fumigation.lean  (== SHA256SUMS.txt)
OK  1C28C9A679F6EDC7E46B0174DD74CF87191113244F24DD13F671AF50F06714F5  Indra/Dynamics/LawvereRosen.lean  (== SHA256SUMS.txt)
OK  15C4D4024FBD65879D46AD5A9F66B8FB9E4456D5C2AFFB64AF88360CE434DA0D  Indra/Dynamics/PhaseGapOptic.lean  (== SHA256SUMS.txt)
OK  24E82E39CFF43965CDC56028F02D2EDCBA61AA55337CC9904AC24B065CF97509  Indra/Dynamics/SeveringWF.lean  (== SHA256SUMS.txt)
OK  750C348653E8706379CA9F33C21A8F96296F7B6B447EF1F11D76D23393A9BA78  Indra/Epistemic/SituationFrame.lean  (== SHA256SUMS.txt)
OK  C314C67AA8B2552471C930A2D340A214D36493B4A195F504D9F3972D0731397D  Indra/Epistemic/BarwiseCommonKnowledge.lean  (== SHA256SUMS.txt)
OK  46600406CBB459BEF0F6F4FEC70E742A6D0A19D8344E6C353ABE810DB475C4F7  Indra/Extensions/FullBoffaModel.lean  (== SHA256SUMS.txt)
OK  EAFAD32E169F270BED3EB966C08BE7B289D18EC1D3D141AFF6C9B059C074A148  Indra/Extensions/PrimeEventNet.lean  (== SHA256SUMS.txt)
OK  2E9297E46EEE0EAC595E9360D6A23D2518E6C1A032D0575FB754D4222F6FA89A  Indra/Extensions/FiveElementDamping.lean  (== SHA256SUMS.txt)
RESULT: 26/26 FROZEN SOURCE/CONFIG FILES EXACT MATCH AGAINST PUBLISHED v0.2.0 SHA256SUMS.txt (0 BYTES CHANGED)
```

---

## §2. `E5` Verbatim Public Definitions & Theorem Signatures (`Indra/Extensions/TransfiniteSurge.lean`)

```lean
-- L56
theorem small_members {A : Type u} (x : Hyperset.{u} A) :
    Small.{u} {y : Hyperset.{u} A // Mem y x} :=

-- L61
noncomputable def memberCard {A : Type u} (x : Hyperset.{u} A) : Cardinal.{u} :=
  Cardinal.mk (@Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x))

-- L65
noncomputable def memberEquiv {A : Type u} (x : Hyperset.{u} A) :
    {y : Hyperset.{u} A // Mem y x} ≃
      @Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x) :=
  @equivShrink {y : Hyperset.{u} A // Mem y x} (small_members x)

-- L82
theorem memberCard_le_of_mem_imp {A : Type u} {x y : Hyperset.{u} A}
    (h : ∀ z, Mem z x → Mem z y) : memberCard x ≤ memberCard y := by

-- L97
theorem two_pow_memberCard_le_powerset {A : Type u} (x : Hyperset.{u} A) :
    2 ^ memberCard x ≤ memberCard (powerset x) := by

-- L118
theorem memberCard_lt_powerset {A : Type u} (x : Hyperset.{u} A) :
    memberCard x < memberCard (powerset x) :=

-- L123
theorem memberCard_not_surj_of_lt {A : Type u} {x y : Hyperset.{u} A}
    (h : memberCard x < memberCard y) :
    ¬ ∃ f : {z : Hyperset.{u} A // Mem z x} → {z : Hyperset.{u} A // Mem z y},
      Function.Surjective f := by

-- L143
inductive TwoIdx : Type u
  | a
  | m

-- L149
def twoAtomSys {A : Type u} (uA uM : A) {PA PM : Type u}
    (pA : PA → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    FlatSystem.{u} A TwoIdx.{u} where
  edge i j := i ≠ j
  Param
    | .a => PUnit.{u + 1} ⊕ PA
    | .m => PUnit.{u + 1} ⊕ PM
  param
    | .a => Sum.elim (fun _ => atom uA) pA
    | .m => Sum.elim (fun _ => atom uM) pM

-- L161
noncomputable def twoAtomSol {A : Type u} (uA uM : A) {PA PM : Type u}
    (pA : PA → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let sol := Classical.choose (solution_exists (twoAtomSys uA uM pA pM))
  (sol .a, sol .m)

-- L208
noncomputable abbrev PowIdx {A : Type u} (x : Hyperset.{u} A) : Type u :=
  @Shrink.{u} {s : Hyperset.{u} A // Mem s (powerset x)} (small_members (powerset x))

-- L212
noncomputable def powEl {A : Type u} (x : Hyperset.{u} A) (p : PowIdx x) :
    Hyperset.{u} A :=
  ((@equivShrink _ (small_members (powerset x))).symm p).val

-- L240
noncomputable def spiralLimitParam {A : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, Hyperset.{u} A × Hyperset.{u} A) (side : Bool) :
    l.ToType ⊕ (Σ i : l.ToType, PowIdx (if side then (f i.toOrd.val i.toOrd.property).2
      else (f i.toOrd.val i.toOrd.property).1)) → Hyperset.{u} A
  | .inl i =>
      if side then (f i.toOrd.val i.toOrd.property).2 else (f i.toOrd.val i.toOrd.property).1
  | .inr ⟨i, p⟩ =>
      powEl (if side then (f i.toOrd.val i.toOrd.property).2
        else (f i.toOrd.val i.toOrd.property).1) p

-- L251
noncomputable def transfiniteSpiral {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Hyperset.{u} A × Hyperset.{u} A :=
  Ordinal.limitRecOn α
    (motive := fun _ => Hyperset.{u} A × Hyperset.{u} A)
    (twoAtomSol uA uM (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim)
    (fun _ prev => twoAtomSol uA uM (powEl prev.1) (powEl prev.2))
    (fun _ _ f => twoAtomSol uA uM (spiralLimitParam f false) (spiralLimitParam f true))

-- L352
theorem transfiniteSpiral_isSet {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    IsSet (transfiniteSpiral uA uM α).1 ∧ IsSet (transfiniteSpiral uA uM α).2 := by

-- L360
theorem transfiniteSpiral_mutual_mem {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Mem (transfiniteSpiral uA uM α).2 (transfiniteSpiral uA uM α).1 ∧
    Mem (transfiniteSpiral uA uM α).1 (transfiniteSpiral uA uM α).2 := by

-- L375
theorem transfiniteSpiral_not_wf {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    ¬ IsWF (transfiniteSpiral uA uM α).1 ∧ ¬ IsWF (transfiniteSpiral uA uM α).2 := by

-- L395
theorem transfiniteSpiral_atom_separation {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (α : Ordinal.{u}) :
    Mem (atom uA) (transfiniteSpiral uA uM α).1 ∧
    ¬ Mem (atom uA) (transfiniteSpiral uA uM α).2 ∧
    Mem (atom uM) (transfiniteSpiral uA uM α).2 ∧
    ¬ Mem (atom uM) (transfiniteSpiral uA uM α).1 := by

-- L447
theorem transfiniteSpiral_succ_cantor_jump {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    2 ^ memberCard (transfiniteSpiral uA uM α).1 ≤
      memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧
    2 ^ memberCard (transfiniteSpiral uA uM α).2 ≤
      memberCard (transfiniteSpiral uA uM (α + 1)).2 := by

-- L476
theorem transfiniteSpiral_limit_absorbs {A : Type u} (uA uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) {β : Ordinal.{u}} (hβ : β < l) :
    Mem (transfiniteSpiral uA uM β).1 (transfiniteSpiral uA uM l).1 ∧
    2 ^ memberCard (transfiniteSpiral uA uM β).1 ≤
      memberCard (transfiniteSpiral uA uM l).1 :=

-- L485
theorem transfiniteSpiral_strictMono_card {A : Type u} (uA uM : A) {β α : Ordinal.{u}}
    (h : β < α) :
    memberCard (transfiniteSpiral uA uM β).1 < memberCard (transfiniteSpiral uA uM α).1 ∧
    memberCard (transfiniteSpiral uA uM β).2 < memberCard (transfiniteSpiral uA uM α).2 := by

-- L510
theorem transfiniteSpiral_all_distinct {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    {β α : Ordinal.{u}} (h : β < α) :
    (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).1 ∧
    (transfiniteSpiral uA uM β).2 ≠ (transfiniteSpiral uA uM α).2 ∧
    (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).2 := by

-- L524
def tetration2 : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ tetration2 n

-- L554
theorem transfiniteSpiral_finite_tetration {A : Type u} (uA uM : A) (n : ℕ) :
    (tetration2 n : Cardinal.{u}) ≤ memberCard (transfiniteSpiral uA uM n).1 := by

-- L608
theorem transfiniteSpiral_omega_infinite {A : Type u} (uA uM : A) :
    Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM Ordinal.omega0).1 :=

-- L613
theorem transfiniteSpiral_beth_dominates {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).1 ∧
    Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).2 := by

-- L642
theorem transfiniteSpiral_beats_hilbert_duplication {A : Type u} (uA uM : A)
    {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) {κ : Cardinal.{u}}
    (hκ : κ ≤ memberCard (transfiniteSpiral uA uM α).1) :
    memberCard (transfiniteSpiral uA uM α).1 + κ <
      memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧
    memberCard (transfiniteSpiral uA uM α).1 * κ <
      memberCard (transfiniteSpiral uA uM (α + 1)).1 := by

-- L706
theorem transfiniteSpiral_no_ceiling {A : Type u} (uA uM : A) (U : Hyperset.{u} A) :
    ∃ α : Ordinal.{u}, memberCard U < memberCard (transfiniteSpiral uA uM α).1 ∧
      ¬ ∃ f : {z : Hyperset.{u} A // Mem z U} →
        {z : Hyperset.{u} A // Mem z (transfiniteSpiral uA uM α).1},
        Function.Surjective f := by

-- L787
theorem transfiniteSpiral_finite_hImageFinite {A : Type u} (uA uM : A) (n : ℕ) :
    Dynamics.HImageFinite (transfiniteSpiral uA uM n).1 ∧
    Dynamics.HImageFinite (transfiniteSpiral uA uM n).2 := by

-- L841
theorem transfiniteSpiral_escapes_hImageFinite {A : Type u} (uA uM : A) :
    ¬ Dynamics.HImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1 := by

-- L860
def multiAgentSys {A I : Type u} (anchor : I → A) (uM : A)
    (PA : I → Type u) (PM : Type u)
    (pA : ∀ i, PA i → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    FlatSystem.{u} A (Option I) where
  edge x y := x ≠ y
  Param
    | none => PUnit.{u + 1} ⊕ PM
    | some i => PUnit.{u + 1} ⊕ PA i
  param
    | none => Sum.elim (fun _ => atom uM) pM
    | some i => Sum.elim (fun _ => atom (anchor i)) (pA i)

-- L873
noncomputable def multiAgentSol {A I : Type u} (anchor : I → A) (uM : A)
    {PA : I → Type u} {PM : Type u}
    (pA : ∀ i, PA i → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    (I → Hyperset.{u} A) × Hyperset.{u} A :=
  let sol := Classical.choose (solution_exists (multiAgentSys anchor uM PA PM pA pM))
  (fun i => sol (some i), sol none)

-- L922
noncomputable def maLimitAgentParam {A I : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, (I → Hyperset.{u} A) × Hyperset.{u} A) (i : I) :
    l.ToType ⊕ (Σ k : l.ToType, PowIdx ((f k.toOrd.val k.toOrd.property).1 i)) → Hyperset.{u} A
  | .inl k => (f k.toOrd.val k.toOrd.property).1 i
  | .inr ⟨k, p⟩ => powEl ((f k.toOrd.val k.toOrd.property).1 i) p

-- L929
noncomputable def maLimitMacroParam {A I : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, (I → Hyperset.{u} A) × Hyperset.{u} A) :
    l.ToType ⊕ (Σ k : l.ToType, PowIdx (f k.toOrd.val k.toOrd.property).2) → Hyperset.{u} A
  | .inl k => (f k.toOrd.val k.toOrd.property).2
  | .inr ⟨k, p⟩ => powEl (f k.toOrd.val k.toOrd.property).2 p

-- L937
noncomputable def multiAgentTransfiniteNet {A I : Type u} (anchor : I → A) (uM : A)
    (α : Ordinal.{u}) : (I → Hyperset.{u} A) × Hyperset.{u} A :=
  Ordinal.limitRecOn α
    (motive := fun _ => (I → Hyperset.{u} A) × Hyperset.{u} A)
    (multiAgentSol anchor uM (fun _ => (PEmpty.elim : PEmpty.{u + 1} → _))
      (PEmpty.elim : PEmpty.{u + 1} → _))
    (fun _ prev => multiAgentSol anchor uM (fun i => powEl (prev.1 i)) (powEl prev.2))
    (fun _ _ f => multiAgentSol anchor uM (maLimitAgentParam f) (maLimitMacroParam f))

-- L1050
theorem multiAgent_mutual_mem {A I : Type u} (anchor : I → A) (uM : A) :
    (∀ α i, Mem (multiAgentTransfiniteNet anchor uM α).2
        ((multiAgentTransfiniteNet anchor uM α).1 i) ∧
      Mem ((multiAgentTransfiniteNet anchor uM α).1 i)
        (multiAgentTransfiniteNet anchor uM α).2) ∧
    (∀ α i j, i ≠ j → Mem ((multiAgentTransfiniteNet anchor uM α).1 j)
      ((multiAgentTransfiniteNet anchor uM α).1 i)) := by

-- L1076
theorem multiAgent_atom_isolation {A I : Type u} {anchor : I → A} {uM : A}
    (hinj : Function.Injective anchor) (hM : ∀ i, anchor i ≠ uM) :
    (∀ α i j, Mem (atom (anchor i)) ((multiAgentTransfiniteNet anchor uM α).1 j) ↔ i = j) ∧
    (∀ α i, ¬ Mem (atom (anchor i)) (multiAgentTransfiniteNet anchor uM α).2) ∧
    (∀ α i, ¬ Mem (atom uM) ((multiAgentTransfiniteNet anchor uM α).1 i)) := by

-- L1156
theorem multiAgent_pairwise_distinct {A I : Type u} {anchor : I → A} {uM : A}
    (hinj : Function.Injective anchor) (hM : ∀ i, anchor i ≠ uM) :
    (∀ α i j, i ≠ j → (multiAgentTransfiniteNet anchor uM α).1 i ≠
      (multiAgentTransfiniteNet anchor uM α).1 j) ∧
    (∀ α i, (multiAgentTransfiniteNet anchor uM α).1 i ≠
      (multiAgentTransfiniteNet anchor uM α).2) := by

-- L1258
theorem multiAgent_beth_surge {A I : Type u} (anchor : I → A) (uM : A) (α : Ordinal.{u}) :
    (∀ i, Cardinal.beth α ≤
      memberCard ((multiAgentTransfiniteNet anchor uM (Ordinal.omega0 + α)).1 i)) ∧
    Cardinal.beth α ≤ memberCard (multiAgentTransfiniteNet anchor uM (Ordinal.omega0 + α)).2 := by

-- L1286
noncomputable def familyUnionSys {A J : Type u}
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    FlatSystem.{u} A PUnit.{u + 1} where
  edge _ _ := False
  Param _ := @Shrink.{u} {z : Hyperset.{u} A // Mem z x} (small_members x) ⊕
    (Σ j : J, @Shrink.{u} {z : Hyperset.{u} A // Mem z (R j x)} (small_members (R j x)))
  param _ := Sum.elim (fun p => ((memberEquiv x).symm p).val)
    (fun jp => ((memberEquiv (R jp.1 x)).symm jp.2).val)

-- L1296
noncomputable def familyUnion {A J : Type u}
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Classical.choose (solution_exists (familyUnionSys R x)) PUnit.unit

-- L1317
noncomputable def diagonalRuleStep {A J : Type u} (uA uM : A)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let U := familyUnion R x
  twoAtomSol uA uM (powEl U) (powEl U)

-- L1324
theorem diagonalRuleStep_mutual_mem {A J : Type u} {uA uM : A} (hne : uA ≠ uM)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    Mem (diagonalRuleStep uA uM R x).2 (diagonalRuleStep uA uM R x).1 ∧
    Mem (diagonalRuleStep uA uM R x).1 (diagonalRuleStep uA uM R x).2 ∧
    Mem (atom uA) (diagonalRuleStep uA uM R x).1 ∧
    ¬ Mem (atom uA) (diagonalRuleStep uA uM R x).2 ∧
    Mem (atom uM) (diagonalRuleStep uA uM R x).2 ∧
    ¬ Mem (atom uM) (diagonalRuleStep uA uM R x).1 := by

-- L1350
theorem diagonalRuleStep_dominates_family {A J : Type u} (uA uM : A)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    memberCard x < memberCard (diagonalRuleStep uA uM R x).1 ∧
    ∀ j : J, memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 ∧
      (diagonalRuleStep uA uM R x).1 ≠ R j x := by

-- L1366
noncomputable def diagonalRuleIter {A : Type u} (uA uM : A) {J : ℕ → Type u}
    (R : ∀ n, J n → Hyperset.{u} A → Hyperset.{u} A) (x₀ : Hyperset.{u} A) :
    ℕ → Hyperset.{u} A
  | 0 => x₀
  | n + 1 =>
      (diagonalRuleStep uA uM
        (fun p : Σ k : Fin (n + 1), Σ _ : Fin (n + 1), J k.val =>
          fun _ => R p.1.val p.2.2 (diagonalRuleIter uA uM R x₀ p.2.1.val))
        (diagonalRuleIter uA uM R x₀ n)).1
termination_by n => n
decreasing_by
  · exact p.2.1.isLt
  · exact Nat.lt_succ_self n

-- L1382
theorem ruleSpace_strict_escalation {A : Type u} (uA uM : A) {J : ℕ → Type u}
    (R : ∀ n, J n → Hyperset.{u} A → Hyperset.{u} A) (x₀ : Hyperset.{u} A) :
    StrictMono (fun n => memberCard (diagonalRuleIter uA uM R x₀ n)) ∧
    ∀ n : ℕ, ∀ k ≤ n, ∀ m ≤ n, ∀ j : J k,
      memberCard (R k j (diagonalRuleIter uA uM R x₀ m)) <
        memberCard (diagonalRuleIter uA uM R x₀ (n + 1)) := by

-- L1405
inductive SurgeMode : Type
  | damped
  | surge
  deriving DecidableEq

-- L1412
structure DualModeState (E : Type v) where
  /-- Active dynamical regime (`damped` vs. `surge`). -/
  mode : SurgeMode
  /-- Five-phase real state vector governed by `T_bal` in `damped` mode. -/
  phase : Fin 5 → ℝ
  /-- Ordinal stage along `transfiniteSpiral` advanced in `surge` mode. -/
  stage : Ordinal.{u}
  /-- Preserved auxiliary environment. -/
  env : E

-- L1424
def toggleMode {E : Type v} (s : DualModeState.{u, v} E) : DualModeState.{u, v} E :=
  { s with mode := match s.mode with | .damped => .surge | .surge => .damped }

-- L1430
noncomputable def dualModeStep {E : Type v} (s : DualModeState.{u, v} E) :
    DualModeState.{u, v} E :=
  match s.mode with
  | .damped => { s with phase := T_bal s.phase }
  | .surge => { s with stage := s.stage + 1 }

-- L1437
noncomputable def dualModeHyperset {A : Type u} {E : Type v} (uA uM : A)
    (s : DualModeState.{u, v} E) : Hyperset.{u} A :=
  (transfiniteSpiral uA uM s.stage).1

-- L1474
theorem damping_vs_transfiniteSurge_switch {A : Type u} (uA uM : A) {E : Type v} (e : E) :
    (∀ s : DualModeState.{u, v} E,
      toggleMode (toggleMode s) = s ∧ (toggleMode s).mode ≠ s.mode) ∧
    ((∀ s : DualModeState.{u, v} E, s.mode = .damped → ∀ n : ℕ,
        (dualModeStep^[n] s).mode = .damped ∧
        (dualModeStep^[n] s).stage = s.stage ∧
        lyapEnergy eqState (dualModeStep^[n] s).phase ≤
          (99 / 100) ^ n * lyapEnergy eqState s.phase) ∧
      (∃ sStar : DualModeState.{u, v} E,
        sStar.mode = .damped ∧ sStar.phase = eqState ∧ dualModeStep sStar = sStar ∧
        (let L : Dynamics.PutGetLens (DualModeState.{u, v} E) (Fin 5 → ℝ) :=
          ⟨⟨DualModeState.phase, fun s a => { s with phase := a }⟩, fun _ _ => rfl⟩
         sStar = L.put sStar (T_bal (L.get sStar))) ∧
        (toggleMode sStar).mode = .surge ∧
        (∀ n : ℕ, 2 ^ memberCard (dualModeHyperset uA uM (dualModeStep^[n] (toggleMode sStar))) ≤
          memberCard (dualModeHyperset uA uM (dualModeStep^[n + 1] (toggleMode sStar)))))) ∧
    ((∀ s : DualModeState.{u, v} E, s.mode = .surge → dualModeStep s ≠ s) ∧
      (∀ s : DualModeState.{u, v} E, s.mode = .surge → ∀ n : ℕ,
        (dualModeStep^[n] (toggleMode s)).mode = .damped ∧
        (dualModeStep^[n] (toggleMode s)).stage = s.stage ∧
        lyapEnergy eqState (dualModeStep^[n] (toggleMode s)).phase ≤
          (99 / 100) ^ n * lyapEnergy eqState s.phase) ∧
      (∀ n : ℕ, Dynamics.HImageFinite (transfiniteSpiral uA uM n).1 ∧
        Dynamics.HImageFinite (transfiniteSpiral uA uM n).2) ∧
      ¬ Dynamics.HImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1 ∧
      (∀ α : Ordinal.{u},
        Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).1 ∧
        Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).2) ∧
      (∀ U : Hyperset.{u} A, ∃ α : Ordinal.{u},
        memberCard U < memberCard (transfiniteSpiral uA uM α).1 ∧
        ¬ ∃ f : {z : Hyperset.{u} A // Mem z U} →
          {z : Hyperset.{u} A // Mem z (transfiniteSpiral uA uM α).1},
          Function.Surjective f) ∧
      (∀ {J : Type u} (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A),
        memberCard x < memberCard (diagonalRuleStep uA uM R x).1 ∧
        ∀ j : J, memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 ∧
          (diagonalRuleStep uA uM R x).1 ≠ R j x)) := by
```

---

## §3. `E6` Verbatim Public Definitions & Theorem Signatures (`Indra/Extensions/WinskelCategory.lean`)

```lean
-- L54
def WeaklyPointSurjective {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (f : A ⊗ A ⟶ B) : Prop :=
  ∀ h : A ⟶ B, ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = h

-- L61
theorem ccc_lawvere_fixed_point {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (f : A ⊗ A ⟶ B) (hf : WeaklyPointSurjective f) (g : B ⟶ B) :
    ∃ b : 𝟙_ C ⟶ B, b ≫ g = b := by

-- L84
theorem ccc_lawvere_exponential {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    {A B : C} (f : A ⟶ (A ⟹ B))
    (hf : ∀ k : 𝟙_ C ⟶ (A ⟹ B), ∃ a : 𝟙_ C ⟶ A, a ≫ f = k) :
    WeaklyPointSurjective (MonoidalClosed.uncurry f) ∧
    ∀ g : B ⟶ B, ∃ b : 𝟙_ C ⟶ B, b ≫ g = b := by

-- L112
theorem ccc_lawvere_obstruction {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (δ : B ⟶ B) (hno : ∀ b : 𝟙_ C ⟶ B, b ≫ δ ≠ b) :
    ¬ ∃ f : A ⊗ A ⟶ B, WeaklyPointSurjective f := by

-- L121
theorem ccc_lawvere_exponential_obstruction {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    {A B : C} (δ : B ⟶ B) (hno : ∀ b : 𝟙_ C ⟶ B, b ≫ δ ≠ b) :
    ¬ ∃ f : A ⟶ (A ⟹ B), ∀ k : 𝟙_ C ⟶ (A ⟹ B), ∃ a : 𝟙_ C ⟶ A, a ≫ f = k := by

-- L131
theorem ccc_lawvere_recovers_type {α β : Type u} (f : α → α → β)
    (hsurj : Function.Surjective f) :
    WeaklyPointSurjective (C := Type u) (A := α) (B := β)
      (TypeCat.ofHom fun p : α × α => f p.2 p.1) ∧
    ∀ g : β → β, ∃ b : β, g b = b := by

-- L149
structure CatPutGetLens {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    (M A : C) where
  /-- Observation morphism extracting the view `A` from the state `M`. -/
  get : M ⟶ A
  /-- Update morphism combining the current state `M` with a new view `A`. -/
  put : M ⊗ A ⟶ M
  /-- PutGet law: observing immediately after updating returns the supplied view. -/
  put_get : put ≫ get = snd M A

-- L161
theorem cat_lens_zero_phase_gap_impossible {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] {M A : C} (L : CatPutGetLens M A)
    (act : A ⟶ A) (hno : ∀ a : 𝟙_ C ⟶ A, a ≫ act ≠ a) :
    ¬ ∃ m : 𝟙_ C ⟶ M, m = lift m (m ≫ L.get ≫ act) ≫ L.put := by

-- L185
structure PESCat : Type (u + 1) where
  /-- Underlying event type. -/
  Event : Type u
  /-- Prime event structure data on `Event`. -/
  es : PrimeEventStructure Event

-- L192
structure PrimeAlgDomCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Partial order structure on `Carrier`. -/
  instOrder : PartialOrder Carrier
  /-- Prime algebraic domain data on `Carrier`. -/
  dom : @PrimeAlgebraicDomain Carrier instOrder

-- L200
instance instPartialOrderPrimeAlgDomCat (X : PrimeAlgDomCat.{u}) : PartialOrder X.Carrier :=
  X.instOrder

-- L205
def primePred {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) (p : D) : D :=
  dom.sup {q : D | dom.IsCompletePrime q ∧ q < p}
    (fun _ h₁ _ h₂ => ⟨p, le_of_lt h₁.2, le_of_lt h₂.2⟩)

-- L209
theorem primePred_le {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) (p : D) :
    primePred dom p ≤ p :=

-- L213
theorem primePred_configDomain_val {E : Type u} (ES : PrimeEventStructure E) (e : E) :
    (primePred (configDomain ES) ⟨principalCause ES e, principalCause_isConfig ES e⟩).val =
      {d : E | ES.le d e ∧ d ≠ e} := by

-- L246
structure PESHom (X Y : PESCat.{u}) : Type u where
  /-- Partial map on events. -/
  toFun : X.Event → Option Y.Event
  /-- Every causal predecessor of an image event is itself covered by a causal predecessor. -/
  cause_cover : ∀ e₁ e₂, toFun e₁ = some e₂ → ∀ d₂, Y.es.le d₂ e₂ →
    ∃ d₁, X.es.le d₁ e₁ ∧ toFun d₁ = some d₂
  /-- Conflicts and distinct collisions reflect to conflicts in the source. -/
  conflict_reflect : ∀ e₁ e₁' e₂ e₂', toFun e₁ = some e₂ → toFun e₁' = some e₂' →
    (Y.es.conflict e₂ e₂' ∨ (e₂ = e₂' ∧ e₁ ≠ e₁')) → X.es.conflict e₁ e₁'

-- L257
instance instCategoryPESCat : Category.{u} PESCat.{u} where
  Hom := PESHom
  id _ :=
    { toFun := some
      cause_cover := fun _ _ h d₂ hd₂ =>
        ⟨d₂, (Option.some.inj h) ▸ hd₂, rfl⟩
      conflict_reflect := fun _ _ _ _ h₁ h₂ hc => by
        cases h₁; cases h₂
        rcases hc with hconf | ⟨heq, hne⟩
        · exact hconf
        · exact absurd heq hne }
  comp f g :=
    { toFun := fun e₁ => (f.toFun e₁).bind g.toFun
      cause_cover := fun e₁ e₃ h d₃ hd₃ => by
        cases hf : f.toFun e₁ with
        | none => simp [hf] at h
        | some e₂ =>
          simp only [hf, Option.bind_some] at h
          rcases g.cause_cover e₂ e₃ h d₃ hd₃ with ⟨d₂, hd₂, hg₂⟩
          rcases f.cause_cover e₁ e₂ hf d₂ hd₂ with ⟨d₁, hd₁, hf₁⟩
          exact ⟨d₁, hd₁, by simp [hf₁, hg₂]⟩
      conflict_reflect := fun e₁ e₁' e₃ e₃' h₁ h₁' hc => by
        cases hf₁ : f.toFun e₁ with
        | none => simp [hf₁] at h₁
        | some e₂ =>
          cases hf₁' : f.toFun e₁' with
          | none => simp [hf₁'] at h₁'
          | some e₂' =>
            simp only [hf₁, Option.bind_some] at h₁
            simp only [hf₁', Option.bind_some] at h₁'
            rcases hc with hconf | ⟨heq, hne⟩
            · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁'
                (Or.inl (g.conflict_reflect e₂ e₂' e₃ e₃' h₁ h₁' (Or.inl hconf)))
            · by_cases he₂ : e₂ = e₂'
              · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁' (Or.inr ⟨he₂, hne⟩)
              · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁'
                  (Or.inl (g.conflict_reflect e₂ e₂' e₃ e₃' h₁ h₁' (Or.inr ⟨heq, he₂⟩))) }
  id_comp _ := by apply PESHom.ext; funext e; rfl
  comp_id f := by
    apply PESHom.ext; funext e
    change (f.toFun e).bind some = f.toFun e
    cases f.toFun e <;> rfl
  assoc f g h := by
    apply PESHom.ext; funext e
    change ((f.toFun e).bind g.toFun).bind h.toFun =
  -- ... (body truncated)

-- L309
structure PrimeAlgDomHom (X Y : PrimeAlgDomCat.{u}) : Type u where
  /-- Underlying map on domain carriers. -/
  toFun : X.Carrier → Y.Carrier
  /-- Preservation of pairwise-compatible suprema. -/
  map_sup : ∀ (S : Set X.Carrier) (hS : PairwiseCompat S),
    ∃ hIm : PairwiseCompat (toFun '' S),
      toFun (X.dom.sup S hS) = Y.dom.sup (toFun '' S) hIm
  /-- Stability (binary compatible-infimum preservation) phrased via lower bounds. -/
  map_compat_inf : ∀ x y : X.Carrier, Compat x y →
    ∀ z : Y.Carrier, z ≤ toFun x → z ≤ toFun y →
      ∃ w : X.Carrier, w ≤ x ∧ w ≤ y ∧ z ≤ toFun w
  /-- Each complete prime step introduces at most one new complete prime in the codomain. -/
  prime_step_subsingleton : ∀ p : X.Carrier, X.dom.IsCompletePrime p →
    {r : Y.Carrier | Y.dom.IsCompletePrime r ∧ r ≤ toFun p ∧
      ¬ r ≤ toFun (primePred X.dom p)}.Subsingleton

-- L325
theorem PrimeAlgDomHom.mono {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    {x y : X.Carrier} (hxy : x ≤ y) : f.toFun x ≤ f.toFun y := by

-- L344
theorem prime_le_map_sup_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (S : Set X.Carrier) (hS : PairwiseCompat S) {r : Y.Carrier} (hr : Y.dom.IsCompletePrime r) :
    r ≤ f.toFun (X.dom.sup S hS) ↔ ∃ s ∈ S, r ≤ f.toFun s := by

-- L356
theorem prime_le_map_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (x : X.Carrier) {r : Y.Carrier} (hr : Y.dom.IsCompletePrime r) :
    r ≤ f.toFun x ↔ ∃ p : X.Carrier, X.dom.IsCompletePrime p ∧ p ≤ x ∧ r ≤ f.toFun p := by

-- L369
theorem dom_le_of_primes {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D)
    {x y : D} (h : ∀ p, dom.IsCompletePrime p → p ≤ x → p ≤ y) : x ≤ y := by

-- L374
theorem prime_step_comp_subsingleton {X Y Z : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) (g : PrimeAlgDomHom Y Z)
    (p : X.Carrier) (hp : X.dom.IsCompletePrime p) :
    {r : Z.Carrier | Z.dom.IsCompletePrime r ∧ r ≤ g.toFun (f.toFun p) ∧
      ¬ r ≤ g.toFun (f.toFun (primePred X.dom p))}.Subsingleton := by

-- L410
instance instCategoryPrimeAlgDomCat : Category.{u} PrimeAlgDomCat.{u} where
  Hom := PrimeAlgDomHom
  id X :=
    { toFun := id
      map_sup := fun S hS => by
        refine ⟨by simpa only [Set.image_id] using hS, ?_⟩
        refine le_antisymm ?_ ?_
        · exact (X.dom.sup_le_iff _ _ _).mpr fun a ha =>
            X.dom.le_sup (by simpa only [Set.image_id] using hS)
              (by simpa only [Set.image_id] using ha)
        · exact (X.dom.sup_le_iff _ _ _).mpr fun a ha =>
            X.dom.le_sup hS (by simpa only [Set.image_id] using ha)
      map_compat_inf := fun x y _ z hzx hzy => ⟨z, hzx, hzy, le_rfl⟩
      prime_step_subsingleton := fun p _ => by
        intro r₁ hr₁ r₂ hr₂
        have heq₁ : r₁ = p := le_antisymm hr₁.2.1 (by
          by_contra hne
          have hlt : r₁ < p := lt_of_le_of_ne hr₁.2.1 (fun h => hne h.symm.le)
          exact hr₁.2.2 (X.dom.le_sup _ ⟨hr₁.1, hlt⟩))
        have heq₂ : r₂ = p := le_antisymm hr₂.2.1 (by
          by_contra hne
          have hlt : r₂ < p := lt_of_le_of_ne hr₂.2.1 (fun h => hne h.symm.le)
          exact hr₂.2.2 (X.dom.le_sup _ ⟨hr₂.1, hlt⟩))
        exact heq₁.trans heq₂.symm }
  comp {X Y Z} f g :=
    { toFun := g.toFun ∘ f.toFun
      map_sup := fun S hS => by
        obtain ⟨hIm₁, heq₁⟩ := f.map_sup S hS
        obtain ⟨hIm₂, heq₂⟩ := g.map_sup (f.toFun '' S) hIm₁
        have hIm : PairwiseCompat ((g.toFun ∘ f.toFun) '' S) := by
          simpa only [Set.image_comp] using hIm₂
        refine ⟨hIm, ?_⟩
        change g.toFun (f.toFun (X.dom.sup S hS)) = Z.dom.sup ((g.toFun ∘ f.toFun) '' S) hIm
        rw [heq₁, heq₂]
        refine le_antisymm ?_ ?_
        · exact (Z.dom.sup_le_iff _ hIm₂ _).mpr fun a ha =>
            Z.dom.le_sup hIm (by simpa only [Set.image_comp] using ha)
        · exact (Z.dom.sup_le_iff _ hIm _).mpr fun a ha =>
            Z.dom.le_sup hIm₂ (by simpa only [Set.image_comp] using ha)
      map_compat_inf := fun x y hxy z hzx hzy => by
        rcases hxy with ⟨u, hxu, hyu⟩
        have hcomp : Compat (f.toFun x) (f.toFun y) :=
          ⟨f.toFun u, f.mono hxu, f.mono hyu⟩
        obtain ⟨w', hw'x, hw'y, hzw'⟩ := g.map_compat_inf (f.toFun x) (f.toFun y) hcomp z hzx hzy
        obtain ⟨w, hwx, hwy, hw'w⟩ := f.map_compat_inf x y ⟨u, hxu, hyu⟩ w' hw'x hw'y
  -- ... (body truncated)

-- L461
theorem pes_hom_map_isConfig {X Y : PESCat.{u}} (f : PESHom X Y) (C : Config X.es) :
    IsConfig Y.es {e₂ : Y.Event | ∃ e₁ ∈ C.val, f.toFun e₁ = some e₂} := by

-- L470
def configMap {X Y : PESCat.{u}} (f : PESHom X Y) (C : Config X.es) : Config Y.es :=
  ⟨{e₂ : Y.Event | ∃ e₁ ∈ C.val, f.toFun e₁ = some e₂}, pes_hom_map_isConfig f C⟩

-- L473
def configFunctorMap {X Y : PESCat.{u}} (f : PESHom X Y) :
    PrimeAlgDomHom ⟨Config X.es, inferInstance, configDomain X.es⟩
      ⟨Config Y.es, inferInstance, configDomain Y.es⟩ where
  toFun := configMap f
  map_sup S hS := by
    have hIm : PairwiseCompat (configMap f '' S) := by
      rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
      rcases hS C₁ hC₁ C₂ hC₂ with ⟨U, h1U, h2U⟩
      exact ⟨configMap f U,
        fun _ ⟨e₁, he₁, hf₁⟩ => ⟨e₁, h1U he₁, hf₁⟩,
        fun _ ⟨e₁, he₁, hf₁⟩ => ⟨e₁, h2U he₁, hf₁⟩⟩
    refine ⟨hIm, Subtype.ext (Set.ext fun e₂ => ?_)⟩
    constructor
    · rintro ⟨e₁, ⟨C, hCS, heC⟩, hf₁⟩
      exact ⟨configMap f C, ⟨C, hCS, rfl⟩, ⟨e₁, heC, hf₁⟩⟩
    · rintro ⟨_, ⟨C, hCS, rfl⟩, ⟨e₁, heC, hf₁⟩⟩
      exact ⟨e₁, ⟨C, hCS, heC⟩, hf₁⟩
  map_compat_inf C₁ C₂ hcomp Z hZ₁ hZ₂ := by
    rcases hcomp with ⟨U, h1U, h2U⟩
    let W : Config X.es := ⟨C₁.val ∩ C₂.val,
      ⟨fun e he d hde => ⟨C₁.property.1 e he.1 d hde, C₂.property.1 e he.2 d hde⟩,
       fun e₁ he₁ e₂ he₂ => C₁.property.2 e₁ he₁.1 e₂ he₂.1⟩⟩
    refine ⟨W, Set.inter_subset_left, Set.inter_subset_right, fun e₂ he₂ => ?_⟩
    rcases hZ₁ he₂ with ⟨e₁, he₁, hf₁⟩
    rcases hZ₂ he₂ with ⟨e₁', he₁', hf₁'⟩
    have heq : e₁ = e₁' := by
      by_contra hne
      exact U.property.2 e₁ (h1U he₁) e₁' (h2U he₁')
        (f.conflict_reflect e₁ e₁' e₂ e₂ hf₁ hf₁' (Or.inr ⟨rfl, hne⟩))
    subst heq
    exact ⟨e₁, ⟨he₁, he₁'⟩, hf₁⟩
  prime_step_subsingleton P hP := by
    rcases (configDomain_isCompletePrime_iff X.es P).mp hP with ⟨e₁, hPeq⟩
    have hPsub : P = ⟨principalCause X.es e₁, principalCause_isConfig X.es e₁⟩ :=
      Subtype.ext hPeq
    have hpred : (primePred (configDomain X.es) P).val = {d : X.Event | X.es.le d e₁ ∧ d ≠ e₁} := by
      rw [hPsub]
      exact primePred_configDomain_val X.es e₁
    intro R₁ hR₁ R₂ hR₂
    have hdet : ∀ R : Config Y.es,
        (configDomain Y.es).IsCompletePrime R ∧ R ≤ configMap f P ∧
          ¬ R ≤ configMap f (primePred (configDomain X.es) P) →
        ∃ e₂ : Y.Event, f.toFun e₁ = some e₂ ∧ R.val = principalCause Y.es e₂ := by
      rintro R ⟨hRp, hRP, hRn⟩
      rcases (configDomain_isCompletePrime_iff Y.es R).mp hRp with ⟨e₂, hReq⟩
  -- ... (body truncated)

-- L538
def configFunctor : PESCat.{u} ⥤ PrimeAlgDomCat.{u} where
  obj X := ⟨Config X.es, inferInstance, configDomain X.es⟩
  map := configFunctorMap
  map_id X := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e
    change (∃ e₁ ∈ C.val, some e₁ = some e) ↔ e ∈ C.val
    simp only [Option.some.injEq, exists_eq_right]
  map_comp f g := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e₃
    change (∃ e₁ ∈ C.val, (f.toFun e₁).bind g.toFun = some e₃) ↔
      ∃ e₂, (∃ e₁ ∈ C.val, f.toFun e₁ = some e₂) ∧ g.toFun e₂ = some e₃
    constructor
    · rintro ⟨e₁, he₁, hfg⟩
      cases hf : f.toFun e₁ with
      | none => simp [hf] at hfg
      | some e₂ =>
        simp only [hf, Option.bind_some] at hfg
        exact ⟨e₂, ⟨e₁, he₁, hf⟩, hfg⟩
    · rintro ⟨e₂, ⟨e₁, he₁, hf⟩, hg⟩
      exact ⟨e₁, he₁, by simp [hf, hg]⟩

-- L565
def domStepSet {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p}) : Set Y.Carrier :=
  {r : Y.Carrier | Y.dom.IsCompletePrime r ∧ r ≤ f.toFun p.val ∧
    ¬ r ≤ f.toFun (primePred X.dom p.val)}

-- L570
noncomputable def domToESFun {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p}) :
    Option {r : Y.Carrier // Y.dom.IsCompletePrime r} :=
  open Classical in
  if h : (domStepSet f p).Nonempty then
    some ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else
    none

-- L579
theorem domToESFun_eq_some_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p})
    (r : {r : Y.Carrier // Y.dom.IsCompletePrime r}) :
    domToESFun f p = some r ↔ r.val ∈ domStepSet f p := by

-- L623
theorem exists_minimal_prime_above {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (x : X.Carrier) (r : {r : Y.Carrier // Y.dom.IsCompletePrime r}) (hr : r.val ≤ f.toFun x) :
    ∃ q : {q : X.Carrier // X.dom.IsCompletePrime q}, q.val ≤ x ∧ r.val ∈ domStepSet f q := by

-- L646
noncomputable def domainToESFunctorMap {X Y : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) :
    PESHom ⟨_, domainToES X.dom⟩ ⟨_, domainToES Y.dom⟩ where
  toFun := domToESFun f
  cause_cover p₁ r₁ h₁ r₂ hr₂ := by
    have hstep := (domToESFun_eq_some_iff f p₁ r₁).mp h₁
    obtain ⟨q, hqp, hqstep⟩ := exists_minimal_prime_above f p₁.val r₂ (le_trans hr₂ hstep.2.1)
    exact ⟨q, hqp, (domToESFun_eq_some_iff f q r₂).mpr hqstep⟩
  conflict_reflect p₁ p₁' r₁ r₁' h₁ h₁' hc := by
    intro hcompat
    have hs₁ := (domToESFun_eq_some_iff f p₁ r₁).mp h₁
    have hs₁' := (domToESFun_eq_some_iff f p₁' r₁').mp h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · rcases hcompat with ⟨u, h1u, h2u⟩
      exact hconf ⟨f.toFun u, le_trans hs₁.2.1 (f.mono h1u), le_trans hs₁'.2.1 (f.mono h2u)⟩
    · subst heq
      obtain ⟨w, hwp₁, hwp₁', hrw⟩ :=
        f.map_compat_inf p₁.val p₁'.val hcompat r₁.val hs₁.2.1 hs₁'.2.1
      obtain ⟨q, hq_prime, hqw, hrq⟩ := (prime_le_map_iff f w r₁.property).mp hrw
      have hqp₁ : q = p₁.val := by
        refine le_antisymm (le_trans hqw hwp₁) ?_
        by_contra hnot
        have hlt : q < p₁.val := lt_of_le_of_ne (le_trans hqw hwp₁) (fun h => hnot h.symm.le)
        exact hs₁.2.2 (le_trans hrq (f.mono (X.dom.le_sup _ ⟨hq_prime, hlt⟩)))
      have hqp₁' : q = p₁'.val := by
        refine le_antisymm (le_trans hqw hwp₁') ?_
        by_contra hnot
        have hlt : q < p₁'.val := lt_of_le_of_ne (le_trans hqw hwp₁') (fun h => hnot h.symm.le)
        exact hs₁'.2.2 (le_trans hrq (f.mono (X.dom.le_sup _ ⟨hq_prime, hlt⟩)))
      exact hne (Subtype.ext (hqp₁.symm.trans hqp₁'))

-- L677
theorem domToES_map_comp_iff {X Y Z : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) (g : PrimeAlgDomHom Y Z)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p})
    (r : {r : Z.Carrier // Z.dom.IsCompletePrime r}) :
    domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p = some r ↔
      ((domToESFun f p).bind (domToESFun g)) = some r := by

-- L714
noncomputable def domainToESFunctor : PrimeAlgDomCat.{u} ⥤ PESCat.{u} where
  obj X := ⟨{p : X.Carrier // X.dom.IsCompletePrime p}, domainToES X.dom⟩
  map := domainToESFunctorMap
  map_id X := by
    apply PESHom.ext
    funext p
    have hself : p.val ∈ domStepSet (CategoryStruct.id (obj := PrimeAlgDomCat.{u}) X) p := by
      refine ⟨p.property, le_rfl, fun hpred => ?_⟩
      rw [primePred] at hpred
      rcases p.property _ _ hpred with ⟨q, ⟨_, hqp⟩, hpq⟩
      exact hqp.not_ge hpq
    exact (domToESFun_eq_some_iff
      (CategoryStruct.id (obj := PrimeAlgDomCat.{u}) X) p p).mpr hself
  map_comp f g := by
    apply PESHom.ext
    funext p
    change domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p =
      (domToESFun f p).bind (domToESFun g)
    cases h₁ : domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p with
    | some r =>
      exact ((domToES_map_comp_iff f g p r).mp h₁).symm
    | none =>
      cases h₂ : (domToESFun f p).bind (domToESFun g) with
      | none => rfl
      | some r =>
        have h1' := (domToES_map_comp_iff f g p r).mpr h₂
        rw [h₁] at h1'
        cases h1'

-- L743
def pesIsoToHom {X Y : PESCat.{u}} (iso : EventStructureIso X.es Y.es) : PESHom X Y where
  toFun e := some (iso.toEquiv e)
  cause_cover e₁ e₂ h d₂ hd₂ := by
    cases h
    refine ⟨iso.toEquiv.symm d₂, ?_, by simp⟩
    exact (iso.map_le_iff (iso.toEquiv.symm d₂) e₁).mp (by
      rw [Equiv.apply_symm_apply]; exact hd₂)
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    cases h₁; cases h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · exact (iso.map_conflict_iff e₁ e₁').mp hconf
    · exact absurd (iso.toEquiv.injective heq) hne

-- L756
def pesIsoToInv {X Y : PESCat.{u}} (iso : EventStructureIso X.es Y.es) : PESHom Y X where
  toFun e := some (iso.toEquiv.symm e)
  cause_cover e₁ e₂ h d₂ hd₂ := by
    cases h
    refine ⟨iso.toEquiv d₂, ?_, by simp⟩
    have hle := (iso.map_le_iff d₂ (iso.toEquiv.symm e₁)).mpr hd₂
    rwa [Equiv.apply_symm_apply] at hle
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    cases h₁; cases h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · have hcf := (iso.map_conflict_iff (iso.toEquiv.symm e₁) (iso.toEquiv.symm e₁')).mpr hconf
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcf
    · exact absurd (iso.toEquiv.symm.injective heq) hne

-- L770
noncomputable def unitAppIso (X : PESCat.{u}) :
    X ≅ (configFunctor ⋙ domainToESFunctor).obj X where
  hom := pesIsoToHom (Y := (configFunctor ⋙ domainToESFunctor).obj X)
    (winskel_eventStructure_representation X.es)
  inv := pesIsoToInv (Y := (configFunctor ⋙ domainToESFunctor).obj X)
    (winskel_eventStructure_representation X.es)
  hom_inv_id := by
    apply PESHom.ext; funext e
    change some ((winskel_eventStructure_representation X.es).toEquiv.symm
      ((winskel_eventStructure_representation X.es).toEquiv e)) = some e
    exact congrArg some ((winskel_eventStructure_representation X.es).toEquiv.symm_apply_apply e)
  inv_hom_id := by
    apply PESHom.ext; funext p
    change some ((winskel_eventStructure_representation X.es).toEquiv
      ((winskel_eventStructure_representation X.es).toEquiv.symm p)) = some p
    exact congrArg some ((winskel_eventStructure_representation X.es).toEquiv.apply_symm_apply p)

-- L788
noncomputable def winskelUnitIso :
    𝟭 PESCat.{u} ≅ configFunctor.{u} ⋙ domainToESFunctor.{u} :=
  NatIso.ofComponents unitAppIso fun {X Y} f => by
    apply PESHom.ext
    funext e₁
    let eX := (winskel_eventStructure_representation X.es).toEquiv
    let eY := (winskel_eventStructure_representation Y.es).toEquiv
    have hiff : ∀ e₂ : Y.Event,
        domToESFun (configFunctorMap f) (eX e₁) = some (eY e₂) ↔ f.toFun e₁ = some e₂ := by
      intro e₂
      rw [domToESFun_eq_some_iff]
      have hpred : (primePred (configDomain X.es) (eX e₁).val).val =
          {d : X.Event | X.es.le d e₁ ∧ d ≠ e₁} :=
        primePred_configDomain_val X.es e₁
      constructor
      · rintro ⟨_, hle, hnot⟩
        have hmem : e₂ ∈ (configMap f (eX e₁).val).val :=
          hle (Y.es.le_refl e₂)
        rcases hmem with ⟨d₁, hd₁, hfd₁⟩
        by_cases hde : d₁ = e₁
        · rwa [← hde]
        · exfalso; apply hnot
          intro y hy
          rcases f.cause_cover d₁ e₂ hfd₁ y hy with ⟨c₁, hc₁d, hfc₁⟩
          have hc₁e : X.es.le c₁ e₁ := X.es.le_trans c₁ d₁ e₁ hc₁d hd₁
          have hc₁ne : c₁ ≠ e₁ := by
            rintro rfl
            exact hde (X.es.le_antisymm d₁ c₁ hd₁ hc₁d)
          exact ⟨c₁, by rw [hpred]; exact ⟨hc₁e, hc₁ne⟩, hfc₁⟩
      · intro hf
        refine ⟨(eY e₂).property, ?_, ?_⟩
        · intro y hy
          rcases f.cause_cover e₁ e₂ hf y hy with ⟨d₁, hd₁, hfd₁⟩
          exact ⟨d₁, hd₁, hfd₁⟩
        · intro hsub
          have hmem : e₂ ∈ (configMap f (primePred (configDomain X.es) (eX e₁).val)).val :=
            hsub (Y.es.le_refl e₂)
          rcases hmem with ⟨d₁, hd₁, hfd₁⟩
          rw [hpred] at hd₁
          have hconf := f.conflict_reflect d₁ e₁ e₂ e₂ hfd₁ hf (Or.inr ⟨rfl, hd₁.2⟩)
          exact (principalCause_isConfig X.es e₁).2 d₁ hd₁.1 e₁ (X.es.le_refl e₁) hconf
    change (f.toFun e₁).bind (fun e₂ => some (eY e₂)) = domToESFun (configFunctorMap f) (eX e₁)
    cases hL : (f.toFun e₁).bind (fun e₂ => some (eY e₂)) with
    | some p =>
      cases hf : f.toFun e₁ with
  -- ... (body truncated)

-- L847
theorem orderIso_isCompletePrime_iff {X Y : PrimeAlgDomCat.{u}} (o : X.Carrier ≃o Y.Carrier)
    (p : X.Carrier) :
    Y.dom.IsCompletePrime (o p) ↔ X.dom.IsCompletePrime p := by

-- L887
def orderIsoToHom {X Y : PrimeAlgDomCat.{u}} (o : X.Carrier ≃o Y.Carrier) :
    PrimeAlgDomHom X Y where
  toFun := o
  map_sup S hS := by
    have hIm : PairwiseCompat (o '' S) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hS a ha b hb with ⟨u, hau, hbu⟩
      exact ⟨o u, o.monotone hau, o.monotone hbu⟩
    refine ⟨hIm, le_antisymm ?_ ?_⟩
    · apply (o.le_symm_apply).mp
      exact (X.dom.sup_le_iff S hS _).mpr fun a ha =>
        (o.le_symm_apply).mpr (Y.dom.le_sup hIm ⟨a, ha, rfl⟩)
    · exact (Y.dom.sup_le_iff _ hIm _).mpr fun _ ⟨a, ha, h⟩ =>
        h ▸ o.monotone (X.dom.le_sup hS ha)
  map_compat_inf _ _ _ z hzx hzy :=
    ⟨o.symm z, o.symm_apply_le.mpr hzx, o.symm_apply_le.mpr hzy, by simp⟩
  prime_step_subsingleton p _ := by
    intro r₁ hr₁ r₂ hr₂
    have heq : ∀ r : Y.Carrier,
        Y.dom.IsCompletePrime r ∧ r ≤ o p ∧ ¬ r ≤ o (primePred X.dom p) → r = o p := by
      rintro r ⟨hrp, hrle, hrn⟩
      refine le_antisymm hrle ?_
      by_contra hnot
      have hlt : o.symm r < p :=
        lt_of_le_of_ne (o.symm_apply_le.mpr hrle) (fun h => hnot (by
          have : r = o p := by rw [← h, o.apply_symm_apply]
          exact this.symm.le))
      have hpr : X.dom.IsCompletePrime (o.symm r) :=
        (orderIso_isCompletePrime_iff o (o.symm r)).mp (by simpa using hrp)
      have hle_pred : o.symm r ≤ primePred X.dom p := by
        unfold primePred
        exact X.dom.le_sup _ ⟨hpr, hlt⟩
      exact hrn (by simpa only [OrderIso.apply_symm_apply] using o.monotone hle_pred)
    exact (heq r₁ hr₁).trans (heq r₂ hr₂).symm

-- L922
noncomputable def counitAppIso (X : PrimeAlgDomCat.{u}) :
    (domainToESFunctor ⋙ configFunctor).obj X ≅ X where
  hom := orderIsoToHom (X := (domainToESFunctor ⋙ configFunctor).obj X) (Y := X)
    (winskel_domain_representation X.dom)
  inv := orderIsoToHom (X := X) (Y := (domainToESFunctor ⋙ configFunctor).obj X)
    (winskel_domain_representation X.dom).symm
  hom_inv_id := by
    apply PrimeAlgDomHom.ext; funext C
    exact (winskel_domain_representation X.dom).symm_apply_apply C
  inv_hom_id := by
    apply PrimeAlgDomHom.ext; funext x
    exact (winskel_domain_representation X.dom).apply_symm_apply x

-- L936
noncomputable def winskelCounitIso :
    domainToESFunctor.{u} ⋙ configFunctor.{u} ≅ 𝟭 PrimeAlgDomCat.{u} :=
  NatIso.ofComponents counitAppIso fun {X Y} f => by
    apply PrimeAlgDomHom.ext
    funext C
    let oX := winskel_domain_representation X.dom
    let oY := winskel_domain_representation Y.dom
    have hprime_iff : ∀ r : {r : Y.Carrier // Y.dom.IsCompletePrime r},
        r.val ≤ oY (configMap (domainToESFunctorMap f) C) ↔ r.val ≤ f.toFun (oX C) := by
      intro r
      have hcompatC : PairwiseCompat (Subtype.val '' C.val) := by
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
        exact Classical.not_not.mp (C.property.2 p₁ hp₁ p₂ hp₂)
      have hcompatD : PairwiseCompat (Subtype.val '' (configMap (domainToESFunctorMap f) C).val) :=
        by
          rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
          exact Classical.not_not.mp
            ((configMap (domainToESFunctorMap f) C).property.2 q₁ hq₁ q₂ hq₂)
      constructor
      · intro hle
        rcases r.property _ hcompatD hle with ⟨_, ⟨r', ⟨p, hpC, hfp⟩, rfl⟩, hrr'⟩
        have hstep := (domToESFun_eq_some_iff f p r').mp hfp
        exact le_trans hrr' (le_trans hstep.2.1 (f.mono (X.dom.le_sup hcompatC ⟨p, hpC, rfl⟩)))
      · intro hle
        change r.val ≤ f.toFun (X.dom.sup (Subtype.val '' C.val) hcompatC) at hle
        rw [prime_le_map_sup_iff f _ hcompatC r.property] at hle
        rcases hle with ⟨_, ⟨p, hpC, rfl⟩, hrp⟩
        obtain ⟨q, hqp, hqstep⟩ := exists_minimal_prime_above f p.val r hrp
        have hqC : q ∈ C.val := C.property.1 p hpC q hqp
        have hr_in : r ∈ (configMap (domainToESFunctorMap f) C).val :=
          ⟨q, hqC, (domToESFun_eq_some_iff f q r).mpr hqstep⟩
        exact Y.dom.le_sup hcompatD ⟨r, hr_in, rfl⟩
    refine le_antisymm ?_ ?_
    · exact dom_le_of_primes Y.dom fun r hr hle => (hprime_iff ⟨r, hr⟩).mp hle
    · exact dom_le_of_primes Y.dom fun r hr hle => (hprime_iff ⟨r, hr⟩).mpr hle

-- L975
noncomputable def winskelEquivalence :
    CategoryTheory.Equivalence PESCat.{u} PrimeAlgDomCat.{u} where
  functor := configFunctor.{u}
  inverse := domainToESFunctor.{u}
  unitIso := winskelUnitIso.{u}
  counitIso := winskelCounitIso.{u}
  functor_unitIso_comp X := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e
    constructor
    · rintro ⟨_, ⟨p, ⟨e₁, he₁, hfe₁⟩, rfl⟩, hep⟩
      cases hfe₁
      exact C.property.1 e₁ he₁ e hep
    · intro he
      refine ⟨⟨principalCause X.es e, principalCause_isConfig X.es e⟩, ?_, X.es.le_refl e⟩
      exact ⟨(winskel_eventStructure_representation X.es).toEquiv e, ⟨e, he, rfl⟩, rfl⟩

-- L995
noncomputable def winskelAdjunction :
    configFunctor.{u} ⊣ domainToESFunctor.{u} :=
  winskelEquivalence.toAdjunction

-- L1000
def linearNatES : PrimeEventStructure ℕ where
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ := Nat.le_antisymm
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm _ _ h := h
  finite_causes n := Set.finite_le_nat n
  conflict_hereditary _ _ _ h _ := h

-- L1013
def spiralTrackProjection :
    PESHom ⟨Bool × ℕ, spiralEventNet⟩ ⟨ℕ, linearNatES⟩ where
  toFun
    | (false, n) => some n
    | (true, _) => none
  cause_cover e₁ e₂ h d₂ hd₂ := by
    rcases e₁ with ⟨b, n⟩
    cases b with
    | false =>
      cases h
      exact ⟨(false, d₂), Or.inl ⟨rfl, hd₂⟩, rfl⟩
    | true => cases h
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    rcases e₁ with ⟨b₁, n₁⟩
    rcases e₁' with ⟨b₁', n₁'⟩
    cases b₁ <;> cases b₁'
    · cases h₁; cases h₁'
      rcases hc with hconf | ⟨heq, hne⟩
      · exact hconf
      · exact absurd (congrArg (Prod.mk false) heq) hne
    · cases h₁'
    · cases h₁
    · cases h₁

-- L1038
theorem spiralTrackProjection_partial :
    spiralTrackProjection.toFun (true, 0) = none ∧
    spiralTrackProjection.toFun (false, 0) = some 0 :=

-- L1045
theorem configFunctor_map_spiralTrackProjection_balanced (n : ℕ) :
    ((configFunctor.map spiralTrackProjection).toFun
      ⟨(balancedConfig n).val, (balancedConfig n).property.1⟩).val =
      principalCause linearNatES n := by
```

---

## §4. `E7` Verbatim Public Definitions & Theorem Signatures (`Indra/Extensions/PetriUnfolding.lean`)

```lean
-- L49
def IsOrdinary {P T : Type*} (N : PetriNet P T) : Prop :=
  ∀ t p, N.pre t p ≤ 1 ∧ N.post t p ≤ 1

-- L54
def IsOneSafe {P T : Type*} (N : PetriNet P T) (m₀ : Marking P) : Prop :=
  IsOrdinary N ∧ ∀ m, Reachable N m₀ m → ∀ p, m p ≤ 1

-- L58
def OccCausalStep {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  ∃ b, b ∈ postCond e₁ ∧ b ∈ preCond e₂

-- L62
def OccLe {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  Relation.ReflTransGen (OccCausalStep preCond postCond) e₁ e₂

-- L66
def OccImmConflict {B E : Type u} (preCond : E → Set B) (e₁ e₂ : E) : Prop :=
  e₁ ≠ e₂ ∧ ∃ b, b ∈ preCond e₁ ∧ b ∈ preCond e₂

-- L70
def OccConflict {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  ∃ d₁ d₂, OccLe preCond postCond d₁ e₁ ∧ OccLe preCond postCond d₂ e₂ ∧
    OccImmConflict preCond d₁ d₂

-- L75
structure OccurrenceNet (B E : Type u) where
  /-- Precondition set of each event. -/
  preCond : E → Set B
  /-- Postcondition set of each event. -/
  postCond : E → Set B
  /-- No backward branching: each condition is produced by at most one event. -/
  no_backward_branching : ∀ b e₁ e₂, b ∈ postCond e₁ → b ∈ postCond e₂ → e₁ = e₂
  /-- Acyclicity of the immediate causal step relation. -/
  acyclic : ∀ e, ¬ Relation.TransGen (OccCausalStep preCond postCond) e e
  /-- Every event has finitely many causal predecessors. -/
  finite_causes : ∀ e, {d : E | OccLe preCond postCond d e}.Finite
  /-- No event is in self-conflict. -/
  no_self_conflict : ∀ e, ¬ OccConflict preCond postCond e e

-- L90
def occNetToPES {B E : Type u} (O : OccurrenceNet B E) : PrimeEventStructure E where
  le := OccLe O.preCond O.postCond
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm e₁ e₂ h12 h21 := by
    by_contra hne
    have ht12 : Relation.TransGen (OccCausalStep O.preCond O.postCond) e₁ e₂ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h12).resolve_left (Ne.symm hne)
    have ht21 : Relation.TransGen (OccCausalStep O.preCond O.postCond) e₂ e₁ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h21).resolve_left hne
    exact O.acyclic e₁ (ht12.trans ht21)
  conflict := OccConflict O.preCond O.postCond
  conflict_irrefl := O.no_self_conflict
  conflict_symm _ _ := by
    rintro ⟨d₁, d₂, h₁, h₂, hne, b, hb₁, hb₂⟩
    exact ⟨d₂, d₁, h₂, h₁, hne.symm, b, hb₂, hb₁⟩
  finite_causes := O.finite_causes
  conflict_hereditary _ _ _ := by
    rintro ⟨d₁, d₂, h₁, h₂, hc⟩ h23
    exact ⟨d₁, d₂, h₁, h₂.trans h23, hc⟩

-- L113
def OccCond {E : Type u} (ES : PrimeEventStructure E) : Type u :=
  {p : E × E // ES.le p.1 p.2 ∧ p.1 ≠ p.2} ⊕
    {s : Set E // ∃ e₁ e₂, ES.conflict e₁ e₂ ∧ s = {e₁, e₂}}

-- L117
abbrev pesPre {E : Type u} (ES : PrimeEventStructure E) (e : E) : Set (OccCond ES) :=
  {b | (∃ p, b = Sum.inl p ∧ p.val.2 = e) ∨ (∃ s, b = Sum.inr s ∧ e ∈ s.val)}

-- L120
abbrev pesPost {E : Type u} (ES : PrimeEventStructure E) (e : E) : Set (OccCond ES) :=
  {b | ∃ p, b = Sum.inl p ∧ p.val.1 = e}

-- L123
lemma pesToOccNet_step_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccCausalStep (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.le e₁ e₂ ∧ e₁ ≠ e₂ := by

-- L134
lemma pesToOccNet_transGen_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    Relation.TransGen (OccCausalStep (pesPre ES) (pesPost ES)) e₁ e₂ ↔
    ES.le e₁ e₂ ∧ e₁ ≠ e₂ := by

-- L154
lemma pesToOccNet_le_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccLe (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.le e₁ e₂ := by

-- L166
lemma pesToOccNet_conflict_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccConflict (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.conflict e₁ e₂ := by

-- L199
def pesToOccNet {E : Type u} (ES : PrimeEventStructure E) : OccurrenceNet (OccCond ES) E where
  preCond := pesPre ES
  postCond := pesPost ES
  no_backward_branching _ _ _ := by
    rintro ⟨p, rfl, hp1⟩ ⟨q, hq, hq1⟩
    cases hq
    exact hp1.symm.trans hq1
  acyclic e ht := ((pesToOccNet_transGen_iff ES e e).mp ht).2 rfl
  finite_causes e := by
    have heq : {d : E | OccLe (pesPre ES) (pesPost ES) d e} = {d : E | ES.le d e} :=
      Set.ext fun d => pesToOccNet_le_iff ES d e
    rw [heq]
    exact ES.finite_causes e
  no_self_conflict e hc :=
    ES.conflict_irrefl e ((pesToOccNet_conflict_iff ES e e).mp hc)

-- L216
def occNetToPES_pesToOccNet_iso {E : Type u} (ES : PrimeEventStructure E) :
    EventStructureIso ES (occNetToPES (pesToOccNet ES)) where
  toEquiv := Equiv.refl E
  map_le_iff x y := pesToOccNet_le_iff ES x y
  map_conflict_iff x y := pesToOccNet_conflict_iff ES x y

-- L226 (mutual block)
mutual
  /-- Syntactic condition node in the canonical unfolding tree of a Petri net. -/
  inductive RawCond {P T : Type u} (N : PetriNet P T) : Type u
    | init (p : P) : RawCond N
    | post (e : RawEvent N) (p : P) : RawCond N

  /-- Syntactic event node in the canonical unfolding tree of a Petri net. -/
  inductive RawEvent {P T : Type u} (N : PetriNet P T) : Type u
    | mk (t : T) (preMap : {p : P // N.pre t p = 1} → RawCond N) : RawEvent N
end

-- L238
def rawCondPlace {P T : Type u} {N : PetriNet P T} : RawCond N → P
  | .init p => p
  | .post _ p => p

-- L243
def rawEventTrans {P T : Type u} {N : PetriNet P T} : RawEvent N → T
  | .mk t _ => t

-- L247
def rawPre {P T : Type u} {N : PetriNet P T} : RawEvent N → Set (RawCond N)
  | .mk _ preMap => Set.range preMap

-- L251
def rawEventStep {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  ∃ p, RawCond.post e₁ p ∈ rawPre e₂

-- L255
def rawEventLe {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  Relation.ReflTransGen rawEventStep e₁ e₂

-- L259
def rawEventImmConflict {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  e₁ ≠ e₂ ∧ ∃ c, c ∈ rawPre e₁ ∧ c ∈ rawPre e₂

-- L263
def rawEventConflict {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  ∃ d₁ d₂, rawEventLe d₁ e₁ ∧ rawEventLe d₂ e₂ ∧ rawEventImmConflict d₁ d₂

-- L267
def rawCondLe {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  c₁ = c₂ ∨ ∃ e₂ p₂, c₂ = .post e₂ p₂ ∧ ∃ e', rawEventLe e' e₂ ∧ c₁ ∈ rawPre e'

-- L271
def rawCondConflict {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  ∃ e₁ p₁ e₂ p₂, c₁ = .post e₁ p₁ ∧ c₂ = .post e₂ p₂ ∧ rawEventConflict e₁ e₂

-- L275
def rawCo {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  ¬ rawCondLe c₁ c₂ ∧ ¬ rawCondLe c₂ c₁ ∧ ¬ rawCondConflict c₁ c₂

-- L279
theorem rawEventStep_wf {P T : Type u} {N : PetriNet P T} :
    WellFounded (rawEventStep (N := N)) := by

-- L294
theorem rawEventStep_acyclic {P T : Type u} {N : PetriNet P T} (e : RawEvent N) :
    ¬ Relation.TransGen rawEventStep e e :=

-- L301
theorem rawEventLe_antisymm {P T : Type u} {N : PetriNet P T} {e₁ e₂ : RawEvent N}
    (h12 : rawEventLe e₁ e₂) (h21 : rawEventLe e₂ e₁) : e₁ = e₂ := by

-- L310
lemma rawEvent_finite_causes {P T : Type u} [Finite P] {N : PetriNet P T}
    (e : RawEvent N) : {d : RawEvent N | rawEventLe d e}.Finite := by

-- L338
theorem rawEventConflict_symm {P T : Type u} {N : PetriNet P T} {e₁ e₂ : RawEvent N}
    (h : rawEventConflict e₁ e₂) : rawEventConflict e₂ e₁ := by

-- L344
theorem rawCo_symm {P T : Type u} {N : PetriNet P T} {c₁ c₂ : RawCond N}
    (h : rawCo c₁ c₂) : rawCo c₂ c₁ :=

-- L349 (mutual block)
mutual
  /-- Validity predicate for syntactic conditions relative to net `N` and initial marking `m₀`. -/
  inductive IsValidCond {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) :
      RawCond N → Prop
    | init (p : P) (hm : m₀ p = 1) : IsValidCond N m₀ (.init p)
    | post (e : RawEvent N) (p : P) (he : IsValidEvent N m₀ e)
        (hp : N.post (rawEventTrans e) p = 1) : IsValidCond N m₀ (.post e p)

  /-- Validity predicate for syntactic events relative to net `N` and initial marking `m₀`. -/
  inductive IsValidEvent {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) :
      RawEvent N → Prop
    | mk (t : T) (preMap : {p : P // N.pre t p = 1} → RawCond N)
        (hvalid : ∀ p, IsValidCond N m₀ (preMap p))
        (hplace : ∀ p, rawCondPlace (preMap p) = p.val)
        (hco : ∀ p₁ p₂, p₁ ≠ p₂ → rawCo (preMap p₁) (preMap p₂)) :
        IsValidEvent N m₀ (.mk t preMap)
end

-- L368
abbrev ValidCond {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) : Type u :=
  {c : RawCond N // IsValidCond N m₀ c}

-- L372
abbrev ValidEvent {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) : Type u :=
  {e : RawEvent N // IsValidEvent N m₀ e}

-- L375
lemma isValidEvent_of_step {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e₁ e₂ : RawEvent N} (hstep : rawEventStep e₁ e₂) (he₂ : IsValidEvent N m₀ e₂) :
    IsValidEvent N m₀ e₁ := by

-- L386
lemma isValidEvent_of_le {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e₁ e₂ : RawEvent N} (hle : rawEventLe e₁ e₂) (he₂ : IsValidEvent N m₀ e₂) :
    IsValidEvent N m₀ e₁ := by

-- L393
lemma isValidCond_of_mem_rawPre {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e : RawEvent N} {c : RawCond N} (hc : c ∈ rawPre e) (he : IsValidEvent N m₀ e) :
    IsValidCond N m₀ c := by

-- L401
lemma isValidEvent_co_of_ne {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e : RawEvent N} (he : IsValidEvent N m₀ e) {c₁ c₂ : RawCond N}
    (hc1 : c₁ ∈ rawPre e) (hc2 : c₂ ∈ rawPre e) (hne : c₁ ≠ c₂) :
    rawCo c₁ c₂ := by

-- L411
lemma rawEvent_no_self_conflict {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : RawEvent N) (he : IsValidEvent N m₀ e) : ¬ rawEventConflict e e := by

-- L444
abbrev unfoldPre {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : ValidEvent N m₀) : Set (ValidCond N m₀) :=
  {c | c.val ∈ rawPre e.val}

-- L448
abbrev unfoldPost {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : ValidEvent N m₀) : Set (ValidCond N m₀) :=
  {c | ∃ p, c.val = .post e.val p}

-- L452
lemma unfold_step_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccCausalStep unfoldPre unfoldPost e₁ e₂ ↔ rawEventStep e₁.val e₂.val := by

-- L461
lemma unfold_le_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccLe unfoldPre unfoldPost e₁ e₂ ↔ rawEventLe e₁.val e₂.val := by

-- L484
lemma unfold_conflict_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccConflict unfoldPre unfoldPost e₁ e₂ ↔ rawEventConflict e₁.val e₂.val := by

-- L499
def unfoldOccNet {P T : Type u} [Finite P] (N : PetriNet P T) (m₀ : Marking P) :
    OccurrenceNet (ValidCond N m₀) (ValidEvent N m₀) where
  preCond := unfoldPre
  postCond := unfoldPost
  no_backward_branching _ e₁ e₂ := by
    rintro ⟨p₁, h1⟩ ⟨p₂, h2⟩
    have heq : (RawCond.post e₁.val p₁ : RawCond N) = .post e₂.val p₂ := h1.symm.trans h2
    exact Subtype.ext (RawCond.post.inj heq).1
  acyclic e ht := by
    have hraw : ∀ {a b : ValidEvent N m₀},
        Relation.TransGen (OccCausalStep unfoldPre unfoldPost) a b →
        Relation.TransGen rawEventStep a.val b.val := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single ((unfold_step_iff a _).mp h)
      | @tail _ c _ hbc ih => exact ih.tail ((unfold_step_iff _ c).mp hbc)
    exact rawEventStep_acyclic e.val (hraw ht)
  finite_causes e := by
    have hsub : Subtype.val '' {d : ValidEvent N m₀ | OccLe unfoldPre unfoldPost d e} ⊆
      {x : RawEvent N | rawEventLe x e.val} := by
      rintro _ ⟨d, hd, rfl⟩
      exact (unfold_le_iff d e).mp hd
    exact ((rawEvent_finite_causes e.val).subset hsub).of_finite_image Subtype.val_injective.injOn
  no_self_conflict e hc :=
    rawEvent_no_self_conflict e.val e.property ((unfold_conflict_iff e e).mp hc)

-- L526
def unfoldPES {P T : Type u} [Finite P] (N : PetriNet P T) (m₀ : Marking P) :
    PrimeEventStructure (ValidEvent N m₀) :=
  occNetToPES (unfoldOccNet N m₀)

-- L531
def producedConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  {c | (∃ p, c.val = .init p ∧ m₀ p = 1) ∨
       (∃ e ∈ C.val, ∃ p, c.val = .post e.val p ∧ N.post (rawEventTrans e.val) p = 1)}

-- L537
def consumedConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  {c | ∃ e ∈ C.val, c.val ∈ rawPre e.val}

-- L542
def cutConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  producedConds C \ consumedConds C

-- L547
theorem cutConds_finite {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : (cutConds C).Finite := by

-- L576
noncomputable def cutMarking {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Marking P :=
  fun p => (cutConds C ∩ {c | rawCondPlace c.val = p}).ncard

-- L699
theorem unfold_soundness_step {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) {C C' : FinConfig (unfoldPES N m₀)} {e : ValidEvent N m₀}
    (hstep : ConfigStep (unfoldPES N m₀) C C' e) :
    N.Enabled (cutMarking C) (rawEventTrans e.val) ∧
    cutMarking C' = fire N (cutMarking C) (rawEventTrans e.val) := by

-- L864
theorem unfold_soundness_reachable {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) (C : FinConfig (unfoldPES N m₀)) :
    Reachable N m₀ (cutMarking C) := by

-- L906
theorem unfold_completeness_reachable {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) {m : Marking P} (hr : Reachable N m₀ m) :
    ∃ C : FinConfig (unfoldPES N m₀), cutMarking C = m := by

-- L999
def fivePhaseTwoTokenInit : Marking (Fin 5) :=
  fun p => if p = 0 ∨ p = 2 then 1 else 0

-- L1034
theorem fivePhaseNet_twoToken_oneSafe : IsOneSafe fivePhaseNet fivePhaseTwoTokenInit := by

-- L1042
theorem fivePhaseNet_twoToken_live : Live fivePhaseNet fivePhaseTwoTokenInit := by

-- L1133
theorem fivePhaseNet_twoToken_oneSafe_and_live :
    IsOneSafe fivePhaseNet fivePhaseTwoTokenInit ∧
    Live fivePhaseNet fivePhaseTwoTokenInit ∧
    (∃ chain : ℕ → ValidEvent fivePhaseNet fivePhaseTwoTokenInit,
      (∀ n, rawEventTrans (chain n).val = -(Fin.ofNat 5 n)) ∧
      (∀ n, (unfoldPES fivePhaseNet fivePhaseTwoTokenInit).le (chain n) (chain (n + 1)) ∧
            chain n ≠ chain (n + 1)) ∧
      let X : PESCat.{0} :=
        ⟨ValidEvent fivePhaseNet fivePhaseTwoTokenInit,
          unfoldPES fivePhaseNet fivePhaseTwoTokenInit⟩
      let D : PrimeAlgDomCat.{0} := configFunctor.obj X
      ∃ domChain : ℕ → D.Carrier,
        (∀ n, D.dom.IsCompletePrime (domChain n)) ∧
        (∀ n, domChain n < domChain (n + 1)) ∧
        (∀ n, (domChain n).val = principalCause X.es (chain n)) ∧
        (∀ n, ∃ hp : D.dom.IsCompletePrime (domChain n),
          (winskelUnitIso.hom.app X).toFun (chain n) = some ⟨domChain n, hp⟩)) := by

-- L1182
def concurrentDiamondNet : PetriNet (Fin 4) (Fin 2) where
  pre t p := if (t = 0 ∧ p = 0) ∨ (t = 1 ∧ p = 1) then 1 else 0
  post t p := if (t = 0 ∧ p = 2) ∨ (t = 1 ∧ p = 3) then 1 else 0

-- L1187
def concurrentDiamondInit : Marking (Fin 4) :=
  fun p => if p = 0 ∨ p = 1 then 1 else 0

-- L1191
theorem concurrentDiamondNet_unfold_concurrent :
    IsOneSafe concurrentDiamondNet concurrentDiamondInit ∧
    ∃ e₀ e₁ : ValidEvent concurrentDiamondNet concurrentDiamondInit,
      rawEventTrans e₀.val = 0 ∧ rawEventTrans e₁.val = 1 ∧
      Concurrent (unfoldPES concurrentDiamondNet concurrentDiamondInit) e₀ e₁ := by

-- L1266
def choiceConflictNet : PetriNet (Fin 3) (Fin 2) where
  pre _ p := if p = 0 then 1 else 0
  post t p := if (t = 0 ∧ p = 1) ∨ (t = 1 ∧ p = 2) then 1 else 0

-- L1271
def choiceConflictInit : Marking (Fin 3) :=
  fun p => if p = 0 then 1 else 0

-- L1275
theorem choiceConflictNet_unfold_conflict :
    IsOneSafe choiceConflictNet choiceConflictInit ∧
    ∃ e₀ e₁ : ValidEvent choiceConflictNet choiceConflictInit,
      rawEventTrans e₀.val = 0 ∧ rawEventTrans e₁.val = 1 ∧
      (unfoldPES choiceConflictNet choiceConflictInit).conflict e₀ e₁ := by
```

---

## §5. `E8` Verbatim Public Definitions & Theorem Signatures (`Indra/Extensions/KripkeTruth.lean`)

```lean
-- L47
inductive Kleene3 : Type
  | f
  | u
  | t
  deriving DecidableEq, Inhabited

-- L55
def infoLe : Kleene3 → Kleene3 → Prop
  | .u, _ => True
  | .f, .f => True
  | .t, .t => True
  | _, _ => False

-- L61
instance : PartialOrder Kleene3 where
  le := infoLe
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [infoLe]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [infoLe]

-- L67
instance : OrderBot Kleene3 where
  bot := .u
  bot_le x := by cases x <;> trivial

-- L97
def kNot : Kleene3 → Kleene3
  | .f => .t
  | .u => .u
  | .t => .f

-- L103
def kAnd : Kleene3 → Kleene3 → Kleene3
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

-- L110
def kOr : Kleene3 → Kleene3 → Kleene3
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

-- L117
noncomputable def kExists (f : ℕ → Kleene3) : Kleene3 := by
  classical
  exact if ∃ n, f n = .t then .t else if ∀ n, f n = .f then .f else .u

-- L122
def ofBool : Bool → Kleene3
  | false => .f
  | true => .t

-- L127
theorem kNot_u : kNot .u = .u := rfl

-- L130
theorem kNot_mono {x y : Kleene3} (h : infoLe x y) : infoLe (kNot x) (kNot y) := by

-- L134
theorem kAnd_mono {x₁ x₂ y₁ y₂ : Kleene3} (h₁ : infoLe x₁ y₁) (h₂ : infoLe x₂ y₂) :
    infoLe (kAnd x₁ x₂) (kAnd y₁ y₂) := by

-- L139
theorem kOr_mono {x₁ x₂ y₁ y₂ : Kleene3} (h₁ : infoLe x₁ y₁) (h₂ : infoLe x₂ y₂) :
    infoLe (kOr x₁ x₂) (kOr y₁ y₂) := by

-- L158
theorem kExists_mono {f g : ℕ → Kleene3} (h : ∀ n, infoLe (f n) (g n)) :
    infoLe (kExists f) (kExists g) := by

-- L172
theorem kNot_ofBool (b : Bool) : kNot (ofBool b) = ofBool (!b) := by

-- L176
theorem kAnd_ofBool (a b : Bool) : kAnd (ofBool a) (ofBool b) = ofBool (a && b) := by

-- L180
theorem kOr_ofBool (a b : Bool) : kOr (ofBool a) (ofBool b) = ofBool (a || b) := by

-- L184
theorem kExists_ofBool (f : ℕ → Bool) :
    kExists (fun n => ofBool (f n)) =
      ofBool (@decide (∃ n, f n = true) (Classical.propDecidable _)) := by

-- L215
inductive KFormula (Code : Type u) : Type u
  | tt : KFormula Code
  | ff : KFormula Code
  | neg : KFormula Code → KFormula Code
  | and : KFormula Code → KFormula Code → KFormula Code
  | or : KFormula Code → KFormula Code → KFormula Code
  | existsNat : (ℕ → KFormula Code) → KFormula Code
  | truth : Code → KFormula Code

-- L225
def IsTruthFree {Code : Type u} : KFormula Code → Prop
  | .tt => True
  | .ff => True
  | .neg φ => IsTruthFree φ
  | .and φ ψ => IsTruthFree φ ∧ IsTruthFree ψ
  | .or φ ψ => IsTruthFree φ ∧ IsTruthFree ψ
  | .existsNat f => ∀ n, IsTruthFree (f n)
  | .truth _ => False

-- L235
structure CodingModel (Code : Type u) : Type u where
  /-- Decoding map from codes to formulas. -/
  decode : Code → KFormula Code

-- L240
noncomputable def evalK3 {Code : Type u} (v : Code → Kleene3) : KFormula Code → Kleene3
  | .tt => .t
  | .ff => .f
  | .neg φ => kNot (evalK3 v φ)
  | .and φ ψ => kAnd (evalK3 v φ) (evalK3 v ψ)
  | .or φ ψ => kOr (evalK3 v φ) (evalK3 v ψ)
  | .existsNat f => kExists (fun n => evalK3 v (f n))
  | .truth c => v c

-- L250
theorem evalK3_mono {Code : Type u} {v₁ v₂ : Code → Kleene3}
    (h : ∀ c, infoLe (v₁ c) (v₂ c)) (φ : KFormula Code) :
    infoLe (evalK3 v₁ φ) (evalK3 v₂ φ) := by

-- L263
noncomputable def evalBool {Code : Type u} (v : Code → Bool) : KFormula Code → Bool
  | .tt => true
  | .ff => false
  | .neg φ => !(evalBool v φ)
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ
  | .existsNat f => @decide (∃ n, evalBool v (f n) = true) (Classical.propDecidable _)
  | .truth c => v c

-- L273
noncomputable def evalBoolClassical {Code : Type u} (φ : KFormula Code) : Bool :=
  evalBool (fun _ => false) φ

-- L278
noncomputable def kripkeJump {Code : Type u} (M : CodingModel Code)
    (v : Code → Kleene3) : Code → Kleene3 :=
  fun c => evalK3 v (M.decode c)

-- L283
theorem kripkeJump_mono {Code : Type u} (M : CodingModel Code)
    {v₁ v₂ : Code → Kleene3} (h : ∀ c, infoLe (v₁ c) (v₂ c)) :
    ∀ c, infoLe (kripkeJump M v₁ c) (kripkeJump M v₂ c) :=

-- L289
noncomputable def limitVal {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3) (c : Code) : Kleene3 := by
  classical
  exact if ∃ β h, f β h c = .t then .t else if ∃ β h, f β h c = .f then .f else .u

-- L344
noncomputable def kripkeStageFrom {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (α : Ordinal.{u}) : Code → Kleene3 :=
  Ordinal.limitRecOn α v₀
    (fun _ v => kripkeJump M v)
    (fun _ _ f => limitVal f)

-- L351
noncomputable abbrev kripkeStage {Code : Type u} (M : CodingModel Code) :
    Ordinal.{u} → (Code → Kleene3) :=
  kripkeStageFrom M (fun _ => .u)

-- L391
theorem kripkeStageFrom_mono_and_progressive {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (hprog : ∀ c, infoLe (v₀ c) (kripkeJump M v₀ c))
    (α : Ordinal.{u}) :
    (∀ β ≤ α, ∀ c, infoLe (kripkeStageFrom M v₀ β c) (kripkeStageFrom M v₀ α c)) ∧
    (∀ c, infoLe (kripkeStageFrom M v₀ α c) (kripkeJump M (kripkeStageFrom M v₀ α) c)) := by

-- L449
theorem kripkeStageFrom_stabilizes {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (hprog : ∀ c, infoLe (v₀ c) (kripkeJump M v₀ c)) :
    ∃ α : Ordinal.{u},
      α < (Order.succ (Cardinal.mk Code)).ord ∧
      kripkeJump M (kripkeStageFrom M v₀ α) = kripkeStageFrom M v₀ α := by

-- L491
noncomputable def groundedTruth {Code : Type u} (M : CodingModel Code) : Code → Kleene3 :=
  kripkeStage M (Classical.choose (kripkeStageFrom_stabilizes M (fun _ => .u) (fun _ => trivial)))

-- L510
theorem groundedTruth_isLeastFixedPoint {Code : Type u} (M : CodingModel Code) :
    kripkeJump M (groundedTruth M) = groundedTruth M ∧
    ∀ v : Code → Kleene3, kripkeJump M v = v → ∀ c, infoLe (groundedTruth M c) (v c) := by

-- L519
theorem groundedTruth_tSchema {Code : Type u} (M : CodingModel Code) :
    ∀ c : Code, groundedTruth M c = evalK3 (groundedTruth M) (M.decode c) := by

-- L526
theorem liar_undefined_in_every_fixed_point {Code : Type u} (M : CodingModel Code)
    {v : Code → Kleene3} (hfix : kripkeJump M v = v)
    {c : Code} (hliar : M.decode c = .neg (.truth c)) :
    v c = .u := by

-- L537
theorem truthFree_classical_agree {Code : Type u} {φ : KFormula Code}
    (htf : IsTruthFree φ) (v : Code → Kleene3) :
    evalK3 v φ = ofBool (evalBoolClassical φ) := by

-- L564
def standardModel : CodingModel ℕ where
  decode
    | 0 => .tt
    | 1 => .ff
    | 2 => .neg (.truth 2)
    | 3 => .truth 3
    | 4 => .existsNat (fun n => .truth (n + 5))
    | 5 => .ff
    | n + 6 => .truth (n + 5)

-- L599
theorem truthTeller_three_fixed_points :
    ∃ v₀ v₁ v₂ : ℕ → Kleene3,
      kripkeJump standardModel v₀ = v₀ ∧
      kripkeJump standardModel v₁ = v₁ ∧
      kripkeJump standardModel v₂ = v₂ ∧
      v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₀ ≠ v₂ ∧
      v₀ 3 = .u ∧ v₁ 3 = .t ∧ v₂ 3 = .f ∧
      (v₀ 2 = .u ∧ v₁ 2 = .u ∧ v₂ 2 = .u) ∧
      (v₀ 0 = .t ∧ v₁ 0 = .t ∧ v₂ 0 = .t) ∧
      (v₀ 1 = .f ∧ v₁ 1 = .f ∧ v₂ 1 = .f) := by

-- L673
theorem kripke_closure_exceeds_omega :
    (∀ n : ℕ, kripkeStage standardModel (n : Ordinal.{0}) 4 = .u) ∧
    kripkeStage standardModel Ordinal.omega0 4 = .u ∧
    kripkeStage standardModel (Ordinal.omega0 + 1) 4 = .f ∧
    kripkeJump standardModel (kripkeStage standardModel Ordinal.omega0) ≠
      kripkeStage standardModel Ordinal.omega0 := by

-- L733
theorem classical_tarski_lawvere_vs_kripke_k3 {Code : Type u} (M : CodingModel Code) :
    (¬ ∃ f : Code → Code → Bool, Function.Surjective f) ∧
    ((∃ c : Code, M.decode c = .neg (.truth c)) →
      ¬ ∃ v : Code → Bool, ∀ d, v d = evalBool v (M.decode d)) ∧
    ((∀ d, groundedTruth M d = evalK3 (groundedTruth M) (M.decode d)) ∧
      (∀ c, M.decode c = .neg (.truth c) → groundedTruth M c = .u) ∧
      (∀ φ : KFormula Code, IsTruthFree φ →
        evalK3 (groundedTruth M) φ = ofBool (evalBoolClassical φ))) := by
```

---

## §6. Verbatim `Indra/Synthesis.lean`, `Indra/AuditSynthesis.lean`, & Full `107`-Entry `#print axioms` Output

### `Indra/Synthesis.lean`

```lean
/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions
public import Indra.Extensions.TransfiniteSurge
public import Indra.Extensions.WinskelCategory
public import Indra.Extensions.PetriUnfolding
public import Indra.Extensions.KripkeTruth

/-!
# Project INDRA (`v0.3.0`) — Additive Synthesis Root

Public additive root importing `Indra.Extensions` together with all four verified `v0.3.0`
synthesis modules without modifying any of the `26` frozen `v0.1.0` + `v0.2.0` source or
configuration files:

- `E5` (`Indra.Extensions.TransfiniteSurge`): Small member cardinality on `Hyperset.{u} A`,
  two-atom and multi-agent transfinite mutual-inclusion spirals climbing `tetration2 n`
  (`2 ↑↑ (n + 1)`) through the full `Cardinal.beth` tower over `Ordinal.{u}`, escape from
  `Dynamics.HImageFinite` precisely at `Ordinal.omega0`, anti-Hilbert duplication domination,
  diagonal rule-family escalation, and the dual-mode damping vs. transfinite-surge switch with `E3`.
- `E6` (`Indra.Extensions.WinskelCategory`): Diagrammatic Cartesian monoidal and monoidal-closed
  Lawvere fixed-point theorems (`ccc_lawvere_fixed_point`, `ccc_lawvere_exponential`,
  `ccc_lawvere_recovers_type`), categorical `PutGetLens` obstruction, and Winskel's (1986) full
  category-level equivalence `winskelEquivalence : PESCat.{u} ≌ PrimeAlgDomCat.{u}` (and derived
  `winskelAdjunction`) on general partial morphisms.
- `E7` (`Indra.Extensions.PetriUnfolding`): Occurrence nets ⇄ prime event structures
  (`occNetToPES_pesToOccNet_iso`), Engelfriet (1991) canonical branching-process unfolding of
  arbitrary `[Finite P]` 1-safe Petri nets (`unfoldOccNet`, `unfoldPES`, `unfold_soundness_step`,
  `unfold_soundness_reachable`, `unfold_completeness_reachable`), and concrete instantiations on
  1-safe L4-live `fivePhaseNet` (lifting its cyclic chain via `principalCause` and `winskelUnitIso`
  into `PrimeAlgDomCat`), a concurrent diamond net, and a conflict choice net.
- `E8` (`Indra.Extensions.KripkeTruth`): Kripke (1975) Strong Kleene `K₃` algebra with countable
  existential quantification `existsNat`, transfinite monotone iteration stabilizing strictly below
  `(Order.succ (Cardinal.mk Code)).ord`, minimal grounded fixed point (`groundedTruth_tSchema`),
  universal Liar undefinedness, three-fixed-point Truth-Teller split, closure ordinal `> ω`
  witness, and classical Lawvere/Tarski contrast.

Note: `Indra.AuditSynthesis` is intentionally excluded from this root so downstream consumers are
not polluted by `#print axioms` output.
-/
```

### `Indra/AuditSynthesis.lean`

```lean
/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
import Indra.Synthesis

/-!
# Project INDRA (`v0.3.0`) — Synthesis Axiom Audit

Standalone `#print axioms` verification for all `107` public theorems and flagship constructions
across `E5` (`TransfiniteSurge`), `E6` (`WinskelCategory`), `E7` (`PetriUnfolding`), and `E8`
(`KripkeTruth`). Every entry must depend strictly on subsets of
`{propext, Classical.choice, Quot.sound}` — zero custom axioms, zero `sorryAx`, zero large-cardinal
assumptions.

Run standalone via:
```
lake env lean Indra/AuditSynthesis.lean
```
-/

-- ============================================================================
-- E5: Transfinite Mutual-Inclusion Surge, Multi-Agent Network & Rule Escalation
-- ============================================================================
#print axioms Indra.Extensions.small_members
#print axioms Indra.Extensions.memberCard_le_of_mem_imp
#print axioms Indra.Extensions.two_pow_memberCard_le_powerset
#print axioms Indra.Extensions.memberCard_lt_powerset
#print axioms Indra.Extensions.memberCard_not_surj_of_lt
#print axioms Indra.Extensions.transfiniteSpiral_isSet
#print axioms Indra.Extensions.transfiniteSpiral_mutual_mem
#print axioms Indra.Extensions.transfiniteSpiral_not_wf
#print axioms Indra.Extensions.transfiniteSpiral_atom_separation
#print axioms Indra.Extensions.transfiniteSpiral_succ_cantor_jump
#print axioms Indra.Extensions.transfiniteSpiral_limit_absorbs
#print axioms Indra.Extensions.transfiniteSpiral_strictMono_card
#print axioms Indra.Extensions.transfiniteSpiral_all_distinct
#print axioms Indra.Extensions.transfiniteSpiral_finite_tetration
#print axioms Indra.Extensions.transfiniteSpiral_omega_infinite
#print axioms Indra.Extensions.transfiniteSpiral_beth_dominates
#print axioms Indra.Extensions.transfiniteSpiral_beats_hilbert_duplication
#print axioms Indra.Extensions.transfiniteSpiral_no_ceiling
#print axioms Indra.Extensions.transfiniteSpiral_finite_hImageFinite
#print axioms Indra.Extensions.transfiniteSpiral_escapes_hImageFinite
#print axioms Indra.Extensions.multiAgent_mutual_mem
#print axioms Indra.Extensions.multiAgent_atom_isolation
#print axioms Indra.Extensions.multiAgent_pairwise_distinct
#print axioms Indra.Extensions.multiAgent_beth_surge
#print axioms Indra.Extensions.diagonalRuleStep_mutual_mem
#print axioms Indra.Extensions.diagonalRuleStep_dominates_family
#print axioms Indra.Extensions.ruleSpace_strict_escalation
#print axioms Indra.Extensions.damping_vs_transfiniteSurge_switch

-- ============================================================================
-- E6: Categorical Lawvere/Lens Foundations & Winskel (1986) Category Equivalence
-- ============================================================================
#print axioms Indra.Extensions.ccc_lawvere_fixed_point
#print axioms Indra.Extensions.ccc_lawvere_exponential
#print axioms Indra.Extensions.ccc_lawvere_obstruction
#print axioms Indra.Extensions.ccc_lawvere_exponential_obstruction
#print axioms Indra.Extensions.ccc_lawvere_recovers_type
#print axioms Indra.Extensions.cat_lens_zero_phase_gap_impossible
#print axioms Indra.Extensions.primePred_le
#print axioms Indra.Extensions.primePred_configDomain_val
#print axioms Indra.Extensions.PrimeAlgDomHom.mono
#print axioms Indra.Extensions.prime_le_map_sup_iff
#print axioms Indra.Extensions.prime_le_map_iff
#print axioms Indra.Extensions.dom_le_of_primes
#print axioms Indra.Extensions.prime_step_comp_subsingleton
#print axioms Indra.Extensions.pes_hom_map_isConfig
#print axioms Indra.Extensions.configFunctor
#print axioms Indra.Extensions.domToESFun_eq_some_iff
#print axioms Indra.Extensions.exists_minimal_prime_above
#print axioms Indra.Extensions.domToES_map_comp_iff
#print axioms Indra.Extensions.domainToESFunctor
#print axioms Indra.Extensions.winskelUnitIso
#print axioms Indra.Extensions.orderIso_isCompletePrime_iff
#print axioms Indra.Extensions.winskelCounitIso
#print axioms Indra.Extensions.winskelEquivalence
#print axioms Indra.Extensions.winskelAdjunction
#print axioms Indra.Extensions.spiralTrackProjection_partial
#print axioms Indra.Extensions.configFunctor_map_spiralTrackProjection_balanced

-- ============================================================================
-- E7: Occurrence Nets & Engelfriet (1991) 1-Safe Petri Net Unfolding
-- ============================================================================
#print axioms Indra.Extensions.occNetToPES
#print axioms Indra.Extensions.pesToOccNet_step_iff
#print axioms Indra.Extensions.pesToOccNet_transGen_iff
#print axioms Indra.Extensions.pesToOccNet_le_iff
#print axioms Indra.Extensions.pesToOccNet_conflict_iff
#print axioms Indra.Extensions.pesToOccNet
#print axioms Indra.Extensions.occNetToPES_pesToOccNet_iso
#print axioms Indra.Extensions.rawEventStep_wf
#print axioms Indra.Extensions.rawEventStep_acyclic
#print axioms Indra.Extensions.rawEventLe_antisymm
#print axioms Indra.Extensions.rawEvent_finite_causes
#print axioms Indra.Extensions.rawEventConflict_symm
#print axioms Indra.Extensions.rawCo_symm
#print axioms Indra.Extensions.isValidEvent_of_step
#print axioms Indra.Extensions.isValidEvent_of_le
#print axioms Indra.Extensions.isValidCond_of_mem_rawPre
#print axioms Indra.Extensions.isValidEvent_co_of_ne
#print axioms Indra.Extensions.rawEvent_no_self_conflict
#print axioms Indra.Extensions.unfold_step_iff
#print axioms Indra.Extensions.unfold_le_iff
#print axioms Indra.Extensions.unfold_conflict_iff
#print axioms Indra.Extensions.unfoldOccNet
#print axioms Indra.Extensions.unfoldPES
#print axioms Indra.Extensions.cutConds_finite
#print axioms Indra.Extensions.unfold_soundness_step
#print axioms Indra.Extensions.unfold_soundness_reachable
#print axioms Indra.Extensions.unfold_completeness_reachable
#print axioms Indra.Extensions.fivePhaseNet_twoToken_oneSafe
#print axioms Indra.Extensions.fivePhaseNet_twoToken_live
#print axioms Indra.Extensions.fivePhaseNet_twoToken_oneSafe_and_live
#print axioms Indra.Extensions.concurrentDiamondNet_unfold_concurrent
#print axioms Indra.Extensions.choiceConflictNet_unfold_conflict

-- ============================================================================
-- E8: Kripke (1975) Strong Kleene K₃ Transfinite Truth Fixed-Point Theory
-- ============================================================================
#print axioms Indra.Extensions.kNot_u
#print axioms Indra.Extensions.kNot_mono
#print axioms Indra.Extensions.kAnd_mono
#print axioms Indra.Extensions.kOr_mono
#print axioms Indra.Extensions.kExists_mono
#print axioms Indra.Extensions.kNot_ofBool
#print axioms Indra.Extensions.kAnd_ofBool
#print axioms Indra.Extensions.kOr_ofBool
#print axioms Indra.Extensions.kExists_ofBool
#print axioms Indra.Extensions.evalK3_mono
#print axioms Indra.Extensions.kripkeJump_mono
#print axioms Indra.Extensions.kripkeStageFrom_mono_and_progressive
#print axioms Indra.Extensions.kripkeStageFrom_stabilizes
#print axioms Indra.Extensions.groundedTruth
#print axioms Indra.Extensions.groundedTruth_isLeastFixedPoint
#print axioms Indra.Extensions.groundedTruth_tSchema
#print axioms Indra.Extensions.liar_undefined_in_every_fixed_point
#print axioms Indra.Extensions.truthFree_classical_agree
#print axioms Indra.Extensions.truthTeller_three_fixed_points
#print axioms Indra.Extensions.kripke_closure_exceeds_omega
#print axioms Indra.Extensions.classical_tarski_lawvere_vs_kripke_k3
```

### Verbatim Normalized `lake env lean Indra/AuditSynthesis.lean` Output (`107/107` Entries)

```text
'Indra.Extensions.small_members' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.memberCard_le_of_mem_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.two_pow_memberCard_le_powerset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.memberCard_lt_powerset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.memberCard_not_surj_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_isSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_mutual_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_not_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_atom_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_succ_cantor_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_limit_absorbs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_strictMono_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_all_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_finite_tetration' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_omega_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_beth_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_beats_hilbert_duplication' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_no_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_finite_hImageFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.transfiniteSpiral_escapes_hImageFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.multiAgent_mutual_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.multiAgent_atom_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.multiAgent_pairwise_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.multiAgent_beth_surge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.diagonalRuleStep_mutual_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.diagonalRuleStep_dominates_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ruleSpace_strict_escalation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.damping_vs_transfiniteSurge_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ccc_lawvere_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ccc_lawvere_exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ccc_lawvere_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ccc_lawvere_exponential_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.ccc_lawvere_recovers_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.cat_lens_zero_phase_gap_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.primePred_le' does not depend on any axioms
'Indra.Extensions.primePred_configDomain_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.PrimeAlgDomHom.mono' depends on axioms: [propext]
'Indra.Extensions.prime_le_map_sup_iff' depends on axioms: [propext]
'Indra.Extensions.prime_le_map_iff' depends on axioms: [propext]
'Indra.Extensions.dom_le_of_primes' does not depend on any axioms
'Indra.Extensions.prime_step_comp_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.pes_hom_map_isConfig' does not depend on any axioms
'Indra.Extensions.configFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.domToESFun_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.exists_minimal_prime_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.domToES_map_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.domainToESFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.winskelUnitIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.orderIso_isCompletePrime_iff' depends on axioms: [propext, Quot.sound]
'Indra.Extensions.winskelCounitIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.winskelEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.winskelAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.spiralTrackProjection_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.configFunctor_map_spiralTrackProjection_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.occNetToPES' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.pesToOccNet_step_iff' does not depend on any axioms
'Indra.Extensions.pesToOccNet_transGen_iff' does not depend on any axioms
'Indra.Extensions.pesToOccNet_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.pesToOccNet_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.pesToOccNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.occNetToPES_pesToOccNet_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.rawEventStep_wf' does not depend on any axioms
'Indra.Extensions.rawEventStep_acyclic' depends on axioms: [Classical.choice]
'Indra.Extensions.rawEventLe_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.rawEvent_finite_causes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.rawEventConflict_symm' does not depend on any axioms
'Indra.Extensions.rawCo_symm' does not depend on any axioms
'Indra.Extensions.isValidEvent_of_step' does not depend on any axioms
'Indra.Extensions.isValidEvent_of_le' does not depend on any axioms
'Indra.Extensions.isValidCond_of_mem_rawPre' does not depend on any axioms
'Indra.Extensions.isValidEvent_co_of_ne' does not depend on any axioms
'Indra.Extensions.rawEvent_no_self_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unfold_step_iff' does not depend on any axioms
'Indra.Extensions.unfold_le_iff' does not depend on any axioms
'Indra.Extensions.unfold_conflict_iff' does not depend on any axioms
'Indra.Extensions.unfoldOccNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unfoldPES' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.cutConds_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unfold_soundness_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unfold_soundness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.unfold_completeness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_twoToken_oneSafe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_twoToken_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.fivePhaseNet_twoToken_oneSafe_and_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.concurrentDiamondNet_unfold_concurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.choiceConflictNet_unfold_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kNot_u' does not depend on any axioms
'Indra.Extensions.kNot_mono' depends on axioms: [propext, Classical.choice]
'Indra.Extensions.kAnd_mono' depends on axioms: [propext, Classical.choice]
'Indra.Extensions.kOr_mono' depends on axioms: [propext, Classical.choice]
'Indra.Extensions.kExists_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kNot_ofBool' does not depend on any axioms
'Indra.Extensions.kAnd_ofBool' depends on axioms: [propext, Classical.choice]
'Indra.Extensions.kOr_ofBool' depends on axioms: [propext, Classical.choice]
'Indra.Extensions.kExists_ofBool' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.evalK3_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kripkeJump_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kripkeStageFrom_mono_and_progressive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kripkeStageFrom_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.groundedTruth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.groundedTruth_isLeastFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.groundedTruth_tSchema' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.liar_undefined_in_every_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.truthFree_classical_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.truthTeller_three_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.kripke_closure_exceeds_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'Indra.Extensions.classical_tarski_lawvere_vs_kripke_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
