# Project INDRA (`v0.3.0`) — Additive Synthesis Specification (FROZEN · Post-3-Round Red-Team)

- **Version**: `v0.3.0` (Strictly additive over frozen `v0.1.0` core + frozen `v0.2.0` extensions)
- **Status**: **FROZEN** (Passed 3 rounds of zero-memory Astra-persona Spec Red-Team: R1 `3` P0 / `5` P1 / `6` P2 fixed → R2 `0` P0 / `3` P1 / `3` P2 fixed → R3 **`0` P0 / `0` P1 / `3` P2 `READY`**, all 3 P2 builder notes folded in)
- **Toolchain**: `leanprover/lean4:v4.37.0` + `mathlib4` `v4.37.0` (`module` system, `weak.linter.mathlibStandardSet = true`, `relaxedAutoImplicit = false`, `0` warnings, `0` `set_option` overrides; avoid deprecated `Cardinal.beth_succ` and `Ordinal.isInitial_succ` — use `Cardinal.beth_add_one`, `o + 1`, `Ordinal.limitRecOn_add_one`, `Ordinal.ToType.mk`, `Ordinal.ToType.toOrd`)
- **Axiom Hygiene**: Strictly `{propext, Classical.choice, Quot.sound}` — **zero large cardinals**, zero custom `axiom`, zero `sorry`/`admit`/`unsafe`/`partial`/`native_decide`/`implemented_by`, zero `maxHeartbeats` overrides, 100% UTF-8 LF (`0` BOM, `0` CRLF).
- **Frozen Isolation (`26/26` Files)**: ALL `26` sealed `v0.1.0` + `v0.2.0` source and configuration files (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Indra.lean`, `Indra/Audit.lean`, `Indra/Extensions.lean`, `Indra/AuditExtensions.lean`, `16` core `.lean` files, and `3` `v0.2.0` extension `.lean` files) remain **byte-for-byte SHA-256 unchanged**.
- **Decoupled Presentation Policy**: 100% standard mathematical terminology in all `.lean` files, public theorem names, and docstrings; worldbuilding/philosophical mappings remain exclusively in `docs/MOTIVATION.md`.

---

## §0. Exact Claim Boundaries (Hardened Against Astra-Class Audit)

1. **Axiom Whitelist**: All `v0.3.0` theorems depend strictly on Lean's standard axioms `{propext, Classical.choice, Quot.sound}` (with exact zero-axiom / choice-free subsets logged verbatim in `Indra/AuditSynthesis.lean`). Describe as *zero custom axioms, zero large cardinals, zero sorry* — never *choice-free*.
2. **Transfinite Surge (`E5`) Universe & Recursion Scope**:
   - `memberCard (x : Hyperset.{u} A) : Cardinal.{u}` is defined via `Small.{u} {y : Hyperset.{u} A // Mem y x}` (`Shrink.{u}`), staying strictly inside `Cardinal.{u}` without universe inflation or large-cardinal assumptions.
   - `transfiniteSpiral` and `multiAgentTransfiniteNet` are indexed by `Ordinal.{u}` (using `Ordinal.limitRecOn` with limit parameter families indexed via `λ.ToType : Type u` via `Ordinal.ToType.mk` / `Ordinal.ToType.toOrd` and `Shrink.{u}`); `transfiniteSpiral` satisfies `Dynamics.HImageFinite` at every finite `n : ℕ` (`transfiniteSpiral_finite_hImageFinite`), exhibits power-tower growth `2 ↑↑ n`, breaks `Dynamics.HImageFinite` precisely at `Ordinal.omega0` (`transfiniteSpiral_escapes_hImageFinite`), and dominates `Cardinal.beth α` at `Ordinal.omega0 + α` for every `α : Ordinal.{u}`.
   - In `multiAgentTransfiniteNet`, `multiAgent_beth_surge` holds for all `I : Type u` (including `IsEmpty I`, since `memberCard (Macro 0) = 1` still yields `2^1 = 2`, `2^2 = 4`, ...); non-well-foundedness `¬ IsWF (Macro α)` holds when `[Nonempty I]` (or via `Agents α i` whenever `i : I`).
   - `diagonalRuleStep` and `diagonalRuleIter` diagonalize over arbitrary **`Type u`-small** operator families `R : J → Hyperset.{u} A → Hyperset.{u} A` (not proper-class families in `Type (u + 1)`).
3. **Categorical Foundations (`E6`) Scope**:
   - Uses Mathlib4 `v4.37.0`'s non-deprecated monoidal-closed API (`[CartesianMonoidalCategory C]`, `[MonoidalClosed C]`, `Mathlib.CategoryTheory.Monoidal.Closed.Cartesian`, `open scoped CategoryTheory.CartesianClosed`) rather than deprecated `CartesianClosed`.
   - `WeaklyPointSurjective (f : A ⊗ A ⟶ B)` puts the parameter on the **right** factor matching Mathlib4's `MonoidalClosed.uncurry : (Y ⟶ A ⟹ X) → (A ⊗ Y ⟶ X)`: `∀ h : A ⟶ B, ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = h`. `ccc_lawvere_fixed_point` is proved diagrammatically in any `[CartesianMonoidalCategory C]` (note Mathlib4's `CartesianMonoidalCategory` API depends on `{propext, Classical.choice, Quot.sound}`), and `ccc_lawvere_exponential` derives it for any point-surjective `f : A ⟶ (A ⟹ B)` under `[MonoidalClosed C]`.
   - `winskelEquivalence : CategoryTheory.Equivalence PESCat.{u} PrimeAlgDomCat.{u}` (and its derived `CategoryTheory.Adjunction`) formalizes Winskel's (1986) **full category-level equivalence** between prime event structures with **Winskel partial morphisms (`PESHom`)** and coherent finitary prime algebraic domains with **compatible-sup-preserving, binary-compatible-inf-preserving (stable), prime-step-subsingleton morphisms (`PrimeAlgDomHom`)** — lifting `E2`'s frozen object-level isomorphisms into natural isomorphisms.
4. **Petri Unfolding (`E7`) Scope**:
   - `IsOneSafe N m₀` requires both ordinary arc multiplicities (`∀ t p, N.pre t p ≤ 1 ∧ N.post t p ≤ 1`) and 1-boundedness of every reachable marking (`∀ m, Reachable N m₀ m → ∀ p, m p ≤ 1`).
   - Canonical Engelfriet (1991) branching-process unfolding `unfoldOccNet` / `unfoldPES` applies to **arbitrary finite-place nets** (`[Finite P]`, arbitrary transition type `T`, including empty presets, empty postsets, self-loops, identical-signature transitions, arbitrary cycles, concurrency, and conflicts), proving `OccurrenceNet` structural soundness under `[Finite P]`, while **all three behavioral correspondence theorems — single-step simulation soundness (`unfold_soundness_step`), reachability simulation soundness (`unfold_soundness_reachable`), and marking completeness (`unfold_completeness_reachable`) — hold under `[Finite P]` and `IsOneSafe N m₀`** (requiring no extra non-empty-preset hypothesis; empty-preset transitions under `IsOneSafe N m₀` must have empty postsets so `fire N m t = m` reuses `C`, rather than claiming single-step replay for repeated empty-preset no-ops), plus concrete instantiations on `fivePhaseNet` (`m₀ = e₀ + e₂`), a concurrent diamond net, and a conflict choice net.
   - `occNetToPES` and `pesToOccNet` establish the exact object-level round-trip `EventStructureIso ES (occNetToPES (pesToOccNet ES))`; categorical coreflection of *all* 1-safe Petri nets (with Petri-net morphisms) is outside scope.
5. **Kripke Strong Kleene Truth (`E8`) Scope**:
   - Formalizes Kripke (1975) Strong Kleene `K₃` partial truth valuation over `Code : Type u` with countable existential quantification `existsNat : (ℕ → KFormula Code) → KFormula Code` (yielding genuine transfinite closure ordinal strictly exceeding `ω`).
   - Consistency is encoded by total maps `Code → Kleene3` ordered by the flat information order `infoLe` (`u ≤ f`, `u ≤ t`), with `u` as bottom; transfinite iteration from any progressive seed stabilizes strictly below the **cardinal-successor initial ordinal** `(Order.succ (Cardinal.mk Code)).ord` (e.g., `< ω₁` for `Code = ℕ`, `< n + 1` for finite `|Code| = n`) without large cardinals.
   - Classical vs. `K₃` separation contrasts 2-valued classical Tarski/Lawvere impossibility against `K₃` exact T-schema satisfaction (`groundedTruth_tSchema`), while disclosing that `groundedTruth` assigns every Liar code `.u` (gappy/paracomplete, not paraconsistent/dialetheic).

---

## §1. File & Module Layout (`6` New Additive Files; `26` Frozen Files Untouched)

| ID | File Path | Key Imports | Purpose |
| :--- | :--- | :--- | :--- |
| **`E5`** | `Indra/Extensions/TransfiniteSurge.lean` | `Indra.Extensions.FiveElementDamping`, `Indra.Hyperset.ZFAU`, `Indra.Hyperset.WFEmbed`, `Mathlib.SetTheory.Cardinal.Aleph`, `Mathlib.SetTheory.Cardinal.Arithmetic`, `Mathlib.SetTheory.Ordinal.Arithmetic` | Member cardinality, 2-atom & multi-agent transfinite Beth-tower mutual-inclusion spirals, diagonal rule-rewrite escalation, finite `HImageFinite` vs. `ω` escape, and dual-mode damping/surge switch. |
| **`E6`** | `Indra/Extensions/WinskelCategory.lean` | `Indra.Extensions.PrimeEventNet`, `Indra.Dynamics.LawvereRosen`, `Mathlib.CategoryTheory.Equivalence`, `Mathlib.CategoryTheory.Adjunction.Basic`, `Mathlib.CategoryTheory.Monoidal.Closed.Cartesian`, `Mathlib.CategoryTheory.Monoidal.Types.Basic`, `Mathlib.CategoryTheory.Monoidal.Closed.Types` | CCC Lawvere fixed-point & categorical `PutGetLens` obstruction; full Winskel (1986) `CategoryTheory.Equivalence PESCat PrimeAlgDomCat` & `Adjunction`. |
| **`E7`** | `Indra/Extensions/PetriUnfolding.lean` | `Indra.Extensions.FiveElementDamping`, `Indra.Extensions.WinskelCategory`, `Mathlib.Data.Set.Card` | Occurrence Nets ⇄ Prime Event Structures; Engelfriet canonical unfolding of arbitrary `[Finite P]` 1-safe Petri nets (soundness & marking completeness under `[Finite P]` and `IsOneSafe` vs. `Reachable`/`fire`); `fivePhaseNet` 1-safe L4-live unfolding + diamond/conflict witnesses + end-to-end `E3 → E2 → E6` chain. |
| **`E8`** | `Indra/Extensions/KripkeTruth.lean` | `Indra.Dynamics.LawvereRosen`, `Mathlib.SetTheory.Cardinal.Ordinal` | Strong Kleene `K₃` algebra, `existsNat` self-referential formula syntax, generalized transfinite Kripke iteration & minimal grounded fixed point, universal Liar `.u` theorem, Truth-Teller 3-fixed-point split, exact closure ordinal `> ω` witness, and classical Lawvere/Tarski contrast. |
| **`E9a`** | `Indra/Synthesis.lean` | `Indra.Extensions`, `E5`–`E8` | Quiet additive public root for `v0.3.0` (`lake build Indra Indra.Extensions Indra.Synthesis`). |
| **`E9b`** | `Indra/AuditSynthesis.lean` | `Indra.Synthesis` | Standalone `#print axioms` audit of every public `v0.3.0` theorem. |

---

## §2. Detailed Module Specifications

### Module `E5`: `Indra/Extensions/TransfiniteSurge.lean`

#### Layer 1: Member Cardinality & Anti-Hilbert Cantor Jump on `Hyperset.{u} A`
- `theorem small_members {A : Type u} (x : Hyperset.{u} A) : Small.{u} {y : Hyperset.{u} A // Mem y x}`
- `noncomputable def memberCard {A : Type u} (x : Hyperset.{u} A) : Cardinal.{u} := Cardinal.mk (Shrink.{u} {y : Hyperset.{u} A // Mem y x})`
- `theorem memberCard_le_of_mem_imp {x y : Hyperset.{u} A} (h : ∀ z, Mem z x → Mem z y) : memberCard x ≤ memberCard y`
- `theorem two_pow_memberCard_le_powerset {A : Type u} (x : Hyperset.{u} A) : 2 ^ memberCard x ≤ memberCard (powerset x)`
- `theorem memberCard_lt_powerset {A : Type u} (x : Hyperset.{u} A) : memberCard x < memberCard (powerset x)`
- `theorem memberCard_not_surj_of_lt {x y : Hyperset.{u} A} (h : memberCard x < memberCard y) : ¬ ∃ f : {z // Mem z x} → {z // Mem z y}, Function.Surjective f`

#### Layer 2: Two-Atom Transfinite Beth Mutual-Inclusion Spiral (`Ordinal.{u}`)
- `noncomputable def transfiniteSpiral {A : Type u} (uA uM : A) : Ordinal.{u} → Hyperset.{u} A × Hyperset.{u} A`
  Defined by `Ordinal.limitRecOn`:
  - `0`: Unique solution `(A₀, M₀)` of `A₀ = {atom uA, M₀}`, `M₀ = {atom uM, A₀}`.
  - `β + 1`: Unique solution `(A_{β+1}, M_{β+1})` of
    `A_{β+1} = {atom uA, M_{β+1}} ∪ {s | Mem s (powerset (A β))}`,
    `M_{β+1} = {atom uM, A_{β+1}} ∪ {s | Mem s (powerset (M β))}`
    (parameter type `PUnit.{u + 1} ⊕ Shrink.{u} {s // Mem s (powerset _)} : Type u`).
  - `limit λ` (`Order.IsSuccLimit λ`): Index `< λ` via `λ.ToType : Type u` (`i.toOrd.val < λ` via `Ordinal.ToType.toOrd`, with inverse `Ordinal.ToType.mk ⟨β, hβ⟩`), so parameter type is
    `PUnit.{u + 1} ⊕ λ.ToType ⊕ (Σ i : λ.ToType, Shrink.{u} {s // Mem s (powerset (A i.toOrd.val))}) : Type u`,
    producing unique solution `(A_λ, M_λ)` of:
    `A_λ = {atom uA, M_λ} ∪ {A β | β < λ} ∪ ⋃_{β < λ} {s | Mem s (powerset (A β))}`,
    `M_λ = {atom uM, A_λ} ∪ {M β | β < λ} ∪ ⋃_{β < λ} {s | Mem s (powerset (M β))}`.
- Required theorems (note: theorems 9–15 require NO `uA ≠ uM` hypothesis!):
  1. `transfiniteSpiral_isSet (uA uM : A) (α : Ordinal.{u}) : IsSet (transfiniteSpiral uA uM α).1 ∧ IsSet (transfiniteSpiral uA uM α).2`
  2. `transfiniteSpiral_mutual_mem (uA uM : A) (α : Ordinal.{u}) : Mem (transfiniteSpiral uA uM α).2 (transfiniteSpiral uA uM α).1 ∧ Mem (transfiniteSpiral uA uM α).1 (transfiniteSpiral uA uM α).2`
  3. `transfiniteSpiral_not_wf (uA uM : A) (α : Ordinal.{u}) : ¬ IsWF (transfiniteSpiral uA uM α).1 ∧ ¬ IsWF (transfiniteSpiral uA uM α).2`
  4. `transfiniteSpiral_atom_separation {uA uM : A} (hne : uA ≠ uM) (α : Ordinal.{u}) : Mem (atom uA) (transfiniteSpiral uA uM α).1 ∧ ¬ Mem (atom uA) (transfiniteSpiral uA uM α).2 ∧ Mem (atom uM) (transfiniteSpiral uA uM α).2 ∧ ¬ Mem (atom uM) (transfiniteSpiral uA uM α).1`
  5. `transfiniteSpiral_succ_cantor_jump (uA uM : A) (α : Ordinal.{u}) : 2 ^ memberCard (transfiniteSpiral uA uM α).1 ≤ memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧ 2 ^ memberCard (transfiniteSpiral uA uM α).2 ≤ memberCard (transfiniteSpiral uA uM (α + 1)).2`
  6. `transfiniteSpiral_limit_absorbs (uA uM : A) {λ : Ordinal.{u}} (hlim : Order.IsSuccLimit λ) {β : Ordinal.{u}} (hβ : β < λ) : Mem (transfiniteSpiral uA uM β).1 (transfiniteSpiral uA uM λ).1 ∧ 2 ^ memberCard (transfiniteSpiral uA uM β).1 ≤ memberCard (transfiniteSpiral uA uM λ).1`
  7. `transfiniteSpiral_strictMono_card (uA uM : A) {β α : Ordinal.{u}} (h : β < α) : memberCard (transfiniteSpiral uA uM β).1 < memberCard (transfiniteSpiral uA uM α).1 ∧ memberCard (transfiniteSpiral uA uM β).2 < memberCard (transfiniteSpiral uA uM α).2`
  8. `transfiniteSpiral_all_distinct {uA uM : A} (hne : uA ≠ uM) {β α : Ordinal.{u}} (h : β < α) : (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).1 ∧ (transfiniteSpiral uA uM β).2 ≠ (transfiniteSpiral uA uM α).2 ∧ (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).2`
  9. `def tetration2 : ℕ → ℕ | 0 => 2 | n + 1 => 2 ^ tetration2 n` and `transfiniteSpiral_finite_tetration (uA uM : A) (n : ℕ) : (tetration2 n : Cardinal.{u}) ≤ memberCard (transfiniteSpiral uA uM n).1`
  10. `transfiniteSpiral_omega_infinite (uA uM : A) : Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM Ordinal.omega0).1`
  11. `transfiniteSpiral_beth_dominates (uA uM : A) (α : Ordinal.{u}) : Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).1 ∧ Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).2`
  12. `transfiniteSpiral_beats_hilbert_duplication (uA uM : A) {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) {κ : Cardinal.{u}} (hκ : κ ≤ memberCard (transfiniteSpiral uA uM α).1) : memberCard (transfiniteSpiral uA uM α).1 + κ < memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧ memberCard (transfiniteSpiral uA uM α).1 * κ < memberCard (transfiniteSpiral uA uM (α + 1)).1`
  13. `transfiniteSpiral_no_ceiling (uA uM : A) (U : Hyperset.{u} A) : ∃ α : Ordinal.{u}, memberCard U < memberCard (transfiniteSpiral uA uM α).1 ∧ ¬ ∃ f : {z // Mem z U} → {z // Mem z (transfiniteSpiral uA uM α).1}, Function.Surjective f`
  14. `transfiniteSpiral_finite_hImageFinite (uA uM : A) (n : ℕ) : Dynamics.HImageFinite (transfiniteSpiral uA uM n).1 ∧ Dynamics.HImageFinite (transfiniteSpiral uA uM n).2`
  15. `transfiniteSpiral_escapes_hImageFinite (uA uM : A) : ¬ Dynamics.HImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1`

#### Layer 3: Grand-Scene Multi-Agent Transfinite Network
- `noncomputable def multiAgentTransfiniteNet {A I : Type u} (anchor : I → A) (uM : A) : Ordinal.{u} → (I → Hyperset.{u} A) × Hyperset.{u} A`
  FlatSystem indeterminate type `Option I : Type u` (`some i` = agent `i`, `none` = macro). At every `α : Ordinal.{u}`, edges connect every pair of distinct indeterminates (`i ≠ j`); parameters at `0` are `{atom (anchor i)}` / `{atom uM}`; at `β + 1` adjoin `members (powerset _)` via `Shrink.{u}`; at limit `λ` adjoin `< λ` history and `< λ` powerset members via `λ.ToType` (`Ordinal.ToType.toOrd` / `Ordinal.ToType.mk`) + `Shrink.{u}`.
- Required theorems (assuming `Function.Injective anchor` and `∀ i, anchor i ≠ uM`):
  1. `multiAgent_mutual_mem`: `∀ α i, Mem (Macro α) (Agents α i) ∧ Mem (Agents α i) (Macro α)` and `∀ α i j, i ≠ j → Mem (Agents α j) (Agents α i)`.
  2. `multiAgent_atom_isolation`: `∀ α i j, Mem (atom (anchor i)) (Agents α j) ↔ i = j`, `∀ α i, ¬ Mem (atom (anchor i)) (Macro α)`, `∀ α i, ¬ Mem (atom uM) (Agents α i)`.
  3. `multiAgent_pairwise_distinct`: `∀ α i j, i ≠ j → Agents α i ≠ Agents α j`, and `∀ α i, Agents α i ≠ Macro α`.
  4. `multiAgent_beth_surge`: `∀ α i, Cardinal.beth α ≤ memberCard (Agents (Ordinal.omega0 + α) i)` and `∀ α, Cardinal.beth α ≤ memberCard (Macro (Ordinal.omega0 + α))` (holds for arbitrary `I : Type u`, including `IsEmpty I`).

#### Layer 4: Diagonal Rule-Rewrite Escalation & Dual-Mode Damping/Surge Switch
- `noncomputable def diagonalRuleStep {A J : Type u} (uA uM : A) (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) : Hyperset.{u} A × Hyperset.{u} A`
  Forms the single small union `U` of all members of `x` and all members of `R j x` across `j : J` (via `FlatSystem` with `Param := Shrink.{u} {z // Mem z x} ⊕ Σ j : J, Shrink.{u} {z // Mem z (R j x)}`), then solves:
  `A* = {atom uA, M*} ∪ members (powerset U)`, `M* = {atom uM, A*} ∪ members (powerset U)`.
- Required theorems:
  1. `diagonalRuleStep_mutual_mem {A J : Type u} {uA uM : A} (hne : uA ≠ uM) (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) : Mem (diagonalRuleStep uA uM R x).2 (diagonalRuleStep uA uM R x).1 ∧ Mem (diagonalRuleStep uA uM R x).1 (diagonalRuleStep uA uM R x).2 ∧ Mem (atom uA) (diagonalRuleStep uA uM R x).1 ∧ ¬ Mem (atom uA) (diagonalRuleStep uA uM R x).2 ∧ Mem (atom uM) (diagonalRuleStep uA uM R x).2 ∧ ¬ Mem (atom uM) (diagonalRuleStep uA uM R x).1`
  2. `diagonalRuleStep_dominates_family {A J : Type u} (uA uM : A) (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) : memberCard x < memberCard (diagonalRuleStep uA uM R x).1 ∧ ∀ j : J, memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 ∧ (diagonalRuleStep uA uM R x).1 ≠ R j x`
  3. Given `J : ℕ → Type u`, `R : ∀ n, J n → Hyperset.{u} A → Hyperset.{u} A`, `x₀ : Hyperset.{u} A`, define `diagonalRuleIter uA uM R x₀ : ℕ → Hyperset.{u} A` (via `Nat.strongRecOn` or `termination_by n => n; decreasing_by exact p.2.1.isLt`) by:
     - `0 ↦ x₀`
     - `n + 1 ↦ (diagonalRuleStep uA uM (fun p : Σ k : Fin (n + 1), Σ _ : Fin (n + 1), J k.val => fun _ => R p.1.val p.2.2 (diagonalRuleIter uA uM R x₀ p.2.1.val)) (diagonalRuleIter uA uM R x₀ n)).1`
     Prove `ruleSpace_strict_escalation`:
     `StrictMono (fun n => memberCard (diagonalRuleIter uA uM R x₀ n)) ∧ ∀ n : ℕ, ∀ k ≤ n, ∀ m ≤ n, ∀ j : J k, memberCard (R k j (diagonalRuleIter uA uM R x₀ m)) < memberCard (diagonalRuleIter uA uM R x₀ (n + 1))`.
  4. `damping_vs_transfiniteSurge_switch`: Master dual-mode theorem uniting `E3`'s damped pole (`T_bal` exponential contraction `(99/100)^n` with zero-phase-gap `PutGetLens` fixed point at `eqState`) with `E5`'s unsealed surge pole (`transfiniteSpiral_finite_hImageFinite` vs. `transfiniteSpiral_escapes_hImageFinite`, `transfiniteSpiral_no_ceiling`, `transfiniteSpiral_beth_dominates`, and `diagonalRuleStep_dominates_family`).

---

### Module `E6`: `Indra/Extensions/WinskelCategory.lean`

#### Layer 1: Categorical Lawvere Fixed-Point & Categorical `PutGetLens` Obstruction
- Imports: `Mathlib.CategoryTheory.Monoidal.Closed.Cartesian`, `Mathlib.CategoryTheory.Monoidal.Types.Basic`, `Mathlib.CategoryTheory.Monoidal.Closed.Types`, `open scoped CategoryTheory.CartesianClosed`.
- `def WeaklyPointSurjective {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] {A B : C} (f : A ⊗ A ⟶ B) : Prop := ∀ h : A ⟶ B, ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = h` (parameter on the **RIGHT** factor).
- `theorem ccc_lawvere_fixed_point`: In any `[CartesianMonoidalCategory C]`, if `WeaklyPointSurjective f`, then `∀ g : B ⟶ B, ∃ b : 𝟙_ C ⟶ B, b ≫ g = b` (diagrammatic proof; inherits `{propext, Classical.choice, Quot.sound}` from Mathlib4's `CartesianMonoidalCategory`).
- `theorem ccc_lawvere_exponential`: Under `[MonoidalClosed C]`, if `f : A ⟶ (A ⟹ B)` satisfies `∀ k : 𝟙_ C ⟶ (A ⟹ B), ∃ a : 𝟙_ C ⟶ A, a ≫ f = k`, then `WeaklyPointSurjective (MonoidalClosed.uncurry f)`, hence `∀ g : B ⟶ B, ∃ b : 𝟙_ C ⟶ B, b ≫ g = b`.
- `theorem ccc_lawvere_obstruction`: If `δ : B ⟶ B` has no global fixed point (`∀ b : 𝟙_ C ⟶ B, b ≫ δ ≠ b`), then no `WeaklyPointSurjective` `f : A ⊗ A ⟶ B` exists (and under `[MonoidalClosed C]`, no point-surjective `A ⟶ (A ⟹ B)` exists).
- `theorem ccc_lawvere_recovers_type`: Instantiating `C = Type u` via `TypeCat.ofHom (fun p : α × α => f p.2 p.1)` proves that any `Function.Surjective (f : α → α → β)` induces a `WeaklyPointSurjective` morphism `α ⊗ α ⟶ β` in `Type u`, recovering `Dynamics.lawvere_fixed_point` via `ccc_lawvere_fixed_point`.
- `structure CatPutGetLens {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] (M A : C)` with `get : M ⟶ A`, `put : M ⊗ A ⟶ M`, `put_get : put ≫ get = snd M A`, plus `theorem cat_lens_zero_phase_gap_impossible`: if `∀ a : 𝟙_ C ⟶ A, a ≫ act ≠ a`, then `¬ ∃ m : 𝟙_ C ⟶ M, m = lift m (m ≫ get ≫ act) ≫ put`.

#### Layer 2: Winskel (1986) Full Category Equivalence `PESCat.{u} ≌ PrimeAlgDomCat.{u}`
- **Object wrappers** (directly wrapping `E2`'s frozen `PrimeEventStructure` and `PrimeAlgebraicDomain`):
  - `structure PESCat : Type (u + 1)` with `Event : Type u`, `es : PrimeEventStructure Event`.
  - `structure PrimeAlgDomCat : Type (u + 1)` with `Carrier : Type u`, `instOrder : PartialOrder Carrier`, `dom : PrimeAlgebraicDomain Carrier` (register `instance (X : PrimeAlgDomCat.{u}) : PartialOrder X.Carrier := X.instOrder`).
- **Helper**: `def primePred {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) (p : D) : D := dom.sup {q : D | dom.IsCompletePrime q ∧ q < p} (fun _ h₁ _ h₂ => ⟨p, le_of_lt h₁.2, le_of_lt h₂.2⟩)`.
- **Morphisms**:
  - `structure PESHom (X Y : PESCat.{u}) : Type u`:
    - `toFun : X.Event → Option Y.Event`
    - `cause_cover : ∀ e₁ e₂, toFun e₁ = some e₂ → ∀ d₂, Y.es.le d₂ e₂ → ∃ d₁, X.es.le d₁ e₁ ∧ toFun d₁ = some d₂`
    - `conflict_reflect : ∀ e₁ e₁' e₂ e₂', toFun e₁ = some e₂ → toFun e₁' = some e₂' → (Y.es.conflict e₂ e₂' ∨ (e₂ = e₂' ∧ e₁ ≠ e₁')) → X.es.conflict e₁ e₁'`
  - `structure PrimeAlgDomHom (X Y : PrimeAlgDomCat.{u}) : Type u`:
    - `toFun : X.Carrier → Y.Carrier`
    - `map_sup : ∀ (S : Set X.Carrier) (hS : PairwiseCompat S), ∃ hIm : PairwiseCompat (toFun '' S), toFun (X.dom.sup S hS) = Y.dom.sup (toFun '' S) hIm`
    - `map_compat_inf : ∀ x y : X.Carrier, Compat x y → ∀ z : Y.Carrier, z ≤ toFun x → z ≤ toFun y → ∃ w : X.Carrier, w ≤ x ∧ w ≤ y ∧ z ≤ toFun w`
    - `prime_step_subsingleton : ∀ p : X.Carrier, X.dom.IsCompletePrime p → {r : Y.Carrier | Y.dom.IsCompletePrime r ∧ r ≤ toFun p ∧ ¬ r ≤ toFun (primePred X.dom p)}.Subsingleton`
- **`Category.{u} PESCat.{u}`** and **`Category.{u} PrimeAlgDomCat.{u}`** instances with `@[ext]` lemmas.
- **Functors & Equivalence**:
  1. `def configFunctor : PESCat.{u} ⥤ PrimeAlgDomCat.{u}`
  2. `noncomputable def domainToESFunctor : PrimeAlgDomCat.{u} ⥤ PESCat.{u}`
  3. `noncomputable def winskelUnitIso : 𝟭 PESCat.{u} ≅ configFunctor ⋙ domainToESFunctor`
  4. `noncomputable def winskelCounitIso : domainToESFunctor ⋙ configFunctor ≅ 𝟭 PrimeAlgDomCat.{u}`
  5. `noncomputable def winskelEquivalence : CategoryTheory.Equivalence PESCat.{u} PrimeAlgDomCat.{u}`
  6. `noncomputable def winskelAdjunction : configFunctor.{u} ⊣ domainToESFunctor.{u} := winskelEquivalence.toAdjunction`
  7. **Concrete Partial Morphism Witness**: `spiralTrackProjection : PESHom ⟨Bool × ℕ, spiralEventNet⟩ ⟨ℕ, linearNatES⟩` mapping `(false, n) ↦ some n` and `(true, n) ↦ none`, proving genuine partiality (`toFun (true, 0) = none`, `toFun (false, 0) = some 0`) and verifying `configFunctor.map spiralTrackProjection` on `balancedConfig n`.

---

### Module `E7`: `Indra/Extensions/PetriUnfolding.lean`

#### Layer 1: 1-Safe Petri Nets & Occurrence Nets ⇄ Prime Event Structures
- `def IsOrdinary {P T : Type*} (N : PetriNet P T) : Prop := ∀ t p, N.pre t p ≤ 1 ∧ N.post t p ≤ 1`
- `def IsOneSafe {P T : Type*} (N : PetriNet P T) (m₀ : Marking P) : Prop := IsOrdinary N ∧ ∀ m, Reachable N m₀ m → ∀ p, m p ≤ 1`
- `structure OccurrenceNet (B E : Type u)` where:
  - `preCond : E → Set B`, `postCond : E → Set B`
  - `no_backward_branching : ∀ b e₁ e₂, b ∈ postCond e₁ → b ∈ postCond e₂ → e₁ = e₂`
  - `acyclic : ∀ e, ¬ Relation.TransGen (fun e₁ e₂ => ∃ b, b ∈ postCond e₁ ∧ b ∈ preCond e₂) e e`
  - `finite_causes : ∀ e, {d : E | Relation.ReflTransGen (fun e₁ e₂ => ∃ b, b ∈ postCond e₁ ∧ b ∈ preCond e₂) d e}.Finite`
  - `no_self_conflict : ∀ e, ¬ OccConflict preCond postCond e e` (where `OccImmConflict e₁ e₂ := e₁ ≠ e₂ ∧ ∃ b, b ∈ preCond e₁ ∧ b ∈ preCond e₂` and `OccConflict e₁ e₂ := ∃ d₁ d₂, OccLe d₁ e₁ ∧ OccLe d₂ e₂ ∧ OccImmConflict d₁ d₂`)
- `def occNetToPES (O : OccurrenceNet B E) : PrimeEventStructure E`
- `def OccCond (ES : PrimeEventStructure E) : Type u := {p : E × E // ES.le p.1 p.2 ∧ p.1 ≠ p.2} ⊕ {s : Set E // ∃ e₁ e₂, ES.conflict e₁ e₂ ∧ s = {e₁, e₂}}`
- `def pesToOccNet (ES : PrimeEventStructure E) : OccurrenceNet (OccCond ES) E` (causal condition `(e₁, e₂)` has `postCond` at `e₁` and `preCond` at `e₂`; conflict condition `{e₁, e₂}` has empty `postCond` and `preCond` at `e₁` and `e₂`).
- `def occNetToPES_pesToOccNet_iso (ES : PrimeEventStructure E) : EventStructureIso ES (occNetToPES (pesToOccNet ES))`

#### Layer 2: Engelfriet (1991) Canonical Branching-Process Unfolding (`[Finite P]`)
- Given `P T : Type u`, `[Finite P]` (NEVER `[Fintype P] [DecidableEq P]`, complying with `linter.unusedFintypeInType` and `0 set_option`!), `N : PetriNet P T`, `m₀ : Marking P`:
- Mutual inductive syntactic unfolding trees:
  ```lean
  mutual
    inductive RawCond (N : PetriNet P T) : Type u
      | init (p : P) : RawCond N
      | post (e : RawEvent N) (p : P) : RawCond N
    inductive RawEvent (N : PetriNet P T) : Type u
      | mk (t : T) (preMap : {p : P // N.pre t p = 1} → RawCond N) : RawEvent N
  end
  ```
- Exact structural relations (using `RawCond.rec`/`RawEvent.rec`, zero `Fintype` needed!):
  - `rawCondPlace`, `rawEventTrans`, `rawPre (RawEvent.mk t preMap) := Set.range preMap`.
  - Immediate event predecessor `rawEventStep e₁ e₂ := ∃ p, (rawPre e₂) (RawCond.post e₁ p)` (proved `WellFounded` directly by `RawEvent.rec`!).
  - Event causal order `rawEventLe := Relation.ReflTransGen rawEventStep`, immediate conflict `rawEventImmConflict e₁ e₂ := e₁ ≠ e₂ ∧ ∃ c, c ∈ rawPre e₁ ∧ c ∈ rawPre e₂`, hereditary conflict `rawEventConflict e₁ e₂ := ∃ d₁ d₂, rawEventLe d₁ e₁ ∧ rawEventLe d₂ e₂ ∧ rawEventImmConflict d₁ d₂`.
  - **Exact Engelfriet flow order & conflict on conditions**:
    - `rawCondLe c₁ c₂ := c₁ = c₂ ∨ ∃ e₂ p₂, c₂ = .post e₂ p₂ ∧ ∃ e', rawEventLe e' e₂ ∧ c₁ ∈ rawPre e'`
    - `rawCondConflict c₁ c₂ := ∃ e₁ p₁ e₂ p₂, c₁ = .post e₁ p₁ ∧ c₂ = .post e₂ p₂ ∧ rawEventConflict e₁ e₂`
    - `rawCo c₁ c₂ := ¬ rawCondLe c₁ c₂ ∧ ¬ rawCondLe c₂ c₁ ∧ ¬ rawCondConflict c₁ c₂`
  - Mutual inductive validity predicates `IsValidCond N m₀ : RawCond N → Prop` / `IsValidEvent N m₀ : RawEvent N → Prop` enforcing initial-marking match (`m₀ p = 1`), postset match (`N.post e.trans p = 1`), place match (`rawCondPlace (preMap p) = p.val`), and pairwise `rawCo (preMap p₁) (preMap p₂)` for `p₁ ≠ p₂`, with subtype abbreviations `abbrev ValidCond N m₀ := {c : RawCond N // IsValidCond N m₀ c}` and `abbrev ValidEvent N m₀ := {e : RawEvent N // IsValidEvent N m₀ e}`.
- **Flagship Unfolding Theorems**:
  1. `def unfoldOccNet [Finite P] (N : PetriNet P T) (m₀ : Marking P) : OccurrenceNet (ValidCond N m₀) (ValidEvent N m₀)` (acyclicity via `WellFounded` of `rawEventStep`; `finite_causes` via `[Finite P]` + `RawEvent.rec`).
  2. `def unfoldPES [Finite P] (N : PetriNet P T) (m₀ : Marking P) : PrimeEventStructure (ValidEvent N m₀) := occNetToPES (unfoldOccNet N m₀)`.
  3. `def cutConds {N m₀} (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀)` (`produced C \ consumed C`, where `produced C := {init p | m₀ p = 1} ∪ {post e p | e ∈ C ∧ N.post e.trans p = 1}` and `consumed C := {preMap p | e ∈ C, p ∈ •e.trans}`). Prove `(cutConds C).Finite` (using `[Finite P]` and `C.property.2`) and define `noncomputable def cutMarking (C : FinConfig (unfoldPES N m₀)) : Marking P := fun p => (cutConds C ∩ {c | rawCondPlace c.val = p}).ncard`.
  4. `theorem unfold_soundness_step`: If `IsOneSafe N m₀` and `ConfigStep (unfoldPES N m₀) C C' e`, then `N.Enabled (cutMarking C) e.val.trans ∧ cutMarking C' = fire N (cutMarking C) e.val.trans`.
  5. `theorem unfold_soundness_reachable`: If `IsOneSafe N m₀`, then `∀ C : FinConfig (unfoldPES N m₀), Reachable N m₀ (cutMarking C)` (and hence `∀ p, cutMarking C p ≤ 1`).
  6. `theorem unfold_completeness_reachable`: If `IsOneSafe N m₀`, then `∀ m : Marking P, Reachable N m₀ m → ∃ C : FinConfig (unfoldPES N m₀), cutMarking C = m` (proved by case-splitting on `(∃ p, N.pre t p = 1)` vs `(∀ p, N.pre t p = 0)`, where `IsOneSafe` forces `∀ p, N.post t p = 0`, hence `fire N m t = m` reuses `C`).

#### Layer 3: Concrete Flagship Instantiations & End-to-End `E3 → E2 → E6` Chain
1. `def fivePhaseTwoTokenInit : Marking (Fin 5) := fun p => if p = 0 ∨ p = 2 then 1 else 0`
   `theorem fivePhaseNet_twoToken_oneSafe_and_live`: `IsOneSafe fivePhaseNet fivePhaseTwoTokenInit ∧ Live fivePhaseNet fivePhaseTwoTokenInit` AND explicit infinite causal chain `chain : ℕ → ValidEvent fivePhaseNet fivePhaseTwoTokenInit` in `unfoldPES` realizing the 5-step cyclic transition sequence (`0, 4, 3, 2, 1, 0, ...`), lifted via `configFunctor.obj ⟨_, unfoldPES fivePhaseNet fivePhaseTwoTokenInit⟩` into `PrimeAlgDomCat`.
2. `concurrentDiamondNet` & `concurrentDiamondNet_unfold_concurrent`: Concrete 1-safe Petri net with 2 independent transitions whose `unfoldPES` contains genuine `Concurrent` events.
3. `choiceConflictNet` & `choiceConflictNet_unfold_conflict`: Concrete 1-safe Petri net with 2 transitions competing for 1 shared token whose `unfoldPES` contains genuine `conflict`.

---

### Module `E8`: `Indra/Extensions/KripkeTruth.lean`

#### Layer 1: Strong Kleene `K₃` Algebra
- `inductive Kleene3 | f | u | t deriving DecidableEq`
- `def infoLe : Kleene3 → Kleene3 → Prop` with `PartialOrder Kleene3` and `OrderBot Kleene3` (`⊥ = .u`).
- `def kNot`, `def kAnd`, `def kOr`, `noncomputable def kExists (f : ℕ → Kleene3) : Kleene3` (`t` if `∃ n, f n = .t`, `f` if `∀ n, f n = .f`, else `u`).
- Prove monotonicity of all four connectives w.r.t. `infoLe`, classical `Bool` embedding agreement (`ofBool`), and `kNot .u = .u`.

#### Layer 2: Self-Referential Syntax, Generalized Transfinite Kripke Iteration & Fixed Points
- `inductive KFormula (Code : Type u)`: `tt`, `ff`, `neg`, `and`, `or`, `existsNat (f : ℕ → KFormula Code)`, `truth (c : Code)`.
- `def IsTruthFree : KFormula Code → Prop` (recursing through `neg`, `and`, `or`, and `existsNat (f) ↦ ∀ n, IsTruthFree (f n)`; `truth _ ↦ False`).
- `structure CodingModel (Code : Type u)` with `decode : Code → KFormula Code`.
- `noncomputable def evalK3 (v : Code → Kleene3) : KFormula Code → Kleene3` and `theorem evalK3_mono`.
- `noncomputable def evalBool (v : Code → Bool) : KFormula Code → Bool` (using `Classical.propDecidable` on `existsNat`: `∃ n, evalBool v (f n) = true`), and `noncomputable def evalBoolClassical (φ : KFormula Code) : Bool := evalBool (fun _ => false) φ`.
- `noncomputable def kripkeJump (M : CodingModel Code) (v : Code → Kleene3) : Code → Kleene3 := fun c => evalK3 v (M.decode c)` and `theorem kripkeJump_mono`.
- Total limit helper:
  `noncomputable def limitVal {λ : Ordinal.{u}} (f : ∀ β < λ, Code → Kleene3) (c : Code) : Kleene3 := if ∃ β h, f β h c = .t then .t else if ∃ β h, f β h c = .f then .f else .u`.
- Generalized transfinite iteration `noncomputable def kripkeStageFrom (M : CodingModel Code) (v₀ : Code → Kleene3) : Ordinal.{u} → (Code → Kleene3)` (`0 ↦ v₀`, `β + 1 ↦ kripkeJump M (stage β)`, `limit λ ↦ limitVal f`), with abbreviation `kripkeStage M := kripkeStageFrom M (fun _ => .u)`.
- **Flagship Kripke (1975) Theorems**:
  1. `kripkeStageFrom_mono_and_progressive`: If `∀ c, infoLe (v₀ c) (kripkeJump M v₀ c)`, then simultaneously for all `α : Ordinal.{u}`: `(∀ β ≤ α, ∀ c, infoLe (stage β c) (stage α c)) ∧ (∀ c, infoLe (stage α c) (kripkeJump M (stage α) c))`.
  2. `kripkeStageFrom_stabilizes`: If `∀ c, infoLe (v₀ c) (kripkeJump M v₀ c)`, then `∃ α : Ordinal.{u}, α < (Order.succ (Cardinal.mk Code)).ord ∧ kripkeJump M (kripkeStageFrom M v₀ α) = kripkeStageFrom M v₀ α` (zero large cardinals!).
  3. `groundedTruth M` & **`groundedTruth_isLeastFixedPoint`**: `kripkeJump M (groundedTruth M) = groundedTruth M` AND `∀ v, kripkeJump M v = v → ∀ c, infoLe (groundedTruth M c) (v c)`.
  4. **`groundedTruth_tSchema`**: `∀ c, groundedTruth M c = evalK3 (groundedTruth M) (M.decode c)`.
  5. **`liar_undefined_in_every_fixed_point`**: `∀ v, kripkeJump M v = v → ∀ c, M.decode c = .neg (.truth c) → v c = .u`.
  6. **`truthFree_classical_agree`**: For any `IsTruthFree φ` and any `v : Code → Kleene3`, `evalK3 v φ = ofBool (evalBoolClassical φ)`.
  7. **Concrete `StandardSelfRefModel` (`Code = ℕ`)**: explicitly encoding classical true (`0`), classical false (`1`), Liar (`2`: `.neg (.truth 2)`), Truth-Teller (`3`: `.truth 3`), `ω`-delayed formula (`4`: `.existsNat (fun n => .truth (n + 5))`), and delay chain (`5`: `.ff`, `n + 6`: `.truth (n + 5)`):
     - **`truthTeller_three_fixed_points`**: Exhibits three distinct fixed points `v₀, v₁, v₂` of `kripkeJump standardModel` (`v₀ 3 = .u`, `v₁ 3 = .t`, `v₂ 3 = .f`), all three assigning `.u` to the Liar (`2`) and `.t`/`.f` to classical codes (`0`/`1`).
     - **`kripke_closure_exceeds_omega`**: Proves `(∀ n : ℕ, kripkeStage standardModel n 4 = .u) ∧ kripkeStage standardModel Ordinal.omega0 4 = .u ∧ kripkeStage standardModel (Ordinal.omega0 + 1) 4 = .f ∧ kripkeJump standardModel (kripkeStage standardModel Ordinal.omega0) ≠ kripkeStage standardModel Ordinal.omega0`.
  8. **`classical_tarski_lawvere_vs_kripke_k3`**: Master contrast theorem proving:
     - (Classical Lawvere/Tarski obstruction) `¬ ∃ f : Code → Code → Bool, Function.Surjective f` (via `Dynamics.lawvere_self_closure_obstruction Bool.not ...`), AND for any `M : CodingModel Code` with a Liar code `c` (`M.decode c = .neg (.truth c)`), `¬ ∃ v : Code → Bool, ∀ d, v d = evalBool v (M.decode d)`;
     - (Strong Kleene `K₃` recovery) `groundedTruth M` satisfies `∀ d, groundedTruth M d = evalK3 (groundedTruth M) (M.decode d)`, assigns `.u` to every Liar code, and agrees with classical Boolean evaluation on every truth-free sentence.

---

## §3. Verification & Audit Plan

1. **3-Round Zero-Memory Astra-Persona Spec Red-Team**: Round 1 (`BLOCK` — `3` P0 / `5` P1 / `6` P2 fixed) → Round 2 (`BLOCK` — `0` P0 / `3` P1 / `3` P2 fixed) → Round 3 (fresh zero-memory Neon High final sign-off for `0 P0 / 0 P1 / READY`).
2. **Parallel Build (Helium High)**: Wave 1 (`E5`, `E6`, `E8` in parallel using read-only `lake env lean`) → Wave 2 (`E7` importing compiled `E6`, plus `Indra/Synthesis.lean` + `Indra/AuditSynthesis.lean`).
3. **Full Build + Linter + Frozen Hash + Axiom Audit**: `lake build Indra Indra.Extensions Indra.Synthesis` (`0` errors, `0` warnings, `0` `v0.3.0` `set_option` overrides), `26/26` frozen SHA-256 unchanged, `Indra/AuditSynthesis.lean` strictly within `{propext, Classical.choice, Quot.sound}`.
4. **Zero-Memory Blind Neon Code Audit** of all `6` new `.lean` files.
5. **Quota-Saving Astra 6.3 Blind Audit Pack + Colab Verification Artifacts**.
