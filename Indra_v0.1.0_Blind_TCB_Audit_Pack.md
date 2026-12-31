# Project INDRA `v0.1.0` — Blind TCB & Mathematical Audit Pack (Astra 6.3 Round-4 Final Seal)

- **Repository**: `Project-INDRA` (`v0.1.0`, `D:\DSH\Projects\Indra`)
- **Date**: 2026-12-31
- **Toolchain**: `leanprover/lean4:v4.37.0` + `mathlib4` (`v4.37.0`, rev `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`)
- **Lake Options**: `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `maxSynthPendingDepth = 3`, Lean 4.37 `module` system
- **Round-3 Astra 6.3 Remediation Summary (`M0`, `M1`, `M2`, `M3`, `M4` ALL `PASS` — 0 `.lean` edits, all 18 source SHA-256 unchanged)**:
  - **§0 #7 (`FIX` → Fixed)**: Restricted Claim Boundary #7 prose to match `kripke_three_views_equiv` verbatim — explicitly stating **nonempty agent index (`[Nonempty I]`) and reflexive Kripke frames (`∀ i w, R i w w`)** (plus `[Nonempty I]` finite situation-complete monotone veridical frames for `finite_transparent_three_views_equiv`).
- **Build & Hygiene Evidence (Verified Locally)**:
  - Full build (`lake build Indra`): **exit 0, 0 errors, 0 warnings**
  - Independent axiom check (`lake env lean Indra/Audit.lean`): **exit 0, `128/128` flagship theorems strictly within `{propext, Classical.choice, Quot.sound}`**, 0 warnings
  - Static scan across all `18` `.lean` files (`6720` LOC): **0 matches** for `sorry`, `admit`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `^axiom`, `maxHeartbeats`

---

## §0. Claim Boundaries (7 Mandatory Public Disclosures) & 2 Benign P2 Notes

### Public Claim Boundaries
1. **Standard Classical Axioms**: Every audited theorem (`128/128`) depends strictly on `{propext, Classical.choice, Quot.sound}`: `6` depend on 0 axioms, `31` depend on nonempty choice-free subsets (`6` `[propext]`, `3` `[Quot.sound]`, `22` `[propext, Quot.sound]`), and `91` depend on `[propext, Classical.choice, Quot.sound]`. Publicly described as *zero custom axioms, zero large-cardinal assumptions, zero admitted proofs* — **not** *choice-free*.
2. **Aczel `ZFC⁻` Convention**: Following Aczel (*Non-Well-Founded Sets*, 1988), `ZFC⁻` denotes `ZFC \ {Foundation}` (retaining PowerSet, Replacement, and Choice — not Gitman–Hamkins–Johnstone "ZFC minus PowerSet").
3. **Higher-Order Schemata**: Separation and Replacement in `ZFCMinusModel` use Mathlib's higher-order predicate/function formulation (`P : U → Prop`, `f : U → U`), which strictly implies all first-order schema instances.
4. **Rieger-Bernays vs Full BAFA**: `M1` proves semantic separation between `ZFC⁻ + Foundation` (0 Quine atoms), `ZFC⁻ + AFA` (unique Quine atom), and `ZFC⁻ + ¬Foundation + ¬AFA` with a proper class of distinct Quine atoms (`S α := V_{ω+1+α}`); it does **not** claim the Rieger-Bernays model satisfies Boffa's full superuniversality axiom (BAFA).
5. **`WFPart A` vs `PureWFPart A ≃∈ ZFSet` (Reachable-Acyclicity / FAS Conditions)**: Severing a finite `MarkedGraph` along an edge cut `F` lands the root decoration in `WFPart.{u} A` (well-founded ZFCU) **iff** the `MemStep`-reachable subgraph of `g.sever F` is acyclic (`root_sever_isWF_iff`), lands every vertex in `WFPart.{u} A` **iff** `F` is a feedback arc set for `g.MemStep` (`global_sever_isWF_iff`), and lands every vertex in `PureWFPart.{u} A ≃∈ ZFSet.{u}` when `g` is additionally pure (`∀ v, g.label v = none`, `global_sever_pure_lands_in_zfSet_iff`).
6. **Step Index & `BisimUpTo` Ultrametric Domain**: `M2`/`M3` use an explicit inductive step index `n : ℕ` as a productive guard (clock-free Winskel event structures are deferred to `v0.2.0`). `BisimUpTo` induces a genuine separated ultrametric (`refl`, `symm`, `trans`, and separation `bisimUpTo_eq_of_hImageFinite`) on the hereditarily image-finite subspace `HImageFinite` (which contains `saturatedPair` and every `indraSpiral n`), while remaining a pseudometric on arbitrary infinite-branching hypersets; `indraSpiralStep_pairwise_contraction` holds for all set pairs.
7. **Barwise Separation Domain**: `kripke_three_views_equiv` proves three-way equivalence `(CK_iter ↔ CK_fix) ∧ (CK_fix ↔ CK_shared)` for all **reflexive Kripke frames with nonempty agent set** (`[Nonempty I]`, `∀ i w, R i w w`), and `finite_transparent_three_views_equiv` proves it for all finite situation-complete monotone veridical frames with `[Nonempty I]`; strict separation `CK_fix ⊊ CK_iter` occurs in non-`ω`-cocontinuous S4 topological/neighborhood frames (`s4CounterFrame`, closure ordinal `ω + 1`), matching Barwise (1988).

### Benign P2 Disclosures
- **P2-1 (`Indra/Dynamics/LawvereRosen.lean:74`)**: Single `set_option linter.unusedFintypeInType false in` on `rosen_finite_card_obstruction` solely to keep `[Fintype A] [Fintype B]` warning-free under `mathlibStandardSet`; affects no soundness or heartbeats.
- **P2-2 (`Indra/Mirror/RiegerBernays.lean:78`)**: Local `private theorem isSet_of_pempty` duplicates public `Hyperset.isSet_pempty_univ` (purely cosmetic).

### File Manifest (`18` `.lean` files, `6720` LOC)
| File | LOC | SHA-256 (first 16 hex) |
| :--- | ---: | :--- |
| `lean-toolchain` | 1 | `32041A819F6CAE66` |
| `lakefile.toml` | 18 | `EAB29041954E96F6` |
| `Indra.lean` | 48 | `C024942AD861159F` |
| `Indra/Audit.lean` | 153 | `6348AFB3FB4D665F` |
| `Indra/Hyperset/Graph.lean` | 141 | `E840C431CC7F3C7C` |
| `Indra/Hyperset/Bisim.lean` | 255 | `741633899283862A` |
| `Indra/Hyperset/SolutionLemma.lean` | 224 | `25B32F8EC8A84ACC` |
| `Indra/Hyperset/ZFAU.lean` | 627 | `90F666246D422515` |
| `Indra/Hyperset/WFEmbed.lean` | 288 | `705CAA153ACA5EE3` |
| `Indra/Mirror/CollapseDichotomy.lean` | 277 | `5B9C691597C92E3B` |
| `Indra/Mirror/ZFCMinusModel.lean` | 229 | `0F30F80EE1F3608D` |
| `Indra/Mirror/RiegerBernays.lean` | 380 | `4E042A2862C56D7C` |
| `Indra/Expansion/HilbertCollapse.lean` | 151 | `78E1436CF1C64081` |
| `Indra/Expansion/ModalLogic.lean` | 115 | `514E9782678115B2` |
| `Indra/Expansion/Fumigation.lean` | 338 | `76F8DA440FEF0010` |
| `Indra/Dynamics/LawvereRosen.lean` | 141 | `1C28C9A679F6EDC7` |
| `Indra/Dynamics/PhaseGapOptic.lean` | 1184 | `15C4D4024FBD6587` |
| `Indra/Dynamics/SeveringWF.lean` | 833 | `24E82E39CFF43965` |
| `Indra/Epistemic/SituationFrame.lean` | 707 | `750C348653E87063` |
| `Indra/Epistemic/BarwiseCommonKnowledge.lean` | 629 | `C314C67AA8B25524` |

---

## §1. M0 — ZFAU Universe, Aczel Solution Lemma & Mathlib `ZFSet` Bridge (Verbatim)

### `Indra/Hyperset/Graph.lean`
```lean
-- L27
structure MarkedGraph (A : Type u) : Type (u + 1) where
  /-- Vertex type in universe `u`. -/
  Node : Type u
  /-- Directed membership edge relation. -/
  edge : Node → Node → Prop
  /-- Optional urelement label (`none` = set node, `some a` = atom leaf). -/
  label : Node → Option A
  /-- Distinguished root vertex. -/
  root : Node

-- L42
def MemStep (g : MarkedGraph.{u} A) (v w : g.Node) : Prop :=
  g.label v = none ∧ g.edge v w

-- L46
def shift (g : MarkedGraph.{u} A) (v : g.Node) : MarkedGraph.{u} A where
  Node := g.Node
  edge := g.edge
  label := g.label
  root := v

-- L71
def Reachable (g : MarkedGraph.{u} A) (v : g.Node) : Prop :=
  Relation.ReflTransGen g.MemStep g.root v

-- L74
theorem reachable_root (g : MarkedGraph.{u} A) : g.Reachable g.root := …

-- L77
theorem Reachable.step {g : MarkedGraph.{u} A} {v w : g.Node}
    (hv : g.Reachable v) (hvw : g.MemStep v w) : g.Reachable w := …

-- L82
def sever (g : MarkedGraph.{u} A) (F : Set (g.Node × g.Node)) : MarkedGraph.{u} A where
  Node := g.Node
  edge := fun v w => g.edge v w ∧ (v, w) ∉ F
  label := g.label
  root := g.root

-- L96
def IsBisim (g₁ g₂ : MarkedGraph.{u} A) (R : g₁.Node → g₂.Node → Prop) : Prop :=
  (∀ v₁ v₂, R v₁ v₂ → g₁.label v₁ = g₂.label v₂) ∧
  (∀ v₁ v₂ w₁, R v₁ v₂ → g₁.MemStep v₁ w₁ → ∃ w₂, g₂.MemStep v₂ w₂ ∧ R w₁ w₂) ∧
  (∀ v₁ v₂ w₂, R v₁ v₂ → g₂.MemStep v₂ w₂ → ∃ w₁, g₁.MemStep v₁ w₁ ∧ R w₁ w₂)

-- L102
def Bisim (g₁ g₂ : MarkedGraph.{u} A) : Prop :=
  ∃ R, IsBisim g₁ g₂ R ∧ R g₁.root g₂.root

-- L105
theorem Bisim.refl (g : MarkedGraph.{u} A) : Bisim g g := …

-- L111
theorem Bisim.symm {g₁ g₂ : MarkedGraph.{u} A} (h : Bisim g₁ g₂) : Bisim g₂ g₁ := …

-- L118
theorem Bisim.trans {g₁ g₂ g₃ : MarkedGraph.{u} A}
    (h₁₂ : Bisim g₁ g₂) (h₂₃ : Bisim g₂ g₃) : Bisim g₁ g₃ := …

-- L135
def setoid (A : Type u) : Setoid (MarkedGraph.{u} A) where
  r := Bisim
  iseqv := ⟨Bisim.refl, Bisim.symm, Bisim.trans⟩
```

### `Indra/Hyperset/Bisim.lean`
```lean
-- L26
def Hyperset (A : Type u) : Type (u + 1) :=
  Quotient (MarkedGraph.setoid A)

-- L34
def mk (g : MarkedGraph.{u} A) : Hyperset.{u} A :=
  Quotient.mk (MarkedGraph.setoid A) g

-- L38
def atom (a : A) : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => False, fun _ => some a, PUnit.unit⟩

-- L42
def IsSet (x : Hyperset.{u} A) : Prop :=
  Quotient.liftOn x (fun g => g.label g.root = none) (by
    intro g₁ g₂ ⟨R, ⟨hlab, _, _⟩, hroot⟩
    exact propext (by rw [hlab g₁.root g₂.root hroot]))

-- L48
def Mem (x y : Hyperset.{u} A) : Prop :=
  Quotient.liftOn₂ x y
    (fun g₁ g₂ => ∃ w, g₂.MemStep g₂.root w ∧ MarkedGraph.Bisim g₁ (g₂.shift w))
    (by
      intro g₁ g₂ g₁' g₂' h₁ h₂
      apply propext
      constructor
      · rintro ⟨w, hw, hbw⟩
        rcases h₂ with ⟨R₂, ⟨hlab₂, hf₂, hb₂⟩, hr₂⟩
        rcases hf₂ g₂.root g₂'.root w hr₂ hw with ⟨w', hw', hrw⟩
        exact ⟨w', hw', h₁.symm.trans (hbw.trans ⟨R₂, ⟨hlab₂, hf₂, hb₂⟩, hrw⟩)⟩
      · rintro ⟨w', hw', hbw'⟩
        rcases h₂ with ⟨R₂, ⟨hlab₂, hf₂, hb₂⟩, hr₂⟩
        rcases hb₂ g₂.root g₂'.root w' hr₂ hw' with ⟨w, hw, hrw⟩
        have hback : MarkedGraph.Bisim (g₂'.shift w') (g₂.shift w) :=
          MarkedGraph.Bisim.symm ⟨R₂, ⟨hlab₂, hf₂, hb₂⟩, hrw⟩
        exact ⟨w, hw, h₁.trans (hbw'.trans hback)⟩)

-- L67
def Subset (y x : Hyperset.{u} A) : Prop :=
  IsSet y ∧ ∀ z, Mem z y → Mem z x

-- L71
def IsWF (x : Hyperset.{u} A) : Prop :=
  Acc Mem x

-- L76
def IsPure (x : Hyperset.{u} A) : Prop :=
  ∀ y, Relation.ReflTransGen (flip Mem) x y → IsSet y

-- L79
theorem isSet_mk_iff {g : MarkedGraph.{u} A} :
    IsSet (mk g) ↔ g.label g.root = none := …

-- L82
theorem mk_eq_atom_iff {g : MarkedGraph.{u} A} {a : A} :
    mk g = atom a ↔ g.label g.root = some a := …

-- L95
theorem isSet_or_exists_atom (x : Hyperset.{u} A) : IsSet x ∨ ∃ a : A, x = atom a := …

-- L101
theorem not_isSet_atom (a : A) : ¬ IsSet (atom a) := …

-- L105
theorem atom_ne_of_isSet {x : Hyperset.{u} A} (hx : IsSet x) (a : A) : atom a ≠ x := …

-- L108
theorem atom_injective {a b : A} (h : atom a = atom b) : a = b := …

-- L111
theorem not_mem_atom (a : A) (x : Hyperset.{u} A) : ¬ Mem x (atom a) := …

-- L116
theorem mem_mk_iff {z : Hyperset.{u} A} {g : MarkedGraph.{u} A} :
    Mem z (mk g) ↔ ∃ w, g.MemStep g.root w ∧ z = mk (g.shift w) := …

-- L123
theorem mem_of_memStep {g : MarkedGraph.{u} A} {v w : g.Node} (h : g.MemStep v w) :
    Mem (mk (g.shift w)) (mk (g.shift v)) := …

-- L127
theorem isSet_of_mem {x y : Hyperset.{u} A} (h : Mem x y) : IsSet y := …

-- L132
theorem isSet_pempty_univ (x : Hyperset.{u} PEmpty) : IsSet x := …

-- L137
theorem isPure_pempty_univ (x : Hyperset.{u} PEmpty) : IsPure x := …

-- L140
theorem isPure_isSet {x : Hyperset.{u} A} (h : IsPure x) : IsSet x := …

-- L143
theorem isPure_of_mem {x y : Hyperset.{u} A} (hy : IsPure y) (hxy : Mem x y) : IsPure x := …

-- L146
theorem isPure_iff {x : Hyperset.{u} A} :
    IsPure x ↔ IsSet x ∧ ∀ y, Mem y x → IsPure y := …

-- L157
def IsHypBisim (R : Hyperset.{u} A → Hyperset.{u} A → Prop) : Prop :=
  (∀ x y, R x y → (IsSet x ↔ IsSet y) ∧ (∀ a, x = atom a ↔ y = atom a)) ∧
  (∀ x y z₁, R x y → Mem z₁ x → ∃ z₂, Mem z₂ y ∧ R z₁ z₂) ∧
  (∀ x y z₂, R x y → Mem z₂ y → ∃ z₁, Mem z₁ x ∧ R z₁ z₂)

-- L163
theorem bisim_eq {R : Hyperset.{u} A → Hyperset.{u} A → Prop}
    (hR : IsHypBisim R) {x y : Hyperset.{u} A} (hxy : R x y) : x = y := …

-- L200
theorem ext_set {x y : Hyperset.{u} A} (hx : IsSet x) (hy : IsSet y)
    (hext : ∀ z, Mem z x ↔ Mem z y) : x = y := …

-- L215
theorem ext_pempty_univ {x y : Hyperset.{u} PEmpty}
    (hext : ∀ z, Mem z x ↔ Mem z y) : x = y := …

-- L219
theorem subset_refl {x : Hyperset.{u} A} (hx : IsSet x) : Subset x x := …

-- L222
theorem subset_trans {x y z : Hyperset.{u} A} (hxy : Subset x y) (hyz : Subset y z) :
    Subset x z := …

-- L226
theorem subset_antisymm {x y : Hyperset.{u} A} (hxy : Subset x y) (hyx : Subset y x) :
    x = y := …

-- L230
theorem not_isWF_of_self_mem {x : Hyperset.{u} A} (h : Mem x x) : ¬ IsWF x := …

-- L241
theorem not_isWF_of_two_cycle {x y : Hyperset.{u} A} (hxy : Mem x y) (hyx : Mem y x) :
    ¬ IsWF x := …
```

### `Indra/Hyperset/SolutionLemma.lean`
```lean
-- L32
structure FlatSystem (A : Type u) (I : Type u) : Type (u + 1) where
  /-- Edges between indeterminates. -/
  edge : I → I → Prop
  /-- Parameter index family for each indeterminate. -/
  Param : I → Type u
  /-- Concrete hyperset parameters. -/
  param : ∀ i, Param i → Hyperset.{u} A

-- L42
def IsSolution {I : Type u} (sys : FlatSystem.{u} A I) (sol : I → Hyperset.{u} A) : Prop :=
  ∀ i, IsSet (sol i) ∧
    ∀ z, Mem z (sol i) ↔ (∃ j, sys.edge i j ∧ z = sol j) ∨ (∃ p, z = sys.param i p)

-- L48
theorem solution_unique {I : Type u} {sys : FlatSystem.{u} A I}
    {s₁ s₂ : I → Hyperset.{u} A}
    (hs₁ : IsSolution sys s₁) (hs₂ : IsSolution sys s₂) : s₁ = s₂ := …

-- L71
theorem solution_exists {I : Type u} (sys : FlatSystem.{u} A I) :
    ∃ sol : I → Hyperset.{u} A, IsSolution sys sol := …

-- L126
theorem solution_exists_unique {I : Type u} (sys : FlatSystem.{u} A I) :
    ∃! sol : I → Hyperset.{u} A, IsSolution sys sol := …

-- L133
def IsDecoration (g : MarkedGraph.{u} A) (d : g.Node → Hyperset.{u} A) : Prop :=
  (∀ v a, g.label v = some a → d v = atom a) ∧
  (∀ v, g.label v = none →
    IsSet (d v) ∧ ∀ z, Mem z (d v) ↔ ∃ w, g.edge v w ∧ z = d w)

-- L139
def canonicalDec (g : MarkedGraph.{u} A) (v : g.Node) : Hyperset.{u} A :=
  mk (g.shift v)

-- L142
theorem canonicalDec_isDecoration (g : MarkedGraph.{u} A) :
    IsDecoration g (canonicalDec g) := …

-- L156
theorem afa_unique_decoration (g : MarkedGraph.{u} A) :
    ∃! d : g.Node → Hyperset.{u} A, IsDecoration g d := …

-- L194
theorem afa_pure_unique_decoration (V : Type u) (R : V → V → Prop) :
    ∃! d : V → Hyperset.{u} A,
      (∀ v, IsSet (d v)) ∧ ∀ v z, Mem z (d v) ↔ ∃ w, R v w ∧ z = d w := …
```

### `Indra/Hyperset/ZFAU.lean`
```lean
-- L39
def empty : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => False, fun _ => none, PUnit.unit⟩

-- L43
theorem isSet_empty : IsSet (empty : Hyperset.{u} A) := …

-- L46
theorem not_mem_empty (z : Hyperset.{u} A) : ¬ Mem z empty := …

-- L54
def pairGraph (g₁ g₂ : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := PUnit ⊕ g₁.Node ⊕ g₂.Node
  edge
    | .inl _, .inr (.inl v) => v = g₁.root
    | .inl _, .inr (.inr w) => w = g₂.root
    | .inr (.inl v₁), .inr (.inl v₂) => g₁.edge v₁ v₂
    | .inr (.inr w₁), .inr (.inr w₂) => g₂.edge w₁ w₂
    | _, _ => False
  label
    | .inl _ => none
    | .inr (.inl v) => g₁.label v
    | .inr (.inr w) => g₂.label w
  root := .inl PUnit.unit

-- L124
def pair (x y : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn₂ x y (fun g₁ g₂ => mk (pairGraph g₁ g₂)) (by
    intro g₁ g₂ g₁' g₂' h₁ h₂
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_pairGraph_iff, mem_pairGraph_iff,
      show mk g₁ = mk g₁' from Quotient.sound h₁,
      show mk g₂ = mk g₂' from Quotient.sound h₂])

-- L133
theorem isSet_pair (x y : Hyperset.{u} A) : IsSet (pair x y) := …

-- L137
theorem mem_pair_iff (z x y : Hyperset.{u} A) : Mem z (pair x y) ↔ z = x ∨ z = y := …

-- L141
def singleton (x : Hyperset.{u} A) : Hyperset.{u} A :=
  pair x x

-- L145
theorem isSet_singleton (x : Hyperset.{u} A) : IsSet (singleton x) := …

-- L149
theorem mem_singleton_iff (z x : Hyperset.{u} A) : Mem z (singleton x) ↔ z = x := …

-- L155
def sUnionGraph (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := Option g.Node
  edge
    | none, some w => ∃ y, g.MemStep g.root y ∧ g.MemStep y w
    | some v, some w => g.edge v w
    | _, none => False
  label
    | none => none
    | some v => g.label v
  root := none

-- L199
def sUnion (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (sUnionGraph g)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_sUnionGraph_iff, mem_sUnionGraph_iff, show mk g₁ = mk g₂ from Quotient.sound h])

-- L206
theorem isSet_sUnion (x : Hyperset.{u} A) : IsSet (sUnion x) := …

-- L210
theorem mem_sUnion_iff (z x : Hyperset.{u} A) :
    Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y := …

-- L216
def insert (a x : Hyperset.{u} A) : Hyperset.{u} A :=
  sUnion (pair (singleton a) x)

-- L220
theorem isSet_insert (a x : Hyperset.{u} A) : IsSet (insert a x) := …

-- L224
theorem mem_insert_iff (z a x : Hyperset.{u} A) :
    Mem z (insert a x) ↔ z = a ∨ Mem z x := …

-- L240
def sepGraph (g : MarkedGraph.{u} A) (P : Hyperset.{u} A → Prop) : MarkedGraph.{u} A where
  Node := Option g.Node
  edge
    | none, some w => g.MemStep g.root w ∧ P (mk (g.shift w))
    | some v, some w => g.edge v w
    | _, none => False
  label
    | none => none
    | some v => g.label v
  root := none

-- L284
def sep (x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (sepGraph g P)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_sepGraph_iff, mem_sepGraph_iff, show mk g₁ = mk g₂ from Quotient.sound h])

-- L291
theorem isSet_sep (x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) : IsSet (sep x P) := …

-- L295
theorem mem_sep_iff (z x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) :
    Mem z (sep x P) ↔ Mem z x ∧ P z := …

-- L302
def powersetGraph (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := PUnit ⊕ Set {w : g.Node // g.MemStep g.root w} ⊕ g.Node
  edge
    | .inl _, .inr (.inl _) => True
    | .inr (.inl S), .inr (.inr v) => ∃ h : g.MemStep g.root v, ⟨v, h⟩ ∈ S
    | .inr (.inr v), .inr (.inr w) => g.edge v w
    | _, _ => False
  label
    | .inl _ => none
    | .inr (.inl _) => none
    | .inr (.inr v) => g.label v
  root := .inl PUnit.unit

-- L379
def powerset (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (powersetGraph g)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun y => ?_)
    rw [mem_powersetGraph_iff, mem_powersetGraph_iff,
      show mk g₁ = mk g₂ from Quotient.sound h])

-- L387
theorem isSet_powerset (x : Hyperset.{u} A) : IsSet (powerset x) := …

-- L391
theorem mem_powerset_iff (y x : Hyperset.{u} A) :
    Mem y (powerset x) ↔ Subset y x := …

-- L399
def omegaGraph : MarkedGraph.{u} A where
  Node := Option (ULift.{u} Nat)
  edge
    | none, some _ => True
    | some m, some n => n.down < m.down
    | _, none => False
  label := fun _ => none
  root := none

-- L409
def omega : Hyperset.{u} A :=
  mk (omegaGraph.{u} (A := A))

-- L413
theorem isSet_omega : IsSet (omega : Hyperset.{u} A) := …

-- L453
theorem omega_inductive :
    Mem (empty : Hyperset.{u} A) omega ∧
      ∀ x : Hyperset.{u} A, Mem x omega → Mem (insert x x) omega := …

-- L469
noncomputable def replSystem (x : Hyperset.{u} A)
    (f : Hyperset.{u} A → Hyperset.{u} A) : FlatSystem.{u} A PUnit.{u + 1} where
  edge := fun _ _ => False
  Param := fun _ =>
    {w : (Quotient.out x).Node // (Quotient.out x).MemStep (Quotient.out x).root w}
  param := fun _ p => f (mk ((Quotient.out x).shift p.val))

-- L478
noncomputable def repl (x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    Hyperset.{u} A :=
  Classical.choose (solution_exists (replSystem x f)) PUnit.unit

-- L483
theorem isSet_repl (x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    IsSet (repl x f) := …

-- L488
theorem mem_repl_iff (z x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    Mem z (repl x f) ↔ ∃ y, Mem y x ∧ f y = z := …

-- L509
def kpair (x y : Hyperset.{u} A) : Hyperset.{u} A :=
  pair (singleton x) (pair x y)

-- L513
theorem isSet_kpair (x y : Hyperset.{u} A) : IsSet (kpair x y) := …

-- L534
theorem kpair_inj {x₁ y₁ x₂ y₂ : Hyperset.{u} A} (h : kpair x₁ y₁ = kpair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := …

-- L572
theorem choice_transversal (x : Hyperset.{u} A)
    (hne : ∀ y, Mem y x → ∃ z, Mem z y)
    (hdisj : ∀ y₁ y₂, Mem y₁ x → Mem y₂ x → y₁ ≠ y₂ → ∀ z, ¬ (Mem z y₁ ∧ Mem z y₂)) :
    ∃ c : Hyperset.{u} A, IsSet c ∧ ∀ y, Mem y x → ∃! z, Mem z y ∧ Mem z c := …

-- L597
theorem choice_function (x : Hyperset.{u} A)
    (hne : ∀ y, Mem y x → ∃ z, Mem z y) :
    ∃ g : Hyperset.{u} A, IsSet g ∧
      (∀ p, Mem p g → ∃ y z, Mem y x ∧ Mem z y ∧ p = kpair y z) ∧
      ∀ y, Mem y x → ∃! z, Mem z y ∧ Mem (kpair y z) g := …
```

### `Indra/Hyperset/WFEmbed.lean`
```lean
-- L34
def WFPart (A : Type u) : Type (u + 1) :=
  {x : Hyperset.{u} A // IsWF x}

-- L38
def PureWFPart (A : Type u) : Type (u + 1) :=
  {x : Hyperset.{u} A // IsWF x ∧ IsPure x}

-- L42
theorem small_mem (x : Hyperset.{u} A) : Small.{u} {y : Hyperset.{u} A // Mem y x} := …

-- L52
def PSetNode : PSet.{u} → Type u
  | ⟨α, f⟩ => Option (Σ i : α, PSetNode (f i))

-- L56
def psetRoot : (p : PSet.{u}) → PSetNode p
  | ⟨_, _⟩ => none

-- L60
def psetEdge : (p : PSet.{u}) → PSetNode p → PSetNode p → Prop
  | ⟨_, f⟩, none, some ⟨i, w⟩ => w = psetRoot (f i)
  | ⟨_, f⟩, some ⟨i, w₁⟩, some ⟨j, w₂⟩ => ∃ h : j = i, psetEdge (f i) w₁ (h ▸ w₂)
  | _, _, _ => False

-- L66
def psetToGraph (p : PSet.{u}) : MarkedGraph.{u} A where
  Node := PSetNode p
  edge := psetEdge p
  label := fun _ => none
  root := psetRoot p

-- L90
def psetToHyp (p : PSet.{u}) : Hyperset.{u} A :=
  mk (psetToGraph p)

-- L93
theorem isSet_psetToHyp (p : PSet.{u}) : IsSet (psetToHyp (A := …

-- L96
theorem mem_psetToHyp_iff {z : Hyperset.{u} A} {α : Type u} {f : α → PSet.{u}} :
    Mem z (psetToHyp (A := …

-- L112
theorem psetToHyp_congr : ∀ {p q : PSet.{u}}, PSet.Equiv p q →
    psetToHyp (A := …

-- L139
def zfToHyp (s : ZFSet.{u}) : Hyperset.{u} A :=
  Quotient.lift (psetToHyp (A := A)) (fun _ _ h => psetToHyp_congr h) s

-- L142
theorem isSet_zfToHyp (s : ZFSet.{u}) : IsSet (zfToHyp (A := …

-- L145
theorem zfToHyp_injective : Function.Injective (zfToHyp (A := …

-- L150
theorem mem_zfToHyp_elim {z : Hyperset.{u} A} {t : ZFSet.{u}}
    (h : Mem z (zfToHyp (A := …

-- L157
theorem mem_zfToHyp_iff (s t : ZFSet.{u}) :
    Mem (zfToHyp (A := …

-- L166
theorem isWF_zfToHyp (s : ZFSet.{u}) : IsWF (zfToHyp (A := …

-- L173
theorem isPure_zfToHyp (s : ZFSet.{u}) : IsPure (zfToHyp (A := …

-- L181
noncomputable def hypToZF (x : Hyperset.{u} A) (hx : IsWF x) : ZFSet.{u} :=
  Acc.rec
    (motive := fun _ _ => ZFSet.{u})
    (fun y _ ih =>
      haveI : Small.{u} {z : Hyperset.{u} A // Mem z y} := small_mem y
      ZFSet.range fun z : {z : Hyperset.{u} A // Mem z y} => ih z.val z.property)
    hx

-- L189
theorem mem_hypToZF_iff (x : Hyperset.{u} A) (hx : IsWF x) (s : ZFSet.{u}) :
    s ∈ hypToZF x hx ↔ ∃ (y : Hyperset.{u} A) (hy : Mem y x), hypToZF y (hx.inv hy) = s := …

-- L199
theorem hypToZF_zfToHyp (s : ZFSet.{u}) :
    hypToZF (zfToHyp (A := …

-- L212
theorem zfToHyp_hypToZF (x : Hyperset.{u} A) (hx : IsWF x) (hp : IsPure x) :
    zfToHyp (hypToZF x hx) = x := …

-- L229
noncomputable def pureWFPartEquivZFSet : PureWFPart.{u} A ≃ ZFSet.{u} where
  toFun x := hypToZF x.val x.property.left
  invFun s := ⟨zfToHyp s, isWF_zfToHyp s, isPure_zfToHyp s⟩
  left_inv x := Subtype.ext (zfToHyp_hypToZF x.val x.property.left x.property.right)
  right_inv s := hypToZF_zfToHyp s

-- L235
theorem pureWFPartEquivZFSet_mem_iff (x y : PureWFPart.{u} A) :
    Mem x.val y.val ↔ pureWFPartEquivZFSet x ∈ pureWFPartEquivZFSet y := …

-- L251
noncomputable def wfPartPEmptyEquivZFSet : WFPart.{u} PEmpty ≃ ZFSet.{u} where
  toFun x := hypToZF x.val x.property
  invFun s := ⟨zfToHyp s, isWF_zfToHyp s⟩
  left_inv x := Subtype.ext (zfToHyp_hypToZF x.val x.property (isPure_pempty_univ x.val))
  right_inv s := hypToZF_zfToHyp s

-- L257
theorem wfPartPEmptyEquivZFSet_mem_iff (x y : WFPart.{u} PEmpty) :
    Mem x.val y.val ↔ wfPartPEmptyEquivZFSet x ∈ wfPartPEmptyEquivZFSet y := …

-- L263
theorem isWF_iff_no_descending_chain (x : Hyperset.{u} A) :
    IsWF x ↔ ¬ ∃ f : ℕ → Hyperset.{u} A, f 0 = x ∧ ∀ n, Mem (f (n + 1)) (f n) := …
```

## §2. M1 — Collapse Dichotomy & 3-Universe Foundation/AFA/Non-AFA Triad (Verbatim)

### `Indra/Mirror/CollapseDichotomy.lean`
```lean
-- L31
def quineAtom : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => True, fun _ => none, PUnit.unit⟩

-- L34
theorem isSet_quineAtom : IsSet (quineAtom : Hyperset.{u} A) := …

-- L36
theorem mem_quineAtom_iff (z : Hyperset.{u} A) :
    Mem z (quineAtom : Hyperset.{u} A) ↔ z = quineAtom := …

-- L43
theorem not_isWF_quineAtom : ¬ IsWF (quineAtom : Hyperset.{u} A) := …

-- L47
def uniformQuine (u₀ : A) : Hyperset.{u} A :=
  mk ⟨ULift.{u} Bool,
      fun b₁ _ => b₁.down = true,
      fun b => if b.down then none else some u₀,
      ⟨true⟩⟩

-- L53
theorem isSet_uniformQuine (u₀ : A) : IsSet (uniformQuine u₀) := …

-- L55
theorem mem_uniformQuine_iff (u₀ : A) (z : Hyperset.{u} A) :
    Mem z (uniformQuine u₀) ↔ z = atom u₀ ∨ z = uniformQuine u₀ := …

-- L67
theorem not_isWF_uniformQuine (u₀ : A) : ¬ IsWF (uniformQuine u₀) := …

-- L72
theorem eq_quineAtom_iff {g : MarkedGraph.{u} A} :
    mk g = quineAtom ↔ ∀ v, g.Reachable v → g.label v = none ∧ ∃ w, g.edge v w := …

-- L99
theorem collapse_to_quineAtom (g : MarkedGraph.{u} A)
    (hset : ∀ v, g.label v = none)
    (htotal : ∀ v, ∃ w, g.edge v w) :
    mk g = quineAtom := …

-- L108
theorem eq_uniformQuine_iff {g : MarkedGraph.{u} A} {u₀ : A} :
    mk g = uniformQuine u₀ ↔
      g.label g.root = none ∧
      ∀ v, g.Reachable v →
        (g.label v = none ∧
          (∀ w, g.edge v w → g.label w = none ∨ g.label w = some u₀) ∧
          (∃ w, g.edge v w ∧ g.label w = some u₀) ∧
          (∃ w, g.edge v w ∧ g.label w = none)) ∨
        g.label v = some u₀ := …

-- L184
theorem collapse_uniform_atom (u₀ : A) (g : MarkedGraph.{u} A)
    (hroot : g.label g.root = none)
    (hlabel : ∀ v, g.label v = none ∨ g.label v = some u₀)
    (hset_has_atom : ∀ v, g.label v = none → ∃ w, g.edge v w ∧ g.label w = some u₀)
    (hset_has_set : ∀ v, g.label v = none → ∃ w, g.edge v w ∧ g.label w = none) :
    mk g = uniformQuine u₀ := …

-- L199
theorem distinct_atom_mutual_net (I : Type u) [Nontrivial I] (anchor : I → A)
    (hinv : Function.Injective anchor) :
    ∃! x : I → Hyperset.{u} A,
      (∀ i, IsSet (x i) ∧
        ∀ z, Mem z (x i) ↔ z = atom (anchor i) ∨ ∃ j, j ≠ i ∧ z = x j) ∧
      (∀ i, ¬ IsWF (x i)) ∧
      ∀ i j, i ≠ j →
        Mem (x j) (x i) ∧ x i ≠ x j ∧
        Mem (atom (anchor i)) (x i) ∧ ¬ Mem (atom (anchor i)) (x j) := …

-- L250
theorem two_atom_mutual_witness {uA uM : A} (hne : uA ≠ uM) :
    ∃ xA xM : Hyperset.{u} A,
      IsSet xA ∧ IsSet xM ∧
      ¬ IsWF xA ∧ ¬ IsWF xM ∧
      Mem xM xA ∧ Mem xA xM ∧
      xA ≠ xM ∧
      Mem (atom uA) xA ∧ ¬ Mem (atom uA) xM ∧
      Mem (atom uM) xM ∧ ¬ Mem (atom uM) xA := …
```

### `Indra/Mirror/ZFCMinusModel.lean`
```lean
-- L36
def IsKPair {U : Type (u + 1)} (E : U → U → Prop) (a b p : U) : Prop :=
  ∃ s ab, (∀ z, E z s ↔ z = a) ∧ (∀ z, E z ab ↔ z = a ∨ z = b) ∧ (∀ z, E z p ↔ z = s ∨ z = ab)

-- L41
theorem isKPair_inj {U : Type (u + 1)} {E : U → U → Prop}
    (hext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    {a₁ b₁ a₂ b₂ p : U}
    (h₁ : IsKPair E a₁ b₁ p) (h₂ : IsKPair E a₂ b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := …

-- L89
structure ZFCMinusModel (U : Type (u + 1)) (E : U → U → Prop) : Prop where
  /-- Extensionality. -/
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  /-- Empty Set. -/
  empty : ∃ e, ∀ z, ¬ E z e
  /-- Pairing. -/
  pair : ∀ a b, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b
  /-- Union. -/
  union : ∀ x, ∃ u, ∀ z, E z u ↔ ∃ y, E y x ∧ E z y
  /-- Higher-order Separation. -/
  sep : ∀ x (P : U → Prop), ∃ y, ∀ z, E z y ↔ E z x ∧ P z
  /-- Power Set. -/
  powerset : ∀ x, ∃ p, ∀ y, E y p ↔ ∀ z, E z y → E z x
  /-- Higher-order Replacement. -/
  repl : ∀ x (f : U → U), ∃ y, ∀ z, E z y ↔ ∃ w, E w x ∧ f w = z
  /-- Axiom of Infinity (existence of an inductive set). -/
  infinity : ∃ I, (∃ e, (∀ z, ¬ E z e) ∧ E e I) ∧
    ∀ x, E x I → ∃ s, (∀ z, E z s ↔ E z x ∨ z = x) ∧ E s I
  /-- Zermelo pairwise-disjoint transversal formulation of Choice. -/
  choice_transversal : ∀ x,
    (∀ y, E y x → ∃ z, E z y) →
    (∀ y₁ y₂, E y₁ x → E y₂ x → y₁ ≠ y₂ → ∀ z, ¬ (E z y₁ ∧ E z y₂)) →
    ∃ c, ∀ y, E y x → ∃! z, E z y ∧ E z c
  /-- Internal Kuratowski-pair choice function formulation of Choice. -/
  choice_function : ∀ x,
    (∀ y, E y x → ∃ z, E z y) →
    ∃ g, (∀ p, E p g → ∃ y z, E y x ∧ E z y ∧ IsKPair E y z p) ∧
      ∀ y, E y x → ∃! z, E z y ∧ ∃ p, IsKPair E y z p ∧ E p g

-- L120
theorem ZFCMinusModel.mkOfZF {U : Type (u + 1)} {E : U → U → Prop}
    (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    (empty : ∃ e, ∀ z, ¬ E z e)
    (pair : ∀ a b, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b)
    (union : ∀ x, ∃ u, ∀ z, E z u ↔ ∃ y, E y x ∧ E z y)
    (sep : ∀ x (P : U → Prop), ∃ y, ∀ z, E z y ↔ E z x ∧ P z)
    (powerset : ∀ x, ∃ p, ∀ y, E y p ↔ ∀ z, E z y → E z x)
    (repl : ∀ x (f : U → U), ∃ y, ∀ z, E z y ↔ ∃ w, E w x ∧ f w = z)
    (infinity : ∃ I, (∃ e, (∀ z, ¬ E z e) ∧ E e I) ∧
      ∀ x, E x I → ∃ s, (∀ z, E z s ↔ E z x ∨ z = x) ∧ E s I) :
    ZFCMinusModel U E where
  ext := …

-- L194
def SatisfiesFoundation {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x

-- L199
def SatisfiesAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ (V : Type u) (R : V → V → Prop),
    ∃! d : V → U, ∀ v z, E z (d v) ↔ ∃ w, R v w ∧ z = d w

-- L204
def IsQuineAtom {U : Type (u + 1)} (E : U → U → Prop) (q : U) : Prop :=
  ∀ z, E z q ↔ z = q

-- L208
def HasProperClassOfQuineAtoms {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ u : U, ∃ q : U, IsQuineAtom E q ∧ ¬ E q u

-- L212
theorem not_satisfiesAFA_of_two_quineAtoms {U : Type (u + 1)} {E : U → U → Prop}
    {q₁ q₂ : U} (h₁ : IsQuineAtom E q₁) (h₂ : IsQuineAtom E q₂) (hne : q₁ ≠ q₂) :
    ¬ SatisfiesAFA E := by
  intro hafa
  rcases hafa PUnit.{u + 1} (fun _ _ => True) with ⟨d, _, huniq⟩
  have hd₁ : (fun _ : PUnit.{u + 1} => q₁) = d := huniq (fun _ => q₁) fun _ z => by
    constructor
    · intro hz; exact ⟨PUnit.unit, trivial, (h₁ z).mp hz⟩
    · rintro ⟨_, _, hz⟩; exact (h₁ z).mpr hz
  have hd₂ : (fun _ : PUnit.{u + 1} => q₂) = d := huniq (fun _ => q₂) fun _ z => by
    constructor
    · intro hz; exact ⟨PUnit.unit, trivial, (h₂ z).mp hz⟩
    · rintro ⟨_, _, hz⟩; exact (h₂ z).mpr hz
  exact hne (congrFun (hd₁.trans hd₂.symm) PUnit.unit)
```

### `Indra/Mirror/RiegerBernays.lean`
```lean
-- L44
theorem zfSet_zfcMinus : ZFCMinusModel ZFSet.{u} (· ∈ ·) := …

-- L62
theorem zfSet_foundation : SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := …

-- L72
theorem zfSet_no_quineAtom : ¬ ∃ q : ZFSet.{u}, IsQuineAtom (· ∈ ·) q := …

-- L84
theorem hyperset_zfcMinus :
    ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem := …

-- L104
theorem hyperset_afa :
    SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := …

-- L111
theorem hyperset_not_foundation :
    ¬ SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := …

-- L123
theorem hyperset_unique_quineAtom :
    ∃! q : Hyperset.{u} PEmpty.{u + 1}, IsQuineAtom Hyperset.Mem q := …

-- L141
noncomputable def S (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann (Ordinal.omega0 + 1 + α)

-- L145
theorem S_injective : Function.Injective (S.{u}) := …

-- L150
theorem rank_S (α : Ordinal.{u}) : (S α).rank = Ordinal.omega0 + 1 + α := …

-- L154
theorem rank_S_gt_omega (α : Ordinal.{u}) : Ordinal.omega0 < (S α).rank := …

-- L161
theorem S_ne_singleton (α β : Ordinal.{u}) : S α ≠ {S β} := …

-- L180
noncomputable def pi (x : ZFSet.{u}) : ZFSet.{u} :=
  if ∃ α : Ordinal.{u}, x = S α then {x}
  else if ∃ α : Ordinal.{u}, x = {S α} then ZFSet.sUnion x
  else x

-- L186
theorem pi_S (α : Ordinal.{u}) : pi (S α) = {S α} := …

-- L192
theorem pi_singleton_S (α : Ordinal.{u}) : pi {S α} = S α := …

-- L201
theorem pi_of_not {x : ZFSet.{u}}
    (h₁ : ¬ ∃ α : Ordinal.{u}, x = S α)
    (h₂ : ¬ ∃ α : Ordinal.{u}, x = {S α}) : pi x = x := …

-- L209
theorem pi_involutive : Function.Involutive (pi.{u}) := …

-- L220
theorem pi_injective : Function.Injective (pi.{u}) := …

-- L224
theorem pi_eq_self_of_rank_le_omega {x : ZFSet.{u}} (hx : x.rank ≤ Ordinal.omega0) :
    pi x = x := …

-- L236
def rbMem (x y : ZFSet.{u}) : Prop := x ∈ pi y

-- L261
theorem rbMem_zfcMinus : ZFCMinusModel ZFSet.{u} (rbMem.{u}) := …

-- L324
theorem rbMem_quineAtom_S (α : Ordinal.{u}) : IsQuineAtom (rbMem.{u}) (S α) := by
  intro z
  change z ∈ pi (S α) ↔ z = S α
  rw [pi_S, ZFSet.mem_singleton]

-- L330
theorem rbMem_properClass_quineAtoms : HasProperClassOfQuineAtoms (rbMem.{u}) := by
  intro u
  refine ⟨S (pi u).rank, rbMem_quineAtom_S _, ?_⟩
  intro hmem
  have hlt : (S (pi u).rank).rank < (pi u).rank := ZFSet.rank_lt_of_mem hmem
  have hge : (pi u).rank ≤ (S (pi u).rank).rank := by
    rw [rank_S]
    exact le_add_self
  exact not_lt_of_ge hge hlt

-- L341
theorem rbMem_not_foundation : ¬ SatisfiesFoundation (rbMem.{u}) := …

-- L351
theorem rbMem_not_afa : ¬ SatisfiesAFA (rbMem.{u}) := by
  have hne : S (0 : Ordinal.{u}) ≠ S 1 := fun h => zero_ne_one (S_injective h)
  exact not_satisfiesAFA_of_two_quineAtoms (rbMem_quineAtom_S 0) (rbMem_quineAtom_S 1) hne

-- L362
theorem foundation_afa_nonafa_triad :
    (ZFCMinusModel ZFSet.{u} (· ∈ ·) ∧
      SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ ∃ q : ZFSet.{u}, IsQuineAtom (· ∈ ·) q) ∧
    (ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem ∧
      SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ∃! q : Hyperset.{u} PEmpty.{u + 1}, IsQuineAtom Hyperset.Mem q) ∧
    (ZFCMinusModel ZFSet.{u} (rbMem.{u}) ∧
      ¬ SatisfiesFoundation (rbMem.{u}) ∧
      ¬ SatisfiesAFA (rbMem.{u}) ∧
      HasProperClassOfQuineAtoms (rbMem.{u})) := …
```

## §3. M2 — Hilbert-Hotel Nullification & Counter-Free Modal Expansion (Verbatim)

### `Indra/Expansion/HilbertCollapse.lean`
```lean
-- L34
structure GraphCovering (g₁ g₂ : MarkedGraph.{u} A) (f : g₁.Node → g₂.Node) : Prop where
  /-- Preserves the root vertex. -/
  map_root : f g₁.root = g₂.root
  /-- Preserves optional urelement labels. -/
  map_label : ∀ v, g₁.label v = g₂.label (f v)
  /-- Preserves effective `MemStep` transitions forward. -/
  map_memStep : ∀ v w, g₁.MemStep v w → g₂.MemStep (f v) (f w)
  /-- Lifts effective `MemStep` transitions backward. -/
  lift_memStep : ∀ v w₂, g₂.MemStep (f v) w₂ → ∃ w₁, g₁.MemStep v w₁ ∧ f w₁ = w₂

-- L45
theorem covering_nullification {g₁ g₂ : MarkedGraph.{u} A} {f : g₁.Node → g₂.Node}
    (hf : GraphCovering g₁ g₂ f) : mk g₁ = mk g₂ := …

-- L56
def copyProduct (g : MarkedGraph.{u} A) (K : Type u) (k₀ : K) : MarkedGraph.{u} A where
  Node := g.Node × K
  edge := fun p q => g.edge p.1 q.1
  label := fun p => g.label p.1
  root := (g.root, k₀)

-- L62
theorem copyProduct_nullification (g : MarkedGraph.{u} A) (K : Type u) (k₀ : K) :
    mk (copyProduct g K k₀) = mk g := …

-- L71
def hilbertShift (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := g.Node × ULift.{u} Nat
  edge := fun p q => g.edge p.1 q.1 ∧ q.2.down = p.2.down + 1
  label := fun p => g.label p.1
  root := (g.root, ⟨0⟩)

-- L77
theorem hilbertShift_acyclic (g : MarkedGraph.{u} A) :
    ∀ v, ¬ Relation.TransGen (hilbertShift g).MemStep v v := …

-- L91
theorem acyclicHilbertShift_nullification (g : MarkedGraph.{u} A) :
    mk (hilbertShift g) = mk g := …

-- L100
inductive IsMemWalk (g : MarkedGraph.{u} A) : List g.Node → Prop
  | root : IsMemWalk g [g.root]
  | step {v w : g.Node} {rest : List g.Node} :
      IsMemWalk g (v :: rest) → g.MemStep v w → IsMemWalk g (w :: v :: rest)

-- L105
theorem IsMemWalk.ne_nil {g : MarkedGraph.{u} A} {p : List g.Node} (hp : IsMemWalk g p) :
    p ≠ [] := …

-- L109
theorem IsMemWalk.cons_step {g : MarkedGraph.{u} A} {p : List g.Node} (hp : IsMemWalk g p)
    {w : g.Node} (hstep : g.MemStep (p.head hp.ne_nil) w) :
    IsMemWalk g (w :: p) := …

-- L117
def unravelingTree (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := {p : List g.Node // IsMemWalk g p}
  edge := fun p q => ∃ w : g.Node, q.val = w :: p.val ∧ g.MemStep (p.val.head p.property.ne_nil) w
  label := fun p => g.label (p.val.head p.property.ne_nil)
  root := ⟨[g.root], IsMemWalk.root⟩

-- L123
theorem unravelingTree_acyclic (g : MarkedGraph.{u} A) :
    ∀ p, ¬ Relation.TransGen (unravelingTree g).MemStep p p := …

-- L139
theorem unravelingTree_nullification (g : MarkedGraph.{u} A) :
    mk (unravelingTree g) = mk g := …
```

### `Indra/Expansion/ModalLogic.lean`
```lean
-- L32
inductive HMLFormula (A : Type u) : Type u
  | top
  | atom (a : A)
  | neg (φ : HMLFormula A)
  | and (φ ψ : HMLFormula A)
  | diamond (φ : HMLFormula A)

-- L42
def sat : HMLFormula A → Hyperset.{u} A → Prop
  | .top, _ => True
  | .atom a, x => x = Hyperset.atom a
  | .neg φ, x => ¬ φ.sat x
  | .and φ ψ, x => φ.sat x ∧ ψ.sat x
  | .diamond φ, x => ∃ y, Mem y x ∧ φ.sat y

-- L65
def satGraph : HMLFormula A → MarkedGraph.{u} A → Prop
  | .top, _ => True
  | .atom a, g => g.label g.root = some a
  | .neg φ, g => ¬ φ.satGraph g
  | .and φ ψ, g => φ.satGraph g ∧ ψ.satGraph g
  | .diamond φ, g => ∃ w, g.MemStep g.root w ∧ φ.satGraph (g.shift w)

-- L73
theorem satGraph_iff_sat (φ : HMLFormula A) (g : MarkedGraph.{u} A) :
    φ.satGraph g ↔ φ.sat (mk g) := …

-- L89
theorem satGraph_bisim_invariant (φ : HMLFormula A) {g₁ g₂ : MarkedGraph.{u} A}
    (h : MarkedGraph.Bisim g₁ g₂) :
    φ.satGraph g₁ ↔ φ.satGraph g₂ := …

-- L99
def depthFormula (u : A) : Nat → HMLFormula A
  | 0 => .diamond (.atom u)
  | k + 1 => .and (.diamond (.atom u)) (.diamond (depthFormula u k))

-- L103
theorem depthFormula_implies_mem_atom {u : A} {k : Nat} {x : Hyperset.{u} A}
    (h : (depthFormula u k).sat x) : Mem (Hyperset.atom u) x := …
```

### `Indra/Expansion/Fumigation.lean`
```lean
-- L40
noncomputable def indraSpiralStep (uA uM : A)
    (prev : Option (Hyperset.{u} A × Hyperset.{u} A)) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let sys : FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun i j => i.down ≠ j.down
      Param := fun _ => ULift.{u} (Option Unit)
      param := fun i p =>
        match i.down, p.down, prev with
        | false, none, _ => atom uA
        | true, none, _ => atom uM
        | false, some (), none => atom uA
        | true, some (), none => atom uM
        | false, some (), some (prevA, _) => prevA
        | true, some (), some (_, prevM) => prevM }
  let sol := Classical.choose (solution_exists sys)
  (sol ⟨false⟩, sol ⟨true⟩)

-- L57
theorem indraSpiralStep_spec (uA uM : A) (prev : Option (Hyperset.{u} A × Hyperset.{u} A)) :
    let (aS, mS) := …

-- L113
noncomputable def indraSpiral (uA uM : A) : Nat → Hyperset.{u} A × Hyperset.{u} A
  | 0 => indraSpiralStep uA uM none
  | n + 1 => indraSpiralStep uA uM (some (indraSpiral uA uM n))

-- L117
theorem indraSpiral_isSet (uA uM : A) (n : Nat) :
    IsSet (indraSpiral uA uM n).1 ∧ IsSet (indraSpiral uA uM n).2 := …

-- L127
theorem indraSpiral_mutual_mem (uA uM : A) (n : Nat) :
    Mem (indraSpiral uA uM n).2 (indraSpiral uA uM n).1 ∧
    Mem (indraSpiral uA uM n).1 (indraSpiral uA uM n).2 := …

-- L138
theorem indraSpiral_not_wf (uA uM : A) (n : Nat) :
    ¬ IsWF (indraSpiral uA uM n).1 ∧ ¬ IsWF (indraSpiral uA uM n).2 := …

-- L193
theorem indraSpiral_collapse_of_eq {uA uM : A} (heq : uA = uM) (n : Nat) :
    indraSpiral uA uM n = (uniformQuine uA, uniformQuine uA) := …

-- L203
theorem not_mem_atom_macro {uA uM : A} (hne : uA ≠ uM) (n : Nat) :
    ¬ Mem (atom uA) (indraSpiral uA uM n).2 := …

-- L222
theorem not_mem_atom_agent {uA uM : A} (hne : uA ≠ uM) (n : Nat) :
    ¬ Mem (atom uM) (indraSpiral uA uM n).1 := …

-- L243
theorem indraSpiral_modalDepth_iff {uA uM : A} (hne : uA ≠ uM) :
    ∀ n k, (depthFormula uA k).sat (indraSpiral uA uM n).1 ↔ k ≤ n := …

-- L280
theorem indraSpiral_macro_modalDepth_iff {uA uM : A} (hne : uA ≠ uM) :
    ∀ n k, (depthFormula uM k).sat (indraSpiral uA uM n).2 ↔ k ≤ n := …

-- L317
theorem indraSpiral_all_distinct {uA uM : A} (hne : uA ≠ uM) :
    (∀ k n, k < n →
      (indraSpiral uA uM n).1 ≠ (indraSpiral uA uM k).1 ∧
      (indraSpiral uA uM n).2 ≠ (indraSpiral uA uM k).2) ∧
    ∀ n k, (indraSpiral uA uM n).1 ≠ (indraSpiral uA uM k).2 := …
```

## §4. M3 — Lawvere/Rosen Obstructions, Phase-Gap Spiral & Feedback Arc Severing (Verbatim)

### `Indra/Dynamics/LawvereRosen.lean`
```lean
-- L38
theorem lawvere_fixed_point {α β : Type*} (f : α → α → β)
    (hsurj : Function.Surjective f) (g : β → β) : ∃ b : β, g b = b := by
  obtain ⟨a, ha⟩ := hsurj (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩

-- L45
theorem lawvere_self_closure_obstruction {α β : Type*} (δ : β → β)
    (hno_fix : ∀ b, δ b ≠ b) : ¬ ∃ f : α → α → β, Function.Surjective f := by
  rintro ⟨f, hsurj⟩
  obtain ⟨b, hb⟩ := lawvere_fixed_point f hsurj δ
  exact hno_fix b hb

-- L53
def rosenEval {A B : Type*} (b₀ : B) (Φ : B → A → B) : A → B :=
  Φ b₀

-- L58
theorem rosen_eval_not_injective {A B : Type*} [Nonempty A] [Nontrivial B] (b₀ : B) :
    ¬ Function.Injective (rosenEval (A := A) (B := B) b₀) := by
  intro hinj
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₁, hb₁⟩ := exists_ne b₀
  let Φ₁ : B → A → B := fun _ _ => b₀
  let Φ₂ : B → A → B := fun b _ => if b = b₀ then b₀ else b₁
  have heq : rosenEval b₀ Φ₁ = rosenEval b₀ Φ₂ := by
    funext a
    simp [rosenEval, Φ₁, Φ₂]
  have hΦ : Φ₁ = Φ₂ := hinj heq
  have hcontra : Φ₁ b₁ a₀ = Φ₂ b₁ a₀ := congrFun (congrFun hΦ b₁) a₀
  simp [Φ₁, Φ₂, hb₁] at hcontra
  exact hb₁ hcontra.symm

set_option linter.unusedFintypeInType false in

-- L77
theorem rosen_finite_card_obstruction {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nontrivial B] :
    ¬ ∃ β : (A → B) → (B → A → B), Function.Surjective β := …

-- L101
theorem rosen_restricted_closure_exists {A B : Type*} [Nonempty A] [Nontrivial B] (b₀ : B) :
    ∃ R_sub : Set (B → A → B),
      Nontrivial R_sub ∧
      (∀ Φ ∈ R_sub, ∃ b₁ b₂ : B, Φ b₁ ≠ Φ b₂) ∧
      Function.Bijective (fun Φ : R_sub => rosenEval b₀ Φ.val) := by
  classical
  let flip : B → B := fun y => Classical.choose (exists_ne y)
  have hflip : ∀ y : B, flip y ≠ y := fun y => Classical.choose_spec (exists_ne y)
  let σ : (A → B) → (B → A → B) := fun f b a => if b = b₀ then f a else flip (f a)
  refine ⟨Set.range σ, ?_, ?_, ?_⟩
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    refine ⟨⟨σ (fun _ => b₀), ⟨_, rfl⟩⟩, ⟨σ (fun _ => b₁), ⟨_, rfl⟩⟩, ?_⟩
    intro h
    have hval := congrFun (congrFun (congrArg Subtype.val h) b₀) a₀
    simp [σ] at hval
    exact hb₁ hval.symm
  · rintro _ ⟨f, rfl⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    refine ⟨b₀, b₁, ?_⟩
    intro h
    have hval := congrFun h a₀
    simp [σ, hb₁] at hval
    exact hflip (f a₀) hval.symm
  · refine ⟨?_, ?_⟩
    · rintro ⟨_, f₁, rfl⟩ ⟨_, f₂, rfl⟩ h
      apply Subtype.ext
      have hf : f₁ = f₂ := by
        funext a
        have hval := congrFun h a
        simpa [rosenEval, σ] using hval
      rw [hf]
    · intro f
      refine ⟨⟨σ f, ⟨f, rfl⟩⟩, ?_⟩
      funext a
      simp [rosenEval, σ]
```

### `Indra/Dynamics/PhaseGapOptic.lean`
```lean
-- L47
structure RawLens (M A : Type*) where
  /-- Extract the focused component from the macro state. -/
  get : M → A
  /-- Update the focused component of the macro state. -/
  put : M → A → M

-- L54
structure PutGetLens (M A : Type*) extends RawLens M A where
  /-- Reading back immediately after writing yields the written value. -/
  put_get : ∀ m a, get (put m a) = a

-- L59
def halfBeatOrbit {M A : Type*} (L : RawLens M A) (act : A → A) (m₀ : M) : Nat → M
  | 0 => m₀
  | n + 1 => L.put (halfBeatOrbit L act m₀ n) (act (L.get (halfBeatOrbit L act m₀ n)))

-- L65
theorem passive_container_stagnation {M A : Type*} (L : RawLens M A)
    (hpass : ∀ m a, L.put m a = m) (act : A → A) (m₀ : M) (n : Nat) :
    halfBeatOrbit L act m₀ n = m₀ ∧ L.get (halfBeatOrbit L act m₀ n) = L.get m₀ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : halfBeatOrbit L act m₀ (k + 1) = m₀ := by
      dsimp only [halfBeatOrbit]
      rw [hpass, ih.1]
    exact ⟨h1, congrArg L.get h1⟩

-- L79
theorem lens_zero_phase_gap_impossible {M A : Type*} (L : PutGetLens M A) (act : A → A)
    (hno_fix : ∀ a, act a ≠ a) :
    ¬ ∃ m : M, m = L.put m (act (L.get m)) := by
  rintro ⟨m, hm⟩
  have h : L.get m = act (L.get m) := by
    calc
      L.get m = L.get (L.put m (act (L.get m))) := congrArg L.get hm
      _ = act (L.get m) := L.put_get m (act (L.get m))
  exact hno_fix (L.get m) h.symm

-- L91
theorem halfBeatOrbit_strict_step {M A : Type*} (L : PutGetLens M A) (act : A → A)
    (hno_fix : ∀ a, act a ≠ a) (m₀ : M) (n : Nat) :
    L.get (halfBeatOrbit L.toRawLens act m₀ (n + 1)) ≠
      L.get (halfBeatOrbit L.toRawLens act m₀ n) := by
  simp only [halfBeatOrbit]
  rw [L.put_get]
  exact hno_fix _

-- L103
theorem saturated_fixed_point_exists {A : Type u} (uA uM : A) :
    ∃ p : Hyperset.{u} A × Hyperset.{u} A,
      Expansion.indraSpiralStep uA uM (some p) = p ∧
      Hyperset.Mem p.2 p.1 ∧
      Hyperset.Mem p.1 p.2 ∧
      (∀ k, (Expansion.depthFormula uA k).sat p.1) ∧
      (∀ k, (Expansion.depthFormula uM k).sat p.2) := …

-- L207
def FinDepthState {A : Type u} (uA uM : A) : Type (u + 1) :=
  { p : Hyperset.{u} A × Hyperset.{u} A //
    Hyperset.IsSet p.1 ∧ Hyperset.IsSet p.2 ∧
    ¬ Hyperset.Mem (Hyperset.atom uA) p.2 ∧ ¬ Hyperset.Mem (Hyperset.atom uM) p.1 ∧
    ∃ n : Nat, (∀ k, (Expansion.depthFormula uA k).sat p.1 ↔ k ≤ n) ∧
             (∀ k, (Expansion.depthFormula uM k).sat p.2 ↔ k ≤ n) }

-- L215
theorem finDepthState_atoms_ne {A : Type u} {uA uM : A} (s : FinDepthState uA uM) :
    uA ≠ uM := …

-- L290
noncomputable def finDepthStep {A : Type u} {uA uM : A}
    (s : FinDepthState uA uM) : FinDepthState uA uM :=
  ⟨Expansion.indraSpiralStep uA uM (some s.val), by
    rcases s.property with ⟨_, _, _, _, n, hA, hM⟩
    have hsp := finDepthStep_spec s hA hM
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, n + 1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩⟩

-- L299
theorem finDepthStep_no_fix {A : Type u} {uA uM : A} (s : FinDepthState uA uM) :
    finDepthStep s ≠ s := …

-- L310
noncomputable def initFinDepthState {A : Type u} {uA uM : A}
    (hne : uA ≠ uM) : FinDepthState uA uM :=
  ⟨Expansion.indraSpiral uA uM 0,
    (Expansion.indraSpiral_isSet uA uM 0).1,
    (Expansion.indraSpiral_isSet uA uM 0).2,
    Expansion.not_mem_atom_macro hne 0,
    Expansion.not_mem_atom_agent hne 0,
    0,
    Expansion.indraSpiral_modalDepth_iff hne 0,
    Expansion.indraSpiral_macro_modalDepth_iff hne 0⟩

-- L322
def prodLens {A : Type u} {uA uM : A} (E : Type*) :
    PutGetLens (FinDepthState uA uM × E) (FinDepthState uA uM) where
  get := Prod.fst
  put m a := (a, m.2)
  put_get _ _ := rfl

-- L330
theorem halfBeatOrbit_spiral_eq {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (E : Type*) (e : E) (n : Nat) :
    (halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) n).1.val =
      Expansion.indraSpiral uA uM n := …

-- L346
theorem halfBeatOrbit_no_cycle {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (E : Type*) (e : E) :
    (¬ ∃ m : FinDepthState uA uM × E,
      m = (prodLens E).put m (finDepthStep ((prodLens E).get m))) ∧
    ∀ k n : Nat, k < n →
      halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) n ≠
        halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) k := …

-- L374
def BisimUpTo {A : Type u} : Nat → Hyperset.{u} A → Hyperset.{u} A → Prop
  | 0 => fun x y =>
    (Hyperset.IsSet x ↔ Hyperset.IsSet y) ∧
      ∀ a : A, x = Hyperset.atom a ↔ y = Hyperset.atom a
  | k + 1 => fun x y =>
    BisimUpTo 0 x y ∧
      (∀ z₁, Hyperset.Mem z₁ x → ∃ z₂, Hyperset.Mem z₂ y ∧ BisimUpTo k z₁ z₂) ∧
      (∀ z₂, Hyperset.Mem z₂ y → ∃ z₁, Hyperset.Mem z₁ x ∧ BisimUpTo k z₁ z₂)

-- L384
theorem bisimUpTo_refl {A : Type u} : ∀ (k : Nat) (x : Hyperset.{u} A), BisimUpTo k x x := …

-- L396
theorem bisimUpTo_mono {A : Type u} :
    ∀ {k₁ k₂ : Nat} {x y : Hyperset.{u} A},
      k₁ ≤ k₂ → BisimUpTo k₂ x y → BisimUpTo k₁ x y := …

-- L416
theorem bisimUpTo_zero_of_isSet {A : Type u} {x y : Hyperset.{u} A}
    (hx : Hyperset.IsSet x) (hy : Hyperset.IsSet y) : BisimUpTo 0 x y := …

-- L424
def modalRank {A : Type u} : Expansion.HMLFormula A → Nat
  | .top => 0
  | .atom _ => 0
  | .neg φ => modalRank φ
  | .and φ ψ => max (modalRank φ) (modalRank ψ)
  | .diamond φ => modalRank φ + 1

-- L433
theorem bisimUpTo_hml_agree {A : Type u} :
    ∀ (φ : Expansion.HMLFormula A) {k : Nat} {x y : Hyperset.{u} A},
      modalRank φ ≤ k → BisimUpTo k x y → (φ.sat x ↔ φ.sat y) := …

-- L459
noncomputable def saturatedPair {A : Type u} (uA uM : A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun _ _ => True
      Param := fun _ => PUnit.{u + 1}
      param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA }
  let sol := Classical.choose (Hyperset.solution_exists sys)
  (sol ⟨false⟩, sol ⟨true⟩)

-- L507
theorem saturated_fixed_point_unique {A : Type u} (uA uM : A)
    (p : Hyperset.{u} A × Hyperset.{u} A) :
    Expansion.indraSpiralStep uA uM (some p) = p ↔ p = saturatedPair uA uM := by
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun _ _ => True
      Param := fun _ => PUnit.{u + 1}
      param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA }
  constructor
  · intro hfix
    have hs := Expansion.indraSpiralStep_spec uA uM (some p)
    rw [hfix] at hs
    dsimp only at hs
    let solP : ULift.{u} Bool → Hyperset.{u} A := fun i => if i.down then p.2 else p.1
    have hsolP : Hyperset.IsSolution sys solP := by
      intro ⟨b⟩
      cases b with
      | false =>
        refine ⟨hs.1, fun z => ?_⟩
        simp only [solP, sys, Bool.false_eq_true, ↓reduceIte]
        rw [hs.2.2.1 z]
        constructor
        · rintro (rfl | rfl | ⟨_, hp, rfl⟩)
          · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
          · exact Or.inr ⟨PUnit.unit, rfl⟩
          · cases hp
            exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
        · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
          · cases j with
            | false => exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)
            | true => exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      | true =>
        refine ⟨hs.2.1, fun z => ?_⟩
        simp only [solP, sys, ↓reduceIte]
        rw [hs.2.2.2 z]
        constructor
        · rintro (rfl | rfl | ⟨_, hp, rfl⟩)
          · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
          · exact Or.inr ⟨PUnit.unit, rfl⟩
          · cases hp
            exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
        · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
          · cases j with
            | false => exact Or.inl rfl
            | true => exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)
          · exact Or.inr (Or.inl rfl)
    have hsolStar := Classical.choose_spec (Hyperset.solution_exists sys)
    have heq := Hyperset.solution_unique hsolP hsolStar
    exact Prod.ext (congrFun heq ⟨false⟩) (congrFun heq ⟨true⟩)
  · rintro rfl
    have hstar := saturatedPair_spec uA uM
    have hs := Expansion.indraSpiralStep_spec uA uM (some (saturatedPair uA uM))
    cases hst : saturatedPair uA uM with
    | mk xStar yStar =>
    rw [hst] at hstar hs
    cases hpair : Expansion.indraSpiralStep uA uM (some (xStar, yStar)) with
    | mk aS mS =>
    rw [hpair] at hs
    dsimp only at hstar hs
    have hR : Hyperset.IsHypBisim (fun x y =>
        x = y ∨ (x = aS ∧ y = xStar) ∨ (x = mS ∧ y = yStar)) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x y (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
        · rw [hx, hy]
          exact ⟨⟨fun _ => hstar.1, fun _ => hs.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hstar.1 a)⟩⟩
        · rw [hx, hy]
          exact ⟨⟨fun _ => hstar.2.1, fun _ => hs.2.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.2.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hstar.2.1 a)⟩⟩
      · rintro x y z₁ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) hz
        · exact ⟨z₁, hz, Or.inl rfl⟩
        · rw [hx] at hz; rw [hy]
          rcases (hs.2.2.1 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨xStar, (hstar.2.2.1 _).mpr (Or.inl rfl), Or.inl rfl⟩
        · rw [hx] at hz; rw [hy]
          rcases (hs.2.2.2 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨yStar, (hstar.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · rintro x y z₂ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) hz
        · exact ⟨z₂, hz, Or.inl rfl⟩
        · rw [hx]; rw [hy] at hz
          rcases (hstar.2.2.1 z₂).mp hz with hz₂ | hz₂ | hz₂
          · rw [hz₂]
            exact ⟨xStar, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · rw [hz₂]
            exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · rw [hz₂]
            exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · rw [hx]; rw [hy] at hz
          rcases (hstar.2.2.2 z₂).mp hz with hz₂ | hz₂ | hz₂
          · rw [hz₂]
            exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · rw [hz₂]
            exact ⟨yStar, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · rw [hz₂]
            exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
    exact Prod.ext (Hyperset.bisim_eq hR (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Hyperset.bisim_eq hR (Or.inr (Or.inr ⟨rfl, rfl⟩)))

-- L615
noncomputable def spiralIter {A : Type u} (uA uM : A)
    (p₀ : Hyperset.{u} A × Hyperset.{u} A) : Nat → Hyperset.{u} A × Hyperset.{u} A
  | 0 => p₀
  | n + 1 => Expansion.indraSpiralStep uA uM (some (spiralIter uA uM p₀ n))

-- L634
theorem indraSpiralStep_contraction {A : Type u} (uA uM : A) :
    ∀ (k : Nat) (p : Hyperset.{u} A × Hyperset.{u} A),
      Hyperset.IsSet p.1 → Hyperset.IsSet p.2 →
      BisimUpTo k p.1 (saturatedPair uA uM).1 →
      BisimUpTo k p.2 (saturatedPair uA uM).2 →
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).2 (saturatedPair uA uM).2 := by
  intro k p hp₁ hp₂
  have hstar := saturatedPair_spec uA uM
  have hs := Expansion.indraSpiralStep_spec uA uM (some p)
  cases hst : saturatedPair uA uM with
  | mk xStar yStar =>
  rw [hst] at hstar
  cases hpair : Expansion.indraSpiralStep uA uM (some p) with
  | mk aS mS =>
  rw [hpair] at hs
  dsimp only at hstar hs ⊢
  have hstep : ∀ m : Nat,
      BisimUpTo m p.1 xStar → BisimUpTo m p.2 yStar →
      BisimUpTo m mS yStar → BisimUpTo m aS xStar →
      BisimUpTo (m + 1) aS xStar ∧ BisimUpTo (m + 1) mS yStar := by
    intro m hp1m hp2m hmSm haSm
    constructor
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hs.1 hstar.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hs.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, rfl⟩
        · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)), hmSm⟩
        · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl m _⟩
        · cases hp
          exact ⟨xStar, (hstar.2.2.1 _).mpr (Or.inl rfl), hp1m⟩
      · intro z₂ hz₂
        rcases (hstar.2.2.1 z₂).mp hz₂ with rfl | rfl | rfl
        · exact ⟨p.1, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hp1m⟩
        · exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), hmSm⟩
        · exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hs.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, rfl⟩
        · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl), haSm⟩
        · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl m _⟩
        · cases hp
          exact ⟨yStar, (hstar.2.2.2 _).mpr (Or.inr (Or.inl rfl)), hp2m⟩
      · intro z₂ hz₂
        rcases (hstar.2.2.2 z₂).mp hz₂ with rfl | rfl | rfl
        · exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), haSm⟩
        · exact ⟨p.2, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hp2m⟩
        · exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
  induction k with
  | zero =>
    intro h1 h2
    exact hstep 0 h1 h2
      (bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1)
      (bisimUpTo_zero_of_isSet hs.1 hstar.1)
  | succ j ih =>
    intro h1 h2
    have hprev := ih
      (bisimUpTo_mono (Nat.le_succ j) h1)
      (bisimUpTo_mono (Nat.le_succ j) h2)
    exact hstep (j + 1) h1 h2 hprev.2 hprev.1

-- L704
theorem saturated_global_attractor {A : Type u} (uA uM : A)
    (p₀ : Hyperset.{u} A × Hyperset.{u} A)
    (hp₁ : Hyperset.IsSet p₀.1) (hp₂ : Hyperset.IsSet p₀.2) :
    (∀ p : Hyperset.{u} A × Hyperset.{u} A,
      Expansion.indraSpiralStep uA uM (some p) = p ↔ p = saturatedPair uA uM) ∧
    (∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (saturatedPair uA uM).2) ∧
    (∀ n (φ : Expansion.HMLFormula A), modalRank φ ≤ n →
      (φ.sat (spiralIter uA uM p₀ n).1 ↔ φ.sat (saturatedPair uA uM).1) ∧
      (φ.sat (spiralIter uA uM p₀ n).2 ↔ φ.sat (saturatedPair uA uM).2)) ∧
    (∀ n : Nat,
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).2 (saturatedPair uA uM).2) := by
  have hstar := saturatedPair_spec uA uM
  have hconv : ∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (saturatedPair uA uM).2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨bisimUpTo_zero_of_isSet hp₁ hstar.1, bisimUpTo_zero_of_isSet hp₂ hstar.2.1⟩
    | succ k ih =>
      have hs := spiralIter_isSet uA uM p₀ hp₁ hp₂ k
      exact indraSpiralStep_contraction uA uM k (spiralIter uA uM p₀ k) hs.1 hs.2 ih.1 ih.2
  have hspiral : ∀ n : Nat,
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).2 (saturatedPair uA uM).2 := by
    intro n
    induction n with
    | zero =>
      have hs := Expansion.indraSpiralStep_spec uA uM none
      cases hst : saturatedPair uA uM with
      | mk xStar yStar =>
      rw [hst] at hstar
      change BisimUpTo 1 (Expansion.indraSpiralStep uA uM none).1 xStar ∧
        BisimUpTo 1 (Expansion.indraSpiralStep uA uM none).2 yStar
      cases hpair : Expansion.indraSpiralStep uA uM none with
      | mk a0 m0 =>
      rw [hpair] at hs
      dsimp only at hstar hs ⊢
      constructor
      · rw [BisimUpTo]
        refine ⟨bisimUpTo_zero_of_isSet hs.1 hstar.1, ?_, ?_⟩
        · intro z₁ hz₁
          rcases (hs.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, _⟩
          · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)),
              bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl 0 _⟩
          · cases hp
        · intro z₂ hz₂
          rcases (hstar.2.2.1 z₂).mp hz₂ with rfl | rfl | rfl
          · exact ⟨m0, (hs.2.2.1 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.2.1 hstar.1⟩
          · exact ⟨m0, (hs.2.2.1 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl 0 _⟩
      · rw [BisimUpTo]
        refine ⟨bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1, ?_, ?_⟩
        · intro z₁ hz₁
          rcases (hs.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, _⟩
          · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl),
              bisimUpTo_zero_of_isSet hs.1 hstar.1⟩
          · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl 0 _⟩
          · cases hp
        · intro z₂ hz₂
          rcases (hstar.2.2.2 z₂).mp hz₂ with rfl | rfl | rfl
          · exact ⟨a0, (hs.2.2.2 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.1 hstar.1⟩
          · exact ⟨a0, (hs.2.2.2 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl 0 _⟩
    | succ k ih =>
      have hs := Expansion.indraSpiral_isSet uA uM k
      exact indraSpiralStep_contraction uA uM (k + 1) (Expansion.indraSpiral uA uM k)
        hs.1 hs.2 ih.1 ih.2
  refine ⟨saturated_fixed_point_unique uA uM, hconv, ?_, hspiral⟩
  intro n φ hrank
  exact ⟨bisimUpTo_hml_agree φ hrank (hconv n).1, bisimUpTo_hml_agree φ hrank (hconv n).2⟩

-- L791
theorem bisimUpTo_symm {A : Type u} :
    ∀ {k : Nat} {x y : Hyperset.{u} A}, BisimUpTo k x y → BisimUpTo k y x
  | 0, _, _, h => by
    rw [BisimUpTo] at h ⊢
    exact ⟨h.1.symm, fun a => (h.2 a).symm⟩
  | _ + 1, _, _, h => by
    rw [BisimUpTo] at h ⊢
    rcases h with ⟨h0, hf, hb⟩
    refine ⟨?_,
      fun z₂ hz₂ =>
        let ⟨z₁, hz₁, hbz⟩ := hb z₂ hz₂
        ⟨z₁, hz₁, bisimUpTo_symm hbz⟩,
      fun z₁ hz₁ =>
        let ⟨z₂, hz₂, hbz⟩ := hf z₁ hz₁
        ⟨z₂, hz₂, bisimUpTo_symm hbz⟩⟩
    rw [BisimUpTo] at h0 ⊢
    exact ⟨h0.1.symm, fun a => (h0.2 a).symm⟩

-- L811
theorem bisimUpTo_trans {A : Type u} :
    ∀ {k : Nat} {x y z : Hyperset.{u} A},
      BisimUpTo k x y → BisimUpTo k y z → BisimUpTo k x z
  | 0, _, _, _, hxy, hyz => by
    rw [BisimUpTo] at hxy hyz ⊢
    exact ⟨hxy.1.trans hyz.1, fun a => (hxy.2 a).trans (hyz.2 a)⟩
  | _ + 1, _, _, _, hxy, hyz => by
    rw [BisimUpTo] at hxy hyz ⊢
    rcases hxy with ⟨h0₁, hf₁, hb₁⟩
    rcases hyz with ⟨h0₂, hf₂, hb₂⟩
    refine ⟨?_,
      fun w₁ hw₁ =>
        let ⟨w₂, hw₂, h12⟩ := hf₁ w₁ hw₁
        let ⟨w₃, hw₃, h23⟩ := hf₂ w₂ hw₂
        ⟨w₃, hw₃, bisimUpTo_trans h12 h23⟩,
      fun w₃ hw₃ =>
        let ⟨w₂, hw₂, h23⟩ := hb₂ w₃ hw₃
        let ⟨w₁, hw₁, h12⟩ := hb₁ w₂ hw₂
        ⟨w₁, hw₁, bisimUpTo_trans h12 h23⟩⟩
    rw [BisimUpTo] at h0₁ h0₂ ⊢
    exact ⟨h0₁.1.trans h0₂.1, fun a => (h0₁.2 a).trans (h0₂.2 a)⟩

-- L834
def ImageFinite {A : Type u} (x : Hyperset.{u} A) : Prop :=
  {z : Hyperset.{u} A | Hyperset.Mem z x}.Finite

-- L839
def HImageFinite {A : Type u} (x : Hyperset.{u} A) : Prop :=
  ∀ w, Relation.ReflTransGen (flip Hyperset.Mem) x w → ImageFinite w

-- L843
theorem hImageFinite_of_mem {A : Type u} {x y : Hyperset.{u} A}
    (hx : HImageFinite x) (hyx : Hyperset.Mem y x) : HImageFinite y := …

-- L848
theorem hImageFinite_atom {A : Type u} (a : A) : HImageFinite (Hyperset.atom a) := …

-- L886
theorem bisimUpTo_eq_of_hImageFinite {A : Type u} {x y : Hyperset.{u} A}
    (hx : HImageFinite x) (hy : HImageFinite y)
    (hall : ∀ k : Nat, BisimUpTo k x y) : x = y := by
  have hR : Hyperset.IsHypBisim (fun u v : Hyperset.{u} A =>
      HImageFinite u ∧ HImageFinite v ∧ ∀ k : Nat, BisimUpTo k u v) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro u v ⟨_, _, h⟩
      have h0 := h 0
      rw [BisimUpTo] at h0
      exact h0
    · rintro u v z₁ ⟨hu, hv, h⟩ hz₁
      have hchoose : ∀ k : Nat, ∃ z₂ : Hyperset.{u} A,
          Hyperset.Mem z₂ v ∧ BisimUpTo k z₁ z₂ := by
        intro k
        have hk := h (k + 1)
        rw [BisimUpTo] at hk
        exact hk.2.1 z₁ hz₁
      choose f hfmem hfbisim using hchoose
      obtain ⟨z₂, hz₂, hfreq⟩ :=
        exists_ge_mem_of_finite (hv v Relation.ReflTransGen.refl) f hfmem
      refine ⟨z₂, hz₂, hImageFinite_of_mem hu hz₁, hImageFinite_of_mem hv hz₂, ?_⟩
      intro n
      obtain ⟨k, hnk, hfk⟩ := hfreq n
      have hbz : BisimUpTo k z₁ z₂ := by
        have h' := hfbisim k
        rwa [hfk] at h'
      exact bisimUpTo_mono hnk hbz
    · rintro u v z₂ ⟨hu, hv, h⟩ hz₂
      have hchoose : ∀ k : Nat, ∃ z₁ : Hyperset.{u} A,
          Hyperset.Mem z₁ u ∧ BisimUpTo k z₁ z₂ := by
        intro k
        have hk := h (k + 1)
        rw [BisimUpTo] at hk
        exact hk.2.2 z₂ hz₂
      choose f hfmem hfbisim using hchoose
      obtain ⟨z₁, hz₁, hfreq⟩ :=
        exists_ge_mem_of_finite (hu u Relation.ReflTransGen.refl) f hfmem
      refine ⟨z₁, hz₁, hImageFinite_of_mem hu hz₁, hImageFinite_of_mem hv hz₂, ?_⟩
      intro n
      obtain ⟨k, hnk, hfk⟩ := hfreq n
      have hbz : BisimUpTo k z₁ z₂ := by
        have h' := hfbisim k
        rwa [hfk] at h'
      exact bisimUpTo_mono hnk hbz
  exact Hyperset.bisim_eq hR ⟨hx, hy, hall⟩

-- L944
theorem hImageFinite_saturatedPair {A : Type u} (uA uM : A) :
    HImageFinite (saturatedPair uA uM).1 ∧ HImageFinite (saturatedPair uA uM).2 := by
  have hstar := saturatedPair_spec uA uM
  cases hst : saturatedPair uA uM with
  | mk xStar yStar =>
  rw [hst] at hstar
  dsimp only at hstar ⊢
  have hclosed : ∀ {r w : Hyperset.{u} A},
      (r = xStar ∨ r = yStar) →
      Relation.ReflTransGen (flip Hyperset.Mem) r w →
      w = xStar ∨ w = yStar ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM := by
    intro r w hr hw
    induction hw with
    | refl => exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
    | tail _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases (hstar.2.2.1 _).mp hstep with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases (hstar.2.2.2 _).mp hstep with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hstep (Hyperset.not_mem_atom uA _)
      · exact absurd hstep (Hyperset.not_mem_atom uM _)
  have hinf : ∀ w, (w = xStar ∨ w = yStar ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM) →
      ImageFinite w := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact imageFinite_of_subset_three fun z hz => (hstar.2.2.1 z).mp hz
    · exact imageFinite_of_subset_three fun z hz => (hstar.2.2.2 z).mp hz
    · exact imageFinite_atom uA
    · exact imageFinite_atom uM
  exact ⟨fun w hw => hinf w (hclosed (Or.inl rfl) hw),
    fun w hw => hinf w (hclosed (Or.inr rfl) hw)⟩

-- L981
theorem hImageFinite_indraSpiralStep {A : Type u} (uA uM : A)
    {p : Hyperset.{u} A × Hyperset.{u} A}
    (hp₁ : HImageFinite p.1) (hp₂ : HImageFinite p.2) :
    HImageFinite (Expansion.indraSpiralStep uA uM (some p)).1 ∧
    HImageFinite (Expansion.indraSpiralStep uA uM (some p)).2 := …

-- L1042
theorem hImageFinite_indraSpiral {A : Type u} (uA uM : A) :
    ∀ n : Nat,
      HImageFinite (Expansion.indraSpiral uA uM n).1 ∧
      HImageFinite (Expansion.indraSpiral uA uM n).2
  | 0 => by
    have hs := Expansion.indraSpiralStep_spec uA uM none
    change HImageFinite (Expansion.indraSpiralStep uA uM none).1 ∧
      HImageFinite (Expansion.indraSpiralStep uA uM none).2
    cases hpair : Expansion.indraSpiralStep uA uM none with
    | mk a0 m0 =>
    rw [hpair] at hs
    dsimp only at hs ⊢
    have hmemA : ∀ z, Hyperset.Mem z a0 → z = m0 ∨ z = Hyperset.atom uA := by
      intro z hz
      rcases (hs.2.2.1 z).mp hz with rfl | rfl | ⟨_, hp, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · cases hp
    have hmemM : ∀ z, Hyperset.Mem z m0 → z = a0 ∨ z = Hyperset.atom uM := by
      intro z hz
      rcases (hs.2.2.2 z).mp hz with rfl | rfl | ⟨_, hp, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · cases hp
    have hclosed : ∀ {r w : Hyperset.{u} A},
        (r = a0 ∨ r = m0) →
        Relation.ReflTransGen (flip Hyperset.Mem) r w →
        w = a0 ∨ w = m0 ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM := by
      intro r w hr hw
      induction hw with
      | refl => exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
      | tail _ hstep ih =>
        rcases ih with rfl | rfl | rfl | rfl
        · rcases hmemA _ hstep with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hmemM _ hstep with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hstep (Hyperset.not_mem_atom uA _)
        · exact absurd hstep (Hyperset.not_mem_atom uM _)
    have hinf : ∀ w, (w = a0 ∨ w = m0 ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM) →
        ImageFinite w := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact imageFinite_of_subset_two hmemA
      · exact imageFinite_of_subset_two hmemM
      · exact imageFinite_atom uA
      · exact imageFinite_atom uM
    exact ⟨fun w hw => hinf w (hclosed (Or.inl rfl) hw),
      fun w hw => hinf w (hclosed (Or.inr rfl) hw)⟩
  | n + 1 =>
    let ih := hImageFinite_indraSpiral uA uM n
    hImageFinite_indraSpiralStep uA uM ih.1 ih.2

-- L1099
theorem indraSpiralStep_pairwise_contraction {A : Type u} (uA uM : A) :
    ∀ (k : Nat) {p q : Hyperset.{u} A × Hyperset.{u} A},
      Hyperset.IsSet p.1 → Hyperset.IsSet p.2 →
      Hyperset.IsSet q.1 → Hyperset.IsSet q.2 →
      BisimUpTo k p.1 q.1 → BisimUpTo k p.2 q.2 →
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).1
        (Expansion.indraSpiralStep uA uM (some q)).1 ∧
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).2
        (Expansion.indraSpiralStep uA uM (some q)).2 := by
  intro k p q _ _ _ _
  have hsp := Expansion.indraSpiralStep_spec uA uM (some p)
  have hsq := Expansion.indraSpiralStep_spec uA uM (some q)
  cases hp : Expansion.indraSpiralStep uA uM (some p) with
  | mk aP mP =>
  cases hq : Expansion.indraSpiralStep uA uM (some q) with
  | mk aQ mQ =>
  rw [hp] at hsp
  rw [hq] at hsq
  dsimp only at hsp hsq ⊢
  have hstep : ∀ m : Nat,
      BisimUpTo m p.1 q.1 → BisimUpTo m p.2 q.2 →
      BisimUpTo m mP mQ → BisimUpTo m aP aQ →
      BisimUpTo (m + 1) aP aQ ∧ BisimUpTo (m + 1) mP mQ := by
    intro m hpq1 hpq2 hmPQ haPQ
    constructor
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hsp.1 hsq.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hsp.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hpr, rfl⟩
        · exact ⟨mQ, (hsq.2.2.1 _).mpr (Or.inl rfl), hmPQ⟩
        · exact ⟨Hyperset.atom uA, (hsq.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hpr
          exact ⟨q.1, (hsq.2.2.1 _).mpr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)), hpq1⟩
      · intro z₂ hz₂
        rcases (hsq.2.2.1 z₂).mp hz₂ with rfl | rfl | ⟨_, hqr, rfl⟩
        · exact ⟨mP, (hsp.2.2.1 _).mpr (Or.inl rfl), hmPQ⟩
        · exact ⟨Hyperset.atom uA, (hsp.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hqr
          exact ⟨p.1, (hsp.2.2.1 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hpq1⟩
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hsp.2.1 hsq.2.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hsp.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hpr, rfl⟩
        · exact ⟨aQ, (hsq.2.2.2 _).mpr (Or.inl rfl), haPQ⟩
        · exact ⟨Hyperset.atom uM, (hsq.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hpr
          exact ⟨q.2, (hsq.2.2.2 _).mpr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)), hpq2⟩
      · intro z₂ hz₂
        rcases (hsq.2.2.2 z₂).mp hz₂ with rfl | rfl | ⟨_, hqr, rfl⟩
        · exact ⟨aP, (hsp.2.2.2 _).mpr (Or.inl rfl), haPQ⟩
        · exact ⟨Hyperset.atom uM, (hsp.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hqr
          exact ⟨p.2, (hsp.2.2.2 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hpq2⟩
  induction k with
  | zero =>
    intro h1 h2
    exact hstep 0 h1 h2
      (bisimUpTo_zero_of_isSet hsp.2.1 hsq.2.1)
      (bisimUpTo_zero_of_isSet hsp.1 hsq.1)
  | succ j ih =>
    intro h1 h2
    have hprev := ih
      (bisimUpTo_mono (Nat.le_succ j) h1)
      (bisimUpTo_mono (Nat.le_succ j) h2)
    exact hstep (j + 1) h1 h2 hprev.2 hprev.1

-- L1168
theorem spiralIter_cauchy_pairwise {A : Type u} (uA uM : A)
    {p₀ q₀ : Hyperset.{u} A × Hyperset.{u} A}
    (hp₁ : Hyperset.IsSet p₀.1) (hp₂ : Hyperset.IsSet p₀.2)
    (hq₁ : Hyperset.IsSet q₀.1) (hq₂ : Hyperset.IsSet q₀.2) :
    ∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (spiralIter uA uM q₀ n).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (spiralIter uA uM q₀ n).2
  | 0 => ⟨bisimUpTo_zero_of_isSet hp₁ hq₁, bisimUpTo_zero_of_isSet hp₂ hq₂⟩
  | k + 1 =>
    let hsp := spiralIter_isSet uA uM p₀ hp₁ hp₂ k
    let hsq := spiralIter_isSet uA uM q₀ hq₁ hq₂ k
    let ih := spiralIter_cauchy_pairwise uA uM hp₁ hp₂ hq₁ hq₂ k
    indraSpiralStep_pairwise_contraction uA uM k hsp.1 hsp.2 hsq.1 hsq.2 ih.1 ih.2
```

### `Indra/Dynamics/SeveringWF.lean`
```lean
-- L56
def IsFeedbackArcSet {V : Type*} (R : V → V → Prop) (F : Set (V × V)) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun x y => R x y ∧ (x, y) ∉ F) v v

-- L60
def walkEdges {V : Type*} : List V → List (V × V)
  | a :: b :: rest => (a, b) :: walkEdges (b :: rest)
  | _ => []

-- L66
def IsClosedWalk {V : Type*} (R : V → V → Prop) (w : List V) : Prop :=
  ∃ v, 2 ≤ w.length ∧ w.head? = some v ∧ w.getLast? = some v ∧ w.IsChain R

-- L130
theorem isFeedbackArcSet_iff_hits_cycles {V : Type*} (R : V → V → Prop) (F : Set (V × V)) :
    IsFeedbackArcSet R F ↔ ∀ w, IsClosedWalk R w → ∃ e ∈ walkEdges w, e ∈ F := …

-- L195
theorem root_sever_isWF_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node)) :
    Hyperset.IsWF (Hyperset.mk (g.sever F)) ↔
      ¬ ∃ v, (g.sever F).Reachable v ∧ Relation.TransGen (g.sever F).MemStep v v := …

-- L243
theorem global_sever_isWF_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node)) :
    (∀ v : g.Node, Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v))) ↔
      IsFeedbackArcSet g.MemStep F := …

-- L286
theorem global_sever_pure_lands_in_zfSet (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node))
    (hpure : ∀ v : g.Node, g.label v = none)
    (hfas : IsFeedbackArcSet g.MemStep F) (v : g.Node) :
    Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) ∧
      Hyperset.IsPure (Hyperset.mk ((g.sever F).shift v)) := …

-- L297
theorem global_sever_pure_lands_in_zfSet_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node))
    (hpure : ∀ v : g.Node, g.label v = none) :
    (∀ v : g.Node,
      Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) ∧
        Hyperset.IsPure (Hyperset.mk ((g.sever F).shift v))) ↔
      IsFeedbackArcSet g.MemStep F := by
  constructor
  · intro hall
    exact (global_sever_isWF_iff g F).mp (fun v => (hall v).1)
  · intro hfas v
    exact global_sever_pure_lands_in_zfSet g F hpure hfas v

-- L317
abbrev SpiralNode (n : ℕ) : Type u :=
  ULift.{u} (Bool ⊕ (Bool × Fin (n + 1)))

-- L321
def spiralAtomA {n : ℕ} : SpiralNode.{u} n := ⟨Sum.inl false⟩

-- L324
def spiralAtomM {n : ℕ} : SpiralNode.{u} n := ⟨Sum.inl true⟩

-- L327
def spiralAgent {n : ℕ} (k : Fin (n + 1)) : SpiralNode.{u} n := ⟨Sum.inr (false, k)⟩

-- L330
def spiralMacro {n : ℕ} (k : Fin (n + 1)) : SpiralNode.{u} n := ⟨Sum.inr (true, k)⟩

-- L333
def spiralEdge {n : ℕ} : SpiralNode.{u} n → SpiralNode.{u} n → Prop
  | ⟨.inr (false, _)⟩, ⟨.inl false⟩ => True
  | ⟨.inr (false, k)⟩, ⟨.inr (true, k')⟩ => k = k'
  | ⟨.inr (false, k)⟩, ⟨.inr (false, k')⟩ => k'.val + 1 = k.val
  | ⟨.inr (true, _)⟩, ⟨.inl true⟩ => True
  | ⟨.inr (true, k)⟩, ⟨.inr (false, k')⟩ => k = k'
  | ⟨.inr (true, k)⟩, ⟨.inr (true, k')⟩ => k'.val + 1 = k.val
  | _, _ => False

-- L343
def spiralLabel (uA uM : A) {n : ℕ} : SpiralNode.{u} n → Option A
  | ⟨.inl false⟩ => some uA
  | ⟨.inl true⟩ => some uM
  | ⟨.inr _⟩ => none

-- L349
def spiralGraph (uA uM : A) (n : ℕ) : MarkedGraph.{u} A where
  Node := SpiralNode.{u} n
  edge := spiralEdge
  label := spiralLabel uA uM
  root := spiralAgent ⟨n, Nat.lt_succ_self n⟩

-- L538
theorem spiralGraph_decorates_indraSpiral (uA uM : A) (n : ℕ) (k : Fin (n + 1)) :
    Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent k)) =
      (Expansion.indraSpiral uA uM k.val).1 ∧
    Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro k)) =
      (Expansion.indraSpiral uA uM k.val).2 := …

-- L601
theorem spiralGraph_minFAS_lower (uA uM : A) (n : ℕ)
    (F : Finset (SpiralNode.{u} n × SpiralNode.{u} n)) (hcard : F.card ≤ n) :
    ∃ v : SpiralNode.{u} n,
      ¬ Hyperset.IsWF
        (Hyperset.mk
          (((spiralGraph uA uM n).sever (F : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift
            v)) := …

-- L656
def canonicalBackEdges (n : ℕ) : Finset (SpiralNode.{u} n × SpiralNode.{u} n) :=
  Finset.univ.image fun k : Fin (n + 1) => (spiralMacro k, spiralAgent k)

-- L659
theorem canonicalBackEdges_card (n : ℕ) :
    (canonicalBackEdges.{u} n).card = n + 1 := …

-- L669
def spiralRank {n : ℕ} : SpiralNode.{u} n → ℕ
  | ⟨.inl _⟩ => 0
  | ⟨.inr (true, k)⟩ => 2 * k.val + 1
  | ⟨.inr (false, k)⟩ => 2 * k.val + 2

-- L677
theorem spiralGraph_minFAS_upper (uA uM : A) (n : ℕ) (v : SpiralNode.{u} n) :
    Hyperset.IsWF
      (Hyperset.mk
        (((spiralGraph uA uM n).sever
          (canonicalBackEdges.{u} n : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift v)) := …

-- L747
def rootTwoEdges {n : ℕ} (hn : 1 ≤ n) : Finset (SpiralNode.{u} n × SpiralNode.{u} n) :=
  {(spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralMacro ⟨n, Nat.lt_succ_self n⟩),
   (spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralAgent ⟨n - 1, by omega⟩)}

-- L754
theorem spiralGraph_root_two_edge_contrast (uA uM : A) {n : ℕ} (hn : 1 ≤ n) :
    (rootTwoEdges.{u} hn).card = 2 ∧
    Hyperset.IsWF
      (Hyperset.mk ((spiralGraph uA uM n).sever
        (rootTwoEdges.{u} hn : Set (SpiralNode.{u} n × SpiralNode.{u} n)))) ∧
    ¬ Hyperset.IsWF
      (Hyperset.mk
        (((spiralGraph uA uM n).sever
          (rootTwoEdges.{u} hn : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift
          (spiralAgent ⟨0, Nat.zero_lt_succ n⟩))) := …
```

## §5. M4 — Barwise (1988) Three Views of Common Knowledge (Verbatim)

### `Indra/Epistemic/SituationFrame.lean`
```lean
-- L50
structure SitFrame (I W Sit : Type*) where
  /-- Nonemptiness of the agent set, ensuring `E X ⊆ X`. -/
  nonempty_agents : Nonempty I
  /-- Per-agent neighborhood knowledge operator. -/
  K : I → Set W → Set W
  /-- Monotonicity of each agent's knowledge operator. -/
  K_mono : ∀ i {X Y}, X ⊆ Y → K i X ⊆ K i Y
  /-- Necessity: every agent knows the tautology `Set.univ`. -/
  K_univ : ∀ i, K i Set.univ = Set.univ
  /-- Veridicality / Truth axiom (T). -/
  K_veridical : ∀ i X, K i X ⊆ X
  /-- Situation extension mapping each situation token to its holding set of worlds. -/
  ext : Sit → Set W

-- L69
def E (X : Set W) : Set W :=
  ⋂ i, F.K i X

-- L73
theorem mem_E {X : Set W} {w : W} : w ∈ F.E X ↔ ∀ i, w ∈ F.K i X := …

-- L77
theorem E_mono {X Y : Set W} (h : X ⊆ Y) : F.E X ⊆ F.E Y := …

-- L85
theorem E_univ : F.E Set.univ = Set.univ := …

-- L90
theorem E_subset (X : Set W) : F.E X ⊆ X := …

-- L96
theorem E_iterate_subset (P : Set W) : ∀ n : ℕ, (F.E)^[n] P ⊆ P := …

-- L103
def stepHom (P : Set W) : Set W →o Set W where
  toFun X := P ∩ F.E X
  monotone' _ _ h := Set.inter_subset_inter_right P (F.E_mono h)

-- L108
theorem stepHom_apply (P X : Set W) : F.stepHom P X = P ∩ F.E X := …

-- L111
def CK_iter (w : W) (P : Set W) : Prop :=
  w ∈ ⋂ n : ℕ, (F.E)^[n] P

-- L115
def CK_fix (w : W) (P : Set W) : Prop :=
  w ∈ (F.stepHom P).gfp

-- L119
def CK_shared (w : W) (P : Set W) : Prop :=
  ∃ s : Sit, w ∈ F.ext s ∧ F.ext s ⊆ P ∧ F.ext s ⊆ F.E (F.ext s)

-- L123
theorem iterate_stepHom_succ (P : Set W) :
    ∀ n : ℕ, (F.stepHom P)^[n + 1] Set.univ = (F.E)^[n] P := …

-- L133
theorem ck_iter_eq_sInf_iterate (P : Set W) :
    {w | F.CK_iter w P} = ⨅ n : ℕ, (F.stepHom P)^[n] Set.univ := …

-- L149
theorem ck_fix_eq_self (P : Set W) :
    {w | F.CK_fix w P} = P ∩ F.E {w | F.CK_fix w P} := …

-- L155
theorem ck_shared_implies_ck_fix (w : W) (P : Set W) (h : F.CK_shared w P) :
    F.CK_fix w P := …

-- L162
theorem ck_fix_implies_ck_iter (w : W) (P : Set W) (h : F.CK_fix w P) :
    F.CK_iter w P := …

-- L180
def IsS4Frame : Prop :=
  (∀ i X, F.K i X ⊆ F.K i (F.K i X)) ∧
    (∀ i X Y, F.K i (X ∩ Y) = F.K i X ∩ F.K i Y)

-- L185
def IsS5Frame : Prop :=
  F.IsS4Frame ∧ ∀ i X, (F.K i X)ᶜ ⊆ F.K i (F.K i X)ᶜ

-- L193
def s4KA (X : Set (Option ℕ)) : Set (Option ℕ) :=
  {w | match w with
    | none => none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X
    | some n => if n % 2 = 0 then some n ∈ X else some (n - 1) ∈ X ∧ some n ∈ X}

-- L199
def s4KB (X : Set (Option ℕ)) : Set (Option ℕ) :=
  {w | match w with
    | none => none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X
    | some 0 => some 0 ∈ X
    | some (n + 1) =>
      if (n + 1) % 2 = 1 then some (n + 1) ∈ X else some n ∈ X ∧ some (n + 1) ∈ X}

-- L297
def s4CounterFrame : SitFrame Bool (Option ℕ) PEmpty.{1} where
  nonempty_agents := ⟨false⟩
  K i := if i then s4KB else s4KA
  K_mono i := by
    cases i
    · exact @s4KA_mono
    · exact @s4KB_mono
  K_univ i := by
    cases i
    · exact s4KA_univ
    · exact s4KB_univ
  K_veridical i := by
    cases i
    · exact s4KA_veridical
    · exact s4KB_veridical
  ext := PEmpty.elim

-- L315
theorem s4CounterFrame_isS4 : s4CounterFrame.IsS4Frame := …

-- L399
def s4Prop : Set (Option ℕ) :=
  {w | w ≠ some 0}

-- L460
theorem s4CounterFrame_ck_iter_eq :
    {w | s4CounterFrame.CK_iter w s4Prop} = {none} := …

-- L483
theorem s4CounterFrame_ck_fix_eq :
    {w | s4CounterFrame.CK_fix w s4Prop} = ∅ := …

-- L508
theorem ck_fix_ssubset_ck_iter_S4 :
    s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop := …

-- L519
def s5OpaqueFrame : SitFrame Bool Bool Bool where
  nonempty_agents := ⟨false⟩
  K _ X := {w | X = Set.univ}
  K_mono _ _ _ h _ hw := Set.eq_univ_of_subset h hw
  K_univ _ := by ext w; simp
  K_veridical _ _ _ hw := hw ▸ Set.mem_univ _
  ext b := {b}

-- L528
theorem s5OpaqueFrame_isS5 : s5OpaqueFrame.IsS5Frame := …

-- L548
theorem ck_shared_ssubset_ck_fix_S5 :
    ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ := …

-- L567
def ofKripke {I W : Type*} [Nonempty I] (R : I → W → W → Prop)
    (hrefl : ∀ i w, R i w w) : SitFrame I W W where
  nonempty_agents := inferInstance
  K i X := {w | ∀ v, R i w v → v ∈ X}
  K_mono _ _ _ h _ hw v hrv := h (hw v hrv)
  K_univ _ := by ext w; simp
  K_veridical i X w hw := hw w (hrefl i w)
  ext w₀ := {v | Relation.ReflTransGen (fun x y => ∃ i, R i x y) w₀ v}

-- L607
theorem kripke_three_views_equiv {I W : Type*} [Nonempty I] (R : I → W → W → Prop)
    (hrefl : ∀ i w, R i w w) (w : W) (P : Set W) :
    ((ofKripke R hrefl).CK_iter w P ↔ (ofKripke R hrefl).CK_fix w P) ∧
      ((ofKripke R hrefl).CK_fix w P ↔ (ofKripke R hrefl).CK_shared w P) := …

-- L681
theorem finite_ck_iter_iff_ck_fix {I W Sit : Type*} [Finite W]
    (F : SitFrame I W Sit) (w : W) (P : Set W) :
    F.CK_iter w P ↔ F.CK_fix w P := …

-- L693
theorem finite_transparent_three_views_equiv {I W Sit : Type*} [Finite W]
    (F : SitFrame I W Sit)
    (hcomp : ∀ X : Set W, X ⊆ F.E X → ∃ s : Sit, F.ext s = X)
    (w : W) (P : Set W) :
    (F.CK_iter w P ↔ F.CK_fix w P) ∧ (F.CK_fix w P ↔ F.CK_shared w P) := …
```

### `Indra/Epistemic/BarwiseCommonKnowledge.lean`
```lean
-- L53
def aczelCommonEdge : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop
  | ⟨0⟩, ⟨1⟩ => True
  | ⟨0⟩, ⟨2⟩ => True
  | ⟨1⟩, ⟨0⟩ => True
  | ⟨2⟩, ⟨0⟩ => True
  | _, _ => False

-- L62
def aczelCommonSys (p a b : A) : FlatSystem.{u} A (ULift.{u} (Fin 3)) where
  edge := aczelCommonEdge
  Param := fun _ => PUnit.{u + 1}
  param
    | ⟨0⟩, _ => atom p
    | ⟨1⟩, _ => atom a
    | ⟨2⟩, _ => atom b

-- L71
noncomputable def aczelCommonSol (p a b : A) : ULift.{u} (Fin 3) → Hyperset.{u} A :=
  Classical.choose (solution_exists (aczelCommonSys p a b))

-- L79
noncomputable def aczelCommonSit (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨0⟩

-- L83
noncomputable def aczelCommonKnowA (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨1⟩

-- L87
noncomputable def aczelCommonKnowB (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨2⟩

-- L91
theorem isSet_aczelCommonSit (p a b : A) : IsSet (aczelCommonSit p a b) := …

-- L95
theorem aczelCommonKnowA_eq_pair (p a b : A) :
    aczelCommonKnowA p a b = pair (atom a) (aczelCommonSit p a b) := …

-- L112
theorem aczelCommonKnowB_eq_pair (p a b : A) :
    aczelCommonKnowB p a b = pair (atom b) (aczelCommonSit p a b) := …

-- L129
theorem mem_aczelCommonSit_iff (p a b : A) (z : Hyperset.{u} A) :
    Mem z (aczelCommonSit p a b) ↔
      z = atom p ∨
        z = pair (atom a) (aczelCommonSit p a b) ∨
        z = pair (atom b) (aczelCommonSit p a b) := …

-- L150
theorem aczelCommonSit_spec (p a b : A) :
    IsSet (aczelCommonSit p a b) ∧
      ∀ z : Hyperset.{u} A,
        Mem z (aczelCommonSit p a b) ↔
          z = atom p ∨
            z = pair (atom a) (aczelCommonSit p a b) ∨
            z = pair (atom b) (aczelCommonSit p a b) := …

-- L160
theorem aczelCommonSit_not_wf (p a b : A) : ¬ IsWF (aczelCommonSit p a b) := …

-- L172
def aczelTruncSit (p a b : A) : ℕ → Hyperset.{u} A
  | 0 => singleton (atom p)
  | n + 1 =>
    insert (atom p)
      (pair (pair (atom a) (aczelTruncSit p a b n)) (pair (atom b) (aczelTruncSit p a b n)))

-- L179
theorem isSet_aczelTruncSit (p a b : A) : ∀ n : ℕ, IsSet (aczelTruncSit p a b n) := …

-- L184
theorem mem_aczelTruncSit_zero_iff (p a b : A) (z : Hyperset.{u} A) :
    Mem z (aczelTruncSit p a b 0) ↔ z = atom p := …

-- L189
theorem mem_aczelTruncSit_succ_iff (p a b : A) (n : ℕ) (z : Hyperset.{u} A) :
    Mem z (aczelTruncSit p a b (n + 1)) ↔
      z = atom p ∨
        z = pair (atom a) (aczelTruncSit p a b n) ∨
        z = pair (atom b) (aczelTruncSit p a b n) := …

-- L207
theorem aczelTruncSit_isWF (p a b : A) : ∀ n : ℕ, IsWF (aczelTruncSit p a b n) := …

-- L220
def knowFormula (i : A) (φ : HMLFormula A) : HMLFormula A :=
  .diamond (.and (.diamond (.atom i)) (.diamond φ))

-- L224
theorem knowFormula_sat_iff (i : A) (φ : HMLFormula A) (x : Hyperset.{u} A) :
    (knowFormula i φ).sat x ↔
      ∃ y, Mem y x ∧ Mem (atom i) y ∧ ∃ z, Mem z y ∧ φ.sat z := …

-- L237
def iterKnowFormula (p a b : A) : ℕ → HMLFormula A
  | 0 => .diamond (.atom p)
  | k + 1 =>
    .and (.diamond (.atom p))
      (.and (knowFormula a (iterKnowFormula p a b k)) (knowFormula b (iterKnowFormula p a b k)))

-- L255
theorem aczelCommon_sat_all (p a b : A) :
    ∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b) := …

-- L274
theorem aczelTrunc_sat_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n := …

-- L333
theorem aczelCommon_ne_trunc (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (n : ℕ) :
    aczelCommonSit p a b ≠ aczelTruncSit p a b n := …

-- L344
def aczelAgentTag (a b : A) : Bool → A
  | false => a
  | true => b

-- L349
def aczelFactProp (p : A) : Set (Hyperset.{u} A) :=
  {s | Mem (atom p) s}

-- L356
def aczelRel (a b : A) (i : Bool) (s t : Hyperset.{u} A) : Prop :=
  t = s ∨
    (∃ k, Mem k s ∧ Mem (atom (aczelAgentTag a b i)) k ∧ Mem t k ∧ IsSet t) ∨
    (¬ (∃ k, Mem k s ∧ Mem (atom (aczelAgentTag a b i)) k) ∧ t = empty)

-- L362
theorem aczelRel_refl (a b : A) (i : Bool) (s : Hyperset.{u} A) :
    aczelRel a b i s s :=
  Or.inl rfl

-- L367
def aczelSitFrame (a b : A) : SitFrame Bool (Hyperset.{u} A) (Hyperset.{u} A) :=
  ofKripke (aczelRel a b) (aczelRel_refl a b)

-- L396
theorem aczelRel_common_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (i : Bool) (t : Hyperset.{u} A) :
    aczelRel a b i (aczelCommonSit p a b) t ↔ t = aczelCommonSit p a b := …

-- L422
theorem aczelRel_trunc_zero (p a b : A) (i : Bool) :
    aczelRel a b i (aczelTruncSit p a b 0) empty := …

-- L431
theorem aczelRel_trunc_succ_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (n : ℕ) (i : Bool) (t : Hyperset.{u} A) :
    aczelRel a b i (aczelTruncSit p a b (n + 1)) t ↔
      t = aczelTruncSit p a b (n + 1) ∨ t = aczelTruncSit p a b n := …

-- L466
theorem aczelCommonSit_all_three_views (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (aczelSitFrame a b).CK_shared (aczelCommonSit p a b) (aczelFactProp p) ∧
      (aczelSitFrame a b).CK_fix (aczelCommonSit p a b) (aczelFactProp p) ∧
      (aczelSitFrame a b).CK_iter (aczelCommonSit p a b) (aczelFactProp p) := by
  let F := aczelSitFrame a b
  have hshared : F.CK_shared (aczelCommonSit p a b) (aczelFactProp p) := by
    refine ⟨aczelCommonSit p a b, Relation.ReflTransGen.refl, ?_, ?_⟩
    · intro t ht
      have hteq : t = aczelCommonSit p a b := by
        induction ht with
        | refl => rfl
        | tail _ hstep ih =>
          obtain ⟨i, hri⟩ := hstep
          rw [ih] at hri
          exact (aczelRel_common_iff p a b hpa hpb hab i _).mp hri
      rw [hteq]
      exact (mem_aczelCommonSit_iff p a b _).mpr (Or.inl rfl)
    · intro t ht
      rw [F.mem_E]
      intro i u hru
      exact Relation.ReflTransGen.tail ht ⟨i, hru⟩
  have hfix : F.CK_fix (aczelCommonSit p a b) (aczelFactProp p) :=
    F.ck_shared_implies_ck_fix _ _ hshared
  have hiter : F.CK_iter (aczelCommonSit p a b) (aczelFactProp p) :=
    F.ck_fix_implies_ck_iter _ _ hfix
  exact ⟨hshared, hfix, hiter⟩

-- L495
theorem aczelTruncSit_iter_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ∀ k n : ℕ, aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) ↔ k ≤ n := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [Function.iterate_zero_apply, aczelFactProp, Set.mem_ofPred_eq, Nat.zero_le, iff_true]
    cases n with
    | zero => exact (mem_aczelTruncSit_zero_iff p a b _).mpr rfl
    | succ m => exact (mem_aczelTruncSit_succ_iff p a b m _).mpr (Or.inl rfl)
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', SitFrame.mem_E]
    cases n with
    | zero =>
      constructor
      · intro h
        have hemp : empty ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) :=
          h false empty (aczelRel_trunc_zero p a b false)
        have hmem : Mem (atom p) empty :=
          (aczelSitFrame a b).E_iterate_subset (aczelFactProp p) k hemp
        exact absurd hmem (not_mem_empty _)
      · intro hk
        omega
    | succ m =>
      constructor
      · intro h
        have hm : aczelTruncSit p a b m ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) :=
          h false (aczelTruncSit p a b m)
            ((aczelRel_trunc_succ_iff p a b hpa hpb hab m false _).mpr (Or.inr rfl))
        exact Nat.succ_le_succ ((ih m).mp hm)
      · intro hk i t hrt
        rcases (aczelRel_trunc_succ_iff p a b hpa hpb hab m i t).mp hrt with rfl | rfl
        · exact (ih (m + 1)).mpr (by omega)
        · exact (ih m).mpr (by omega)

-- L533
theorem aczelTruncSit_no_common_knowledge (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (n : ℕ) :
    ¬ (aczelSitFrame a b).CK_iter (aczelTruncSit p a b n) (aczelFactProp p) ∧
      ¬ (aczelSitFrame a b).CK_fix (aczelTruncSit p a b n) (aczelFactProp p) ∧
      ¬ (aczelSitFrame a b).CK_shared (aczelTruncSit p a b n) (aczelFactProp p) := by
  let F := aczelSitFrame a b
  have hnot_iter : ¬ F.CK_iter (aczelTruncSit p a b n) (aczelFactProp p) := by
    intro h
    have hmem : aczelTruncSit p a b n ∈ (F.E)^[n + 1] (aczelFactProp p) :=
      Set.mem_iInter.mp h (n + 1)
    have hle : n + 1 ≤ n := (aczelTruncSit_iter_iff p a b hpa hpb hab (n + 1) n).mp hmem
    exact Nat.not_succ_le_self n hle
  have hnot_fix : ¬ F.CK_fix (aczelTruncSit p a b n) (aczelFactProp p) :=
    fun h => hnot_iter (F.ck_fix_implies_ck_iter _ _ h)
  have hnot_shared : ¬ F.CK_shared (aczelTruncSit p a b n) (aczelFactProp p) :=
    fun h => hnot_fix (F.ck_shared_implies_ck_fix _ _ h)
  exact ⟨hnot_iter, hnot_fix, hnot_shared⟩

-- L554
theorem aczelSitFrame_hml_semantic_bridge (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b) ↔
        aczelCommonSit p a b ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) ∧
      (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔
        aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) := by
  refine ⟨fun k => ?_, fun n k => ?_⟩
  · exact ⟨fun _ => Set.mem_iInter.mp (aczelCommonSit_all_three_views p a b hpa hpb hab).2.2 k,
      fun _ => aczelCommon_sat_all p a b k⟩
  · rw [aczelTrunc_sat_iff p a b hpa hpb hab n k,
      aczelTruncSit_iter_iff p a b hpa hpb hab k n]

-- L575
theorem barwise_three_views_summary {p a b : A} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (s4CounterFrame.IsS4Frame ∧
        s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop) ∧
      (s5OpaqueFrame.IsS5Frame ∧
        ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ) ∧
      (¬ IsWF (aczelCommonSit p a b) ∧
        (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n) ∧
        (∀ n : ℕ, IsWF (aczelTruncSit p a b n)) ∧
        (∀ n : ℕ, aczelCommonSit p a b ≠ aczelTruncSit p a b n)) := …

-- L597
theorem barwise_three_views_bridged_summary {p a b : A}
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ((s4CounterFrame.IsS4Frame ∧
        s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop) ∧
      (s5OpaqueFrame.IsS5Frame ∧
        ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ) ∧
      (¬ IsWF (aczelCommonSit p a b) ∧
        (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n) ∧
        (∀ n : ℕ, IsWF (aczelTruncSit p a b n)) ∧
        (∀ n : ℕ, aczelCommonSit p a b ≠ aczelTruncSit p a b n))) ∧
      ((aczelSitFrame a b).CK_shared (aczelCommonSit p a b) (aczelFactProp p) ∧
        (aczelSitFrame a b).CK_fix (aczelCommonSit p a b) (aczelFactProp p) ∧
        (aczelSitFrame a b).CK_iter (aczelCommonSit p a b) (aczelFactProp p)) ∧
      (∀ k n : ℕ,
        aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) ↔ k ≤ n) ∧
      (∀ n : ℕ,
        ¬ (aczelSitFrame a b).CK_iter (aczelTruncSit p a b n) (aczelFactProp p) ∧
        ¬ (aczelSitFrame a b).CK_fix (aczelTruncSit p a b n) (aczelFactProp p) ∧
        ¬ (aczelSitFrame a b).CK_shared (aczelTruncSit p a b n) (aczelFactProp p)) ∧
      ((∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b) ↔
          aczelCommonSit p a b ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔
          aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p))) := …
```

## §6. M5 — Root Export (`Indra.lean`) & Complete `128/128` `#print axioms` Ledger

### `Indra.lean`
```lean
/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Graph
public import Indra.Hyperset.Bisim
public import Indra.Hyperset.SolutionLemma
public import Indra.Hyperset.ZFAU
public import Indra.Hyperset.WFEmbed
public import Indra.Mirror.CollapseDichotomy
public import Indra.Mirror.ZFCMinusModel
public import Indra.Mirror.RiegerBernays
public import Indra.Expansion.HilbertCollapse
public import Indra.Expansion.ModalLogic
public import Indra.Expansion.Fumigation
public import Indra.Dynamics.LawvereRosen
public import Indra.Dynamics.PhaseGapOptic
public import Indra.Dynamics.SeveringWF
public import Indra.Epistemic.SituationFrame
public import Indra.Epistemic.BarwiseCommonKnowledge

/-!
# Project INDRA (`v0.1.0`)

Public library root importing all verified `M0`–`M4` modules:
- `M0` (`Indra.Hyperset.*`): Universe-polymorphic marked Aczel hypersets (`ZFAU`),
  coinduction, Aczel's flat `SolutionLemma`, unique decoration (`AFA`), and the
  order/membership isomorphism `PureWFPart.{u} A ≃∈ ZFSet.{u}`.
- `M1` (`Indra.Mirror.*`): Reachable-subgraph collapse dichotomy (`Ω`, `Ω_{u₀}`,
  distinct-atom mutual nets), uniform `ZFCMinusModel` (`ZFC \ {Foundation}`), and
  the 3-universe Foundation / AFA / Rieger-Bernays proper-class Quine-atom separation triad.
- `M2` (`Indra.Expansion.*`): Graph-covering Hilbert-hotel nullification (copy-product,
  acyclic Hilbert shift, unraveling tree), Hennessy-Milner modal logic, and the
  counter-free 2-atom mutual-inclusion spiral with exact modal depth.
- `M3` (`Indra.Dynamics.*`): Lawvere fixed-point theorem, faithful Rosen `(M, R)` closure
  obstructions and restricted witness, `PutGetLens` zero-phase-gap obstruction vs half-beat
  `FinDepthState` resonance spiral (contrasted with the saturated `ω`-attractor), and
  feedback-arc-set severing characterizations (`minFAS = n + 1` + 2-edge root contrast).
- `M4` (`Indra.Epistemic.*`): Barwise (1988) three views of common knowledge — full 2-agent
  S4 topological and S5 opaque-situation 3-way strict separations, non-circular Kripke and
  finite transparent 3-way equivalences, and the Aczel circular hyperset situation bridge.

Note: `Indra.Audit` is intentionally excluded from the public root so downstream consumers
are not polluted by `#print axioms` output.
-/
```

### Complete `#print axioms` Output (`lake env lean Indra/Audit.lean` — 128/128 Whitelisted)

- **`NONE (0 axioms)` (6)**: `Indra.Mirror.not_satisfiesAFA_of_two_quineAtoms`, `Indra.Dynamics.lawvere_fixed_point`, `Indra.Dynamics.lawvere_self_closure_obstruction`, `Indra.Dynamics.passive_container_stagnation`, `Indra.Dynamics.lens_zero_phase_gap_impossible`, `Indra.Dynamics.halfBeatOrbit_strict_step`
- **`[propext]` (6)**: `Indra.Hyperset.not_mem_atom`, `Indra.Mirror.isKPair_inj`, `Indra.Dynamics.bisimUpTo_zero_of_isSet`, `Indra.Dynamics.hImageFinite_of_mem`, `Indra.Dynamics.finDepthState_atoms_ne`, `Indra.Epistemic.aczelRel_refl`
- **`[Quot.sound]` (3)**: `Indra.Expansion.covering_nullification`, `Indra.Expansion.copyProduct_nullification`, `Indra.Expansion.acyclicHilbertShift_nullification`
- **`[propext, Quot.sound]` (22)**: `Indra.Hyperset.bisim_eq`, `Indra.Hyperset.ext_set`, `Indra.Hyperset.isSet_or_exists_atom`, `Indra.Hyperset.solution_unique`, `Indra.Hyperset.afa_unique_decoration`, `Indra.Hyperset.afa_pure_unique_decoration`, `Indra.Hyperset.mem_sUnion_iff`, `Indra.Hyperset.mem_sep_iff`, `Indra.Hyperset.eq_quineAtom_iff`, `Indra.Hyperset.collapse_to_quineAtom`, `Indra.Hyperset.eq_uniformQuine_iff`, `Indra.Hyperset.collapse_uniform_atom`, `Indra.Mirror.hyperset_afa`, `Indra.Mirror.hyperset_unique_quineAtom`, `Indra.Expansion.unravelingTree_nullification`, `Indra.Expansion.HMLFormula.satGraph_iff_sat`, `Indra.Expansion.HMLFormula.satGraph_bisim_invariant`, `Indra.Dynamics.bisimUpTo_refl`, `Indra.Dynamics.bisimUpTo_mono`, `Indra.Dynamics.bisimUpTo_symm`, `Indra.Dynamics.bisimUpTo_trans`, `Indra.Dynamics.bisimUpTo_hml_agree`
- **`[propext, Classical.choice, Quot.sound]` (91)**: `Indra.Hyperset.solution_exists`, `Indra.Hyperset.solution_exists_unique`, `Indra.Hyperset.mem_pair_iff`, `Indra.Hyperset.mem_powerset_iff`, `Indra.Hyperset.omega_inductive`, `Indra.Hyperset.mem_repl_iff`, `Indra.Hyperset.kpair_inj`, `Indra.Hyperset.choice_transversal`, `Indra.Hyperset.choice_function`, `Indra.Hyperset.small_mem`, `Indra.Hyperset.pureWFPartEquivZFSet`, `Indra.Hyperset.pureWFPartEquivZFSet_mem_iff`, `Indra.Hyperset.wfPartPEmptyEquivZFSet`, `Indra.Hyperset.wfPartPEmptyEquivZFSet_mem_iff`, `Indra.Hyperset.isWF_iff_no_descending_chain`, `Indra.Hyperset.distinct_atom_mutual_net`, `Indra.Hyperset.two_atom_mutual_witness`, `Indra.Mirror.zfSet_zfcMinus`, `Indra.Mirror.zfSet_foundation`, `Indra.Mirror.zfSet_no_quineAtom`, `Indra.Mirror.hyperset_zfcMinus`, `Indra.Mirror.hyperset_not_foundation`, `Indra.Mirror.rbMem_zfcMinus`, `Indra.Mirror.rbMem_quineAtom_S`, `Indra.Mirror.rbMem_properClass_quineAtoms`, `Indra.Mirror.rbMem_not_foundation`, `Indra.Mirror.rbMem_not_afa`, `Indra.Mirror.foundation_afa_nonafa_triad`, `Indra.Expansion.hilbertShift_acyclic`, `Indra.Expansion.unravelingTree_acyclic`, `Indra.Expansion.indraSpiral_mutual_mem`, `Indra.Expansion.indraSpiral_not_wf`, `Indra.Expansion.indraSpiral_collapse_of_eq`, `Indra.Expansion.indraSpiral_modalDepth_iff`, `Indra.Expansion.indraSpiral_macro_modalDepth_iff`, `Indra.Expansion.indraSpiral_all_distinct`, `Indra.Dynamics.rosen_eval_not_injective`, `Indra.Dynamics.rosen_finite_card_obstruction`, `Indra.Dynamics.rosen_restricted_closure_exists`, `Indra.Dynamics.saturated_fixed_point_exists`, `Indra.Dynamics.hImageFinite_atom`, `Indra.Dynamics.bisimUpTo_eq_of_hImageFinite`, `Indra.Dynamics.hImageFinite_saturatedPair`, `Indra.Dynamics.hImageFinite_indraSpiralStep`, `Indra.Dynamics.hImageFinite_indraSpiral`, `Indra.Dynamics.saturated_fixed_point_unique`, `Indra.Dynamics.indraSpiralStep_contraction`, `Indra.Dynamics.indraSpiralStep_pairwise_contraction`, `Indra.Dynamics.spiralIter_cauchy_pairwise`, `Indra.Dynamics.saturated_global_attractor`, `Indra.Dynamics.finDepthStep_no_fix`, `Indra.Dynamics.halfBeatOrbit_spiral_eq`, `Indra.Dynamics.halfBeatOrbit_no_cycle`, `Indra.Dynamics.isFeedbackArcSet_iff_hits_cycles`, `Indra.Dynamics.root_sever_isWF_iff`, `Indra.Dynamics.global_sever_isWF_iff`, `Indra.Dynamics.global_sever_pure_lands_in_zfSet`, `Indra.Dynamics.global_sever_pure_lands_in_zfSet_iff`, `Indra.Dynamics.spiralGraph_decorates_indraSpiral`, `Indra.Dynamics.spiralGraph_minFAS_lower`, `Indra.Dynamics.canonicalBackEdges_card`, `Indra.Dynamics.spiralGraph_minFAS_upper`, `Indra.Dynamics.spiralGraph_root_two_edge_contrast`, `Indra.Epistemic.SitFrame.ck_iter_eq_sInf_iterate`, `Indra.Epistemic.SitFrame.ck_fix_eq_self`, `Indra.Epistemic.SitFrame.ck_shared_implies_ck_fix`, `Indra.Epistemic.SitFrame.ck_fix_implies_ck_iter`, `Indra.Epistemic.s4CounterFrame_isS4`, `Indra.Epistemic.s4CounterFrame_ck_iter_eq`, `Indra.Epistemic.s4CounterFrame_ck_fix_eq`, `Indra.Epistemic.ck_fix_ssubset_ck_iter_S4`, `Indra.Epistemic.s5OpaqueFrame_isS5`, `Indra.Epistemic.ck_shared_ssubset_ck_fix_S5`, `Indra.Epistemic.kripke_three_views_equiv`, `Indra.Epistemic.finite_ck_iter_iff_ck_fix`, `Indra.Epistemic.finite_transparent_three_views_equiv`, `Indra.Epistemic.aczelCommonSit_spec`, `Indra.Epistemic.aczelCommonSit_not_wf`, `Indra.Epistemic.aczelTruncSit_isWF`, `Indra.Epistemic.aczelCommon_sat_all`, `Indra.Epistemic.aczelTrunc_sat_iff`, `Indra.Epistemic.aczelCommon_ne_trunc`, `Indra.Epistemic.aczelRel_common_iff`, `Indra.Epistemic.aczelRel_trunc_zero`, `Indra.Epistemic.aczelRel_trunc_succ_iff`, `Indra.Epistemic.aczelCommonSit_all_three_views`, `Indra.Epistemic.aczelTruncSit_iter_iff`, `Indra.Epistemic.aczelTruncSit_no_common_knowledge`, `Indra.Epistemic.aczelSitFrame_hml_semantic_bridge`, `Indra.Epistemic.barwise_three_views_summary`, `Indra.Epistemic.barwise_three_views_bridged_summary`
