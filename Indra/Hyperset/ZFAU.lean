/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.SolutionLemma

/-!
# ZFAU Set-Theoretic Operations, Infinity, Replacement, and Choice

This module establishes the axioms of Zermelo–Fraenkel set theory with urelements and Choice
(minus Foundation) on `Indra.Hyperset.{u} A`:

- Constructive graph-level operations (`empty`, `pair`, `singleton`, `sUnion`, `insert`, `sep`,
  `powerset`, `omega`) built strictly over `MarkedGraph.MemStep` so that urelement vertices never
  leak outgoing edges.
- Higher-order Replacement (`repl`) using Aczel's `solution_exists` and `Quotient.out`.
- Kuratowski ordered pairs (`kpair`) with injectivity proved solely from pairing and membership
  (without Foundation).
- Zermelo pairwise-disjoint transversal Choice (`choice_transversal`) and internal Kuratowski
  choice functions (`choice_function`).
-/

@[expose] public section

namespace Indra

universe u

namespace Hyperset

variable {A : Type u}

/-! ### Empty Set -/

/-- The empty set hyperset. -/
def empty : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => False, fun _ => none, PUnit.unit⟩

/-- `empty` is a set (not an urelement). -/
theorem isSet_empty : IsSet (empty : Hyperset.{u} A) := rfl

/-- No hyperset is a member of `empty`. -/
theorem not_mem_empty (z : Hyperset.{u} A) : ¬ Mem z empty := by
  intro h
  rcases mem_mk_iff.mp h with ⟨_, ⟨_, hf⟩, _⟩
  exact hf

/-! ### Pairing and Singletons -/

/-- Underlying marked graph representing the unordered pair `{mk g₁, mk g₂}`. -/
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

private theorem bisim_pairGraph_inl (g₁ g₂ : MarkedGraph.{u} A) (v : g₁.Node) :
    MarkedGraph.Bisim ((pairGraph g₁ g₂).shift (.inr (.inl v))) (g₁.shift v) := by
  refine ⟨fun u w => u = .inr (.inl w), ⟨?_, ?_, ?_⟩, rfl⟩
  · intro u w h; subst h; rfl
  · rintro u w u' h ⟨hl, he⟩
    subst h
    cases u' with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl v' => exact ⟨v', ⟨hl, he⟩, rfl⟩
      | inr _ => cases he
  · rintro u w w' h ⟨hl, he⟩
    subst h
    exact ⟨.inr (.inl w'), ⟨hl, he⟩, rfl⟩

private theorem bisim_pairGraph_inr (g₁ g₂ : MarkedGraph.{u} A) (w : g₂.Node) :
    MarkedGraph.Bisim ((pairGraph g₁ g₂).shift (.inr (.inr w))) (g₂.shift w) := by
  refine ⟨fun u v => u = .inr (.inr v), ⟨?_, ?_, ?_⟩, rfl⟩
  · intro u v h; subst h; rfl
  · rintro u v u' h ⟨hl, he⟩
    subst h
    cases u' with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl _ => cases he
      | inr w' => exact ⟨w', ⟨hl, he⟩, rfl⟩
  · rintro u v v' h ⟨hl, he⟩
    subst h
    exact ⟨.inr (.inr v'), ⟨hl, he⟩, rfl⟩

private theorem mem_pairGraph_iff (g₁ g₂ : MarkedGraph.{u} A) (z : Hyperset.{u} A) :
    Mem z (mk (pairGraph g₁ g₂)) ↔ z = mk g₁ ∨ z = mk g₂ := by
  rw [mem_mk_iff]
  constructor
  · rintro ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl v =>
        dsimp only [pairGraph] at he
        subst he
        exact Or.inl (Quotient.sound (bisim_pairGraph_inl g₁ g₂ g₁.root))
      | inr w =>
        dsimp only [pairGraph] at he
        subst he
        exact Or.inr (Quotient.sound (bisim_pairGraph_inr g₁ g₂ g₂.root))
  · rintro (rfl | rfl)
    · exact ⟨.inr (.inl g₁.root), ⟨rfl, rfl⟩,
        (Quotient.sound (bisim_pairGraph_inl g₁ g₂ g₁.root)).symm⟩
    · exact ⟨.inr (.inr g₂.root), ⟨rfl, rfl⟩,
        (Quotient.sound (bisim_pairGraph_inr g₁ g₂ g₂.root)).symm⟩

/-- The unordered pair `{x, y}` of two hypersets. -/
def pair (x y : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn₂ x y (fun g₁ g₂ => mk (pairGraph g₁ g₂)) (by
    intro g₁ g₂ g₁' g₂' h₁ h₂
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_pairGraph_iff, mem_pairGraph_iff,
      show mk g₁ = mk g₁' from Quotient.sound h₁,
      show mk g₂ = mk g₂' from Quotient.sound h₂])

/-- `pair x y` is always a set. -/
theorem isSet_pair (x y : Hyperset.{u} A) : IsSet (pair x y) := by
  refine Quotient.inductionOn₂ x y fun _ _ => rfl

/-- Membership characterization for unordered pairs. -/
theorem mem_pair_iff (z x y : Hyperset.{u} A) : Mem z (pair x y) ↔ z = x ∨ z = y := by
  refine Quotient.inductionOn₂ x y fun g₁ g₂ => mem_pairGraph_iff g₁ g₂ z

/-- The singleton `{x}` of a hyperset. -/
def singleton (x : Hyperset.{u} A) : Hyperset.{u} A :=
  pair x x

/-- `singleton x` is always a set. -/
theorem isSet_singleton (x : Hyperset.{u} A) : IsSet (singleton x) :=
  isSet_pair x x

/-- Membership characterization for singletons. -/
theorem mem_singleton_iff (z x : Hyperset.{u} A) : Mem z (singleton x) ↔ z = x := by
  rw [singleton, mem_pair_iff, or_self]

/-! ### Union and Insertion -/

/-- Underlying marked graph representing the union `⋃₀ (mk g)`. -/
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

private theorem bisim_sUnionGraph_some (g : MarkedGraph.{u} A) (v : g.Node) :
    MarkedGraph.Bisim ((sUnionGraph g).shift (some v)) (g.shift v) := by
  refine ⟨fun u w => u = some w, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro u w h; subst h; rfl
  · rintro u w u' h ⟨hl, he⟩
    subst h
    cases u' with
    | none => cases he
    | some w' => exact ⟨w', ⟨hl, he⟩, rfl⟩
  · rintro u w w' h ⟨hl, he⟩
    subst h
    exact ⟨some w', ⟨hl, he⟩, rfl⟩

private theorem mem_sUnionGraph_iff (g : MarkedGraph.{u} A) (z : Hyperset.{u} A) :
    Mem z (mk (sUnionGraph g)) ↔ ∃ y, Mem y (mk g) ∧ Mem z y := by
  rw [mem_mk_iff]
  constructor
  · rintro ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | none => cases he
    | some w =>
      rcases he with ⟨y, hrooty, hyw⟩
      refine ⟨mk (g.shift y), mem_mk_iff.mpr ⟨y, hrooty, rfl⟩, ?_⟩
      rw [show mk ((sUnionGraph g).shift (some w)) = mk (g.shift w) from
        Quotient.sound (bisim_sUnionGraph_some g w)]
      exact mem_of_memStep hyw
  · rintro ⟨y, hy, hzy⟩
    rcases mem_mk_iff.mp hy with ⟨yv, hrooty, rfl⟩
    rcases mem_mk_iff.mp hzy with ⟨w, hyw, rfl⟩
    exact ⟨some w, ⟨rfl, ⟨yv, hrooty, hyw⟩⟩,
      (Quotient.sound (bisim_sUnionGraph_some g w)).symm⟩

/-- The union `⋃₀ x` of all members of `x`. When `x` is an urelement, `sUnion x = empty`. -/
def sUnion (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (sUnionGraph g)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_sUnionGraph_iff, mem_sUnionGraph_iff, show mk g₁ = mk g₂ from Quotient.sound h])

/-- `sUnion x` is always a set. -/
theorem isSet_sUnion (x : Hyperset.{u} A) : IsSet (sUnion x) := by
  refine Quotient.inductionOn x fun _ => rfl

/-- Membership characterization for `sUnion`. -/
theorem mem_sUnion_iff (z x : Hyperset.{u} A) :
    Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y := by
  refine Quotient.inductionOn x fun g => mem_sUnionGraph_iff g z

/-- Insert `a` into `x`. Defined unconditionally via `sUnion (pair (singleton a) x)`, so that
`IsSet (insert a x)` and `Mem z (insert a x) ↔ z = a ∨ Mem z x` hold even when `x` is an atom. -/
def insert (a x : Hyperset.{u} A) : Hyperset.{u} A :=
  sUnion (pair (singleton a) x)

/-- `insert a x` is always a set. -/
theorem isSet_insert (a x : Hyperset.{u} A) : IsSet (insert a x) :=
  isSet_sUnion _

/-- Membership characterization for `insert` (valid for all `x`, including urelements). -/
theorem mem_insert_iff (z a x : Hyperset.{u} A) :
    Mem z (insert a x) ↔ z = a ∨ Mem z x := by
  rw [insert, mem_sUnion_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (mem_pair_iff y (singleton a) x).mp hy with rfl | rfl
    · exact Or.inl ((mem_singleton_iff z a).mp hzy)
    · exact Or.inr hzy
  · rintro (rfl | hzx)
    · exact ⟨singleton z, (mem_pair_iff _ _ _).mpr (Or.inl rfl),
        (mem_singleton_iff z z).mpr rfl⟩
    · exact ⟨x, (mem_pair_iff _ _ _).mpr (Or.inr rfl), hzx⟩

/-! ### Separation -/

/-- Underlying marked graph representing `{z ∈ mk g | P z}`. -/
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

private theorem bisim_sepGraph_some (g : MarkedGraph.{u} A) (P : Hyperset.{u} A → Prop)
    (v : g.Node) :
    MarkedGraph.Bisim ((sepGraph g P).shift (some v)) (g.shift v) := by
  refine ⟨fun u w => u = some w, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro u w h; subst h; rfl
  · rintro u w u' h ⟨hl, he⟩
    subst h
    cases u' with
    | none => cases he
    | some w' => exact ⟨w', ⟨hl, he⟩, rfl⟩
  · rintro u w w' h ⟨hl, he⟩
    subst h
    exact ⟨some w', ⟨hl, he⟩, rfl⟩

private theorem mem_sepGraph_iff (g : MarkedGraph.{u} A) (P : Hyperset.{u} A → Prop)
    (z : Hyperset.{u} A) :
    Mem z (mk (sepGraph g P)) ↔ Mem z (mk g) ∧ P z := by
  rw [mem_mk_iff]
  constructor
  · rintro ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | none => cases he
    | some w =>
      rcases he with ⟨hw, hp⟩
      rw [show mk ((sepGraph g P).shift (some w)) = mk (g.shift w) from
        Quotient.sound (bisim_sepGraph_some g P w)]
      exact ⟨mem_mk_iff.mpr ⟨w, hw, rfl⟩, hp⟩
  · rintro ⟨hz, hp⟩
    rcases mem_mk_iff.mp hz with ⟨w, hw, rfl⟩
    exact ⟨some w, ⟨rfl, ⟨hw, hp⟩⟩,
      (Quotient.sound (bisim_sepGraph_some g P w)).symm⟩

/-- Separation `{z ∈ x | P z}` for an arbitrary predicate `P : Hyperset.{u} A → Prop`. -/
def sep (x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (sepGraph g P)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun z => ?_)
    rw [mem_sepGraph_iff, mem_sepGraph_iff, show mk g₁ = mk g₂ from Quotient.sound h])

/-- `sep x P` is always a set. -/
theorem isSet_sep (x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) : IsSet (sep x P) := by
  refine Quotient.inductionOn x fun _ => rfl

/-- Membership characterization for Separation. -/
theorem mem_sep_iff (z x : Hyperset.{u} A) (P : Hyperset.{u} A → Prop) :
    Mem z (sep x P) ↔ Mem z x ∧ P z := by
  refine Quotient.inductionOn x fun g => mem_sepGraph_iff g P z

/-! ### Power Set -/

/-- Underlying marked graph representing the power set `𝒫(mk g)`. -/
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

private theorem bisim_powersetGraph_inr (g : MarkedGraph.{u} A) (v : g.Node) :
    MarkedGraph.Bisim ((powersetGraph g).shift (.inr (.inr v))) (g.shift v) := by
  refine ⟨fun u w => u = .inr (.inr w), ⟨?_, ?_, ?_⟩, rfl⟩
  · intro u w h; subst h; rfl
  · rintro u w u' h ⟨hl, he⟩
    subst h
    cases u' with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl _ => cases he
      | inr w' => exact ⟨w', ⟨hl, he⟩, rfl⟩
  · rintro u w w' h ⟨hl, he⟩
    subst h
    exact ⟨.inr (.inr w'), ⟨hl, he⟩, rfl⟩

private theorem mem_powersetGraph_subset_iff (g : MarkedGraph.{u} A)
    (S : Set {w : g.Node // g.MemStep g.root w}) (z : Hyperset.{u} A) :
    Mem z (mk ((powersetGraph g).shift (.inr (.inl S)))) ↔
      ∃ (v : g.Node) (h : g.MemStep g.root v), ⟨v, h⟩ ∈ S ∧ z = mk (g.shift v) := by
  rw [mem_mk_iff]
  constructor
  · rintro ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl _ => cases he
      | inr v =>
        rcases he with ⟨h, hmem⟩
        exact ⟨v, h, hmem, Quotient.sound (bisim_powersetGraph_inr g v)⟩
  · rintro ⟨v, h, hmem, rfl⟩
    exact ⟨.inr (.inr v), ⟨rfl, ⟨h, hmem⟩⟩,
      (Quotient.sound (bisim_powersetGraph_inr g v)).symm⟩

private theorem mem_powersetGraph_iff (g : MarkedGraph.{u} A) (y : Hyperset.{u} A) :
    Mem y (mk (powersetGraph g)) ↔ Subset y (mk g) := by
  constructor
  · intro hy
    rcases mem_mk_iff.mp hy with ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | inl _ => cases he
    | inr s =>
      cases s with
      | inl S =>
        refine ⟨rfl, fun z hz => ?_⟩
        rcases (mem_powersetGraph_subset_iff g S z).mp hz with ⟨v, hv, _, rfl⟩
        exact mem_mk_iff.mpr ⟨v, hv, rfl⟩
      | inr _ => cases he
  · rintro ⟨hySet, hsub⟩
    let S : Set {w : g.Node // g.MemStep g.root w} := {p | Mem (mk (g.shift p.val)) y}
    have hyeq : y = mk ((powersetGraph g).shift (.inr (.inl S))) := by
      refine ext_set hySet rfl (fun z => ?_)
      rw [mem_powersetGraph_subset_iff]
      constructor
      · intro hzy
        rcases mem_mk_iff.mp (hsub z hzy) with ⟨v, hv, rfl⟩
        exact ⟨v, hv, hzy, rfl⟩
      · rintro ⟨v, _, hzy, rfl⟩
        exact hzy
    exact mem_mk_iff.mpr ⟨.inr (.inl S), ⟨rfl, trivial⟩, hyeq⟩

/-- The power set `𝒫(x)` of all set subsets of `x`. When `x` is an urelement,
`powerset x = singleton empty`. -/
def powerset (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Quotient.liftOn x (fun g => mk (powersetGraph g)) (by
    intro g₁ g₂ h
    refine ext_set rfl rfl (fun y => ?_)
    rw [mem_powersetGraph_iff, mem_powersetGraph_iff,
      show mk g₁ = mk g₂ from Quotient.sound h])

/-- `powerset x` is always a set. -/
theorem isSet_powerset (x : Hyperset.{u} A) : IsSet (powerset x) := by
  refine Quotient.inductionOn x fun _ => rfl

/-- Membership characterization for Power Set. -/
theorem mem_powerset_iff (y x : Hyperset.{u} A) :
    Mem y (powerset x) ↔ Subset y x := by
  refine Quotient.inductionOn x fun g => mem_powersetGraph_iff g y

/-! ### Axiom of Infinity (von Neumann ω) -/

/-- Underlying marked graph representing the first infinite von Neumann ordinal `ω`
over `Option (ULift.{u} Nat)`. -/
def omegaGraph : MarkedGraph.{u} A where
  Node := Option (ULift.{u} Nat)
  edge
    | none, some _ => True
    | some m, some n => n.down < m.down
    | _, none => False
  label := fun _ => none
  root := none

/-- The first infinite von Neumann ordinal `ω` in `Hyperset.{u} A`. -/
def omega : Hyperset.{u} A :=
  mk (omegaGraph.{u} (A := A))

/-- `omega` is a set. -/
theorem isSet_omega : IsSet (omega : Hyperset.{u} A) := rfl

private theorem omega_zero_eq_empty :
    mk ((omegaGraph.{u} (A := A)).shift (some ⟨0⟩)) = empty := by
  refine ext_set rfl isSet_empty (fun z => ?_)
  constructor
  · intro hz
    rcases mem_mk_iff.mp hz with ⟨u, ⟨_, he⟩, _⟩
    cases u with
    | none => cases he
    | some n => exact (Nat.not_lt_zero n.down he).elim
  · intro hz
    exact (not_mem_empty z hz).elim

private theorem omega_succ_eq_insert (n : Nat) :
    mk ((omegaGraph.{u} (A := A)).shift (some ⟨n + 1⟩)) =
      insert (mk ((omegaGraph.{u} (A := A)).shift (some ⟨n⟩)))
             (mk ((omegaGraph.{u} (A := A)).shift (some ⟨n⟩))) := by
  refine ext_set rfl (isSet_insert _ _) (fun z => ?_)
  rw [mem_insert_iff, mem_mk_iff, mem_mk_iff]
  constructor
  · rintro ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | none => cases he
    | some m =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
      · exact Or.inr ⟨some m, ⟨rfl, hlt⟩, rfl⟩
      · cases m with
        | up m =>
          dsimp at heq
          subst heq
          exact Or.inl rfl
  · rintro (rfl | ⟨u, ⟨_, he⟩, rfl⟩)
    · exact ⟨some ⟨n⟩, ⟨rfl, Nat.lt_succ_self n⟩, rfl⟩
    · cases u with
      | none => cases he
      | some m =>
        exact ⟨some m, ⟨rfl, Nat.lt_succ_of_lt he⟩, rfl⟩

/-- `omega` is an inductive set: it contains `empty` and is closed under `x ↦ insert x x`. -/
theorem omega_inductive :
    Mem (empty : Hyperset.{u} A) omega ∧
      ∀ x : Hyperset.{u} A, Mem x omega → Mem (insert x x) omega := by
  refine ⟨?_, ?_⟩
  · exact mem_mk_iff.mpr ⟨some ⟨0⟩, ⟨rfl, trivial⟩, omega_zero_eq_empty.symm⟩
  · intro x hx
    rcases mem_mk_iff.mp hx with ⟨u, ⟨_, he⟩, rfl⟩
    cases u with
    | none => cases he
    | some n =>
      exact mem_mk_iff.mpr
        ⟨some ⟨n.down + 1⟩, ⟨rfl, trivial⟩, (omega_succ_eq_insert n.down).symm⟩

/-! ### Replacement -/

/-- Flat equation system realizing the image `{f y | y ∈ x}` for Replacement. -/
noncomputable def replSystem (x : Hyperset.{u} A)
    (f : Hyperset.{u} A → Hyperset.{u} A) : FlatSystem.{u} A PUnit.{u + 1} where
  edge := fun _ _ => False
  Param := fun _ =>
    {w : (Quotient.out x).Node // (Quotient.out x).MemStep (Quotient.out x).root w}
  param := fun _ p => f (mk ((Quotient.out x).shift p.val))

/-- Higher-order Replacement `{f y | y ∈ x}` for an arbitrary function
`f : Hyperset.{u} A → Hyperset.{u} A`. -/
noncomputable def repl (x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    Hyperset.{u} A :=
  Classical.choose (solution_exists (replSystem x f)) PUnit.unit

/-- `repl x f` is always a set. -/
theorem isSet_repl (x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    IsSet (repl x f) :=
  (Classical.choose_spec (solution_exists (replSystem x f)) PUnit.unit).1

/-- Membership characterization for Replacement. -/
theorem mem_repl_iff (z x : Hyperset.{u} A) (f : Hyperset.{u} A → Hyperset.{u} A) :
    Mem z (repl x f) ↔ ∃ y, Mem y x ∧ f y = z := by
  have hspec := (Classical.choose_spec (solution_exists (replSystem x f)) PUnit.unit).2 z
  change Mem z (repl x f) ↔ _ at hspec
  rw [hspec]
  have hout : mk (Quotient.out x) = x := Quotient.out_eq x
  constructor
  · rintro (⟨_, hf, _⟩ | ⟨p, rfl⟩)
    · exact hf.elim
    · have hm : Mem (mk ((Quotient.out x).shift p.val)) (mk (Quotient.out x)) :=
        mem_mk_iff.mpr ⟨p.val, p.property, rfl⟩
      rw [hout] at hm
      exact ⟨mk ((Quotient.out x).shift p.val), hm, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← hout] at hy
    rcases mem_mk_iff.mp hy with ⟨w, hw, rfl⟩
    exact Or.inr ⟨⟨w, hw⟩, rfl⟩

/-! ### Kuratowski Ordered Pairs -/

/-- Kuratowski ordered pair `⟨x, y⟩ := {{x}, {x, y}}`. -/
def kpair (x y : Hyperset.{u} A) : Hyperset.{u} A :=
  pair (singleton x) (pair x y)

/-- `kpair x y` is always a set. -/
theorem isSet_kpair (x y : Hyperset.{u} A) : IsSet (kpair x y) :=
  isSet_pair _ _

private theorem singleton_eq_singleton_iff {x y : Hyperset.{u} A} :
    singleton x = singleton y ↔ x = y := by
  constructor
  · intro h
    have hm : Mem x (singleton y) := h ▸ (mem_singleton_iff x x).mpr rfl
    exact (mem_singleton_iff x y).mp hm
  · intro h; subst h; rfl

private theorem pair_eq_singleton_iff {x y z : Hyperset.{u} A} :
    pair x y = singleton z ↔ x = z ∧ y = z := by
  constructor
  · intro h
    have hx : Mem x (singleton z) := h ▸ (mem_pair_iff x x y).mpr (Or.inl rfl)
    have hy : Mem y (singleton z) := h ▸ (mem_pair_iff y x y).mpr (Or.inr rfl)
    exact ⟨(mem_singleton_iff x z).mp hx, (mem_singleton_iff y z).mp hy⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Injectivity of Kuratowski ordered pairs, proved without Foundation. -/
theorem kpair_inj {x₁ y₁ x₂ y₂ : Hyperset.{u} A} (h : kpair x₁ y₁ = kpair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  unfold kpair at h
  have hs₁ : Mem (singleton x₁) (pair (singleton x₂) (pair x₂ y₂)) :=
    h ▸ (mem_pair_iff _ _ _).mpr (Or.inl rfl)
  have hp₁ : Mem (pair x₁ y₁) (pair (singleton x₂) (pair x₂ y₂)) :=
    h ▸ (mem_pair_iff _ _ _).mpr (Or.inr rfl)
  have hp₂ : Mem (pair x₂ y₂) (pair (singleton x₁) (pair x₁ y₁)) :=
    h.symm ▸ (mem_pair_iff _ _ _).mpr (Or.inr rfl)
  rcases (mem_pair_iff _ _ _).mp hs₁ with hs | hsp
  · have hx : x₁ = x₂ := singleton_eq_singleton_iff.mp hs
    refine ⟨hx, ?_⟩
    rcases (mem_pair_iff _ _ _).mp hp₁ with hps | hpp
    · have hy₁ : y₁ = x₁ := (pair_eq_singleton_iff.mp hps).2.trans hx.symm
      rcases (mem_pair_iff _ _ _).mp hp₂ with hps₂ | hpp₂
      · exact hy₁.trans (pair_eq_singleton_iff.mp hps₂).2.symm
      · have hps₂ : pair x₂ y₂ = singleton x₁ := by
          rw [hpp₂, hy₁]; rfl
        exact hy₁.trans (pair_eq_singleton_iff.mp hps₂).2.symm
    · have hy₁_mem : Mem y₁ (pair x₂ y₂) := hpp ▸ (mem_pair_iff y₁ x₁ y₁).mpr (Or.inr rfl)
      rcases (mem_pair_iff y₁ x₂ y₂).mp hy₁_mem with hy₁ | hy₁
      · have hy₁' : y₁ = x₁ := hy₁.trans hx.symm
        have hps₂ : pair x₂ y₂ = singleton x₁ := by
          rw [← hpp, hy₁']; rfl
        exact hy₁'.trans (pair_eq_singleton_iff.mp hps₂).2.symm
      · exact hy₁
  · rcases pair_eq_singleton_iff.mp hsp.symm with ⟨hx₂, hy₂⟩
    refine ⟨hx₂.symm, ?_⟩
    rcases (mem_pair_iff _ _ _).mp hp₁ with hps | hpp
    · have hy₁ : y₁ = x₂ := (pair_eq_singleton_iff.mp hps).2
      exact hy₁.trans (hx₂.trans hy₂.symm)
    · have hy₁ : y₁ = x₁ := (pair_eq_singleton_iff.mp (hpp.trans hsp.symm)).2
      exact hy₁.trans hy₂.symm

/-! ### Axiom of Choice -/

/-- Zermelo transversal formulation of the Axiom of Choice: every family of nonempty,
pairwise-disjoint sets admits a transversal set meeting each member in exactly one element. -/
theorem choice_transversal (x : Hyperset.{u} A)
    (hne : ∀ y, Mem y x → ∃ z, Mem z y)
    (hdisj : ∀ y₁ y₂, Mem y₁ x → Mem y₂ x → y₁ ≠ y₂ → ∀ z, ¬ (Mem z y₁ ∧ Mem z y₂)) :
    ∃ c : Hyperset.{u} A, IsSet c ∧ ∀ y, Mem y x → ∃! z, Mem z y ∧ Mem z c := by
  classical
  let f : Hyperset.{u} A → Hyperset.{u} A := fun y =>
    if h : ∃ z, Mem z y then Classical.choose h else y
  refine ⟨repl x f, isSet_repl x f, fun y hy => ?_⟩
  have hf_mem : ∀ w, Mem w x → Mem (f w) w := by
    intro w hw
    have hwe := hne w hw
    dsimp only [f]
    split
    · next h => exact Classical.choose_spec h
    · next h => exact absurd hwe h
  refine ⟨f y, ⟨hf_mem y hy, (mem_repl_iff (f y) x f).mpr ⟨y, hy, rfl⟩⟩, ?_⟩
  rintro z ⟨hzy, hzc⟩
  rcases (mem_repl_iff z x f).mp hzc with ⟨y', hy', rfl⟩
  have hfeq : y' = y := by
    by_contra hne'
    exact hdisj y y' hy hy' (Ne.symm hne') (f y') ⟨hzy, hf_mem y' hy'⟩
  rw [hfeq]

/-- Internal choice function formulation of the Axiom of Choice: every family of nonempty sets
admits a set of Kuratowski pairs selecting exactly one element from each member. -/
theorem choice_function (x : Hyperset.{u} A)
    (hne : ∀ y, Mem y x → ∃ z, Mem z y) :
    ∃ g : Hyperset.{u} A, IsSet g ∧
      (∀ p, Mem p g → ∃ y z, Mem y x ∧ Mem z y ∧ p = kpair y z) ∧
      ∀ y, Mem y x → ∃! z, Mem z y ∧ Mem (kpair y z) g := by
  classical
  let pick : Hyperset.{u} A → Hyperset.{u} A := fun y =>
    if h : ∃ z, Mem z y then Classical.choose h else y
  let f : Hyperset.{u} A → Hyperset.{u} A := fun y => kpair y (pick y)
  have hpick_mem : ∀ w, Mem w x → Mem (pick w) w := by
    intro w hw
    have hwe := hne w hw
    dsimp only [pick]
    split
    · next h => exact Classical.choose_spec h
    · next h => exact absurd hwe h
  refine ⟨repl x f, isSet_repl x f, ?_, ?_⟩
  · intro p hp
    rcases (mem_repl_iff p x f).mp hp with ⟨y, hy, rfl⟩
    exact ⟨y, pick y, hy, hpick_mem y hy, rfl⟩
  · intro y hy
    refine ⟨pick y, ⟨hpick_mem y hy, (mem_repl_iff (f y) x f).mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    rintro z ⟨_, hzg⟩
    rcases (mem_repl_iff (kpair y z) x f).mp hzg with ⟨y', _, hpair⟩
    rcases kpair_inj hpair with ⟨hy', hz'⟩
    subst hy'
    exact hz'.symm

end Hyperset

end Indra
