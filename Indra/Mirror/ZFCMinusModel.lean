/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Mathlib.Basic.ExistsUnique

/-!
# Uniform `ZFC⁻` Model Interface and Axiom Predicates

This module defines a single uniform interface `ZFCMinusModel (U : Type (u + 1)) (E : U → U → Prop)`
encoding all nine axioms of Aczel's `ZFC⁻ = ZFC \ {Foundation}` (Extensionality, Empty, Pairing,
Union, higher-order Separation, PowerSet, higher-order Replacement, Infinity, and both Zermelo
transversal Choice and internal Kuratowski Choice) purely in terms of the binary membership relation
`E`.

It also defines the uniform semantic predicates `SatisfiesFoundation`, `SatisfiesAFA`,
`IsQuineAtom`, and `HasProperClassOfQuineAtoms`, together with the separation helper
`not_satisfiesAFA_of_two_quineAtoms`.

Following Mathlib's `ZFSet` convention, Separation and Replacement are formulated as higher-order
schemata (`P : U → Prop`, `f : U → U`), which strictly imply all first-order instances.
-/

@[expose] public section

namespace Indra

universe u

namespace Mirror

/-- Purely relational Kuratowski ordered pair predicate: `p = {{a}, {a, b}}` in terms of `E`. -/
def IsKPair {U : Type (u + 1)} (E : U → U → Prop) (a b p : U) : Prop :=
  ∃ s ab, (∀ z, E z s ↔ z = a) ∧ (∀ z, E z ab ↔ z = a ∨ z = b) ∧ (∀ z, E z p ↔ z = s ∨ z = ab)

/-- Injectivity of purely relational Kuratowski ordered pairs, requiring only Extensionality
(no Foundation). -/
theorem isKPair_inj {U : Type (u + 1)} {E : U → U → Prop}
    (hext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    {a₁ b₁ a₂ b₂ p : U}
    (h₁ : IsKPair E a₁ b₁ p) (h₂ : IsKPair E a₂ b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨s₁, ab₁, hs₁, hab₁, hp₁⟩
  rcases h₂ with ⟨s₂, ab₂, hs₂, hab₂, hp₂⟩
  have sing_eq : ∀ {s s' x y : U},
      (∀ z, E z s ↔ z = x) → (∀ z, E z s' ↔ z = y) → s = s' → x = y := by
    intro s s' x y hs hs' hss'
    have hx : E x s' := hss' ▸ (hs x).mpr rfl
    exact (hs' x).mp hx
  have pair_eq_sing : ∀ {ab s x y w : U},
      (∀ z, E z ab ↔ z = x ∨ z = y) → (∀ z, E z s ↔ z = w) → ab = s → x = w ∧ y = w := by
    intro ab s x y w hab hs h
    have hx : E x s := h ▸ (hab x).mpr (Or.inl rfl)
    have hy : E y s := h ▸ (hab y).mpr (Or.inr rfl)
    exact ⟨(hs x).mp hx, (hs y).mp hy⟩
  have hs₁_in : E s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
  have hab₁_in : E ab₁ p := (hp₁ ab₁).mpr (Or.inr rfl)
  have hab₂_in : E ab₂ p := (hp₂ ab₂).mpr (Or.inr rfl)
  rcases (hp₂ s₁).mp hs₁_in with hs_eq | hs_ab
  · have ha : a₁ = a₂ := sing_eq hs₁ hs₂ hs_eq
    refine ⟨ha, ?_⟩
    rcases (hp₂ ab₁).mp hab₁_in with hab_s | hab_ab
    · have hb₁ : b₁ = a₁ := (pair_eq_sing hab₁ hs₂ hab_s).2.trans ha.symm
      rcases (hp₁ ab₂).mp hab₂_in with hab₂_s | hab₂_ab
      · exact hb₁.trans (pair_eq_sing hab₂ hs₁ hab₂_s).2.symm
      · have hab₂_eq_s : ab₂ = s₁ := hext ab₂ s₁ fun z => by
          rw [hab₂_ab, hab₁, hs₁, hb₁, or_self]
        exact hb₁.trans (pair_eq_sing hab₂ hs₁ hab₂_eq_s).2.symm
    · have hb₁_mem : E b₁ ab₂ := hab_ab ▸ (hab₁ b₁).mpr (Or.inr rfl)
      rcases (hab₂ b₁).mp hb₁_mem with hb₁ | hb₁
      · have hb₁' : b₁ = a₁ := hb₁.trans ha.symm
        have hab₂_eq_s : ab₂ = s₁ := hext ab₂ s₁ fun z => by
          rw [← hab_ab, hab₁, hs₁, hb₁', or_self]
        exact hb₁'.trans (pair_eq_sing hab₂ hs₁ hab₂_eq_s).2.symm
      · exact hb₁
  · rcases pair_eq_sing hab₂ hs₁ hs_ab.symm with ⟨ha₂, hb₂⟩
    refine ⟨ha₂.symm, ?_⟩
    rcases (hp₂ ab₁).mp hab₁_in with hab_s | hab_ab
    · have hb₁ : b₁ = a₂ := (pair_eq_sing hab₁ hs₂ hab_s).2
      exact hb₁.trans (ha₂.trans hb₂.symm)
    · have hb₁ : b₁ = a₁ := (pair_eq_sing hab₁ hs₁ (hab_ab.trans hs_ab.symm)).2
      exact hb₁.trans hb₂.symm

/-- Uniform structure encoding all nine axioms of Aczel's `ZFC⁻ = ZFC \ {Foundation}`
purely in terms of the binary membership relation `E : U → U → Prop`. -/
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

/-- Build a `ZFCMinusModel` from the eight ZF⁻ axioms; both formulations of Choice are derived
directly from `ext`, `pair`, `repl`, and `Classical.choice`. -/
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
  ext := ext
  empty := empty
  pair := pair
  union := union
  sep := sep
  powerset := powerset
  repl := repl
  infinity := infinity
  choice_transversal := by
    classical
    intro x hne hdisj
    let pick : U → U := fun y => if h : ∃ z, E z y then Classical.choose h else y
    have hpick : ∀ w, E w x → E (pick w) w := by
      intro w hw
      have hwe := hne w hw
      dsimp only [pick]
      split
      · next h => exact Classical.choose_spec h
      · next h => exact absurd hwe h
    rcases repl x pick with ⟨c, hc⟩
    refine ⟨c, fun y hy => ⟨pick y, ⟨hpick y hy, (hc (pick y)).mpr ⟨y, hy, rfl⟩⟩, ?_⟩⟩
    rintro z ⟨hzy, hzc⟩
    rcases (hc z).mp hzc with ⟨y', hy', rfl⟩
    have hy_eq : y' = y :=
      Classical.byContradiction fun hne' =>
        hdisj y y' hy hy' (Ne.symm hne') (pick y') ⟨hzy, hpick y' hy'⟩
    rw [hy_eq]
  choice_function := by
    classical
    intro x hne
    let pick : U → U := fun y => if h : ∃ z, E z y then Classical.choose h else y
    have hpick : ∀ w, E w x → E (pick w) w := by
      intro w hw
      have hwe := hne w hw
      dsimp only [pick]
      split
      · next h => exact Classical.choose_spec h
      · next h => exact absurd hwe h
    let mkPair : U → U → U := fun a b => Classical.choose (pair a b)
    have hmkPair : ∀ a b z, E z (mkPair a b) ↔ z = a ∨ z = b :=
      fun a b z => Classical.choose_spec (pair a b) z
    let mkKP : U → U → U := fun a b => mkPair (mkPair a a) (mkPair a b)
    have hmkKP : ∀ a b, IsKPair E a b (mkKP a b) := fun a b =>
      ⟨mkPair a a, mkPair a b,
       fun z => by rw [hmkPair, or_self],
       fun z => hmkPair a b z,
       fun z => hmkPair (mkPair a a) (mkPair a b) z⟩
    let f : U → U := fun y => mkKP y (pick y)
    rcases repl x f with ⟨g, hg⟩
    refine ⟨g, ?_, ?_⟩
    · intro p hp
      rcases (hg p).mp hp with ⟨y, hy, rfl⟩
      exact ⟨y, pick y, hy, hpick y hy, hmkKP y (pick y)⟩
    · intro y hy
      refine ⟨pick y,
        ⟨hpick y hy, mkKP y (pick y), hmkKP y (pick y), (hg (f y)).mpr ⟨y, hy, rfl⟩⟩, ?_⟩
      rintro z ⟨_, p, hp, hpg⟩
      rcases (hg p).mp hpg with ⟨y', _, rfl⟩
      rcases isKPair_inj ext hp (hmkKP y' (pick y')) with ⟨hy', hz'⟩
      subst hy'
      exact hz'

/-- The Axiom of Foundation (Regularity), stated purely in terms of `E`. -/
def SatisfiesFoundation {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x

/-- Aczel's Anti-Foundation Axiom (AFA), stated purely in terms of `E`: every `Type u`-small
directed graph `(V, R)` admits a unique decoration in `U`. -/
def SatisfiesAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ (V : Type u) (R : V → V → Prop),
    ∃! d : V → U, ∀ v z, E z (d v) ↔ ∃ w, R v w ∧ z = d w

/-- A Quine atom with respect to `E`: an element `q` whose sole member is itself. -/
def IsQuineAtom {U : Type (u + 1)} (E : U → U → Prop) (q : U) : Prop :=
  ∀ z, E z q ↔ z = q

/-- Existence of a proper class of Quine atoms (unbounded: no set contains all of them). -/
def HasProperClassOfQuineAtoms {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ u : U, ∃ q : U, IsQuineAtom E q ∧ ¬ E q u

/-- Any membership structure admitting two distinct Quine atoms refutes AFA. -/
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

end Mirror

end Indra
