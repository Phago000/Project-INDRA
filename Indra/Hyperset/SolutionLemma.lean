/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Bisim
public import Mathlib.Data.Quot

/-!
# Aczel's Solution Lemma and Unique Decoration (AFA)

This module proves Aczel's full flat `SolutionLemma` (existence and uniqueness for arbitrary
`Type u`-indexed systems of equations with arbitrary `Type u`-indexed hyperset parameters),
together with the canonical Anti-Foundation Axiom (`afa_unique_decoration` for marked graphs
and `afa_pure_unique_decoration` for arbitrary `Type u`-small relations, including empty domains).
-/

@[expose] public section

namespace Indra

universe u

namespace Hyperset

variable {A : Type u}

/-- A flat system of equations over indeterminate indices `I`, with arbitrary `Type u`-indexed
hyperset parameters at each indeterminate. -/
structure FlatSystem (A : Type u) (I : Type u) : Type (u + 1) where
  /-- Edges between indeterminates. -/
  edge : I → I → Prop
  /-- Parameter index family for each indeterminate. -/
  Param : I → Type u
  /-- Concrete hyperset parameters. -/
  param : ∀ i, Param i → Hyperset.{u} A

/-- A family `sol : I → Hyperset A` solves `sys` if every `sol i` is a set whose members
are precisely the `sol j` with `sys.edge i j` together with the parameters `sys.param i p`. -/
def IsSolution {I : Type u} (sys : FlatSystem.{u} A I) (sol : I → Hyperset.{u} A) : Prop :=
  ∀ i, IsSet (sol i) ∧
    ∀ z, Mem z (sol i) ↔ (∃ j, sys.edge i j ∧ z = sol j) ∨ (∃ p, z = sys.param i p)

/-- Aczel's Solution Lemma (Uniqueness): any two solutions of a flat system coincide.
Uses only `[propext, Quot.sound]`. -/
theorem solution_unique {I : Type u} {sys : FlatSystem.{u} A I}
    {s₁ s₂ : I → Hyperset.{u} A}
    (hs₁ : IsSolution sys s₁) (hs₂ : IsSolution sys s₂) : s₁ = s₂ := by
  funext i₀
  refine bisim_eq (R := fun x y => x = y ∨ ∃ i, x = s₁ i ∧ y = s₂ i) ⟨?_, ?_, ?_⟩
    (Or.inr ⟨i₀, rfl, rfl⟩)
  · rintro x y (rfl | ⟨i, rfl, rfl⟩)
    · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    · refine ⟨⟨fun _ => (hs₂ i).1, fun _ => (hs₁ i).1⟩, fun a => ?_⟩
      exact ⟨fun h => absurd h.symm (atom_ne_of_isSet (hs₁ i).1 a),
             fun h => absurd h.symm (atom_ne_of_isSet (hs₂ i).1 a)⟩
  · rintro x y z₁ (rfl | ⟨i, rfl, rfl⟩) hz
    · exact ⟨z₁, hz, Or.inl rfl⟩
    · rcases ((hs₁ i).2 z₁).mp hz with ⟨j, hij, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨s₂ j, ((hs₂ i).2 (s₂ j)).mpr (Or.inl ⟨j, hij, rfl⟩), Or.inr ⟨j, rfl, rfl⟩⟩
      · exact ⟨sys.param i p, ((hs₂ i).2 _).mpr (Or.inr ⟨p, rfl⟩), Or.inl rfl⟩
  · rintro x y z₂ (rfl | ⟨i, rfl, rfl⟩) hz
    · exact ⟨z₂, hz, Or.inl rfl⟩
    · rcases ((hs₂ i).2 z₂).mp hz with ⟨j, hij, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨s₁ j, ((hs₁ i).2 (s₁ j)).mpr (Or.inl ⟨j, hij, rfl⟩), Or.inr ⟨j, rfl, rfl⟩⟩
      · exact ⟨sys.param i p, ((hs₁ i).2 _).mpr (Or.inr ⟨p, rfl⟩), Or.inl rfl⟩

/-- Aczel's Solution Lemma (Existence): every flat system has a solution in `Hyperset.{u} A`. -/
theorem solution_exists {I : Type u} (sys : FlatSystem.{u} A I) :
    ∃ sol : I → Hyperset.{u} A, IsSolution sys sol := by
  let Idx : Type u := Σ i : I, sys.Param i
  let rep : Idx → MarkedGraph.{u} A := fun k => Quotient.out (sys.param k.1 k.2)
  let Node : Type u := I ⊕ (Σ k : Idx, (rep k).Node)
  let edgeAll : Node → Node → Prop
    | .inl i, .inl j => sys.edge i j
    | .inl i, .inr ⟨k, v⟩ => k.1 = i ∧ v = (rep k).root
    | .inr ⟨k₁, v₁⟩, .inr ⟨k₂, v₂⟩ => ∃ h : k₁ = k₂, (rep k₂).edge (h ▸ v₁) v₂
    | .inr _, .inl _ => False
  let labelAll : Node → Option A
    | .inl _ => none
    | .inr ⟨k, v⟩ => (rep k).label v
  let G (r : Node) : MarkedGraph.{u} A := ⟨Node, edgeAll, labelAll, r⟩
  have hrep : ∀ k : Idx, mk (G (.inr ⟨k, (rep k).root⟩)) = sys.param k.1 k.2 := by
    intro k
    have hbis : MarkedGraph.Bisim (G (.inr ⟨k, (rep k).root⟩)) (rep k) := by
      refine ⟨fun w u => w = .inr ⟨k, u⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · intro w u hw; subst hw; rfl
      · rintro w u w' hw ⟨hl, he⟩
        subst hw
        cases w' with
        | inl _ => cases he
        | inr kv =>
          rcases kv with ⟨k₂, v₂⟩
          rcases he with ⟨hkk, hedge⟩
          subst hkk
          exact ⟨v₂, ⟨hl, hedge⟩, rfl⟩
      · rintro w u u' hw ⟨hl, hedge⟩
        subst hw
        exact ⟨.inr ⟨k, u'⟩, ⟨hl, ⟨rfl, hedge⟩⟩, rfl⟩
    exact (Quotient.sound hbis).trans (Quotient.out_eq (sys.param k.1 k.2))
  let sol : I → Hyperset.{u} A := fun i => mk (G (.inl i))
  refine ⟨sol, fun i => ⟨rfl, fun z => ?_⟩⟩
  refine Quotient.inductionOn z fun gz => ?_
  constructor
  · rintro ⟨w, ⟨_, hw⟩, hbw⟩
    cases w with
    | inl j =>
      exact Or.inl ⟨j, hw, Quotient.sound hbw⟩
    | inr kv =>
      rcases kv with ⟨k, v⟩
      rcases hw with ⟨hki, hvr⟩
      subst hvr
      cases k with
      | mk i' p =>
        dsimp at hki
        subst hki
        exact Or.inr ⟨p, (Quotient.sound hbw).trans (hrep ⟨i', p⟩)⟩
  · rintro (⟨j, hij, heq⟩ | ⟨p, heq⟩)
    · exact ⟨.inl j, ⟨rfl, hij⟩, Quotient.exact heq⟩
    · exact ⟨.inr ⟨⟨i, p⟩, (rep ⟨i, p⟩).root⟩, ⟨rfl, ⟨rfl, rfl⟩⟩,
        Quotient.exact (heq.trans (hrep ⟨i, p⟩).symm)⟩

/-- Aczel's Solution Lemma (Existence and Uniqueness). -/
theorem solution_exists_unique {I : Type u} (sys : FlatSystem.{u} A I) :
    ∃! sol : I → Hyperset.{u} A, IsSolution sys sol := by
  rcases solution_exists sys with ⟨sol, hsol⟩
  exact ⟨sol, hsol, fun s hs => solution_unique hs hsol⟩

/-- A decoration of a marked graph assigns atoms to labeled vertices and respects `MemStep`
membership at every set vertex. -/
def IsDecoration (g : MarkedGraph.{u} A) (d : g.Node → Hyperset.{u} A) : Prop :=
  (∀ v a, g.label v = some a → d v = atom a) ∧
  (∀ v, g.label v = none →
    IsSet (d v) ∧ ∀ z, Mem z (d v) ↔ ∃ w, g.edge v w ∧ z = d w)

/-- Canonical decoration of a marked graph: `v ↦ mk (g.shift v)`. -/
def canonicalDec (g : MarkedGraph.{u} A) (v : g.Node) : Hyperset.{u} A :=
  mk (g.shift v)

theorem canonicalDec_isDecoration (g : MarkedGraph.{u} A) :
    IsDecoration g (canonicalDec g) := by
  refine ⟨?_, ?_⟩
  · intro v a hlab
    exact mk_eq_atom_iff.mpr hlab
  · intro v hlab
    refine ⟨hlab, fun z => ?_⟩
    rw [canonicalDec, mem_mk_iff]
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, ⟨hlab, hw⟩, rfl⟩

/-- **Aczel's Anti-Foundation Axiom (Marked Graph Form)**: every marked graph admits a unique
decoration in `Hyperset.{u} A`. Uses only `[propext, Quot.sound]`. -/
theorem afa_unique_decoration (g : MarkedGraph.{u} A) :
    ∃! d : g.Node → Hyperset.{u} A, IsDecoration g d := by
  refine ⟨canonicalDec g, canonicalDec_isDecoration g, fun d hd => ?_⟩
  funext v₀
  have hc := canonicalDec_isDecoration g
  refine bisim_eq (R := fun x y => ∃ v : g.Node, x = d v ∧ y = canonicalDec g v)
    ⟨?_, ?_, ?_⟩ ⟨v₀, rfl, rfl⟩
  · rintro x y ⟨v, rfl, rfl⟩
    cases hlab : g.label v with
    | none =>
      have hdset : IsSet (d v) := (hd.2 v hlab).1
      have hcset : IsSet (canonicalDec g v) := (hc.2 v hlab).1
      refine ⟨⟨fun _ => hcset, fun _ => hdset⟩, fun a => ?_⟩
      exact ⟨fun h => absurd h.symm (atom_ne_of_isSet hdset a),
             fun h => absurd h.symm (atom_ne_of_isSet hcset a)⟩
    | some a =>
      rw [hd.1 v a hlab, hc.1 v a hlab]
      exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  · rintro x y z₁ ⟨v, rfl, rfl⟩ hz₁
    cases hlab : g.label v with
    | none =>
      rcases ((hd.2 v hlab).2 z₁).mp hz₁ with ⟨w, hvw, rfl⟩
      exact ⟨canonicalDec g w, ((hc.2 v hlab).2 _).mpr ⟨w, hvw, rfl⟩, ⟨w, rfl, rfl⟩⟩
    | some a =>
      rw [hd.1 v a hlab] at hz₁
      exact absurd hz₁ (not_mem_atom a z₁)
  · rintro x y z₂ ⟨v, rfl, rfl⟩ hz₂
    cases hlab : g.label v with
    | none =>
      rcases ((hc.2 v hlab).2 z₂).mp hz₂ with ⟨w, hvw, rfl⟩
      exact ⟨d w, ((hd.2 v hlab).2 _).mpr ⟨w, hvw, rfl⟩, ⟨w, rfl, rfl⟩⟩
    | some a =>
      rw [hc.1 v a hlab] at hz₂
      exact absurd hz₂ (not_mem_atom a z₂)

/-- **Aczel's Anti-Foundation Axiom (Pure Relation Form)**: every `Type u`-small directed graph
`(V, R)` (including `IsEmpty V`) admits a unique set-valued decoration in `Hyperset.{u} A`.
Constructive (uses only `[propext, Quot.sound]`). -/
theorem afa_pure_unique_decoration (V : Type u) (R : V → V → Prop) :
    ∃! d : V → Hyperset.{u} A,
      (∀ v, IsSet (d v)) ∧ ∀ v z, Mem z (d v) ↔ ∃ w, R v w ∧ z = d w := by
  let dec (v : V) : Hyperset.{u} A := mk ⟨V, R, fun _ => none, v⟩
  have hdec : (∀ v, IsSet (dec v)) ∧ ∀ v z, Mem z (dec v) ↔ ∃ w, R v w ∧ z = dec w := by
    refine ⟨fun _ => rfl, fun v z => ?_⟩
    dsimp only [dec]
    rw [mem_mk_iff]
    constructor
    · rintro ⟨w, ⟨_, hvw⟩, rfl⟩; exact ⟨w, hvw, rfl⟩
    · rintro ⟨w, hvw, rfl⟩; exact ⟨w, ⟨rfl, hvw⟩, rfl⟩
  refine ⟨dec, hdec, fun d hd => ?_⟩
  let sys : FlatSystem.{u} A V :=
    { edge := R
      Param := fun _ => PEmpty
      param := fun _ p => p.elim }
  have hs1 : IsSolution sys d := by
    intro v
    refine ⟨hd.1 v, fun z => ?_⟩
    rw [hd.2 v z]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨p, _⟩ => p.elim)⟩
  have hs2 : IsSolution sys dec := by
    intro v
    refine ⟨hdec.1 v, fun z => ?_⟩
    rw [hdec.2 v z]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨p, _⟩ => p.elim)⟩
  exact solution_unique hs1 hs2

end Hyperset

end Indra
