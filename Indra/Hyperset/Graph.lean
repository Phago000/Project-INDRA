/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Mathlib.Logic.Relation

/-!
# Marked Aczel Graphs and Bisimulation

This module defines universe-polymorphic pointed directed graphs with optional urelement (atom)
labels (`Indra.MarkedGraph`), their effective membership transitions (`MarkedGraph.MemStep`),
reachability, edge deletion (`MarkedGraph.sever`), and root bisimilarity (`MarkedGraph.Bisim`).
-/

@[expose] public section

namespace Indra

universe u

/-- A pointed directed graph with optional urelement (atom) labels on vertices.
Nodes with `label v = some a` represent urelements and have no members;
nodes with `label v = none` represent sets whose members are their outgoing neighbors. -/
structure MarkedGraph (A : Type u) : Type (u + 1) where
  /-- Vertex type in universe `u`. -/
  Node : Type u
  /-- Directed membership edge relation. -/
  edge : Node → Node → Prop
  /-- Optional urelement label (`none` = set node, `some a` = atom leaf). -/
  label : Node → Option A
  /-- Distinguished root vertex. -/
  root : Node

namespace MarkedGraph

variable {A : Type u}

/-- Effective membership step: only set nodes (`label v = none`) have members. -/
def MemStep (g : MarkedGraph.{u} A) (v w : g.Node) : Prop :=
  g.label v = none ∧ g.edge v w

/-- Re-root a marked graph at another vertex `v`. -/
def shift (g : MarkedGraph.{u} A) (v : g.Node) : MarkedGraph.{u} A where
  Node := g.Node
  edge := g.edge
  label := g.label
  root := v

@[simp] theorem shift_node (g : MarkedGraph.{u} A) (v : g.Node) :
    (g.shift v).Node = g.Node := rfl

@[simp] theorem shift_edge (g : MarkedGraph.{u} A) (v : g.Node) :
    (g.shift v).edge = g.edge := rfl

@[simp] theorem shift_label (g : MarkedGraph.{u} A) (v : g.Node) :
    (g.shift v).label = g.label := rfl

@[simp] theorem shift_root (g : MarkedGraph.{u} A) (v : g.Node) :
    (g.shift v).root = v := rfl

@[simp] theorem shift_shift (g : MarkedGraph.{u} A) (v w : g.Node) :
    (g.shift v).shift w = g.shift w := rfl

@[simp] theorem shift_memStep (g : MarkedGraph.{u} A) (v x y : g.Node) :
    (g.shift v).MemStep x y ↔ g.MemStep x y := Iff.rfl

/-- Reachability from the root via effective `MemStep` transitions. -/
def Reachable (g : MarkedGraph.{u} A) (v : g.Node) : Prop :=
  Relation.ReflTransGen g.MemStep g.root v

theorem reachable_root (g : MarkedGraph.{u} A) : g.Reachable g.root :=
  Relation.ReflTransGen.refl

theorem Reachable.step {g : MarkedGraph.{u} A} {v w : g.Node}
    (hv : g.Reachable v) (hvw : g.MemStep v w) : g.Reachable w :=
  Relation.ReflTransGen.tail hv hvw

/-- Delete a set of directed edges `F` from a marked graph. -/
def sever (g : MarkedGraph.{u} A) (F : Set (g.Node × g.Node)) : MarkedGraph.{u} A where
  Node := g.Node
  edge := fun v w => g.edge v w ∧ (v, w) ∉ F
  label := g.label
  root := g.root

@[simp] theorem sever_memStep_iff (g : MarkedGraph.{u} A) (F : Set (g.Node × g.Node))
    (v w : g.Node) :
    (g.sever F).MemStep v w ↔ g.MemStep v w ∧ (v, w) ∉ F := by
  unfold MemStep sever
  exact ⟨fun ⟨hl, he, hnf⟩ => ⟨⟨hl, he⟩, hnf⟩, fun ⟨⟨hl, he⟩, hnf⟩ => ⟨hl, he, hnf⟩⟩

/-- A relation `R` between vertices of two marked graphs is a bisimulation if related
vertices have identical labels and match each other's `MemStep` transitions. -/
def IsBisim (g₁ g₂ : MarkedGraph.{u} A) (R : g₁.Node → g₂.Node → Prop) : Prop :=
  (∀ v₁ v₂, R v₁ v₂ → g₁.label v₁ = g₂.label v₂) ∧
  (∀ v₁ v₂ w₁, R v₁ v₂ → g₁.MemStep v₁ w₁ → ∃ w₂, g₂.MemStep v₂ w₂ ∧ R w₁ w₂) ∧
  (∀ v₁ v₂ w₂, R v₁ v₂ → g₂.MemStep v₂ w₂ → ∃ w₁, g₁.MemStep v₁ w₁ ∧ R w₁ w₂)

/-- Two pointed marked graphs are bisimilar if some bisimulation relates their roots. -/
def Bisim (g₁ g₂ : MarkedGraph.{u} A) : Prop :=
  ∃ R, IsBisim g₁ g₂ R ∧ R g₁.root g₂.root

theorem Bisim.refl (g : MarkedGraph.{u} A) : Bisim g g := by
  refine ⟨Eq, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro _ _ h; subst h; rfl
  · intro _ _ w₁ h hw; subst h; exact ⟨w₁, hw, rfl⟩
  · intro _ _ w₂ h hw; subst h; exact ⟨w₂, hw, rfl⟩

theorem Bisim.symm {g₁ g₂ : MarkedGraph.{u} A} (h : Bisim g₁ g₂) : Bisim g₂ g₁ := by
  rcases h with ⟨R, ⟨hlab, hforth, hback⟩, hroot⟩
  refine ⟨fun v₂ v₁ => R v₁ v₂, ⟨?_, ?_, ?_⟩, hroot⟩
  · intro v₂ v₁ hr; exact (hlab v₁ v₂ hr).symm
  · intro v₂ v₁ w₂ hr hw; exact hback v₁ v₂ w₂ hr hw
  · intro v₂ v₁ w₁ hr hw; exact hforth v₁ v₂ w₁ hr hw

theorem Bisim.trans {g₁ g₂ g₃ : MarkedGraph.{u} A}
    (h₁₂ : Bisim g₁ g₂) (h₂₃ : Bisim g₂ g₃) : Bisim g₁ g₃ := by
  rcases h₁₂ with ⟨R₁, ⟨hlab₁, hf₁, hb₁⟩, hr₁⟩
  rcases h₂₃ with ⟨R₂, ⟨hlab₂, hf₂, hb₂⟩, hr₂⟩
  refine ⟨fun v₁ v₃ => ∃ v₂, R₁ v₁ v₂ ∧ R₂ v₂ v₃, ⟨?_, ?_, ?_⟩, ⟨g₂.root, hr₁, hr₂⟩⟩
  · rintro v₁ v₃ ⟨v₂, h1, h2⟩
    exact (hlab₁ v₁ v₂ h1).trans (hlab₂ v₂ v₃ h2)
  · rintro v₁ v₃ w₁ ⟨v₂, h1, h2⟩ hw₁
    rcases hf₁ v₁ v₂ w₁ h1 hw₁ with ⟨w₂, hw₂, hr₁'⟩
    rcases hf₂ v₂ v₃ w₂ h2 hw₂ with ⟨w₃, hw₃, hr₂'⟩
    exact ⟨w₃, hw₃, w₂, hr₁', hr₂'⟩
  · rintro v₁ v₃ w₃ ⟨v₂, h1, h2⟩ hw₃
    rcases hb₂ v₂ v₃ w₃ h2 hw₃ with ⟨w₂, hw₂, hr₂'⟩
    rcases hb₁ v₁ v₂ w₂ h1 hw₂ with ⟨w₁, hw₁, hr₁'⟩
    exact ⟨w₁, hw₁, w₂, hr₁', hr₂'⟩

/-- Setoid of marked graphs under root bisimilarity. -/
def setoid (A : Type u) : Setoid (MarkedGraph.{u} A) where
  r := Bisim
  iseqv := ⟨Bisim.refl, Bisim.symm, Bisim.trans⟩

end MarkedGraph

end Indra
