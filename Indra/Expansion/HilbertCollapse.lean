/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Bisim

/-!
# Graph Coverings and Hilbert-Hotel Nullification

This module formalizes covering morphisms (p-morphisms) between pointed marked graphs and proves
that any covering morphism collapses to the same hyperset (`covering_nullification`). It then
exhibits three cardinality-inflating / topology-stretching instances that all stay in `Type u`:
1. Arbitrary `K`-fold copy product (`copyProduct_nullification`),
2. Infinite acyclic layered Hilbert shift (`acyclicHilbertShift_nullification`),
3. Infinite path-unraveling tree (`unravelingTree_nullification`).
-/

@[expose] public section

namespace Indra

universe u

namespace Expansion

open Hyperset

variable {A : Type u}

/-- A covering morphism (p-morphism / functional bisimulation) between pointed marked graphs. -/
structure GraphCovering (g₁ g₂ : MarkedGraph.{u} A) (f : g₁.Node → g₂.Node) : Prop where
  /-- Preserves the root vertex. -/
  map_root : f g₁.root = g₂.root
  /-- Preserves optional urelement labels. -/
  map_label : ∀ v, g₁.label v = g₂.label (f v)
  /-- Preserves effective `MemStep` transitions forward. -/
  map_memStep : ∀ v w, g₁.MemStep v w → g₂.MemStep (f v) (f w)
  /-- Lifts effective `MemStep` transitions backward. -/
  lift_memStep : ∀ v w₂, g₂.MemStep (f v) w₂ → ∃ w₁, g₁.MemStep v w₁ ∧ f w₁ = w₂

/-- **Covering Nullification**: any graph covering induces equality in `Hyperset.{u} A`. -/
theorem covering_nullification {g₁ g₂ : MarkedGraph.{u} A} {f : g₁.Node → g₂.Node}
    (hf : GraphCovering g₁ g₂ f) : mk g₁ = mk g₂ := by
  apply Quotient.sound
  refine ⟨fun v₁ v₂ => f v₁ = v₂, ⟨?_, ?_, ?_⟩, hf.map_root⟩
  · rintro v₁ v₂ rfl; exact hf.map_label v₁
  · rintro v₁ v₂ w₁ rfl hw; exact ⟨f w₁, hf.map_memStep v₁ w₁ hw, rfl⟩
  · rintro v₁ v₂ w₂ rfl hw; exact hf.lift_memStep v₁ w₂ hw

/-! ## Instance 1: `K`-Fold Copy Product -/

/-- Duplicate every vertex of `g` across an arbitrary index type `K : Type u`. -/
def copyProduct (g : MarkedGraph.{u} A) (K : Type u) (k₀ : K) : MarkedGraph.{u} A where
  Node := g.Node × K
  edge := fun p q => g.edge p.1 q.1
  label := fun p => g.label p.1
  root := (g.root, k₀)

theorem copyProduct_nullification (g : MarkedGraph.{u} A) (K : Type u) (k₀ : K) :
    mk (copyProduct g K k₀) = mk g := by
  refine covering_nullification (f := Prod.fst) ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · intro _ _ hw; exact hw
  · intro v w₂ hw; exact ⟨(w₂, v.2), hw, rfl⟩

/-! ## Instance 2: Infinite Acyclic Layered Hilbert Shift -/

/-- Unroll `g` along `ULift.{u} ℕ` layers so every edge strictly increases the layer number. -/
def hilbertShift (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := g.Node × ULift.{u} Nat
  edge := fun p q => g.edge p.1 q.1 ∧ q.2.down = p.2.down + 1
  label := fun p => g.label p.1
  root := (g.root, ⟨0⟩)

theorem hilbertShift_acyclic (g : MarkedGraph.{u} A) :
    ∀ v, ¬ Relation.TransGen (hilbertShift g).MemStep v v := by
  have hlt : ∀ p q, Relation.TransGen (hilbertShift g).MemStep p q → p.2.down < q.2.down := by
    intro p q hpq
    induction hpq with
    | single h =>
      rcases h with ⟨_, _, hsucc⟩
      omega
    | tail _ h ih =>
      rcases h with ⟨_, _, hsucc⟩
      omega
  intro v hv
  exact Nat.lt_irrefl v.2.down (hlt v v hv)

theorem acyclicHilbertShift_nullification (g : MarkedGraph.{u} A) :
    mk (hilbertShift g) = mk g := by
  refine covering_nullification (f := Prod.fst) ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · rintro _ _ ⟨hl, he, _⟩; exact ⟨hl, he⟩
  · rintro v w₂ ⟨hl, he⟩; exact ⟨(w₂, ⟨v.2.down + 1⟩), ⟨hl, he, rfl⟩, rfl⟩

/-! ## Instance 3: Infinite Path-Unraveling Tree -/

/-- Nonempty reverse-order `MemStep`-walk starting at `g.root`. -/
inductive IsMemWalk (g : MarkedGraph.{u} A) : List g.Node → Prop
  | root : IsMemWalk g [g.root]
  | step {v w : g.Node} {rest : List g.Node} :
      IsMemWalk g (v :: rest) → g.MemStep v w → IsMemWalk g (w :: v :: rest)

theorem IsMemWalk.ne_nil {g : MarkedGraph.{u} A} {p : List g.Node} (hp : IsMemWalk g p) :
    p ≠ [] := by
  cases hp <;> simp

theorem IsMemWalk.cons_step {g : MarkedGraph.{u} A} {p : List g.Node} (hp : IsMemWalk g p)
    {w : g.Node} (hstep : g.MemStep (p.head hp.ne_nil) w) :
    IsMemWalk g (w :: p) := by
  cases hp with
  | root => exact IsMemWalk.step IsMemWalk.root hstep
  | step hprev hs => exact IsMemWalk.step (IsMemWalk.step hprev hs) hstep

/-- Path-unraveling tree of `g` staying in universe `Type u`. -/
def unravelingTree (g : MarkedGraph.{u} A) : MarkedGraph.{u} A where
  Node := {p : List g.Node // IsMemWalk g p}
  edge := fun p q => ∃ w : g.Node, q.val = w :: p.val ∧ g.MemStep (p.val.head p.property.ne_nil) w
  label := fun p => g.label (p.val.head p.property.ne_nil)
  root := ⟨[g.root], IsMemWalk.root⟩

theorem unravelingTree_acyclic (g : MarkedGraph.{u} A) :
    ∀ p, ¬ Relation.TransGen (unravelingTree g).MemStep p p := by
  have hlt : ∀ p q, Relation.TransGen (unravelingTree g).MemStep p q →
      p.val.length < q.val.length := by
    intro p q hpq
    induction hpq with
    | single h =>
      rcases h with ⟨_, w, hq, _⟩
      simp [hq]
    | tail _ h ih =>
      rcases h with ⟨_, w, hq, _⟩
      simp [hq]
      omega
  intro p hp
  exact Nat.lt_irrefl p.val.length (hlt p p hp)

theorem unravelingTree_nullification (g : MarkedGraph.{u} A) :
    mk (unravelingTree g) = mk g := by
  refine covering_nullification (f := fun p => p.val.head p.property.ne_nil)
    ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · rintro p q ⟨_, w, hq, hstep⟩
    have hhead : q.val.head q.property.ne_nil = w := by simp [hq]
    rwa [hhead]
  · intro p w₂ hstep
    refine ⟨⟨w₂ :: p.val, p.property.cons_step hstep⟩, ⟨hstep.1, w₂, rfl, hstep⟩, rfl⟩

end Expansion

end Indra
