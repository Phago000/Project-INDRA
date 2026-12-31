/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Bisim

/-!
# Hennessy-Milner Modal Logic on Hypersets and Marked Graphs

This module defines the Hennessy-Milner modal logic syntax `HMLFormula`, its semantics on both
`Hyperset.{u} A` and `MarkedGraph.{u} A`, equivalence across the quotient (`satGraph_iff_sat`),
bisimulation invariance (`satGraph_bisim_invariant`), and the modal-depth formula family
`depthFormula`.
-/

@[expose] public section

namespace Indra

universe u

namespace Expansion

open Hyperset

variable {A : Type u}

/-- Hennessy-Milner modal logic formulas with urelement propositions in `A`. -/
inductive HMLFormula (A : Type u) : Type u
  | top
  | atom (a : A)
  | neg (φ : HMLFormula A)
  | and (φ ψ : HMLFormula A)
  | diamond (φ : HMLFormula A)

namespace HMLFormula

/-- Semantics of `HMLFormula` on the hyperset universe `Hyperset.{u} A`. -/
def sat : HMLFormula A → Hyperset.{u} A → Prop
  | .top, _ => True
  | .atom a, x => x = Hyperset.atom a
  | .neg φ, x => ¬ φ.sat x
  | .and φ ψ, x => φ.sat x ∧ ψ.sat x
  | .diamond φ, x => ∃ y, Mem y x ∧ φ.sat y

@[simp] theorem sat_top (x : Hyperset.{u} A) : (HMLFormula.top : HMLFormula A).sat x ↔ True :=
  Iff.rfl

@[simp] theorem sat_atom (a : A) (x : Hyperset.{u} A) :
    (HMLFormula.atom a).sat x ↔ x = Hyperset.atom a := Iff.rfl

@[simp] theorem sat_neg (φ : HMLFormula A) (x : Hyperset.{u} A) :
    (HMLFormula.neg φ).sat x ↔ ¬ φ.sat x := Iff.rfl

@[simp] theorem sat_and (φ ψ : HMLFormula A) (x : Hyperset.{u} A) :
    (HMLFormula.and φ ψ).sat x ↔ φ.sat x ∧ ψ.sat x := Iff.rfl

@[simp] theorem sat_diamond (φ : HMLFormula A) (x : Hyperset.{u} A) :
    (HMLFormula.diamond φ).sat x ↔ ∃ y, Mem y x ∧ φ.sat y := Iff.rfl

/-- Semantics of `HMLFormula` directly on pointed marked graphs `MarkedGraph.{u} A`. -/
def satGraph : HMLFormula A → MarkedGraph.{u} A → Prop
  | .top, _ => True
  | .atom a, g => g.label g.root = some a
  | .neg φ, g => ¬ φ.satGraph g
  | .and φ ψ, g => φ.satGraph g ∧ ψ.satGraph g
  | .diamond φ, g => ∃ w, g.MemStep g.root w ∧ φ.satGraph (g.shift w)

/-- Graph semantics and hyperset semantics agree across the bisimulation quotient. -/
theorem satGraph_iff_sat (φ : HMLFormula A) (g : MarkedGraph.{u} A) :
    φ.satGraph g ↔ φ.sat (mk g) := by
  induction φ generalizing g with
  | top => exact Iff.rfl
  | atom a => exact mk_eq_atom_iff.symm
  | neg φ ih => exact not_congr (ih g)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ g) (ihψ g)
  | diamond φ ih =>
    simp only [satGraph, sat, mem_mk_iff]
    constructor
    · rintro ⟨w, hw, hφ⟩
      exact ⟨mk (g.shift w), ⟨w, hw, rfl⟩, (ih (g.shift w)).mp hφ⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hφ⟩
      exact ⟨w, hw, (ih (g.shift w)).mpr hφ⟩

/-- Every `HMLFormula` is invariant under root bisimilarity of marked graphs. -/
theorem satGraph_bisim_invariant (φ : HMLFormula A) {g₁ g₂ : MarkedGraph.{u} A}
    (h : MarkedGraph.Bisim g₁ g₂) :
    φ.satGraph g₁ ↔ φ.satGraph g₂ := by
  rw [satGraph_iff_sat, satGraph_iff_sat, show mk g₁ = mk g₂ from Quotient.sound h]

end HMLFormula

/-- Modal-depth formula family anchored at `u : A`:
- `depthFormula u 0 = ◇u`,
- `depthFormula u (k + 1) = ◇u ∧ ◇(depthFormula u k)`. -/
def depthFormula (u : A) : Nat → HMLFormula A
  | 0 => .diamond (.atom u)
  | k + 1 => .and (.diamond (.atom u)) (.diamond (depthFormula u k))

theorem depthFormula_implies_mem_atom {u : A} {k : Nat} {x : Hyperset.{u} A}
    (h : (depthFormula u k).sat x) : Mem (Hyperset.atom u) x := by
  cases k with
  | zero =>
    rcases h with ⟨y, hy, rfl⟩
    exact hy
  | succ _ =>
    rcases h.1 with ⟨y, hy, rfl⟩
    exact hy

end Expansion

end Indra
