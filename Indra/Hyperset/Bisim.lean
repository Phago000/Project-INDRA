/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Graph

/-!
# Hyperset Universe, Coinduction, and Core ZFAU Predicates

This module defines the quotient universe `Indra.Hyperset.{u} A : Type (u + 1)` of non-well-founded
sets with urelements in `A`, together with `atom`, `IsSet`, `Mem`, `Subset`, `IsWF`, `IsPure`,
the hyperset coinduction principle `Hyperset.bisim_eq`, and extensionality `Hyperset.ext_set`.
-/

@[expose] public section

namespace Indra

universe u

/-- The universe of non-well-founded sets (hypersets) with urelements in `A`,
living at `Type (u + 1)` just like Mathlib's `ZFSet.{u}`. -/
def Hyperset (A : Type u) : Type (u + 1) :=
  Quotient (MarkedGraph.setoid A)

namespace Hyperset

variable {A : Type u}

/-- Embed a marked graph into the hyperset universe. -/
def mk (g : MarkedGraph.{u} A) : Hyperset.{u} A :=
  Quotient.mk (MarkedGraph.setoid A) g

/-- An urelement (atom) in the hyperset universe. -/
def atom (a : A) : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => False, fun _ => some a, PUnit.unit⟩

/-- Predicate distinguishing set nodes from urelements. -/
def IsSet (x : Hyperset.{u} A) : Prop :=
  Quotient.liftOn x (fun g => g.label g.root = none) (by
    intro g₁ g₂ ⟨R, ⟨hlab, _, _⟩, hroot⟩
    exact propext (by rw [hlab g₁.root g₂.root hroot]))

/-- Membership relation on hypersets. -/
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

/-- Subset relation on hypersets: urelements are not subsets of any hyperset. -/
def Subset (y x : Hyperset.{u} A) : Prop :=
  IsSet y ∧ ∀ z, Mem z y → Mem z x

/-- Well-foundedness predicate via inductive accessibility of `Mem`. -/
def IsWF (x : Hyperset.{u} A) : Prop :=
  Acc Mem x

/-- Purity predicate: every element in the reflexive-transitive membership closure is a set
(no reachable urelements). -/
def IsPure (x : Hyperset.{u} A) : Prop :=
  ∀ y, Relation.ReflTransGen (flip Mem) x y → IsSet y

theorem isSet_mk_iff {g : MarkedGraph.{u} A} :
    IsSet (mk g) ↔ g.label g.root = none := Iff.rfl

theorem mk_eq_atom_iff {g : MarkedGraph.{u} A} {a : A} :
    mk g = atom a ↔ g.label g.root = some a := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨R, ⟨hlab, _, _⟩, hroot⟩
    exact hlab g.root PUnit.unit hroot
  · intro hlab_root
    apply Quotient.sound
    refine ⟨fun v _ => v = g.root, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro v _ hv; subst hv; exact hlab_root
    · intro v _ _ hv ⟨hl, _⟩; subst hv; rw [hlab_root] at hl; cases hl
    · intro _ _ _ _ ⟨hl, _⟩; cases hl

theorem isSet_or_exists_atom (x : Hyperset.{u} A) : IsSet x ∨ ∃ a : A, x = atom a := by
  refine Quotient.inductionOn x fun g => ?_
  cases h : g.label g.root with
  | none => exact Or.inl h
  | some a => exact Or.inr ⟨a, mk_eq_atom_iff.mpr h⟩

theorem not_isSet_atom (a : A) : ¬ IsSet (atom a) := by
  change (some a : Option A) ≠ none
  simp

theorem atom_ne_of_isSet {x : Hyperset.{u} A} (hx : IsSet x) (a : A) : atom a ≠ x := by
  intro h; rw [← h] at hx; exact not_isSet_atom a hx

theorem atom_injective {a b : A} (h : atom a = atom b) : a = b :=
  Option.some.inj (mk_eq_atom_iff.mp h)

theorem not_mem_atom (a : A) (x : Hyperset.{u} A) : ¬ Mem x (atom a) := by
  refine Quotient.inductionOn x fun g h => ?_
  rcases h with ⟨_, ⟨hl, _⟩, _⟩
  cases hl

theorem mem_mk_iff {z : Hyperset.{u} A} {g : MarkedGraph.{u} A} :
    Mem z (mk g) ↔ ∃ w, g.MemStep g.root w ∧ z = mk (g.shift w) := by
  refine Quotient.inductionOn z fun gz => ?_
  constructor
  · rintro ⟨w, hw, hbw⟩; exact ⟨w, hw, Quotient.sound hbw⟩
  · rintro ⟨w, hw, heq⟩; exact ⟨w, hw, Quotient.exact heq⟩

theorem mem_of_memStep {g : MarkedGraph.{u} A} {v w : g.Node} (h : g.MemStep v w) :
    Mem (mk (g.shift w)) (mk (g.shift v)) :=
  ⟨w, h, MarkedGraph.Bisim.refl _⟩

theorem isSet_of_mem {x y : Hyperset.{u} A} (h : Mem x y) : IsSet y := by
  rcases isSet_or_exists_atom y with hs | ⟨a, rfl⟩
  · exact hs
  · exact absurd h (not_mem_atom a x)

theorem isSet_pempty_univ (x : Hyperset.{u} PEmpty) : IsSet x := by
  rcases isSet_or_exists_atom x with hs | ⟨a, _⟩
  · exact hs
  · exact a.elim

theorem isPure_pempty_univ (x : Hyperset.{u} PEmpty) : IsPure x :=
  fun y _ => isSet_pempty_univ y

theorem isPure_isSet {x : Hyperset.{u} A} (h : IsPure x) : IsSet x :=
  h x Relation.ReflTransGen.refl

theorem isPure_of_mem {x y : Hyperset.{u} A} (hy : IsPure y) (hxy : Mem x y) : IsPure x :=
  fun z hxz => hy z (Relation.ReflTransGen.head hxy hxz)

theorem isPure_iff {x : Hyperset.{u} A} :
    IsPure x ↔ IsSet x ∧ ∀ y, Mem y x → IsPure y := by
  constructor
  · intro hp
    exact ⟨isPure_isSet hp, fun y hy => isPure_of_mem hp hy⟩
  · rintro ⟨hs, hmem⟩ z hxz
    cases hxz using Relation.ReflTransGen.head_induction_on with
    | refl => exact hs
    | head hstep hrest _ => exact hmem _ hstep z hrest

/-- Hyperset-level bisimulation relation. -/
def IsHypBisim (R : Hyperset.{u} A → Hyperset.{u} A → Prop) : Prop :=
  (∀ x y, R x y → (IsSet x ↔ IsSet y) ∧ (∀ a, x = atom a ↔ y = atom a)) ∧
  (∀ x y z₁, R x y → Mem z₁ x → ∃ z₂, Mem z₂ y ∧ R z₁ z₂) ∧
  (∀ x y z₂, R x y → Mem z₂ y → ∃ z₁, Mem z₁ x ∧ R z₁ z₂)

/-- Coinduction principle for `Hyperset`: bisimilar hypersets are equal (AFA extensionality). -/
theorem bisim_eq {R : Hyperset.{u} A → Hyperset.{u} A → Prop}
    (hR : IsHypBisim R) {x y : Hyperset.{u} A} (hxy : R x y) : x = y := by
  refine Quotient.inductionOn₂ x y (fun g₁ g₂ hxy => ?_) hxy
  rcases hR with ⟨hkind, hforth, hback⟩
  apply Quotient.sound
  refine ⟨fun v₁ v₂ => R (mk (g₁.shift v₁)) (mk (g₂.shift v₂)), ⟨?_, ?_, ?_⟩, hxy⟩
  · intro v₁ v₂ hrv
    rcases hkind _ _ hrv with ⟨hset, hatom⟩
    cases h1 : g₁.label v₁ with
    | none =>
      have hs1 : IsSet (mk (g₁.shift v₁)) := h1
      have hs2 : IsSet (mk (g₂.shift v₂)) := hset.mp hs1
      exact hs2.symm
    | some a =>
      have ha1 : mk (g₁.shift v₁) = atom a := mk_eq_atom_iff.mpr h1
      have ha2 : mk (g₂.shift v₂) = atom a := (hatom a).mp ha1
      exact (mk_eq_atom_iff.mp ha2).symm
  · intro v₁ v₂ w₁ hrv hw₁
    have hmem₁ : Mem (mk (g₁.shift w₁)) (mk (g₁.shift v₁)) := mem_of_memStep hw₁
    rcases hforth _ _ _ hrv hmem₁ with ⟨z₂, hmem₂, hrz⟩
    refine Quotient.inductionOn z₂ (fun gz hmem₂ hrz => ?_) hmem₂ hrz
    rcases hmem₂ with ⟨w₂, hw₂, hbw⟩
    have heq : mk gz = mk (g₂.shift w₂) := Quotient.sound hbw
    change R (mk (g₁.shift w₁)) (mk gz) at hrz
    rw [heq] at hrz
    exact ⟨w₂, hw₂, hrz⟩
  · intro v₁ v₂ w₂ hrv hw₂
    have hmem₂ : Mem (mk (g₂.shift w₂)) (mk (g₂.shift v₂)) := mem_of_memStep hw₂
    rcases hback _ _ _ hrv hmem₂ with ⟨z₁, hmem₁, hrz⟩
    refine Quotient.inductionOn z₁ (fun gz hmem₁ hrz => ?_) hmem₁ hrz
    rcases hmem₁ with ⟨w₁, hw₁, hbw⟩
    have heq : mk gz = mk (g₁.shift w₁) := Quotient.sound hbw
    change R (mk gz) (mk (g₂.shift w₂)) at hrz
    rw [heq] at hrz
    exact ⟨w₁, hw₁, hrz⟩

/-- Axiom of Extensionality for set hypersets. -/
theorem ext_set {x y : Hyperset.{u} A} (hx : IsSet x) (hy : IsSet y)
    (hext : ∀ z, Mem z x ↔ Mem z y) : x = y := by
  refine bisim_eq (R := fun u v => u = v ∨ (u = x ∧ v = y)) ⟨?_, ?_, ?_⟩ (Or.inr ⟨rfl, rfl⟩)
  · rintro u v (rfl | ⟨rfl, rfl⟩)
    · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    · refine ⟨⟨fun _ => hy, fun _ => hx⟩, fun a => ?_⟩
      exact ⟨fun h => absurd h.symm (atom_ne_of_isSet hx a),
             fun h => absurd h.symm (atom_ne_of_isSet hy a)⟩
  · rintro u v z₁ (rfl | ⟨rfl, rfl⟩) hz
    · exact ⟨z₁, hz, Or.inl rfl⟩
    · exact ⟨z₁, (hext z₁).mp hz, Or.inl rfl⟩
  · rintro u v z₂ (rfl | ⟨rfl, rfl⟩) hz
    · exact ⟨z₂, hz, Or.inl rfl⟩
    · exact ⟨z₂, (hext z₂).mpr hz, Or.inl rfl⟩

theorem ext_pempty_univ {x y : Hyperset.{u} PEmpty}
    (hext : ∀ z, Mem z x ↔ Mem z y) : x = y :=
  ext_set (isSet_pempty_univ x) (isSet_pempty_univ y) hext

theorem subset_refl {x : Hyperset.{u} A} (hx : IsSet x) : Subset x x :=
  ⟨hx, fun _ h => h⟩

theorem subset_trans {x y z : Hyperset.{u} A} (hxy : Subset x y) (hyz : Subset y z) :
    Subset x z :=
  ⟨hxy.1, fun w hw => hyz.2 w (hxy.2 w hw)⟩

theorem subset_antisymm {x y : Hyperset.{u} A} (hxy : Subset x y) (hyx : Subset y x) :
    x = y :=
  ext_set hxy.1 hyx.1 (fun z => ⟨hxy.2 z, hyx.2 z⟩)

theorem not_isWF_of_self_mem {x : Hyperset.{u} A} (h : Mem x x) : ¬ IsWF x := by
  intro hwf
  have aux : ∀ y, IsWF y → y ≠ x := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hyx
      subst hyx
      exact ih y h rfl
  exact aux x hwf rfl

theorem not_isWF_of_two_cycle {x y : Hyperset.{u} A} (hxy : Mem x y) (hyx : Mem y x) :
    ¬ IsWF x := by
  intro hwf
  have aux : ∀ z, IsWF z → z ≠ x ∧ z ≠ y := by
    intro z hz
    induction hz with
    | intro z _ ih =>
      refine ⟨?_, ?_⟩
      · intro hzx; subst hzx; exact (ih y hyx).2 rfl
      · intro hzy; subst hzy; exact (ih x hxy).1 rfl
  exact (aux x hwf).1 rfl

end Hyperset

end Indra
