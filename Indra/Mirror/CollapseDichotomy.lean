/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.SolutionLemma
public import Mathlib.Basic.Nontrivial.Defs

/-!
# Collapse Dichotomy for Self-Referential Marked Graphs

This module proves the reachable-subgraph characterizations of collapse to the unique Quine atom
`Ω = {Ω}` and to the uniform-atom fixed point `Ω_{u₀} = {u₀, Ω_{u₀}}`, together with the separation
theorem (`distinct_atom_mutual_net`) showing that pairwise distinct anchors break collapse in any
nontrivial mutual-inclusion network.
-/

@[expose] public section

namespace Indra

universe u

namespace Hyperset

variable {A : Type u}

/-- The unique Quine atom `Ω = {Ω}`. -/
def quineAtom : Hyperset.{u} A :=
  mk ⟨PUnit, fun _ _ => True, fun _ => none, PUnit.unit⟩

theorem isSet_quineAtom : IsSet (quineAtom : Hyperset.{u} A) := rfl

theorem mem_quineAtom_iff (z : Hyperset.{u} A) :
    Mem z (quineAtom : Hyperset.{u} A) ↔ z = quineAtom := by
  refine Quotient.inductionOn z fun gz => ?_
  constructor
  · rintro ⟨_, _, hbw⟩; exact Quotient.sound hbw
  · intro heq; exact ⟨PUnit.unit, ⟨rfl, trivial⟩, Quotient.exact heq⟩

theorem not_isWF_quineAtom : ¬ IsWF (quineAtom : Hyperset.{u} A) :=
  not_isWF_of_self_mem ((mem_quineAtom_iff quineAtom).mpr rfl)

/-- The unique uniform-atom self-containing hyperset `Ω_{u₀} = {u₀, Ω_{u₀}}`. -/
def uniformQuine (u₀ : A) : Hyperset.{u} A :=
  mk ⟨ULift.{u} Bool,
      fun b₁ _ => b₁.down = true,
      fun b => if b.down then none else some u₀,
      ⟨true⟩⟩

theorem isSet_uniformQuine (u₀ : A) : IsSet (uniformQuine u₀) := rfl

theorem mem_uniformQuine_iff (u₀ : A) (z : Hyperset.{u} A) :
    Mem z (uniformQuine u₀) ↔ z = atom u₀ ∨ z = uniformQuine u₀ := by
  rw [uniformQuine, mem_mk_iff]
  constructor
  · rintro ⟨⟨b⟩, _, rfl⟩
    cases b with
    | false => exact Or.inl (mk_eq_atom_iff.mpr rfl)
    | true => exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨false⟩, ⟨rfl, rfl⟩, (mk_eq_atom_iff.mpr rfl).symm⟩
    · exact ⟨⟨true⟩, ⟨rfl, rfl⟩, rfl⟩

theorem not_isWF_uniformQuine (u₀ : A) : ¬ IsWF (uniformQuine u₀) :=
  not_isWF_of_self_mem ((mem_uniformQuine_iff u₀ _).mpr (Or.inr rfl))

/-- **Collapse Characterization (Unlabeled Nets)**: a marked graph denotes the Quine atom `Ω`
if and only if every reachable vertex is a set node with at least one outgoing edge. -/
theorem eq_quineAtom_iff {g : MarkedGraph.{u} A} :
    mk g = quineAtom ↔ ∀ v, g.Reachable v → g.label v = none ∧ ∃ w, g.edge v w := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨R, ⟨hlab, hforth, hback⟩, hroot⟩
    have hrel : ∀ v, g.Reachable v → R v PUnit.unit := by
      intro v hv
      induction hv with
      | refl => exact hroot
      | tail _ hvw ih =>
        rcases hforth _ PUnit.unit _ ih hvw with ⟨⟨⟩, _, hr⟩
        exact hr
    intro v hv
    have hr := hrel v hv
    refine ⟨hlab v PUnit.unit hr, ?_⟩
    rcases hback v PUnit.unit PUnit.unit hr ⟨rfl, trivial⟩ with ⟨w, ⟨_, hw⟩, _⟩
    exact ⟨w, hw⟩
  · intro h
    apply Quotient.sound
    refine ⟨fun v _ => g.Reachable v, ⟨?_, ?_, ?_⟩, g.reachable_root⟩
    · intro v _ hv; exact (h v hv).1
    · intro v _ w hv hvw; exact ⟨PUnit.unit, ⟨rfl, trivial⟩, hv.step hvw⟩
    · intro v _ _ hv _
      rcases h v hv with ⟨hl, w, hw⟩
      exact ⟨w, ⟨hl, hw⟩, hv.step ⟨hl, hw⟩⟩

/-- Global corollary of `eq_quineAtom_iff` when all vertices satisfy the condition. -/
theorem collapse_to_quineAtom (g : MarkedGraph.{u} A)
    (hset : ∀ v, g.label v = none)
    (htotal : ∀ v, ∃ w, g.edge v w) :
    mk g = quineAtom :=
  eq_quineAtom_iff.mpr (fun v _ => ⟨hset v, htotal v⟩)

/-- **Collapse Characterization (Uniform-Atom Nets)**: a marked graph denotes `Ω_{u₀}` if and only
if its root is a set node and every reachable vertex is either labeled `some u₀` or is a set node
whose outgoing edges go solely to set nodes or `u₀`-atoms, with at least one of each. -/
theorem eq_uniformQuine_iff {g : MarkedGraph.{u} A} {u₀ : A} :
    mk g = uniformQuine u₀ ↔
      g.label g.root = none ∧
      ∀ v, g.Reachable v →
        (g.label v = none ∧
          (∀ w, g.edge v w → g.label w = none ∨ g.label w = some u₀) ∧
          (∃ w, g.edge v w ∧ g.label w = some u₀) ∧
          (∃ w, g.edge v w ∧ g.label w = none)) ∨
        g.label v = some u₀ := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨R, ⟨hlab, hforth, hback⟩, hroot⟩
    have hrel : ∀ v, g.Reachable v → ∃ b : ULift.{u} Bool, R v b := by
      intro v hv
      induction hv with
      | refl => exact ⟨⟨true⟩, hroot⟩
      | tail _ hvw ih =>
        rcases ih with ⟨b, hrb⟩
        rcases hforth _ b _ hrb hvw with ⟨b', _, hrb'⟩
        exact ⟨b', hrb'⟩
    refine ⟨hlab g.root ⟨true⟩ hroot, fun v hv => ?_⟩
    rcases hrel v hv with ⟨⟨b⟩, hrb⟩
    cases b with
    | false => exact Or.inr (hlab v ⟨false⟩ hrb)
    | true =>
      have hlv : g.label v = none := hlab v ⟨true⟩ hrb
      refine Or.inl ⟨hlv, ?_, ?_, ?_⟩
      · intro w hw
        rcases hforth v ⟨true⟩ w hrb ⟨hlv, hw⟩ with ⟨⟨b'⟩, _, hrb'⟩
        have hlw := hlab w ⟨b'⟩ hrb'
        cases b' with
        | true => exact Or.inl hlw
        | false => exact Or.inr hlw
      · rcases hback v ⟨true⟩ ⟨false⟩ hrb ⟨rfl, rfl⟩ with ⟨w, ⟨_, hw⟩, hrb'⟩
        exact ⟨w, hw, hlab w ⟨false⟩ hrb'⟩
      · rcases hback v ⟨true⟩ ⟨true⟩ hrb ⟨rfl, rfl⟩ with ⟨w, ⟨_, hw⟩, hrb'⟩
        exact ⟨w, hw, hlab w ⟨true⟩ hrb'⟩
  · rintro ⟨hroot, h⟩
    apply Quotient.sound
    refine ⟨fun v b => g.Reachable v ∧
        ((b.down = true ∧ g.label v = none) ∨ (b.down = false ∧ g.label v = some u₀)),
      ⟨?_, ?_, ?_⟩, ⟨g.reachable_root, Or.inl ⟨rfl, hroot⟩⟩⟩
    · rintro v ⟨b⟩ ⟨_, ⟨hbt, hl⟩ | ⟨hbf, hl⟩⟩
      · dsimp at hbt; subst hbt; exact hl
      · dsimp at hbf; subst hbf; exact hl
    · rintro v ⟨b⟩ w ⟨hv, ⟨hbt, _⟩ | ⟨_, hl⟩⟩ ⟨hlv, hw⟩
      · dsimp at hbt; subst hbt
        have hv_spec : g.label v = none ∧
            (∀ w, g.edge v w → g.label w = none ∨ g.label w = some u₀) ∧
            (∃ w, g.edge v w ∧ g.label w = some u₀) ∧
            (∃ w, g.edge v w ∧ g.label w = none) := by
          rcases h v hv with hleft | hright
          · exact hleft
          · rw [hright] at hlv; cases hlv
        rcases hv_spec.2.1 w hw with hwn | hwa
        · exact ⟨⟨true⟩, ⟨rfl, rfl⟩, ⟨hv.step ⟨hlv, hw⟩, Or.inl ⟨rfl, hwn⟩⟩⟩
        · exact ⟨⟨false⟩, ⟨rfl, rfl⟩, ⟨hv.step ⟨hlv, hw⟩, Or.inr ⟨rfl, hwa⟩⟩⟩
      · rw [hl] at hlv; cases hlv
    · rintro v ⟨b⟩ ⟨b'⟩ ⟨hv, ⟨_, hlv⟩ | ⟨hbf, _⟩⟩ ⟨hb, _⟩
      · have hv_spec : g.label v = none ∧
            (∀ w, g.edge v w → g.label w = none ∨ g.label w = some u₀) ∧
            (∃ w, g.edge v w ∧ g.label w = some u₀) ∧
            (∃ w, g.edge v w ∧ g.label w = none) := by
          rcases h v hv with hleft | hright
          · exact hleft
          · rw [hright] at hlv; cases hlv
        cases b' with
        | true =>
          rcases hv_spec.2.2.2 with ⟨w, hw, hwn⟩
          exact ⟨w, ⟨hlv, hw⟩, ⟨hv.step ⟨hlv, hw⟩, Or.inl ⟨rfl, hwn⟩⟩⟩
        | false =>
          rcases hv_spec.2.2.1 with ⟨w, hw, hwa⟩
          exact ⟨w, ⟨hlv, hw⟩, ⟨hv.step ⟨hlv, hw⟩, Or.inr ⟨rfl, hwa⟩⟩⟩
      · dsimp at hbf; subst hbf; cases hb

/-- Global corollary of `eq_uniformQuine_iff` when all vertices satisfy the condition. -/
theorem collapse_uniform_atom (u₀ : A) (g : MarkedGraph.{u} A)
    (hroot : g.label g.root = none)
    (hlabel : ∀ v, g.label v = none ∨ g.label v = some u₀)
    (hset_has_atom : ∀ v, g.label v = none → ∃ w, g.edge v w ∧ g.label w = some u₀)
    (hset_has_set : ∀ v, g.label v = none → ∃ w, g.edge v w ∧ g.label w = none) :
    mk g = uniformQuine u₀ := by
  refine eq_uniformQuine_iff.mpr ⟨hroot, fun v _ => ?_⟩
  rcases hlabel v with hvn | hva
  · exact Or.inl ⟨hvn, fun w _ => hlabel w, hset_has_atom v hvn, hset_has_set v hvn⟩
  · exact Or.inr hva

/-- **Distinct-Atom Mutual Inclusion Network**: for any nontrivial index type `I : Type u` and
injective anchor map `anchor : I → A`, the unique solution to
`x i = {atom (anchor i)} ∪ {x j | j ≠ i}` consists of pairwise distinct non-well-founded sets
distinguished directly by their anchors. -/
theorem distinct_atom_mutual_net (I : Type u) [Nontrivial I] (anchor : I → A)
    (hinv : Function.Injective anchor) :
    ∃! x : I → Hyperset.{u} A,
      (∀ i, IsSet (x i) ∧
        ∀ z, Mem z (x i) ↔ z = atom (anchor i) ∨ ∃ j, j ≠ i ∧ z = x j) ∧
      (∀ i, ¬ IsWF (x i)) ∧
      ∀ i j, i ≠ j →
        Mem (x j) (x i) ∧ x i ≠ x j ∧
        Mem (atom (anchor i)) (x i) ∧ ¬ Mem (atom (anchor i)) (x j) := by
  let sys : FlatSystem.{u} A I :=
    { edge := fun i j => j ≠ i
      Param := fun _ => PUnit
      param := fun i _ => atom (anchor i) }
  have hsol_iff : ∀ x : I → Hyperset.{u} A,
      IsSolution sys x ↔
        ∀ i, IsSet (x i) ∧
          ∀ z, Mem z (x i) ↔ z = atom (anchor i) ∨ ∃ j, j ≠ i ∧ z = x j := by
    intro x
    constructor
    · intro hx i
      refine ⟨(hx i).1, fun z => ?_⟩
      rw [(hx i).2 z]
      exact ⟨fun h => h.elim Or.inr (fun ⟨_, hz⟩ => Or.inl hz),
             fun h => h.elim (fun hz => Or.inr ⟨PUnit.unit, hz⟩) Or.inl⟩
    · intro hx i
      refine ⟨(hx i).1, fun z => ?_⟩
      rw [(hx i).2 z]
      exact ⟨fun h => h.elim (fun hz => Or.inr ⟨PUnit.unit, hz⟩) Or.inl,
             fun h => h.elim Or.inr (fun ⟨_, hz⟩ => Or.inl hz)⟩
  rcases solution_exists sys with ⟨sol, hsol⟩
  have heq_sol := (hsol_iff sol).mp hsol
  refine ⟨sol, ⟨heq_sol, ?_, ?_⟩, ?_⟩
  · intro i
    rcases exists_ne i with ⟨j, hji⟩
    have hmem_ji : Mem (sol j) (sol i) := ((heq_sol i).2 (sol j)).mpr (Or.inr ⟨j, hji, rfl⟩)
    have hmem_ij : Mem (sol i) (sol j) := ((heq_sol j).2 (sol i)).mpr (Or.inr ⟨i, hji.symm, rfl⟩)
    exact not_isWF_of_two_cycle hmem_ij hmem_ji
  · intro i j hij
    have hmem_ji : Mem (sol j) (sol i) := ((heq_sol i).2 (sol j)).mpr (Or.inr ⟨j, hij.symm, rfl⟩)
    have hmem_ai : Mem (atom (anchor i)) (sol i) := ((heq_sol i).2 _).mpr (Or.inl rfl)
    have hnot_aj : ¬ Mem (atom (anchor i)) (sol j) := by
      intro hm
      rcases ((heq_sol j).2 _).mp hm with ha | ⟨k, _, hk⟩
      · exact hij (hinv (atom_injective ha))
      · exact atom_ne_of_isSet (heq_sol k).1 (anchor i) hk
    have hne : sol i ≠ sol j := fun h => hnot_aj (h ▸ hmem_ai)
    exact ⟨hmem_ji, hne, hmem_ai, hnot_aj⟩
  · rintro y ⟨hy, _, _⟩
    exact solution_unique ((hsol_iff y).mpr hy) hsol

/-- Concrete non-vacuous witness of `distinct_atom_mutual_net` for two distinct atoms `uA ≠ uM`. -/
theorem two_atom_mutual_witness {uA uM : A} (hne : uA ≠ uM) :
    ∃ xA xM : Hyperset.{u} A,
      IsSet xA ∧ IsSet xM ∧
      ¬ IsWF xA ∧ ¬ IsWF xM ∧
      Mem xM xA ∧ Mem xA xM ∧
      xA ≠ xM ∧
      Mem (atom uA) xA ∧ ¬ Mem (atom uA) xM ∧
      Mem (atom uM) xM ∧ ¬ Mem (atom uM) xA := by
  let anchor : ULift.{u} Bool → A := fun b => if b.down then uM else uA
  have hinv : Function.Injective anchor := by
    rintro ⟨a⟩ ⟨b⟩ hab
    cases a <;> cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  have : Nontrivial (ULift.{u} Bool) := ⟨⟨false⟩, ⟨true⟩, fun h => by cases h⟩
  rcases distinct_atom_mutual_net (ULift.{u} Bool) anchor hinv with ⟨x, ⟨hx, hwf, hsep⟩, _⟩
  have hf_ne_t : (⟨false⟩ : ULift.{u} Bool) ≠ ⟨true⟩ := fun h => by cases h
  have hft := hsep ⟨false⟩ ⟨true⟩ hf_ne_t
  have htf := hsep ⟨true⟩ ⟨false⟩ hf_ne_t.symm
  exact ⟨x ⟨false⟩, x ⟨true⟩, (hx ⟨false⟩).1, (hx ⟨true⟩).1,
    hwf ⟨false⟩, hwf ⟨true⟩, hft.1, htf.1, hft.2.1,
    hft.2.2.1, hft.2.2.2, htf.2.2.1, htf.2.2.2⟩

end Hyperset

end Indra
