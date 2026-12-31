/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Mirror.CollapseDichotomy
public import Indra.Expansion.ModalLogic

/-!
# Counter-Free 2-Atom Modal-Depth Expansion

This module constructs the counter-free 2-atom mutual-inclusion spiral `indraSpiral` purely via
Aczel's `solution_exists`, proves that:
1. every stage is mutually inclusive and non-well-founded (`indraSpiral_mutual_mem`,
   `indraSpiral_not_wf`),
2. identifying the two atoms collapses every stage to `uniformQuine uA`
   (`indraSpiral_collapse_of_eq`), and
3. for distinct atoms `uA ≠ uM`, exact Hennessy-Milner modal depth characterizes both tracks
   (`indraSpiral_modalDepth_iff`, `indraSpiral_macro_modalDepth_iff`), separating all nodes across
   all stages (`indraSpiral_all_distinct`).
-/

@[expose] public section

namespace Indra

universe u

namespace Expansion

open Hyperset

variable {A : Type u}

/-- One step of the 2-atom mutual-inclusion spiral via Aczel's Solution Lemma:
- at `none`: `A₀ = {uA, M₀}`, `M₀ = {uM, A₀}`;
- at `some (A_n, M_n)`: `A_{n+1} = {uA, A_n, M_{n+1}}`, `M_{n+1} = {uM, M_n, A_{n+1}}`. -/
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

theorem indraSpiralStep_spec (uA uM : A) (prev : Option (Hyperset.{u} A × Hyperset.{u} A)) :
    let (aS, mS) := indraSpiralStep uA uM prev
    IsSet aS ∧ IsSet mS ∧
    (∀ z, Mem z aS ↔ z = mS ∨ z = atom uA ∨ ∃ p, prev = some p ∧ z = p.1) ∧
    (∀ z, Mem z mS ↔ z = aS ∨ z = atom uM ∨ ∃ p, prev = some p ∧ z = p.2) := by
  dsimp only [indraSpiralStep]
  have h := Classical.choose_spec (solution_exists
    ({ edge := fun i j : ULift.{u} Bool => i.down ≠ j.down
       Param := fun _ => ULift.{u} (Option Unit)
       param := fun i p =>
         match i.down, p.down, prev with
         | false, none, _ => atom uA
         | true, none, _ => atom uM
         | false, some (), none => atom uA
         | true, some (), none => atom uM
         | false, some (), some (prevA, _) => prevA
         | true, some (), some (_, prevM) => prevM } : FlatSystem.{u} A (ULift.{u} Bool)))
  refine ⟨(h ⟨false⟩).1, (h ⟨true⟩).1, ?_, ?_⟩
  · intro z
    rw [(h ⟨false⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
      · cases j with
        | false => exact absurd rfl hij
        | true => exact Or.inl rfl
      · cases p with
        | none => exact Or.inr (Or.inl rfl)
        | some u =>
          cases prev with
          | none => exact Or.inr (Or.inl rfl)
          | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
    · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
      · exact Or.inl ⟨⟨true⟩, by simp, rfl⟩
      · exact Or.inr ⟨⟨none⟩, rfl⟩
      · refine Or.inr ⟨⟨some ()⟩, ?_⟩
        simp [hprev]
  · intro z
    rw [(h ⟨true⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
      · cases j with
        | false => exact Or.inl rfl
        | true => exact absurd rfl hij
      · cases p with
        | none => exact Or.inr (Or.inl rfl)
        | some u =>
          cases prev with
          | none => exact Or.inr (Or.inl rfl)
          | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
    · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
      · exact Or.inl ⟨⟨false⟩, by simp, rfl⟩
      · exact Or.inr ⟨⟨none⟩, rfl⟩
      · refine Or.inr ⟨⟨some ()⟩, ?_⟩
        simp [hprev]

/-- The counter-free 2-atom mutual-inclusion spiral `(A n, M n)`. -/
noncomputable def indraSpiral (uA uM : A) : Nat → Hyperset.{u} A × Hyperset.{u} A
  | 0 => indraSpiralStep uA uM none
  | n + 1 => indraSpiralStep uA uM (some (indraSpiral uA uM n))

theorem indraSpiral_isSet (uA uM : A) (n : Nat) :
    IsSet (indraSpiral uA uM n).1 ∧ IsSet (indraSpiral uA uM n).2 := by
  cases n with
  | zero =>
    have hs := indraSpiralStep_spec uA uM none
    exact ⟨hs.1, hs.2.1⟩
  | succ k =>
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM k))
    exact ⟨hs.1, hs.2.1⟩

theorem indraSpiral_mutual_mem (uA uM : A) (n : Nat) :
    Mem (indraSpiral uA uM n).2 (indraSpiral uA uM n).1 ∧
    Mem (indraSpiral uA uM n).1 (indraSpiral uA uM n).2 := by
  cases n with
  | zero =>
    have hs := indraSpiralStep_spec uA uM none
    exact ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl)⟩
  | succ k =>
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM k))
    exact ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl)⟩

theorem indraSpiral_not_wf (uA uM : A) (n : Nat) :
    ¬ IsWF (indraSpiral uA uM n).1 ∧ ¬ IsWF (indraSpiral uA uM n).2 := by
  rcases indraSpiral_mutual_mem uA uM n with ⟨hMA, hAM⟩
  exact ⟨not_isWF_of_two_cycle hAM hMA, not_isWF_of_two_cycle hMA hAM⟩

private theorem indraSpiralStep_collapse_aux (uA : A)
    (prev : Option (Hyperset.{u} A × Hyperset.{u} A))
    (hprev : prev = none ∨ prev = some (uniformQuine uA, uniformQuine uA)) :
    indraSpiralStep uA uA prev = (uniformQuine uA, uniformQuine uA) := by
  have hs := indraSpiralStep_spec uA uA prev
  cases hpair : indraSpiralStep uA uA prev with
  | mk aS mS =>
  rw [hpair] at hs
  dsimp only at hs
  have hR : IsHypBisim (fun x y => x = y ∨ (x = aS ∧ y = uniformQuine uA) ∨
      (x = mS ∧ y = uniformQuine uA)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
      · exact ⟨⟨fun _ => isSet_uniformQuine uA, fun _ => hs.1⟩, fun a =>
          ⟨fun h => absurd h.symm (atom_ne_of_isSet hs.1 a),
           fun h => absurd h.symm (atom_ne_of_isSet (isSet_uniformQuine uA) a)⟩⟩
      · exact ⟨⟨fun _ => isSet_uniformQuine uA, fun _ => hs.2.1⟩, fun a =>
          ⟨fun h => absurd h.symm (atom_ne_of_isSet hs.2.1 a),
           fun h => absurd h.symm (atom_ne_of_isSet (isSet_uniformQuine uA) a)⟩⟩
    · rintro x y z₁ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hz
      · exact ⟨z₁, hz, Or.inl rfl⟩
      · rcases (hs.2.2.1 z₁).mp hz with rfl | rfl | ⟨p, hp, rfl⟩
        · exact ⟨uniformQuine uA, (mem_uniformQuine_iff uA _).mpr (Or.inr rfl),
            Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨atom uA, (mem_uniformQuine_iff uA _).mpr (Or.inl rfl), Or.inl rfl⟩
        · rcases hprev with hn | hq
          · rw [hn] at hp; cases hp
          · rw [hq] at hp; cases hp
            exact ⟨uniformQuine uA, (mem_uniformQuine_iff uA _).mpr (Or.inr rfl), Or.inl rfl⟩
      · rcases (hs.2.2.2 z₁).mp hz with rfl | rfl | ⟨p, hp, rfl⟩
        · exact ⟨uniformQuine uA, (mem_uniformQuine_iff uA _).mpr (Or.inr rfl),
            Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨atom uA, (mem_uniformQuine_iff uA _).mpr (Or.inl rfl), Or.inl rfl⟩
        · rcases hprev with hn | hq
          · rw [hn] at hp; cases hp
          · rw [hq] at hp; cases hp
            exact ⟨uniformQuine uA, (mem_uniformQuine_iff uA _).mpr (Or.inr rfl), Or.inl rfl⟩
    · rintro x y z₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hz
      · exact ⟨z₂, hz, Or.inl rfl⟩
      · rcases (mem_uniformQuine_iff uA z₂).mp hz with rfl | rfl
        · exact ⟨atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rcases (mem_uniformQuine_iff uA z₂).mp hz with rfl | rfl
        · exact ⟨atom uA, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  exact Prod.ext (bisim_eq hR (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (bisim_eq hR (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- If the two atoms coincide, every stage of `indraSpiral` collapses to `uniformQuine uA`. -/
theorem indraSpiral_collapse_of_eq {uA uM : A} (heq : uA = uM) (n : Nat) :
    indraSpiral uA uM n = (uniformQuine uA, uniformQuine uA) := by
  subst heq
  induction n with
  | zero => exact indraSpiralStep_collapse_aux uA none (Or.inl rfl)
  | succ k ih =>
    change indraSpiralStep uA uA (some (indraSpiral uA uA k)) = _
    rw [ih]
    exact indraSpiralStep_collapse_aux uA _ (Or.inr rfl)

theorem not_mem_atom_macro {uA uM : A} (hne : uA ≠ uM) (n : Nat) :
    ¬ Mem (atom uA) (indraSpiral uA uM n).2 := by
  cases n with
  | zero =>
    have hs := indraSpiralStep_spec uA uM none
    intro hm
    rcases (hs.2.2.2 _).mp hm with h1 | h2 | ⟨_, hprev, _⟩
    · exact atom_ne_of_isSet hs.1 uA h1
    · exact hne (atom_injective h2)
    · cases hprev
  | succ k =>
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM k))
    intro hm
    rcases (hs.2.2.2 _).mp hm with h1 | h2 | ⟨_, hprev, h3⟩
    · exact atom_ne_of_isSet hs.1 uA h1
    · exact hne (atom_injective h2)
    · cases hprev
      exact atom_ne_of_isSet (indraSpiral_isSet uA uM k).2 uA h3

theorem not_mem_atom_agent {uA uM : A} (hne : uA ≠ uM) (n : Nat) :
    ¬ Mem (atom uM) (indraSpiral uA uM n).1 := by
  cases n with
  | zero =>
    have hs := indraSpiralStep_spec uA uM none
    intro hm
    rcases (hs.2.2.1 _).mp hm with h1 | h2 | ⟨_, hprev, _⟩
    · exact atom_ne_of_isSet hs.2.1 uM h1
    · exact hne.symm (atom_injective h2)
    · cases hprev
  | succ k =>
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM k))
    intro hm
    rcases (hs.2.2.1 _).mp hm with h1 | h2 | ⟨_, hprev, h3⟩
    · exact atom_ne_of_isSet hs.2.1 uM h1
    · exact hne.symm (atom_injective h2)
    · cases hprev
      exact atom_ne_of_isSet (indraSpiral_isSet uA uM k).1 uM h3

/-- **Exact Modal-Depth Characterization (Agent Track)**: for `uA ≠ uM`, `(A n)` satisfies
`depthFormula uA k` iff `k ≤ n`. -/
theorem indraSpiral_modalDepth_iff {uA uM : A} (hne : uA ≠ uM) :
    ∀ n k, (depthFormula uA k).sat (indraSpiral uA uM n).1 ↔ k ≤ n
  | 0, 0 => by
    have hs := indraSpiralStep_spec uA uM none
    exact ⟨fun _ => Nat.le_refl 0, fun _ => ⟨atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
  | 0, k + 1 => by
    have hs := indraSpiralStep_spec uA uM none
    constructor
    · rintro ⟨_, y, hy, hmd⟩
      have hbase := depthFormula_implies_mem_atom hmd
      rcases (hs.2.2.1 y).mp hy with rfl | rfl | ⟨_, hprev, _⟩
      · exact absurd hbase (not_mem_atom_macro hne 0)
      · exact absurd hbase (not_mem_atom uA (atom uA))
      · cases hprev
    · intro hle; exact absurd hle (Nat.not_succ_le_zero k)
  | n + 1, 0 => by
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM n))
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
  | n + 1, k + 1 => by
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM n))
    have ih := indraSpiral_modalDepth_iff hne n k
    constructor
    · rintro ⟨_, y, hy, hmd⟩
      have hbase := depthFormula_implies_mem_atom hmd
      rcases (hs.2.2.1 y).mp hy with rfl | rfl | ⟨_, hprev, rfl⟩
      · exact absurd hbase (not_mem_atom_macro hne (n + 1))
      · exact absurd hbase (not_mem_atom uA (atom uA))
      · cases hprev
        exact Nat.succ_le_succ (ih.mp hmd)
    · intro hle
      refine ⟨⟨atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), rfl⟩,
        (indraSpiral uA uM n).1,
        (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨indraSpiral uA uM n, rfl, rfl⟩)),
        ih.mpr (Nat.le_of_succ_le_succ hle)⟩

/-- **Exact Modal-Depth Characterization (Macro Track)**: for `uA ≠ uM`, `(M n)` satisfies
`depthFormula uM k` iff `k ≤ n`. -/
theorem indraSpiral_macro_modalDepth_iff {uA uM : A} (hne : uA ≠ uM) :
    ∀ n k, (depthFormula uM k).sat (indraSpiral uA uM n).2 ↔ k ≤ n
  | 0, 0 => by
    have hs := indraSpiralStep_spec uA uM none
    exact ⟨fun _ => Nat.le_refl 0, fun _ => ⟨atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
  | 0, k + 1 => by
    have hs := indraSpiralStep_spec uA uM none
    constructor
    · rintro ⟨_, y, hy, hmd⟩
      have hbase := depthFormula_implies_mem_atom hmd
      rcases (hs.2.2.2 y).mp hy with rfl | rfl | ⟨_, hprev, _⟩
      · exact absurd hbase (not_mem_atom_agent hne 0)
      · exact absurd hbase (not_mem_atom uM (atom uM))
      · cases hprev
    · intro hle; exact absurd hle (Nat.not_succ_le_zero k)
  | n + 1, 0 => by
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM n))
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
  | n + 1, k + 1 => by
    have hs := indraSpiralStep_spec uA uM (some (indraSpiral uA uM n))
    have ih := indraSpiral_macro_modalDepth_iff hne n k
    constructor
    · rintro ⟨_, y, hy, hmd⟩
      have hbase := depthFormula_implies_mem_atom hmd
      rcases (hs.2.2.2 y).mp hy with rfl | rfl | ⟨_, hprev, rfl⟩
      · exact absurd hbase (not_mem_atom_agent hne (n + 1))
      · exact absurd hbase (not_mem_atom uM (atom uM))
      · cases hprev
        exact Nat.succ_le_succ (ih.mp hmd)
    · intro hle
      refine ⟨⟨atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), rfl⟩,
        (indraSpiral uA uM n).2,
        (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨indraSpiral uA uM n, rfl, rfl⟩)),
        ih.mpr (Nat.le_of_succ_le_succ hle)⟩

/-- **Global Pairwise Distinctness**: for `uA ≠ uM`, all agent nodes across stages are distinct,
all macro nodes across stages are distinct, and no agent node equals any macro node. -/
theorem indraSpiral_all_distinct {uA uM : A} (hne : uA ≠ uM) :
    (∀ k n, k < n →
      (indraSpiral uA uM n).1 ≠ (indraSpiral uA uM k).1 ∧
      (indraSpiral uA uM n).2 ≠ (indraSpiral uA uM k).2) ∧
    ∀ n k, (indraSpiral uA uM n).1 ≠ (indraSpiral uA uM k).2 := by
  refine ⟨fun k n hkn => ⟨?_, ?_⟩, fun n k heq => ?_⟩
  · intro heq
    have h1 := (indraSpiral_modalDepth_iff hne n n).mpr (Nat.le_refl n)
    rw [heq] at h1
    exact Nat.not_le_of_gt hkn ((indraSpiral_modalDepth_iff hne k n).mp h1)
  · intro heq
    have h1 := (indraSpiral_macro_modalDepth_iff hne n n).mpr (Nat.le_refl n)
    rw [heq] at h1
    exact Nat.not_le_of_gt hkn ((indraSpiral_macro_modalDepth_iff hne k n).mp h1)
  · have hmem : Mem (atom uA) (indraSpiral uA uM n).1 :=
      depthFormula_implies_mem_atom ((indraSpiral_modalDepth_iff hne n 0).mpr (Nat.zero_le n))
    rw [heq] at hmem
    exact not_mem_atom_macro hne k hmem

end Expansion

end Indra
