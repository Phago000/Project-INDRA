/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Mathlib.Order.FixedPoints.Kleene
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Situation-Augmented Neighborhood Frames and Barwise's Three Views of Common Knowledge

This module formalizes the core epistemic framework of Project INDRA (`M4`), following
Barwise (1988), "Three Views of Common Knowledge":

1. **Situation-Augmented Neighborhood Frames (`SitFrame`)**: A nonempty agent index type `I`,
   per-agent monotone, necessary, and veridical knowledge operators `K : I → Set W → Set W`,
   and a situation extension map `ext : Sit → Set W`.
2. **Three Views of Common Knowledge**:
   - `CK_iter`: the iterated everyone-knows view `w ∈ ⋂ n, E^[n] P`,
   - `CK_fix`: the greatest fixed-point view `w ∈ (stepHom P).gfp`,
   - `CK_shared`: the shared-situation view `∃ s, w ∈ ext s ∧ ext s ⊆ P ∧ ext s ⊆ E (ext s)`.
   The general hierarchy `CK_shared → CK_fix → CK_iter` always holds.
3. **Theorem 4A — Strict 3-Way Separation**:
   - `s4CounterFrame` is a full 2-agent S4 topological interior frame (obeying monotonicity,
     necessity, T, 4, and finite conjunctivity C) on `Option ℕ` separating
     `CK_fix ⊊ CK_iter` at `w = none` (closure ordinal `ω + 1`).
   - `s5OpaqueFrame` is a full S5 frame on `Bool` with opaque singleton situations separating
     `CK_shared ⊊ CK_fix`.
4. **Theorem 4B — Non-Circular 3-Way Convergence**:
   - On any reflexive Kripke frame `ofKripke R hrefl` (finite or infinite) with canonical
     relational situations `ext w₀ = {v | ReflTransGen (⋃ᵢ R i) w₀ v}`, all three views agree.
   - On any finite monotone neighborhood frame (`[Finite W]`), `CK_iter ↔ CK_fix` via Kleene's
     fixed-point theorem, and under structural situation-completeness
     `∀ X, X ⊆ E X → ∃ s, ext s = X`, all three views agree.
-/

@[expose] public section

namespace Indra.Epistemic

/-- A situation-augmented neighborhood frame.
The agent index type `I` is required to be nonempty so that the derived everyone-knows operator
`E X = ⋂ i, K i X` inherits veridicality (`E X ⊆ X`). -/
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

namespace SitFrame

variable {I W Sit : Type*} (F : SitFrame I W Sit)

/-- The everyone-knows operator: `E X = ⋂ i, K i X`. -/
def E (X : Set W) : Set W :=
  ⋂ i, F.K i X

@[simp]
theorem mem_E {X : Set W} {w : W} : w ∈ F.E X ↔ ∀ i, w ∈ F.K i X :=
  Set.mem_iInter

/-- `E` is monotone. -/
theorem E_mono {X Y : Set W} (h : X ⊆ Y) : F.E X ⊆ F.E Y := by
  intro w hw
  rw [F.mem_E] at hw ⊢
  intro i
  exact F.K_mono i h (hw i)

/-- `E` preserves `Set.univ`. -/
@[simp]
theorem E_univ : F.E Set.univ = Set.univ := by
  ext w
  simp [E, F.K_univ]

/-- `E` is veridical (`E X ⊆ X`), using `F.nonempty_agents`. -/
theorem E_subset (X : Set W) : F.E X ⊆ X := by
  obtain ⟨i₀⟩ := F.nonempty_agents
  intro w hw
  exact F.K_veridical i₀ X (F.mem_E.mp hw i₀)

/-- Every iterate `E^[n] P` is contained in `P`. -/
theorem E_iterate_subset (P : Set W) : ∀ n : ℕ, (F.E)^[n] P ⊆ P
  | 0 => Set.Subset.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (F.E_subset _).trans (E_iterate_subset P n)

/-- The monotone fixed-point operator `X ↦ P ∩ E X`. -/
def stepHom (P : Set W) : Set W →o Set W where
  toFun X := P ∩ F.E X
  monotone' _ _ h := Set.inter_subset_inter_right P (F.E_mono h)

@[simp]
theorem stepHom_apply (P X : Set W) : F.stepHom P X = P ∩ F.E X := rfl

/-- The iterated view of common knowledge: `w ∈ ⋂ n : ℕ, E^[n] P`. -/
def CK_iter (w : W) (P : Set W) : Prop :=
  w ∈ ⋂ n : ℕ, (F.E)^[n] P

/-- The greatest fixed-point view of common knowledge: `w ∈ (stepHom P).gfp`. -/
def CK_fix (w : W) (P : Set W) : Prop :=
  w ∈ (F.stepHom P).gfp

/-- The shared-situation view of common knowledge. -/
def CK_shared (w : W) (P : Set W) : Prop :=
  ∃ s : Sit, w ∈ F.ext s ∧ F.ext s ⊆ P ∧ F.ext s ⊆ F.E (F.ext s)

/-- Successor iterates of `stepHom P` starting from `Set.univ` match iterates of `E` from `P`. -/
theorem iterate_stepHom_succ (P : Set W) :
    ∀ n : ℕ, (F.stepHom P)^[n + 1] Set.univ = (F.E)^[n] P
  | 0 => by
    simp [stepHom_apply, F.E_univ]
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_stepHom_succ P n, stepHom_apply,
      Function.iterate_succ_apply']
    exact Set.inter_eq_right.mpr ((F.E_subset _).trans (F.E_iterate_subset P n))

/-- The iterated common knowledge set equals the countable infimum of `stepHom P` iterates. -/
theorem ck_iter_eq_sInf_iterate (P : Set W) :
    {w | F.CK_iter w P} = ⨅ n : ℕ, (F.stepHom P)^[n] Set.univ := by
  ext w
  simp only [Set.mem_ofPred_eq, CK_iter, Set.mem_iInter, Set.iInf_eq_iInter]
  constructor
  · intro hw n
    cases n with
    | zero => simp
    | succ m =>
      rw [F.iterate_stepHom_succ P m]
      exact hw m
  · intro hw m
    rw [← F.iterate_stepHom_succ P m]
    exact hw (m + 1)

/-- Coinductive fixed-point equation for `CK_fix`. -/
theorem ck_fix_eq_self (P : Set W) :
    {w | F.CK_fix w P} = P ∩ F.E {w | F.CK_fix w P} := by
  change (F.stepHom P).gfp = F.stepHom P (F.stepHom P).gfp
  exact (F.stepHom P).map_gfp.symm

/-- Shared-situation common knowledge always implies fixed-point common knowledge. -/
theorem ck_shared_implies_ck_fix (w : W) (P : Set W) (h : F.CK_shared w P) :
    F.CK_fix w P := by
  obtain ⟨s, hw, hP, hE⟩ := h
  have hle : F.ext s ≤ F.stepHom P (F.ext s) := Set.subset_inter hP hE
  exact OrderHom.le_gfp (F.stepHom P) hle hw

/-- Fixed-point common knowledge always implies iterated common knowledge. -/
theorem ck_fix_implies_ck_iter (w : W) (P : Set W) (h : F.CK_fix w P) :
    F.CK_iter w P := by
  have hsub : ∀ n : ℕ, (F.stepHom P).gfp ⊆ (F.E)^[n] P := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hv' : v ∈ P ∩ F.E {u | F.CK_fix u P} := F.ck_fix_eq_self P ▸ hv
      exact hv'.1
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      have hv' : v ∈ P ∩ F.E {u | F.CK_fix u P} := F.ck_fix_eq_self P ▸ hv
      exact F.E_mono ih hv'.2
  exact Set.mem_iInter.mpr fun n => hsub n h

/-- Full S4 topological interior frame predicate: positive introspection (4) and
finite conjunctivity (C), in addition to monotonicity, necessity, and veridicality (T). -/
def IsS4Frame : Prop :=
  (∀ i X, F.K i X ⊆ F.K i (F.K i X)) ∧
    (∀ i X Y, F.K i (X ∩ Y) = F.K i X ∩ F.K i Y)

/-- Full S5 frame predicate: S4 plus negative introspection (5). -/
def IsS5Frame : Prop :=
  F.IsS4Frame ∧ ∀ i X, (F.K i X)ᶜ ⊆ F.K i (F.K i X)ᶜ

end SitFrame

/-! ### Theorem 4A: Strict 3-Way Separation (`CK_shared ⊊ CK_fix ⊊ CK_iter`) -/

/-- Agent A's S4 topological interior operator on `Option ℕ`. -/
def s4KA (X : Set (Option ℕ)) : Set (Option ℕ) :=
  {w | match w with
    | none => none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X
    | some n => if n % 2 = 0 then some n ∈ X else some (n - 1) ∈ X ∧ some n ∈ X}

/-- Agent B's S4 topological interior operator on `Option ℕ`. -/
def s4KB (X : Set (Option ℕ)) : Set (Option ℕ) :=
  {w | match w with
    | none => none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X
    | some 0 => some 0 ∈ X
    | some (n + 1) =>
      if (n + 1) % 2 = 1 then some (n + 1) ∈ X else some n ∈ X ∧ some (n + 1) ∈ X}

@[simp]
private theorem mem_s4KA_none (X : Set (Option ℕ)) :
    none ∈ s4KA X ↔ none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X := Iff.rfl

@[simp]
private theorem mem_s4KA_some (X : Set (Option ℕ)) (n : ℕ) :
    some n ∈ s4KA X ↔ if n % 2 = 0 then some n ∈ X else some (n - 1) ∈ X ∧ some n ∈ X := Iff.rfl

@[simp]
private theorem mem_s4KB_none (X : Set (Option ℕ)) :
    none ∈ s4KB X ↔ none ∈ X ∧ ∃ N : ℕ, ∀ n ≥ N, some n ∈ X := Iff.rfl

@[simp]
private theorem mem_s4KB_zero (X : Set (Option ℕ)) :
    some 0 ∈ s4KB X ↔ some 0 ∈ X := Iff.rfl

@[simp]
private theorem mem_s4KB_succ (X : Set (Option ℕ)) (n : ℕ) :
    some (n + 1) ∈ s4KB X ↔
      if (n + 1) % 2 = 1 then some (n + 1) ∈ X else some n ∈ X ∧ some (n + 1) ∈ X := Iff.rfl

private theorem s4KA_mono {X Y : Set (Option ℕ)} (h : X ⊆ Y) : s4KA X ⊆ s4KA Y := by
  intro w hw
  cases w with
  | none =>
    exact ⟨h hw.1, hw.2.elim fun N hN => ⟨N, fun n hn => h (hN n hn)⟩⟩
  | some n =>
    rw [mem_s4KA_some] at hw ⊢
    split_ifs at hw ⊢ with he
    · exact h hw
    · exact ⟨h hw.1, h hw.2⟩

private theorem s4KB_mono {X Y : Set (Option ℕ)} (h : X ⊆ Y) : s4KB X ⊆ s4KB Y := by
  intro w hw
  cases w with
  | none =>
    exact ⟨h hw.1, hw.2.elim fun N hN => ⟨N, fun n hn => h (hN n hn)⟩⟩
  | some n =>
    cases n with
    | zero => exact h hw
    | succ m =>
      rw [mem_s4KB_succ] at hw ⊢
      split_ifs at hw ⊢ with ho
      · exact h hw
      · exact ⟨h hw.1, h hw.2⟩

private theorem s4KA_univ : s4KA Set.univ = Set.univ := by
  ext w
  cases w with
  | none => exact ⟨fun _ => trivial, fun _ => ⟨trivial, 0, fun _ _ => trivial⟩⟩
  | some n =>
    rw [mem_s4KA_some]
    split_ifs <;> simp

private theorem s4KB_univ : s4KB Set.univ = Set.univ := by
  ext w
  cases w with
  | none => exact ⟨fun _ => trivial, fun _ => ⟨trivial, 0, fun _ _ => trivial⟩⟩
  | some n =>
    cases n with
    | zero => simp
    | succ m =>
      rw [mem_s4KB_succ]
      split_ifs <;> simp

private theorem s4KA_veridical (X : Set (Option ℕ)) : s4KA X ⊆ X := by
  intro w hw
  cases w with
  | none => exact hw.1
  | some n =>
    rw [mem_s4KA_some] at hw
    split_ifs at hw with he
    · exact hw
    · exact hw.2

private theorem s4KB_veridical (X : Set (Option ℕ)) : s4KB X ⊆ X := by
  intro w hw
  cases w with
  | none => exact hw.1
  | some n =>
    cases n with
    | zero => exact hw
    | succ m =>
      rw [mem_s4KB_succ] at hw
      split_ifs at hw with ho
      · exact hw
      · exact hw.2

/-- Full 2-agent S4 topological interior frame on `Option ℕ` separating `CK_fix` from `CK_iter`.
Agent `false` (`A`) pairs `{2m, 2m+1}` and agent `true` (`B`) pairs `{2m+1, 2m+2}`, with the
cofinite neighborhood filter at `none`. -/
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

/-- `s4CounterFrame` satisfies all S4 topological interior axioms (T, 4, and finite C). -/
theorem s4CounterFrame_isS4 : s4CounterFrame.IsS4Frame := by
  constructor
  · intro i X w hw
    cases i with
    | false =>
      simp only [s4CounterFrame, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      cases w with
      | none =>
        obtain ⟨hnone, N, hN⟩ := hw
        refine ⟨⟨hnone, N, hN⟩, N + 1, fun n hn => ?_⟩
        rw [mem_s4KA_some]
        split_ifs with he
        · exact hN n (by omega)
        · exact ⟨hN (n - 1) (by omega), hN n (by omega)⟩
      | some n =>
        rw [mem_s4KA_some] at hw ⊢
        split_ifs at hw ⊢ with he
        · rw [mem_s4KA_some, ite_eq_left he]; exact hw
        · refine ⟨?_, ?_⟩
          · rw [mem_s4KA_some, ite_eq_left (by omega)]; exact hw.1
          · rw [mem_s4KA_some, ite_eq_right he]; exact hw
    | true =>
      simp only [s4CounterFrame, ↓reduceIte] at hw ⊢
      cases w with
      | none =>
        obtain ⟨hnone, N, hN⟩ := hw
        refine ⟨⟨hnone, N, hN⟩, N + 1, fun n hn => ?_⟩
        cases n with
        | zero => omega
        | succ m =>
          rw [mem_s4KB_succ]
          split_ifs with ho
          · exact hN (m + 1) (by omega)
          · exact ⟨hN m (by omega), hN (m + 1) (by omega)⟩
      | some n =>
        cases n with
        | zero => exact hw
        | succ m =>
          rw [mem_s4KB_succ] at hw ⊢
          split_ifs at hw ⊢ with ho
          · rw [mem_s4KB_succ, ite_eq_left ho]; exact hw
          · refine ⟨?_, ?_⟩
            · cases m with
              | zero => exact hw.1
              | succ k =>
                rw [mem_s4KB_succ, ite_eq_left (by omega)]; exact hw.1
            · rw [mem_s4KB_succ, ite_eq_right ho]; exact hw
  · intro i X Y
    cases i with
    | false =>
      ext w
      simp only [s4CounterFrame, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff]
      cases w with
      | none =>
        rw [mem_s4KA_none, mem_s4KA_none, mem_s4KA_none]
        constructor
        · rintro ⟨⟨hx, hy⟩, N, hN⟩
          exact ⟨⟨hx, N, fun n hn => (hN n hn).1⟩, ⟨hy, N, fun n hn => (hN n hn).2⟩⟩
        · rintro ⟨⟨hx, N₁, hN₁⟩, ⟨hy, N₂, hN₂⟩⟩
          exact ⟨⟨hx, hy⟩, max N₁ N₂, fun n hn =>
            ⟨hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)⟩⟩
      | some n =>
        rw [mem_s4KA_some, mem_s4KA_some, mem_s4KA_some]
        split_ifs <;> simp [and_assoc, and_left_comm, and_comm]
    | true =>
      ext w
      simp only [s4CounterFrame, ↓reduceIte, Set.mem_inter_iff]
      cases w with
      | none =>
        rw [mem_s4KB_none, mem_s4KB_none, mem_s4KB_none]
        constructor
        · rintro ⟨⟨hx, hy⟩, N, hN⟩
          exact ⟨⟨hx, N, fun n hn => (hN n hn).1⟩, ⟨hy, N, fun n hn => (hN n hn).2⟩⟩
        · rintro ⟨⟨hx, N₁, hN₁⟩, ⟨hy, N₂, hN₂⟩⟩
          exact ⟨⟨hx, hy⟩, max N₁ N₂, fun n hn =>
            ⟨hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)⟩⟩
      | some n =>
        cases n with
        | zero => simp
        | succ m =>
          rw [mem_s4KB_succ, mem_s4KB_succ, mem_s4KB_succ]
          split_ifs <;> simp [and_assoc, and_left_comm]

/-- The separating proposition `{w | w ≠ some 0}` for `s4CounterFrame`. -/
def s4Prop : Set (Option ℕ) :=
  {w | w ≠ some 0}

private theorem s4CounterFrame_iterate_succ (n : ℕ) :
    (s4CounterFrame.stepHom s4Prop)^[n + 1] Set.univ =
      {w : Option ℕ | w = none ∨ ∃ m : ℕ, n + 1 ≤ m ∧ w = some m} := by
  induction n with
  | zero =>
    ext w
    rw [s4CounterFrame.iterate_stepHom_succ s4Prop 0]
    cases w with
    | none => simp [s4Prop]
    | some m =>
      simp only [Function.iterate_zero_apply, s4Prop, Set.mem_ofPred_eq, ne_eq, Option.some.injEq,
        reduceCtorEq, false_or, exists_eq_right']
      omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, SitFrame.stepHom_apply]
    ext w
    simp only [Set.mem_inter_iff, s4Prop, Set.mem_ofPred_eq, ne_eq, SitFrame.mem_E,
      Bool.forall_bool, s4CounterFrame, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | none =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _
        refine ⟨by simp, ⟨Or.inl rfl, n + 1, fun m hm => Or.inr ⟨m, hm, rfl⟩⟩,
          ⟨Or.inl rfl, n + 1, fun m hm => Or.inr ⟨m, hm, rfl⟩⟩⟩
    | some m =>
      simp only [Option.some.injEq, reduceCtorEq, false_or, exists_eq_right']
      constructor
      · rintro ⟨_, hA, hB⟩
        rw [mem_s4KA_some] at hA
        split_ifs at hA with he
        · cases m with
          | zero => simp at hA
          | succ k =>
            rw [mem_s4KB_succ] at hB
            have ho : ¬ (k + 1) % 2 = 1 := by omega
            simp only [ho, ↓reduceIte] at hB
            rcases hB.1 with h | ⟨j, hj, hjk⟩
            · simp at h
            · cases hjk; omega
        · rcases hA.1 with h | ⟨j, hj, hjk⟩
          · simp at h
          · cases hjk; omega
      · intro hm
        refine ⟨by omega, ?_, ?_⟩
        · rw [mem_s4KA_some]
          split_ifs with he
          · exact Or.inr ⟨m, by omega, rfl⟩
          · exact ⟨Or.inr ⟨m - 1, by omega, rfl⟩, Or.inr ⟨m, by omega, rfl⟩⟩
        · cases m with
          | zero => omega
          | succ k =>
            rw [mem_s4KB_succ]
            split_ifs with ho
            · exact Or.inr ⟨k + 1, by omega, rfl⟩
            · exact ⟨Or.inr ⟨k, by omega, rfl⟩, Or.inr ⟨k + 1, by omega, rfl⟩⟩

/-- Exact characterization of `CK_iter` on `s4CounterFrame`: it equals `{none}`. -/
theorem s4CounterFrame_ck_iter_eq :
    {w | s4CounterFrame.CK_iter w s4Prop} = {none} := by
  rw [s4CounterFrame.ck_iter_eq_sInf_iterate s4Prop]
  ext w
  simp only [Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hw
    cases w with
    | none => rfl
    | some m =>
      have hm := hw (m + 1)
      rw [s4CounterFrame_iterate_succ m] at hm
      rcases hm with h | ⟨j, hj, hjm⟩
      · simp at h
      · cases hjm; omega
  · rintro rfl n
    cases n with
    | zero => simp
    | succ m =>
      rw [s4CounterFrame_iterate_succ m]
      exact Or.inl rfl

/-- Exact characterization of `CK_fix` on `s4CounterFrame`: it is empty. -/
theorem s4CounterFrame_ck_fix_eq :
    {w | s4CounterFrame.CK_fix w s4Prop} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hw
  have hiter : s4CounterFrame.CK_iter w s4Prop :=
    s4CounterFrame.ck_fix_implies_ck_iter w s4Prop hw
  have hwnone : w = none := by
    have : w ∈ ({none} : Set (Option ℕ)) := s4CounterFrame_ck_iter_eq ▸ hiter
    exact this
  subst hwnone
  have hsub : {u | s4CounterFrame.CK_fix u s4Prop} ⊆ {none} := by
    intro u hu
    have : u ∈ ({none} : Set (Option ℕ)) :=
      s4CounterFrame_ck_iter_eq ▸ s4CounterFrame.ck_fix_implies_ck_iter u s4Prop hu
    exact this
  have hfix : none ∈ s4Prop ∩ s4CounterFrame.E {u | s4CounterFrame.CK_fix u s4Prop} :=
    s4CounterFrame.ck_fix_eq_self s4Prop ▸ hw
  have hEnone : none ∈ s4CounterFrame.E {none} := s4CounterFrame.E_mono hsub hfix.2
  have hA : none ∈ s4KA {none} := (s4CounterFrame.mem_E.mp hEnone) false
  obtain ⟨_, N, hN⟩ := hA
  exact absurd (hN N le_rfl) (by simp)

/-- Strict separation `CK_fix ⊊ CK_iter` in the full 2-agent S4 topological frame
`s4CounterFrame` at the limit point `w = none`. -/
theorem ck_fix_ssubset_ck_iter_S4 :
    s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop := by
  refine ⟨?_, ?_⟩
  · change none ∈ {w | s4CounterFrame.CK_iter w s4Prop}
    rw [s4CounterFrame_ck_iter_eq]
    rfl
  · change none ∉ {w | s4CounterFrame.CK_fix w s4Prop}
    rw [s4CounterFrame_ck_fix_eq]
    exact Set.notMem_empty none

/-- Full S5 frame on `Bool` with global knowledge and opaque singleton situations. -/
def s5OpaqueFrame : SitFrame Bool Bool Bool where
  nonempty_agents := ⟨false⟩
  K _ X := {w | X = Set.univ}
  K_mono _ _ _ h _ hw := Set.eq_univ_of_subset h hw
  K_univ _ := by ext w; simp
  K_veridical _ _ _ hw := hw ▸ Set.mem_univ _
  ext b := {b}

/-- `s5OpaqueFrame` satisfies all S5 axioms (T, 4, C, and negative introspection 5). -/
theorem s5OpaqueFrame_isS5 : s5OpaqueFrame.IsS5Frame := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro _ X w hw
    change {u | X = Set.univ} = Set.univ
    ext u
    simp [Set.mem_ofPred_eq.mp hw]
  · intro _ X Y
    ext w
    simp only [s5OpaqueFrame, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨Set.eq_univ_of_subset Set.inter_subset_left h,
      Set.eq_univ_of_subset Set.inter_subset_right h⟩,
      fun ⟨hx, hy⟩ => by rw [hx, hy, Set.inter_univ]⟩
  · intro _ X w hw
    change {u | X = Set.univ}ᶜ = Set.univ
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hw

/-- Strict separation `CK_shared ⊊ CK_fix` in the full S5 frame `s5OpaqueFrame` with opaque
singleton situations. -/
theorem ck_shared_ssubset_ck_fix_S5 :
    ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ := by
  intro w
  constructor
  · have hle : Set.univ ≤ s5OpaqueFrame.stepHom Set.univ Set.univ := by
      intro u _
      simp [SitFrame.stepHom_apply, s5OpaqueFrame]
    exact OrderHom.le_gfp (s5OpaqueFrame.stepHom Set.univ) hle (Set.mem_univ w)
  · rintro ⟨b, hw, _, hE⟩
    have hb : b ∈ s5OpaqueFrame.E {b} := hE (Set.mem_singleton b)
    have huniv : ({b} : Set Bool) = Set.univ := (s5OpaqueFrame.mem_E.mp hb) false
    have hnb : (!b) ∈ ({b} : Set Bool) := huniv ▸ Set.mem_univ (!b)
    simp at hnb

/-! ### Theorem 4B: Non-Circular 3-Way Convergence -/

/-- Canonical situation-augmented neighborhood frame induced by a reflexive Kripke frame.
The situation extension at `w₀` is the purely relational reflexive-transitive reachability class
`{v | ReflTransGen (fun x y => ∃ i, R i x y) w₀ v}`, with no reference to `P` or `CK_fix`. -/
def ofKripke {I W : Type*} [Nonempty I] (R : I → W → W → Prop)
    (hrefl : ∀ i w, R i w w) : SitFrame I W W where
  nonempty_agents := inferInstance
  K i X := {w | ∀ v, R i w v → v ∈ X}
  K_mono _ _ _ h _ hw v hrv := h (hw v hrv)
  K_univ _ := by ext w; simp
  K_veridical i X w hw := hw w (hrefl i w)
  ext w₀ := {v | Relation.ReflTransGen (fun x y => ∃ i, R i x y) w₀ v}

private theorem ωSup_dual_set {W : Type*}
    (c : OmegaCompletePartialOrder.Chain (Set W)ᵒᵈ) :
    OrderDual.ofDual (OmegaCompletePartialOrder.ωSup c) =
      ⋂ n : ℕ, OrderDual.ofDual (c n) := by
  have h : OmegaCompletePartialOrder.ωSup c = ⨆ n : ℕ, c n :=
    OmegaCompletePartialOrder.ωSup_eq_of_isLUB isLUB_iSup
  rw [h]
  change (⨅ n : ℕ, OrderDual.ofDual (c n)) = ⋂ n : ℕ, OrderDual.ofDual (c n)
  exact Set.iInf_eq_iInter _

private theorem ofKripke_ωScottContinuous {I W : Type*} [Nonempty I]
    (R : I → W → W → Prop) (hrefl : ∀ i w, R i w w) (P : Set W) :
    OmegaCompletePartialOrder.ωScottContinuous ((ofKripke R hrefl).stepHom P).dual := by
  refine OmegaCompletePartialOrder.ωScottContinuous.of_map_ωSup_of_orderHom fun c => ?_
  apply OrderDual.ofDual.injective
  have hlhs : OrderDual.ofDual (((ofKripke R hrefl).stepHom P).dual
      (OmegaCompletePartialOrder.ωSup c)) =
      (ofKripke R hrefl).stepHom P (OrderDual.ofDual (OmegaCompletePartialOrder.ωSup c)) := rfl
  rw [hlhs, ωSup_dual_set, ωSup_dual_set]
  ext w
  simp only [SitFrame.stepHom_apply, Set.mem_inter_iff, SitFrame.mem_E, ofKripke,
    Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hP, hK⟩ n
    exact Set.mem_inter hP (Set.mem_iInter.mpr fun i v hrv => hK i v hrv n)
  · intro h
    refine ⟨(h 0).1, fun i v hrv n => ?_⟩
    exact (Set.mem_iInter.mp (h n).2 i) v hrv

/-- **Theorem 4B-1 (Kripke Convergence)**: On any reflexive Kripke frame (finite or infinite)
with canonical relational situations, all three views of common knowledge coincide. -/
theorem kripke_three_views_equiv {I W : Type*} [Nonempty I] (R : I → W → W → Prop)
    (hrefl : ∀ i w, R i w w) (w : W) (P : Set W) :
    ((ofKripke R hrefl).CK_iter w P ↔ (ofKripke R hrefl).CK_fix w P) ∧
      ((ofKripke R hrefl).CK_fix w P ↔ (ofKripke R hrefl).CK_shared w P) := by
  let F := ofKripke R hrefl
  have h1 : F.CK_iter w P ↔ F.CK_fix w P := by
    have heq : {u | F.CK_iter u P} = {u | F.CK_fix u P} := by
      rw [F.ck_iter_eq_sInf_iterate P]
      exact (fixedPoints.gfp_eq_sInf_iterate (F.stepHom P)
        (ofKripke_ωScottContinuous R hrefl P)).symm
    exact Set.ext_iff.mp heq w
  refine ⟨h1, ?_, F.ck_shared_implies_ck_fix w P⟩
  intro hfix
  refine ⟨w, Relation.ReflTransGen.refl, ?_, ?_⟩
  · intro v hv
    have hreach : F.CK_fix v P := by
      induction hv with
      | refl => exact hfix
      | tail _ hstep ih =>
        obtain ⟨i, hri⟩ := hstep
        have hself : _ ∈ P ∩ F.E {u | F.CK_fix u P} := (Set.ext_iff.mp (F.ck_fix_eq_self P) _).mp ih
        exact (F.mem_E.mp hself.2) i _ hri
    exact ((Set.ext_iff.mp (F.ck_fix_eq_self P) v).mp hreach).1
  · intro v hv
    rw [F.mem_E]
    intro i u hru
    exact Relation.ReflTransGen.tail hv ⟨i, hru⟩

private theorem antitone_stabilizes_of_finite {W : Type*} [Finite W]
    (c : ℕ → Set W) (hc : Antitone c) :
    ∃ N : ℕ, ∀ n ≥ N, c n = c N := by
  have : Fintype W := Set.fintypeOfFiniteUniv Set.finite_univ
  classical
  let S : Set ℕ := {k | ∃ n, (c n).toFinset.card = k}
  have hne : S.Nonempty := ⟨(c 0).toFinset.card, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hne
  refine ⟨N, fun n hn => ?_⟩
  have hsub : (c n).toFinset ⊆ (c N).toFinset := Set.toFinset_subset_toFinset.mpr (hc hn)
  have hle : (c N).toFinset.card ≤ (c n).toFinset.card := by
    rw [hN]
    exact Nat.find_min' hne ⟨n, rfl⟩
  have heq : (c n).toFinset = (c N).toFinset := Finset.eq_of_subset_of_card_le hsub hle
  ext w
  simpa using Finset.ext_iff.mp heq w

private theorem finite_ωScottContinuous_stepHom_dual {I W Sit : Type*} [Finite W]
    (F : SitFrame I W Sit) (P : Set W) :
    OmegaCompletePartialOrder.ωScottContinuous (F.stepHom P).dual := by
  refine OmegaCompletePartialOrder.ωScottContinuous.of_map_ωSup_of_orderHom fun c => ?_
  apply OrderDual.ofDual.injective
  have hlhs : OrderDual.ofDual ((F.stepHom P).dual (OmegaCompletePartialOrder.ωSup c)) =
      F.stepHom P (OrderDual.ofDual (OmegaCompletePartialOrder.ωSup c)) := rfl
  rw [hlhs, ωSup_dual_set, ωSup_dual_set]
  have hanti : Antitone (fun n => OrderDual.ofDual (c n)) := fun m n hmn => c.monotone hmn
  obtain ⟨N, hN⟩ := antitone_stabilizes_of_finite (fun n => OrderDual.ofDual (c n)) hanti
  have hinf_eq : (⋂ n : ℕ, OrderDual.ofDual (c n)) = OrderDual.ofDual (c N) := by
    apply Set.Subset.antisymm (Set.iInter_subset _ N)
    refine Set.subset_iInter fun n => ?_
    rcases le_total n N with h | h
    · exact hanti h
    · exact (hN n h).ge
  have hinf_map : (⋂ n : ℕ, F.stepHom P (OrderDual.ofDual (c n))) =
      F.stepHom P (OrderDual.ofDual (c N)) := by
    apply Set.Subset.antisymm (Set.iInter_subset _ N)
    refine Set.subset_iInter fun n => ?_
    rcases le_total n N with h | h
    · exact (F.stepHom P).monotone (hanti h)
    · rw [hN n h]
  change F.stepHom P (⋂ n : ℕ, OrderDual.ofDual (c n)) =
    ⋂ n : ℕ, F.stepHom P (OrderDual.ofDual (c n))
  rw [hinf_eq, hinf_map]

/-- **Theorem 4B-2a (Finite Neighborhood Convergence)**: On any finite monotone neighborhood
frame, `CK_iter` and `CK_fix` coincide via Kleene's fixed-point theorem. -/
theorem finite_ck_iter_iff_ck_fix {I W Sit : Type*} [Finite W]
    (F : SitFrame I W Sit) (w : W) (P : Set W) :
    F.CK_iter w P ↔ F.CK_fix w P := by
  have heq : {u | F.CK_iter u P} = {u | F.CK_fix u P} := by
    rw [F.ck_iter_eq_sInf_iterate P]
    exact (fixedPoints.gfp_eq_sInf_iterate (F.stepHom P)
      (finite_ωScottContinuous_stepHom_dual F P)).symm
  exact Set.ext_iff.mp heq w

/-- **Theorem 4B-2b (Finite Transparent 3-Way Convergence)**: On any finite monotone neighborhood
frame satisfying structural situation-completeness (`∀ X, X ⊆ E X → ∃ s, ext s = X`),
all three views of common knowledge coincide. -/
theorem finite_transparent_three_views_equiv {I W Sit : Type*} [Finite W]
    (F : SitFrame I W Sit)
    (hcomp : ∀ X : Set W, X ⊆ F.E X → ∃ s : Sit, F.ext s = X)
    (w : W) (P : Set W) :
    (F.CK_iter w P ↔ F.CK_fix w P) ∧ (F.CK_fix w P ↔ F.CK_shared w P) := by
  refine ⟨finite_ck_iter_iff_ck_fix F w P, ?_, F.ck_shared_implies_ck_fix w P⟩
  intro hfix
  let X : Set W := {u | F.CK_fix u P}
  have hXeq : X = P ∩ F.E X := F.ck_fix_eq_self P
  have hXP : X ⊆ P := fun u hu => (hXeq ▸ hu).1
  have hXE : X ⊆ F.E X := fun u hu => (hXeq ▸ hu).2
  obtain ⟨s, hs⟩ := hcomp X hXE
  exact ⟨s, hs ▸ hfix, hs ▸ hXP, hs ▸ hXE⟩

end Indra.Epistemic
