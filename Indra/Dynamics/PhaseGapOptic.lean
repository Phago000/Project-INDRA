/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Expansion.Fumigation
public import Mathlib.Data.Set.Finite.Basic

/-!
# Bidirectional Optics, Zero-Phase-Gap Obstruction, and Half-Beat Resonance Spiral

This module establishes the optic/lens hierarchy (`RawLens` and `PutGetLens`) and the shared
iteration operator `halfBeatOrbit`, then proves:

1. `passive_container_stagnation` — constructive zero-axiom stagnation for passive containers
   (`put m a = m`).
2. `lens_zero_phase_gap_impossible` — constructive zero-axiom obstruction ruling out fixed points
   of `m ↦ L.put m (act (L.get m))` for any `PutGetLens` and fixed-point-free `act`.
3. `halfBeatOrbit_strict_step` — constructive zero-axiom step-by-step strict motion of the
   observed state along `halfBeatOrbit`.
4. `saturated_fixed_point_exists` — contrast theorem exhibiting the saturated `ω`-attractor
   `(x*, y*)` solving `x* = {uA, x*, y*}`, `y* = {uM, x*, y*}` as a genuine fixed point of
   `Expansion.indraSpiralStep uA uM (some ·)` on full `Hyperset.{u} A × Hyperset.{u} A`.
5. `FinDepthState`, `finDepthStep`, `finDepthStep_no_fix`, `initFinDepthState`, `prodLens`,
   `halfBeatOrbit_spiral_eq`, and `halfBeatOrbit_no_cycle` — restriction to the finite-depth
   invariant subtype yields a strictly fixed-point-free step whose `halfBeatOrbit` reproduces
   `Expansion.indraSpiral` and never enters a finite cycle.
6. `BisimUpTo`, `modalRank`, `bisimUpTo_hml_agree`, `saturatedPair`,
   `saturated_fixed_point_unique`, `spiralIter`, `indraSpiralStep_contraction`, and
   `saturated_global_attractor` — finite-depth bisimilarity ultrametric proving that
   `saturatedPair uA uM` is not only a fixed point, but the unique global attractor of
   `Expansion.indraSpiralStep uA uM (some ·)` on all set pairs (converging at rate `n`,
   with modal formulas of rank `≤ n` stabilizing by step `n`).
-/

@[expose] public section

namespace Indra

universe u

namespace Dynamics

/-- A bare bidirectional optic (lens) with getter `get` and setter `put` and no round-trip law. -/
structure RawLens (M A : Type*) where
  /-- Extract the focused component from the macro state. -/
  get : M → A
  /-- Update the focused component of the macro state. -/
  put : M → A → M

/-- A lens obeying the `PutGet` round-trip law `get (put m a) = a`. -/
structure PutGetLens (M A : Type*) extends RawLens M A where
  /-- Reading back immediately after writing yields the written value. -/
  put_get : ∀ m a, get (put m a) = a

/-- The half-beat feedback orbit induced by a `RawLens` and an action `act` on the focused state. -/
def halfBeatOrbit {M A : Type*} (L : RawLens M A) (act : A → A) (m₀ : M) : Nat → M
  | 0 => m₀
  | n + 1 => L.put (halfBeatOrbit L act m₀ n) (act (L.get (halfBeatOrbit L act m₀ n)))

/-- **Passive Container Stagnation** (constructive, zero axioms): if `L.put` ignores updates, then
both the macro state and its observation remain constant along `halfBeatOrbit`. -/
theorem passive_container_stagnation {M A : Type*} (L : RawLens M A)
    (hpass : ∀ m a, L.put m a = m) (act : A → A) (m₀ : M) (n : Nat) :
    halfBeatOrbit L act m₀ n = m₀ ∧ L.get (halfBeatOrbit L act m₀ n) = L.get m₀ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : halfBeatOrbit L act m₀ (k + 1) = m₀ := by
      dsimp only [halfBeatOrbit]
      rw [hpass, ih.1]
    exact ⟨h1, congrArg L.get h1⟩

/-- **Zero-Phase-Gap Obstruction** (constructive, zero axioms): for any `PutGetLens` and
fixed-point-free endomap `act`, the simultaneous equation `m = L.put m (act (L.get m))` has no
solution. -/
theorem lens_zero_phase_gap_impossible {M A : Type*} (L : PutGetLens M A) (act : A → A)
    (hno_fix : ∀ a, act a ≠ a) :
    ¬ ∃ m : M, m = L.put m (act (L.get m)) := by
  rintro ⟨m, hm⟩
  have h : L.get m = act (L.get m) := by
    calc
      L.get m = L.get (L.put m (act (L.get m))) := congrArg L.get hm
      _ = act (L.get m) := L.put_get m (act (L.get m))
  exact hno_fix (L.get m) h.symm

/-- **Strict Half-Beat Progress** (constructive, zero axioms): for any `PutGetLens` and
fixed-point-free endomap `act`, consecutive observations along `halfBeatOrbit` are distinct. -/
theorem halfBeatOrbit_strict_step {M A : Type*} (L : PutGetLens M A) (act : A → A)
    (hno_fix : ∀ a, act a ≠ a) (m₀ : M) (n : Nat) :
    L.get (halfBeatOrbit L.toRawLens act m₀ (n + 1)) ≠
      L.get (halfBeatOrbit L.toRawLens act m₀ n) := by
  simp only [halfBeatOrbit]
  rw [L.put_get]
  exact hno_fix _

/-- **Saturated `ω`-Attractor Contrast**: on full `Hyperset.{u} A × Hyperset.{u} A`, the unique
solution `(x*, y*)` to `x* = {atom uA, x*, y*}`, `y* = {atom uM, x*, y*}` is a fixed point of
`Expansion.indraSpiralStep uA uM (some ·)` that mutually includes both components and satisfies
`depthFormula uA k` / `depthFormula uM k` at every depth `k : Nat`. -/
theorem saturated_fixed_point_exists {A : Type u} (uA uM : A) :
    ∃ p : Hyperset.{u} A × Hyperset.{u} A,
      Expansion.indraSpiralStep uA uM (some p) = p ∧
      Hyperset.Mem p.2 p.1 ∧
      Hyperset.Mem p.1 p.2 ∧
      (∀ k, (Expansion.depthFormula uA k).sat p.1) ∧
      (∀ k, (Expansion.depthFormula uM k).sat p.2) := by
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun _ _ => True
      Param := fun _ => PUnit.{u + 1}
      param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA }
  obtain ⟨sol, hsol⟩ := Hyperset.solution_exists sys
  let xStar : Hyperset.{u} A := sol ⟨false⟩
  let yStar : Hyperset.{u} A := sol ⟨true⟩
  have hxSet : Hyperset.IsSet xStar := (hsol ⟨false⟩).1
  have hySet : Hyperset.IsSet yStar := (hsol ⟨true⟩).1
  have hxMem : ∀ z, Hyperset.Mem z xStar ↔ z = xStar ∨ z = yStar ∨ z = Hyperset.atom uA := by
    intro z
    rw [(hsol ⟨false⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
      · cases j with
        | false => exact Or.inl rfl
        | true => exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
      · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
      · exact Or.inr ⟨PUnit.unit, rfl⟩
  have hyMem : ∀ z, Hyperset.Mem z yStar ↔ z = xStar ∨ z = yStar ∨ z = Hyperset.atom uM := by
    intro z
    rw [(hsol ⟨true⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
      · cases j with
        | false => exact Or.inl rfl
        | true => exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
      · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
      · exact Or.inr ⟨PUnit.unit, rfl⟩
  have hfix : Expansion.indraSpiralStep uA uM (some (xStar, yStar)) = (xStar, yStar) := by
    have hs := Expansion.indraSpiralStep_spec uA uM (some (xStar, yStar))
    cases hpair : Expansion.indraSpiralStep uA uM (some (xStar, yStar)) with
    | mk aS mS =>
    rw [hpair] at hs
    dsimp only at hs
    have hR : Hyperset.IsHypBisim (fun x y =>
        x = y ∨ (x = aS ∧ y = xStar) ∨ (x = mS ∧ y = yStar)) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
        · exact ⟨⟨fun _ => hxSet, fun _ => hs.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hxSet a)⟩⟩
        · exact ⟨⟨fun _ => hySet, fun _ => hs.2.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.2.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hySet a)⟩⟩
      · rintro x y z₁ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hz
        · exact ⟨z₁, hz, Or.inl rfl⟩
        · rcases (hs.2.2.1 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨yStar, (hxMem _).mpr (Or.inr (Or.inl rfl)), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uA, (hxMem _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨xStar, (hxMem _).mpr (Or.inl rfl), Or.inl rfl⟩
        · rcases (hs.2.2.2 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨xStar, (hyMem _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uM, (hyMem _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨yStar, (hyMem _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · rintro x y z₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hz
        · exact ⟨z₂, hz, Or.inl rfl⟩
        · rcases (hxMem z₂).mp hz with rfl | rfl | rfl
          · exact ⟨xStar, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · rcases (hyMem z₂).mp hz with rfl | rfl | rfl
          · exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨yStar, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
    exact Prod.ext (Hyperset.bisim_eq hR (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Hyperset.bisim_eq hR (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hdepthA : ∀ k, (Expansion.depthFormula uA k).sat xStar := by
    intro k
    induction k with
    | zero => exact ⟨Hyperset.atom uA, (hxMem _).mpr (Or.inr (Or.inr rfl)), rfl⟩
    | succ j ih =>
      exact ⟨⟨Hyperset.atom uA, (hxMem _).mpr (Or.inr (Or.inr rfl)), rfl⟩,
        xStar, (hxMem _).mpr (Or.inl rfl), ih⟩
  have hdepthM : ∀ k, (Expansion.depthFormula uM k).sat yStar := by
    intro k
    induction k with
    | zero => exact ⟨Hyperset.atom uM, (hyMem _).mpr (Or.inr (Or.inr rfl)), rfl⟩
    | succ j ih =>
      exact ⟨⟨Hyperset.atom uM, (hyMem _).mpr (Or.inr (Or.inr rfl)), rfl⟩,
        yStar, (hyMem _).mpr (Or.inr (Or.inl rfl)), ih⟩
  exact ⟨(xStar, yStar), hfix,
    (hxMem _).mpr (Or.inr (Or.inl rfl)),
    (hyMem _).mpr (Or.inl rfl),
    hdepthA, hdepthM⟩

/-- The finite-depth invariant subtype on which `Expansion.indraSpiralStep uA uM (some ·)` strictly
shifts modal depth `n ↦ n + 1`. -/
def FinDepthState {A : Type u} (uA uM : A) : Type (u + 1) :=
  { p : Hyperset.{u} A × Hyperset.{u} A //
    Hyperset.IsSet p.1 ∧ Hyperset.IsSet p.2 ∧
    ¬ Hyperset.Mem (Hyperset.atom uA) p.2 ∧ ¬ Hyperset.Mem (Hyperset.atom uM) p.1 ∧
    ∃ n : Nat, (∀ k, (Expansion.depthFormula uA k).sat p.1 ↔ k ≤ n) ∧
             (∀ k, (Expansion.depthFormula uM k).sat p.2 ↔ k ≤ n) }

/-- Any inhabitant of `FinDepthState uA uM` forces the two anchor atoms to be distinct. -/
theorem finDepthState_atoms_ne {A : Type u} {uA uM : A} (s : FinDepthState uA uM) :
    uA ≠ uM := by
  intro heq
  rcases s.property with ⟨_, _, hnotA, _, n, _, hM⟩
  have hmem : Hyperset.Mem (Hyperset.atom uM) s.val.2 :=
    Expansion.depthFormula_implies_mem_atom ((hM 0).mpr (Nat.zero_le n))
  subst heq
  exact hnotA hmem

private theorem finDepthStep_spec {A : Type u} {uA uM : A} (s : FinDepthState uA uM) {n : Nat}
    (hA : ∀ k, (Expansion.depthFormula uA k).sat s.val.1 ↔ k ≤ n)
    (hM : ∀ k, (Expansion.depthFormula uM k).sat s.val.2 ↔ k ≤ n) :
    let p := Expansion.indraSpiralStep uA uM (some s.val)
    Hyperset.IsSet p.1 ∧ Hyperset.IsSet p.2 ∧
    ¬ Hyperset.Mem (Hyperset.atom uA) p.2 ∧ ¬ Hyperset.Mem (Hyperset.atom uM) p.1 ∧
    (∀ k, (Expansion.depthFormula uA k).sat p.1 ↔ k ≤ n + 1) ∧
    (∀ k, (Expansion.depthFormula uM k).sat p.2 ↔ k ≤ n + 1) := by
  have hne : uA ≠ uM := finDepthState_atoms_ne s
  rcases s.property with ⟨hset1, hset2, _, _, _⟩
  have hs := Expansion.indraSpiralStep_spec uA uM (some s.val)
  have hnotA : ¬ Hyperset.Mem (Hyperset.atom uA)
      (Expansion.indraSpiralStep uA uM (some s.val)).2 := by
    intro hm
    rcases (hs.2.2.2 _).mp hm with h1 | h2 | ⟨_, hp, h3⟩
    · exact Hyperset.atom_ne_of_isSet hs.1 uA h1
    · exact hne (Hyperset.atom_injective h2)
    · cases hp
      exact Hyperset.atom_ne_of_isSet hset2 uA h3
  have hnotM : ¬ Hyperset.Mem (Hyperset.atom uM)
      (Expansion.indraSpiralStep uA uM (some s.val)).1 := by
    intro hm
    rcases (hs.2.2.1 _).mp hm with h1 | h2 | ⟨_, hp, h3⟩
    · exact Hyperset.atom_ne_of_isSet hs.2.1 uM h1
    · exact hne.symm (Hyperset.atom_injective h2)
    · cases hp
      exact Hyperset.atom_ne_of_isSet hset1 uM h3
  refine ⟨hs.1, hs.2.1, hnotA, hnotM, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      exact ⟨fun _ => Nat.zero_le _,
        fun _ => ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
    | succ j =>
      constructor
      · rintro ⟨_, y, hy, hmd⟩
        have hbase := Expansion.depthFormula_implies_mem_atom hmd
        rcases (hs.2.2.1 y).mp hy with rfl | rfl | ⟨_, hp, rfl⟩
        · exact absurd hbase hnotA
        · exact absurd hbase (Hyperset.not_mem_atom uA (Hyperset.atom uA))
        · cases hp
          exact Nat.succ_le_succ ((hA j).mp hmd)
      · intro hle
        exact ⟨⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), rfl⟩,
          s.val.1, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨s.val, rfl, rfl⟩)),
          (hA j).mpr (Nat.le_of_succ_le_succ hle)⟩
  · intro k
    cases k with
    | zero =>
      exact ⟨fun _ => Nat.zero_le _,
        fun _ => ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), rfl⟩⟩
    | succ j =>
      constructor
      · rintro ⟨_, y, hy, hmd⟩
        have hbase := Expansion.depthFormula_implies_mem_atom hmd
        rcases (hs.2.2.2 y).mp hy with rfl | rfl | ⟨_, hp, rfl⟩
        · exact absurd hbase hnotM
        · exact absurd hbase (Hyperset.not_mem_atom uM (Hyperset.atom uM))
        · cases hp
          exact Nat.succ_le_succ ((hM j).mp hmd)
      · intro hle
        exact ⟨⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), rfl⟩,
          s.val.2, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨s.val, rfl, rfl⟩)),
          (hM j).mpr (Nat.le_of_succ_le_succ hle)⟩

/-- Restriction of `Expansion.indraSpiralStep uA uM (some ·)` to `FinDepthState uA uM`. -/
noncomputable def finDepthStep {A : Type u} {uA uM : A}
    (s : FinDepthState uA uM) : FinDepthState uA uM :=
  ⟨Expansion.indraSpiralStep uA uM (some s.val), by
    rcases s.property with ⟨_, _, _, _, n, hA, hM⟩
    have hsp := finDepthStep_spec s hA hM
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, n + 1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩⟩

/-- `finDepthStep` is strictly fixed-point-free because it shifts modal depth from `n` to
`n + 1`. -/
theorem finDepthStep_no_fix {A : Type u} {uA uM : A} (s : FinDepthState uA uM) :
    finDepthStep s ≠ s := by
  intro heq
  rcases s.property with ⟨_, _, _, _, n, hA, hM⟩
  have hsp := finDepthStep_spec s hA hM
  have hsat : (Expansion.depthFormula uA (n + 1)).sat (finDepthStep s).val.1 :=
    (hsp.2.2.2.2.1 (n + 1)).mpr (Nat.le_refl (n + 1))
  rw [heq] at hsat
  exact Nat.not_succ_le_self n ((hA (n + 1)).mp hsat)

/-- Initial element of `FinDepthState uA uM` wrapping `Expansion.indraSpiral uA uM 0`. -/
noncomputable def initFinDepthState {A : Type u} {uA uM : A}
    (hne : uA ≠ uM) : FinDepthState uA uM :=
  ⟨Expansion.indraSpiral uA uM 0,
    (Expansion.indraSpiral_isSet uA uM 0).1,
    (Expansion.indraSpiral_isSet uA uM 0).2,
    Expansion.not_mem_atom_macro hne 0,
    Expansion.not_mem_atom_agent hne 0,
    0,
    Expansion.indraSpiral_modalDepth_iff hne 0,
    Expansion.indraSpiral_macro_modalDepth_iff hne 0⟩

/-- The product `PutGetLens` pairing a focused `FinDepthState uA uM` with an environment `E`. -/
def prodLens {A : Type u} {uA uM : A} (E : Type*) :
    PutGetLens (FinDepthState uA uM × E) (FinDepthState uA uM) where
  get := Prod.fst
  put m a := (a, m.2)
  put_get _ _ := rfl

/-- The focused component of `halfBeatOrbit` on `prodLens E` reproduces `Expansion.indraSpiral`
stage-by-stage. -/
theorem halfBeatOrbit_spiral_eq {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (E : Type*) (e : E) (n : Nat) :
    (halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) n).1.val =
      Expansion.indraSpiral uA uM n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Expansion.indraSpiralStep uA uM
      (some (halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) k).1.val)
      = Expansion.indraSpiralStep uA uM (some (Expansion.indraSpiral uA uM k))
    rw [ih]

/-- **Half-Beat Resonance Spiral (No Zero-Phase-Gap Fixpoint, No Finite Cycles)**: for distinct
anchor atoms `uA ≠ uM` and any environment `e : E`, the zero-phase-gap equation on `prodLens E` has
no solution, and the orbit starting at `(initFinDepthState hne, e)` is strictly pairwise distinct
across all `k < n`. -/
theorem halfBeatOrbit_no_cycle {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (E : Type*) (e : E) :
    (¬ ∃ m : FinDepthState uA uM × E,
      m = (prodLens E).put m (finDepthStep ((prodLens E).get m))) ∧
    ∀ k n : Nat, k < n →
      halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) n ≠
        halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) k := by
  refine ⟨lens_zero_phase_gap_impossible (prodLens E) finDepthStep finDepthStep_no_fix, ?_⟩
  intro k n hkn heq
  have hfst :
      (halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) n).1.val =
      (halfBeatOrbit (prodLens E).toRawLens finDepthStep (initFinDepthState hne, e) k).1.val :=
    congrArg (fun m => m.1.val) heq
  rw [halfBeatOrbit_spiral_eq, halfBeatOrbit_spiral_eq] at hfst
  exact ((Expansion.indraSpiral_all_distinct hne).1 k n hkn).1 (congrArg Prod.fst hfst)

/-!
## Finite-Depth Bisimilarity Ultrametric and Global Attractivity

We equip `Hyperset.{u} A` with the `n`-step bisimilarity relation `BisimUpTo n`, show that it
preserves all Hennessy-Milner formulas of modal rank `≤ n`, name the unique saturated solution
`saturatedPair uA uM`, prove strict ultrametric contraction for
`Expansion.indraSpiralStep uA uM (some ·)`, and conclude global attractivity from every pair of
sets (including `Expansion.indraSpiral uA uM`).
-/

/-- Finite-depth `n`-step bisimilarity on `Hyperset.{u} A` (the coalgebraic ultrametric
equivalence up to observation depth `n`). -/
def BisimUpTo {A : Type u} : Nat → Hyperset.{u} A → Hyperset.{u} A → Prop
  | 0 => fun x y =>
    (Hyperset.IsSet x ↔ Hyperset.IsSet y) ∧
      ∀ a : A, x = Hyperset.atom a ↔ y = Hyperset.atom a
  | k + 1 => fun x y =>
    BisimUpTo 0 x y ∧
      (∀ z₁, Hyperset.Mem z₁ x → ∃ z₂, Hyperset.Mem z₂ y ∧ BisimUpTo k z₁ z₂) ∧
      (∀ z₂, Hyperset.Mem z₂ y → ∃ z₁, Hyperset.Mem z₁ x ∧ BisimUpTo k z₁ z₂)

/-- Reflexivity of `BisimUpTo` at every observation depth `k`. -/
theorem bisimUpTo_refl {A : Type u} : ∀ (k : Nat) (x : Hyperset.{u} A), BisimUpTo k x x
  | 0, _ => by
    rw [BisimUpTo]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | k + 1, _ => by
    rw [BisimUpTo]
    exact ⟨by rw [BisimUpTo]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩,
      fun z hz => ⟨z, hz, bisimUpTo_refl k z⟩,
      fun z hz => ⟨z, hz, bisimUpTo_refl k z⟩⟩

/-- Antitonicity of `BisimUpTo` in the observation depth: deeper bisimilarity implies shallower
bisimilarity. -/
theorem bisimUpTo_mono {A : Type u} :
    ∀ {k₁ k₂ : Nat} {x y : Hyperset.{u} A},
      k₁ ≤ k₂ → BisimUpTo k₂ x y → BisimUpTo k₁ x y
  | 0, 0, _, _, _, h => h
  | 0, _ + 1, _, _, _, h => by
    rw [BisimUpTo] at h
    exact h.1
  | _ + 1, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, hle, h => by
    rw [BisimUpTo] at h ⊢
    rcases h with ⟨h0, hf, hb⟩
    exact ⟨h0,
      fun z₁ hz₁ =>
        let ⟨z₂, hz₂, hbz⟩ := hf z₁ hz₁
        ⟨z₂, hz₂, bisimUpTo_mono (Nat.le_of_succ_le_succ hle) hbz⟩,
      fun z₂ hz₂ =>
        let ⟨z₁, hz₁, hbz⟩ := hb z₂ hz₂
        ⟨z₁, hz₁, bisimUpTo_mono (Nat.le_of_succ_le_succ hle) hbz⟩⟩

/-- Any two set hypersets are indistinguishable at observation depth `0`. -/
theorem bisimUpTo_zero_of_isSet {A : Type u} {x y : Hyperset.{u} A}
    (hx : Hyperset.IsSet x) (hy : Hyperset.IsSet y) : BisimUpTo 0 x y := by
  rw [BisimUpTo]
  exact ⟨⟨fun _ => hy, fun _ => hx⟩, fun a =>
    ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hx a),
     fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hy a)⟩⟩

/-- Modal rank (nesting depth of `diamond`) of a Hennessy-Milner formula. -/
def modalRank {A : Type u} : Expansion.HMLFormula A → Nat
  | .top => 0
  | .atom _ => 0
  | .neg φ => modalRank φ
  | .and φ ψ => max (modalRank φ) (modalRank ψ)
  | .diamond φ => modalRank φ + 1

/-- Finite-depth bisimilarity up to `k` forces agreement on all Hennessy-Milner formulas of modal
rank at most `k`. -/
theorem bisimUpTo_hml_agree {A : Type u} :
    ∀ (φ : Expansion.HMLFormula A) {k : Nat} {x y : Hyperset.{u} A},
      modalRank φ ≤ k → BisimUpTo k x y → (φ.sat x ↔ φ.sat y)
  | .top, _, _, _, _, _ => Iff.rfl
  | .atom a, _, _, _, _, hb => by
    have h0 := bisimUpTo_mono (Nat.zero_le _) hb
    rw [BisimUpTo] at h0
    exact h0.2 a
  | .neg φ, _, _, _, hle, hb => not_congr (bisimUpTo_hml_agree φ hle hb)
  | .and φ ψ, _, _, _, hle, hb =>
    and_congr
      (bisimUpTo_hml_agree φ (Nat.le_trans (Nat.le_max_left _ _) hle) hb)
      (bisimUpTo_hml_agree ψ (Nat.le_trans (Nat.le_max_right _ _) hle) hb)
  | .diamond φ, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | .diamond φ, _ + 1, _, _, hle, h => by
    rw [BisimUpTo] at h
    rcases h with ⟨_, hf, hb⟩
    exact ⟨fun ⟨z₁, hz₁, hφ⟩ =>
        let ⟨z₂, hz₂, hbz⟩ := hf z₁ hz₁
        ⟨z₂, hz₂, (bisimUpTo_hml_agree φ (Nat.le_of_succ_le_succ hle) hbz).mp hφ⟩,
      fun ⟨z₂, hz₂, hφ⟩ =>
        let ⟨z₁, hz₁, hbz⟩ := hb z₂ hz₂
        ⟨z₁, hz₁, (bisimUpTo_hml_agree φ (Nat.le_of_succ_le_succ hle) hbz).mpr hφ⟩⟩

/-- The unique saturated `ω`-attractor pair `(x*, y*)` solving
`x* = {atom uA, x*, y*}` and `y* = {atom uM, x*, y*}`. -/
noncomputable def saturatedPair {A : Type u} (uA uM : A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun _ _ => True
      Param := fun _ => PUnit.{u + 1}
      param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA }
  let sol := Classical.choose (Hyperset.solution_exists sys)
  (sol ⟨false⟩, sol ⟨true⟩)

private theorem saturatedPair_spec {A : Type u} (uA uM : A) :
    let (xStar, yStar) := saturatedPair uA uM
    Hyperset.IsSet xStar ∧ Hyperset.IsSet yStar ∧
    (∀ z, Hyperset.Mem z xStar ↔ z = xStar ∨ z = yStar ∨ z = Hyperset.atom uA) ∧
    (∀ z, Hyperset.Mem z yStar ↔ z = xStar ∨ z = yStar ∨ z = Hyperset.atom uM) := by
  dsimp only [saturatedPair]
  have hsol := Classical.choose_spec (Hyperset.solution_exists
    ({ edge := fun _ _ => True
       Param := fun _ => PUnit.{u + 1}
       param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA } :
      Hyperset.FlatSystem.{u} A (ULift.{u} Bool)))
  refine ⟨(hsol ⟨false⟩).1, (hsol ⟨true⟩).1, ?_, ?_⟩
  · intro z
    rw [(hsol ⟨false⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
      · cases j with
        | false => exact Or.inl rfl
        | true => exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
      · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
      · exact Or.inr ⟨PUnit.unit, rfl⟩
  · intro z
    rw [(hsol ⟨true⟩).2 z]
    constructor
    · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
      · cases j with
        | false => exact Or.inl rfl
        | true => exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
      · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
      · exact Or.inr ⟨PUnit.unit, rfl⟩

/-- **Uniqueness of the Saturated Fixed Point**: `saturatedPair uA uM` is the unique fixed point of
`Expansion.indraSpiralStep uA uM (some ·)` on full `Hyperset.{u} A × Hyperset.{u} A`. -/
theorem saturated_fixed_point_unique {A : Type u} (uA uM : A)
    (p : Hyperset.{u} A × Hyperset.{u} A) :
    Expansion.indraSpiralStep uA uM (some p) = p ↔ p = saturatedPair uA uM := by
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun _ _ => True
      Param := fun _ => PUnit.{u + 1}
      param := fun i _ => if i.down then Hyperset.atom uM else Hyperset.atom uA }
  constructor
  · intro hfix
    have hs := Expansion.indraSpiralStep_spec uA uM (some p)
    rw [hfix] at hs
    dsimp only at hs
    let solP : ULift.{u} Bool → Hyperset.{u} A := fun i => if i.down then p.2 else p.1
    have hsolP : Hyperset.IsSolution sys solP := by
      intro ⟨b⟩
      cases b with
      | false =>
        refine ⟨hs.1, fun z => ?_⟩
        simp only [solP, sys, Bool.false_eq_true, ↓reduceIte]
        rw [hs.2.2.1 z]
        constructor
        · rintro (rfl | rfl | ⟨_, hp, rfl⟩)
          · exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
          · exact Or.inr ⟨PUnit.unit, rfl⟩
          · cases hp
            exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
        · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
          · cases j with
            | false => exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)
            | true => exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      | true =>
        refine ⟨hs.2.1, fun z => ?_⟩
        simp only [solP, sys, ↓reduceIte]
        rw [hs.2.2.2 z]
        constructor
        · rintro (rfl | rfl | ⟨_, hp, rfl⟩)
          · exact Or.inl ⟨⟨false⟩, trivial, rfl⟩
          · exact Or.inr ⟨PUnit.unit, rfl⟩
          · cases hp
            exact Or.inl ⟨⟨true⟩, trivial, rfl⟩
        · rintro (⟨⟨j⟩, _, rfl⟩ | ⟨_, rfl⟩)
          · cases j with
            | false => exact Or.inl rfl
            | true => exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)
          · exact Or.inr (Or.inl rfl)
    have hsolStar := Classical.choose_spec (Hyperset.solution_exists sys)
    have heq := Hyperset.solution_unique hsolP hsolStar
    exact Prod.ext (congrFun heq ⟨false⟩) (congrFun heq ⟨true⟩)
  · rintro rfl
    have hstar := saturatedPair_spec uA uM
    have hs := Expansion.indraSpiralStep_spec uA uM (some (saturatedPair uA uM))
    cases hst : saturatedPair uA uM with
    | mk xStar yStar =>
    rw [hst] at hstar hs
    cases hpair : Expansion.indraSpiralStep uA uM (some (xStar, yStar)) with
    | mk aS mS =>
    rw [hpair] at hs
    dsimp only at hstar hs
    have hR : Hyperset.IsHypBisim (fun x y =>
        x = y ∨ (x = aS ∧ y = xStar) ∨ (x = mS ∧ y = yStar)) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x y (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
        · rw [hx, hy]
          exact ⟨⟨fun _ => hstar.1, fun _ => hs.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hstar.1 a)⟩⟩
        · rw [hx, hy]
          exact ⟨⟨fun _ => hstar.2.1, fun _ => hs.2.1⟩, fun a =>
            ⟨fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hs.2.1 a),
             fun h => absurd h.symm (Hyperset.atom_ne_of_isSet hstar.2.1 a)⟩⟩
      · rintro x y z₁ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) hz
        · exact ⟨z₁, hz, Or.inl rfl⟩
        · rw [hx] at hz; rw [hy]
          rcases (hs.2.2.1 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨xStar, (hstar.2.2.1 _).mpr (Or.inl rfl), Or.inl rfl⟩
        · rw [hx] at hz; rw [hy]
          rcases (hs.2.2.2 z₁).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
          · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
          · cases hp
            exact ⟨yStar, (hstar.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · rintro x y z₂ (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) hz
        · exact ⟨z₂, hz, Or.inl rfl⟩
        · rw [hx]; rw [hy] at hz
          rcases (hstar.2.2.1 z₂).mp hz with hz₂ | hz₂ | hz₂
          · rw [hz₂]
            exact ⟨xStar, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · rw [hz₂]
            exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · rw [hz₂]
            exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · rw [hx]; rw [hy] at hz
          rcases (hstar.2.2.2 z₂).mp hz with hz₂ | hz₂ | hz₂
          · rw [hz₂]
            exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · rw [hz₂]
            exact ⟨yStar, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨(xStar, yStar), rfl, rfl⟩)), Or.inl rfl⟩
          · rw [hz₂]
            exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
    exact Prod.ext (Hyperset.bisim_eq hR (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Hyperset.bisim_eq hR (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Iteration of `Expansion.indraSpiralStep uA uM (some ·)` starting from an arbitrary pair `p₀`. -/
noncomputable def spiralIter {A : Type u} (uA uM : A)
    (p₀ : Hyperset.{u} A × Hyperset.{u} A) : Nat → Hyperset.{u} A × Hyperset.{u} A
  | 0 => p₀
  | n + 1 => Expansion.indraSpiralStep uA uM (some (spiralIter uA uM p₀ n))

private theorem spiralIter_isSet {A : Type u} (uA uM : A)
    (p₀ : Hyperset.{u} A × Hyperset.{u} A)
    (hp₁ : Hyperset.IsSet p₀.1) (hp₂ : Hyperset.IsSet p₀.2) :
    ∀ n : Nat,
      Hyperset.IsSet (spiralIter uA uM p₀ n).1 ∧
      Hyperset.IsSet (spiralIter uA uM p₀ n).2
  | 0 => ⟨hp₁, hp₂⟩
  | n + 1 =>
    let hs := Expansion.indraSpiralStep_spec uA uM (some (spiralIter uA uM p₀ n))
    ⟨hs.1, hs.2.1⟩

/-- **Strict Ultrametric Contraction**: from any pair of sets `p` agreeing with
`saturatedPair uA uM` up to observation depth `k`, one application of
`Expansion.indraSpiralStep uA uM (some ·)` agrees up to observation depth `k + 1`. -/
theorem indraSpiralStep_contraction {A : Type u} (uA uM : A) :
    ∀ (k : Nat) (p : Hyperset.{u} A × Hyperset.{u} A),
      Hyperset.IsSet p.1 → Hyperset.IsSet p.2 →
      BisimUpTo k p.1 (saturatedPair uA uM).1 →
      BisimUpTo k p.2 (saturatedPair uA uM).2 →
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).2 (saturatedPair uA uM).2 := by
  intro k p hp₁ hp₂
  have hstar := saturatedPair_spec uA uM
  have hs := Expansion.indraSpiralStep_spec uA uM (some p)
  cases hst : saturatedPair uA uM with
  | mk xStar yStar =>
  rw [hst] at hstar
  cases hpair : Expansion.indraSpiralStep uA uM (some p) with
  | mk aS mS =>
  rw [hpair] at hs
  dsimp only at hstar hs ⊢
  have hstep : ∀ m : Nat,
      BisimUpTo m p.1 xStar → BisimUpTo m p.2 yStar →
      BisimUpTo m mS yStar → BisimUpTo m aS xStar →
      BisimUpTo (m + 1) aS xStar ∧ BisimUpTo (m + 1) mS yStar := by
    intro m hp1m hp2m hmSm haSm
    constructor
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hs.1 hstar.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hs.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, rfl⟩
        · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)), hmSm⟩
        · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl m _⟩
        · cases hp
          exact ⟨xStar, (hstar.2.2.1 _).mpr (Or.inl rfl), hp1m⟩
      · intro z₂ hz₂
        rcases (hstar.2.2.1 z₂).mp hz₂ with rfl | rfl | rfl
        · exact ⟨p.1, (hs.2.2.1 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hp1m⟩
        · exact ⟨mS, (hs.2.2.1 _).mpr (Or.inl rfl), hmSm⟩
        · exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hs.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, rfl⟩
        · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl), haSm⟩
        · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl m _⟩
        · cases hp
          exact ⟨yStar, (hstar.2.2.2 _).mpr (Or.inr (Or.inl rfl)), hp2m⟩
      · intro z₂ hz₂
        rcases (hstar.2.2.2 z₂).mp hz₂ with rfl | rfl | rfl
        · exact ⟨aS, (hs.2.2.2 _).mpr (Or.inl rfl), haSm⟩
        · exact ⟨p.2, (hs.2.2.2 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hp2m⟩
        · exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
  induction k with
  | zero =>
    intro h1 h2
    exact hstep 0 h1 h2
      (bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1)
      (bisimUpTo_zero_of_isSet hs.1 hstar.1)
  | succ j ih =>
    intro h1 h2
    have hprev := ih
      (bisimUpTo_mono (Nat.le_succ j) h1)
      (bisimUpTo_mono (Nat.le_succ j) h2)
    exact hstep (j + 1) h1 h2 hprev.2 hprev.1

/-- **Global Attractivity of the Saturated Fixed Point**: for any anchor atoms `uA uM : A` and any
initial pair of sets `p₀ : Hyperset.{u} A × Hyperset.{u} A`:
1. `saturatedPair uA uM` is the unique fixed point of `Expansion.indraSpiralStep uA uM (some ·)`,
2. `spiralIter uA uM p₀ n` converges to `saturatedPair uA uM` in `BisimUpTo` at rate `n`,
3. every Hennessy-Milner formula of modal rank at most `n` agrees between
   `spiralIter uA uM p₀ n` and `saturatedPair uA uM`, and
4. in particular, `Expansion.indraSpiral uA uM n` agrees with `saturatedPair uA uM` up to
   observation depth `n + 1`. -/
theorem saturated_global_attractor {A : Type u} (uA uM : A)
    (p₀ : Hyperset.{u} A × Hyperset.{u} A)
    (hp₁ : Hyperset.IsSet p₀.1) (hp₂ : Hyperset.IsSet p₀.2) :
    (∀ p : Hyperset.{u} A × Hyperset.{u} A,
      Expansion.indraSpiralStep uA uM (some p) = p ↔ p = saturatedPair uA uM) ∧
    (∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (saturatedPair uA uM).2) ∧
    (∀ n (φ : Expansion.HMLFormula A), modalRank φ ≤ n →
      (φ.sat (spiralIter uA uM p₀ n).1 ↔ φ.sat (saturatedPair uA uM).1) ∧
      (φ.sat (spiralIter uA uM p₀ n).2 ↔ φ.sat (saturatedPair uA uM).2)) ∧
    (∀ n : Nat,
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).2 (saturatedPair uA uM).2) := by
  have hstar := saturatedPair_spec uA uM
  have hconv : ∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (saturatedPair uA uM).2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨bisimUpTo_zero_of_isSet hp₁ hstar.1, bisimUpTo_zero_of_isSet hp₂ hstar.2.1⟩
    | succ k ih =>
      have hs := spiralIter_isSet uA uM p₀ hp₁ hp₂ k
      exact indraSpiralStep_contraction uA uM k (spiralIter uA uM p₀ k) hs.1 hs.2 ih.1 ih.2
  have hspiral : ∀ n : Nat,
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).1 (saturatedPair uA uM).1 ∧
      BisimUpTo (n + 1) (Expansion.indraSpiral uA uM n).2 (saturatedPair uA uM).2 := by
    intro n
    induction n with
    | zero =>
      have hs := Expansion.indraSpiralStep_spec uA uM none
      cases hst : saturatedPair uA uM with
      | mk xStar yStar =>
      rw [hst] at hstar
      change BisimUpTo 1 (Expansion.indraSpiralStep uA uM none).1 xStar ∧
        BisimUpTo 1 (Expansion.indraSpiralStep uA uM none).2 yStar
      cases hpair : Expansion.indraSpiralStep uA uM none with
      | mk a0 m0 =>
      rw [hpair] at hs
      dsimp only at hstar hs ⊢
      constructor
      · rw [BisimUpTo]
        refine ⟨bisimUpTo_zero_of_isSet hs.1 hstar.1, ?_, ?_⟩
        · intro z₁ hz₁
          rcases (hs.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, _⟩
          · exact ⟨yStar, (hstar.2.2.1 _).mpr (Or.inr (Or.inl rfl)),
              bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uA, (hstar.2.2.1 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl 0 _⟩
          · cases hp
        · intro z₂ hz₂
          rcases (hstar.2.2.1 z₂).mp hz₂ with rfl | rfl | rfl
          · exact ⟨m0, (hs.2.2.1 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.2.1 hstar.1⟩
          · exact ⟨m0, (hs.2.2.1 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uA, (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl 0 _⟩
      · rw [BisimUpTo]
        refine ⟨bisimUpTo_zero_of_isSet hs.2.1 hstar.2.1, ?_, ?_⟩
        · intro z₁ hz₁
          rcases (hs.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hp, _⟩
          · exact ⟨xStar, (hstar.2.2.2 _).mpr (Or.inl rfl),
              bisimUpTo_zero_of_isSet hs.1 hstar.1⟩
          · exact ⟨Hyperset.atom uM, (hstar.2.2.2 _).mpr (Or.inr (Or.inr rfl)), bisimUpTo_refl 0 _⟩
          · cases hp
        · intro z₂ hz₂
          rcases (hstar.2.2.2 z₂).mp hz₂ with rfl | rfl | rfl
          · exact ⟨a0, (hs.2.2.2 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.1 hstar.1⟩
          · exact ⟨a0, (hs.2.2.2 _).mpr (Or.inl rfl), bisimUpTo_zero_of_isSet hs.1 hstar.2.1⟩
          · exact ⟨Hyperset.atom uM, (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl 0 _⟩
    | succ k ih =>
      have hs := Expansion.indraSpiral_isSet uA uM k
      exact indraSpiralStep_contraction uA uM (k + 1) (Expansion.indraSpiral uA uM k)
        hs.1 hs.2 ih.1 ih.2
  refine ⟨saturated_fixed_point_unique uA uM, hconv, ?_, hspiral⟩
  intro n φ hrank
  exact ⟨bisimUpTo_hml_agree φ hrank (hconv n).1, bisimUpTo_hml_agree φ hrank (hconv n).2⟩

/-!
## Ultrametric Equivalence, Hereditary Image-Finiteness, and Pairwise Contraction

We complete the ultrametric structure of `BisimUpTo` by proving symmetry and transitivity (the
strong ultrametric triangle inequality), establishing ultrametric separation (Hennessy-Milner
completeness) on the hereditarily image-finite subspace `HImageFinite`, proving that both
`saturatedPair` and `Expansion.indraSpiral` lie in `HImageFinite`, and proving genuine pairwise
Banach contraction of `Expansion.indraSpiralStep uA uM (some ·)`.
-/

/-- Symmetry of finite-depth bisimilarity `BisimUpTo`. -/
theorem bisimUpTo_symm {A : Type u} :
    ∀ {k : Nat} {x y : Hyperset.{u} A}, BisimUpTo k x y → BisimUpTo k y x
  | 0, _, _, h => by
    rw [BisimUpTo] at h ⊢
    exact ⟨h.1.symm, fun a => (h.2 a).symm⟩
  | _ + 1, _, _, h => by
    rw [BisimUpTo] at h ⊢
    rcases h with ⟨h0, hf, hb⟩
    refine ⟨?_,
      fun z₂ hz₂ =>
        let ⟨z₁, hz₁, hbz⟩ := hb z₂ hz₂
        ⟨z₁, hz₁, bisimUpTo_symm hbz⟩,
      fun z₁ hz₁ =>
        let ⟨z₂, hz₂, hbz⟩ := hf z₁ hz₁
        ⟨z₂, hz₂, bisimUpTo_symm hbz⟩⟩
    rw [BisimUpTo] at h0 ⊢
    exact ⟨h0.1.symm, fun a => (h0.2 a).symm⟩

/-- Transitivity of finite-depth bisimilarity `BisimUpTo` (the strong ultrametric triangle
inequality `d(x, z) ≤ max (d(x, y), d(y, z))`). -/
theorem bisimUpTo_trans {A : Type u} :
    ∀ {k : Nat} {x y z : Hyperset.{u} A},
      BisimUpTo k x y → BisimUpTo k y z → BisimUpTo k x z
  | 0, _, _, _, hxy, hyz => by
    rw [BisimUpTo] at hxy hyz ⊢
    exact ⟨hxy.1.trans hyz.1, fun a => (hxy.2 a).trans (hyz.2 a)⟩
  | _ + 1, _, _, _, hxy, hyz => by
    rw [BisimUpTo] at hxy hyz ⊢
    rcases hxy with ⟨h0₁, hf₁, hb₁⟩
    rcases hyz with ⟨h0₂, hf₂, hb₂⟩
    refine ⟨?_,
      fun w₁ hw₁ =>
        let ⟨w₂, hw₂, h12⟩ := hf₁ w₁ hw₁
        let ⟨w₃, hw₃, h23⟩ := hf₂ w₂ hw₂
        ⟨w₃, hw₃, bisimUpTo_trans h12 h23⟩,
      fun w₃ hw₃ =>
        let ⟨w₂, hw₂, h23⟩ := hb₂ w₃ hw₃
        let ⟨w₁, hw₁, h12⟩ := hb₁ w₂ hw₂
        ⟨w₁, hw₁, bisimUpTo_trans h12 h23⟩⟩
    rw [BisimUpTo] at h0₁ h0₂ ⊢
    exact ⟨h0₁.1.trans h0₂.1, fun a => (h0₁.2 a).trans (h0₂.2 a)⟩

/-- A hyperset is image-finite if it has finitely many members. -/
def ImageFinite {A : Type u} (x : Hyperset.{u} A) : Prop :=
  {z : Hyperset.{u} A | Hyperset.Mem z x}.Finite

/-- A hyperset is hereditarily image-finite if every hyperset in its reflexive-transitive
membership closure is image-finite. -/
def HImageFinite {A : Type u} (x : Hyperset.{u} A) : Prop :=
  ∀ w, Relation.ReflTransGen (flip Hyperset.Mem) x w → ImageFinite w

/-- Hereditary image-finiteness is closed under membership. -/
theorem hImageFinite_of_mem {A : Type u} {x y : Hyperset.{u} A}
    (hx : HImageFinite x) (hyx : Hyperset.Mem y x) : HImageFinite y :=
  fun w hyw => hx w (Relation.ReflTransGen.head hyx hyw)

/-- Every urelement (atom) is hereditarily image-finite. -/
theorem hImageFinite_atom {A : Type u} (a : A) : HImageFinite (Hyperset.atom a) := by
  intro w hw
  cases hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hempty : {z : Hyperset.{u} A | Hyperset.Mem z (Hyperset.atom a)} = ∅ := by
      ext z
      exact ⟨fun h => Hyperset.not_mem_atom a z h, False.elim⟩
    rw [ImageFinite, hempty]
    exact Set.finite_empty
  | head hstep _ _ =>
    exact absurd hstep (Hyperset.not_mem_atom a _)

private theorem exists_ge_mem_of_finite {β : Type*} {s : Set β} (hs : s.Finite) :
    ∀ (f : Nat → β), (∀ k, f k ∈ s) →
    ∃ b ∈ s, ∀ n : Nat, ∃ k : Nat, n ≤ k ∧ f k = b := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro f hf
    exact False.elim (hf 0)
  | @insert a t _ _ ih =>
    intro f hf
    by_cases ha : ∀ n : Nat, ∃ k : Nat, n ≤ k ∧ f k = a
    · exact ⟨a, Set.mem_insert a t, ha⟩
    · have ⟨N, hN⟩ : ∃ N : Nat, ∀ k : Nat, N ≤ k → f k ≠ a := by
        by_contra h
        exact ha fun n => by
          by_contra hno
          exact h ⟨n, fun k hnk hfa => hno ⟨k, hnk, hfa⟩⟩
      have hg : ∀ k : Nat, f (N + k) ∈ t := fun k =>
        (hf (N + k)).resolve_left (hN (N + k) (Nat.le_add_right N k))
      obtain ⟨b, hbt, hb⟩ := ih (fun k => f (N + k)) hg
      refine ⟨b, Set.mem_insert_of_mem a hbt, fun n => ?_⟩
      obtain ⟨k, hnk, hfk⟩ := hb n
      exact ⟨N + k, Nat.le_trans hnk (Nat.le_add_left k N), hfk⟩

/-- **Ultrametric Separation on `HImageFinite`** (Hennessy-Milner theorem for hereditarily
image-finite hypersets): two hereditarily image-finite hypersets that are bisimilar at every
finite observation depth `k : Nat` are equal. -/
theorem bisimUpTo_eq_of_hImageFinite {A : Type u} {x y : Hyperset.{u} A}
    (hx : HImageFinite x) (hy : HImageFinite y)
    (hall : ∀ k : Nat, BisimUpTo k x y) : x = y := by
  have hR : Hyperset.IsHypBisim (fun u v : Hyperset.{u} A =>
      HImageFinite u ∧ HImageFinite v ∧ ∀ k : Nat, BisimUpTo k u v) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro u v ⟨_, _, h⟩
      have h0 := h 0
      rw [BisimUpTo] at h0
      exact h0
    · rintro u v z₁ ⟨hu, hv, h⟩ hz₁
      have hchoose : ∀ k : Nat, ∃ z₂ : Hyperset.{u} A,
          Hyperset.Mem z₂ v ∧ BisimUpTo k z₁ z₂ := by
        intro k
        have hk := h (k + 1)
        rw [BisimUpTo] at hk
        exact hk.2.1 z₁ hz₁
      choose f hfmem hfbisim using hchoose
      obtain ⟨z₂, hz₂, hfreq⟩ :=
        exists_ge_mem_of_finite (hv v Relation.ReflTransGen.refl) f hfmem
      refine ⟨z₂, hz₂, hImageFinite_of_mem hu hz₁, hImageFinite_of_mem hv hz₂, ?_⟩
      intro n
      obtain ⟨k, hnk, hfk⟩ := hfreq n
      have hbz : BisimUpTo k z₁ z₂ := by
        have h' := hfbisim k
        rwa [hfk] at h'
      exact bisimUpTo_mono hnk hbz
    · rintro u v z₂ ⟨hu, hv, h⟩ hz₂
      have hchoose : ∀ k : Nat, ∃ z₁ : Hyperset.{u} A,
          Hyperset.Mem z₁ u ∧ BisimUpTo k z₁ z₂ := by
        intro k
        have hk := h (k + 1)
        rw [BisimUpTo] at hk
        exact hk.2.2 z₂ hz₂
      choose f hfmem hfbisim using hchoose
      obtain ⟨z₁, hz₁, hfreq⟩ :=
        exists_ge_mem_of_finite (hu u Relation.ReflTransGen.refl) f hfmem
      refine ⟨z₁, hz₁, hImageFinite_of_mem hu hz₁, hImageFinite_of_mem hv hz₂, ?_⟩
      intro n
      obtain ⟨k, hnk, hfk⟩ := hfreq n
      have hbz : BisimUpTo k z₁ z₂ := by
        have h' := hfbisim k
        rwa [hfk] at h'
      exact bisimUpTo_mono hnk hbz
  exact Hyperset.bisim_eq hR ⟨hx, hy, hall⟩

private theorem imageFinite_of_subset_three {A : Type u} {x a b c : Hyperset.{u} A}
    (hsub : ∀ z, Hyperset.Mem z x → z = a ∨ z = b ∨ z = c) : ImageFinite x :=
  ((((Set.finite_singleton c).insert b).insert a).subset fun z hz => hsub z hz)

private theorem imageFinite_of_subset_two {A : Type u} {x a b : Hyperset.{u} A}
    (hsub : ∀ z, Hyperset.Mem z x → z = a ∨ z = b) : ImageFinite x :=
  (((Set.finite_singleton b).insert a).subset fun z hz => hsub z hz)

private theorem imageFinite_atom {A : Type u} (a : A) : ImageFinite (Hyperset.atom a) :=
  hImageFinite_atom a (Hyperset.atom a) Relation.ReflTransGen.refl

/-- Both components of `saturatedPair uA uM` are hereditarily image-finite. -/
theorem hImageFinite_saturatedPair {A : Type u} (uA uM : A) :
    HImageFinite (saturatedPair uA uM).1 ∧ HImageFinite (saturatedPair uA uM).2 := by
  have hstar := saturatedPair_spec uA uM
  cases hst : saturatedPair uA uM with
  | mk xStar yStar =>
  rw [hst] at hstar
  dsimp only at hstar ⊢
  have hclosed : ∀ {r w : Hyperset.{u} A},
      (r = xStar ∨ r = yStar) →
      Relation.ReflTransGen (flip Hyperset.Mem) r w →
      w = xStar ∨ w = yStar ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM := by
    intro r w hr hw
    induction hw with
    | refl => exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
    | tail _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases (hstar.2.2.1 _).mp hstep with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases (hstar.2.2.2 _).mp hstep with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hstep (Hyperset.not_mem_atom uA _)
      · exact absurd hstep (Hyperset.not_mem_atom uM _)
  have hinf : ∀ w, (w = xStar ∨ w = yStar ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM) →
      ImageFinite w := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact imageFinite_of_subset_three fun z hz => (hstar.2.2.1 z).mp hz
    · exact imageFinite_of_subset_three fun z hz => (hstar.2.2.2 z).mp hz
    · exact imageFinite_atom uA
    · exact imageFinite_atom uM
  exact ⟨fun w hw => hinf w (hclosed (Or.inl rfl) hw),
    fun w hw => hinf w (hclosed (Or.inr rfl) hw)⟩

/-- `Expansion.indraSpiralStep uA uM (some ·)` preserves hereditary image-finiteness. -/
theorem hImageFinite_indraSpiralStep {A : Type u} (uA uM : A)
    {p : Hyperset.{u} A × Hyperset.{u} A}
    (hp₁ : HImageFinite p.1) (hp₂ : HImageFinite p.2) :
    HImageFinite (Expansion.indraSpiralStep uA uM (some p)).1 ∧
    HImageFinite (Expansion.indraSpiralStep uA uM (some p)).2 := by
  have hs := Expansion.indraSpiralStep_spec uA uM (some p)
  cases hpair : Expansion.indraSpiralStep uA uM (some p) with
  | mk aS mS =>
  rw [hpair] at hs
  dsimp only at hs ⊢
  have hmemA : ∀ z, Hyperset.Mem z aS → z = mS ∨ z = Hyperset.atom uA ∨ z = p.1 := by
    intro z hz
    rcases (hs.2.2.1 z).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · cases hp; exact Or.inr (Or.inr rfl)
  have hmemM : ∀ z, Hyperset.Mem z mS → z = aS ∨ z = Hyperset.atom uM ∨ z = p.2 := by
    intro z hz
    rcases (hs.2.2.2 z).mp hz with rfl | rfl | ⟨_, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · cases hp; exact Or.inr (Or.inr rfl)
  have hclosed : ∀ {r w : Hyperset.{u} A},
      (r = aS ∨ r = mS) →
      Relation.ReflTransGen (flip Hyperset.Mem) r w →
      w = aS ∨ w = mS ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM ∨
        Relation.ReflTransGen (flip Hyperset.Mem) p.1 w ∨
        Relation.ReflTransGen (flip Hyperset.Mem) p.2 w := by
    intro r w hr hw
    induction hw with
    | refl => exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
    | tail _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl | h1 | h2
      · rcases hmemA _ hstep with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Relation.ReflTransGen.refl))))
      · rcases hmemM _ hstep with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Relation.ReflTransGen.refl))))
      · exact absurd hstep (Hyperset.not_mem_atom uA _)
      · exact absurd hstep (Hyperset.not_mem_atom uM _)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Relation.ReflTransGen.tail h1 hstep)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Relation.ReflTransGen.tail h2 hstep)))))
  have hinf : ∀ w,
      (w = aS ∨ w = mS ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM ∨
        Relation.ReflTransGen (flip Hyperset.Mem) p.1 w ∨
        Relation.ReflTransGen (flip Hyperset.Mem) p.2 w) →
      ImageFinite w := by
    rintro w (rfl | rfl | rfl | rfl | h1 | h2)
    · exact imageFinite_of_subset_three hmemA
    · exact imageFinite_of_subset_three hmemM
    · exact imageFinite_atom uA
    · exact imageFinite_atom uM
    · exact hp₁ w h1
    · exact hp₂ w h2
  exact ⟨fun w hw => hinf w (hclosed (Or.inl rfl) hw),
    fun w hw => hinf w (hclosed (Or.inr rfl) hw)⟩

/-- Every stage of `Expansion.indraSpiral uA uM` is hereditarily image-finite. -/
theorem hImageFinite_indraSpiral {A : Type u} (uA uM : A) :
    ∀ n : Nat,
      HImageFinite (Expansion.indraSpiral uA uM n).1 ∧
      HImageFinite (Expansion.indraSpiral uA uM n).2
  | 0 => by
    have hs := Expansion.indraSpiralStep_spec uA uM none
    change HImageFinite (Expansion.indraSpiralStep uA uM none).1 ∧
      HImageFinite (Expansion.indraSpiralStep uA uM none).2
    cases hpair : Expansion.indraSpiralStep uA uM none with
    | mk a0 m0 =>
    rw [hpair] at hs
    dsimp only at hs ⊢
    have hmemA : ∀ z, Hyperset.Mem z a0 → z = m0 ∨ z = Hyperset.atom uA := by
      intro z hz
      rcases (hs.2.2.1 z).mp hz with rfl | rfl | ⟨_, hp, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · cases hp
    have hmemM : ∀ z, Hyperset.Mem z m0 → z = a0 ∨ z = Hyperset.atom uM := by
      intro z hz
      rcases (hs.2.2.2 z).mp hz with rfl | rfl | ⟨_, hp, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · cases hp
    have hclosed : ∀ {r w : Hyperset.{u} A},
        (r = a0 ∨ r = m0) →
        Relation.ReflTransGen (flip Hyperset.Mem) r w →
        w = a0 ∨ w = m0 ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM := by
      intro r w hr hw
      induction hw with
      | refl => exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
      | tail _ hstep ih =>
        rcases ih with rfl | rfl | rfl | rfl
        · rcases hmemA _ hstep with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hmemM _ hstep with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hstep (Hyperset.not_mem_atom uA _)
        · exact absurd hstep (Hyperset.not_mem_atom uM _)
    have hinf : ∀ w, (w = a0 ∨ w = m0 ∨ w = Hyperset.atom uA ∨ w = Hyperset.atom uM) →
        ImageFinite w := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact imageFinite_of_subset_two hmemA
      · exact imageFinite_of_subset_two hmemM
      · exact imageFinite_atom uA
      · exact imageFinite_atom uM
    exact ⟨fun w hw => hinf w (hclosed (Or.inl rfl) hw),
      fun w hw => hinf w (hclosed (Or.inr rfl) hw)⟩
  | n + 1 =>
    let ih := hImageFinite_indraSpiral uA uM n
    hImageFinite_indraSpiralStep uA uM ih.1 ih.2

/-- **Pairwise Banach Ultrametric Contraction**: for any two pairs of sets `p` and `q` agreeing
up to observation depth `k`, one application of `Expansion.indraSpiralStep uA uM (some ·)` maps
them to pairs agreeing up to observation depth `k + 1`. -/
theorem indraSpiralStep_pairwise_contraction {A : Type u} (uA uM : A) :
    ∀ (k : Nat) {p q : Hyperset.{u} A × Hyperset.{u} A},
      Hyperset.IsSet p.1 → Hyperset.IsSet p.2 →
      Hyperset.IsSet q.1 → Hyperset.IsSet q.2 →
      BisimUpTo k p.1 q.1 → BisimUpTo k p.2 q.2 →
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).1
        (Expansion.indraSpiralStep uA uM (some q)).1 ∧
      BisimUpTo (k + 1) (Expansion.indraSpiralStep uA uM (some p)).2
        (Expansion.indraSpiralStep uA uM (some q)).2 := by
  intro k p q _ _ _ _
  have hsp := Expansion.indraSpiralStep_spec uA uM (some p)
  have hsq := Expansion.indraSpiralStep_spec uA uM (some q)
  cases hp : Expansion.indraSpiralStep uA uM (some p) with
  | mk aP mP =>
  cases hq : Expansion.indraSpiralStep uA uM (some q) with
  | mk aQ mQ =>
  rw [hp] at hsp
  rw [hq] at hsq
  dsimp only at hsp hsq ⊢
  have hstep : ∀ m : Nat,
      BisimUpTo m p.1 q.1 → BisimUpTo m p.2 q.2 →
      BisimUpTo m mP mQ → BisimUpTo m aP aQ →
      BisimUpTo (m + 1) aP aQ ∧ BisimUpTo (m + 1) mP mQ := by
    intro m hpq1 hpq2 hmPQ haPQ
    constructor
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hsp.1 hsq.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hsp.2.2.1 z₁).mp hz₁ with rfl | rfl | ⟨_, hpr, rfl⟩
        · exact ⟨mQ, (hsq.2.2.1 _).mpr (Or.inl rfl), hmPQ⟩
        · exact ⟨Hyperset.atom uA, (hsq.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hpr
          exact ⟨q.1, (hsq.2.2.1 _).mpr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)), hpq1⟩
      · intro z₂ hz₂
        rcases (hsq.2.2.1 z₂).mp hz₂ with rfl | rfl | ⟨_, hqr, rfl⟩
        · exact ⟨mP, (hsp.2.2.1 _).mpr (Or.inl rfl), hmPQ⟩
        · exact ⟨Hyperset.atom uA, (hsp.2.2.1 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hqr
          exact ⟨p.1, (hsp.2.2.1 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hpq1⟩
    · rw [BisimUpTo]
      refine ⟨bisimUpTo_zero_of_isSet hsp.2.1 hsq.2.1, ?_, ?_⟩
      · intro z₁ hz₁
        rcases (hsp.2.2.2 z₁).mp hz₁ with rfl | rfl | ⟨_, hpr, rfl⟩
        · exact ⟨aQ, (hsq.2.2.2 _).mpr (Or.inl rfl), haPQ⟩
        · exact ⟨Hyperset.atom uM, (hsq.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hpr
          exact ⟨q.2, (hsq.2.2.2 _).mpr (Or.inr (Or.inr ⟨q, rfl, rfl⟩)), hpq2⟩
      · intro z₂ hz₂
        rcases (hsq.2.2.2 z₂).mp hz₂ with rfl | rfl | ⟨_, hqr, rfl⟩
        · exact ⟨aP, (hsp.2.2.2 _).mpr (Or.inl rfl), haPQ⟩
        · exact ⟨Hyperset.atom uM, (hsp.2.2.2 _).mpr (Or.inr (Or.inl rfl)), bisimUpTo_refl m _⟩
        · cases hqr
          exact ⟨p.2, (hsp.2.2.2 _).mpr (Or.inr (Or.inr ⟨p, rfl, rfl⟩)), hpq2⟩
  induction k with
  | zero =>
    intro h1 h2
    exact hstep 0 h1 h2
      (bisimUpTo_zero_of_isSet hsp.2.1 hsq.2.1)
      (bisimUpTo_zero_of_isSet hsp.1 hsq.1)
  | succ j ih =>
    intro h1 h2
    have hprev := ih
      (bisimUpTo_mono (Nat.le_succ j) h1)
      (bisimUpTo_mono (Nat.le_succ j) h2)
    exact hstep (j + 1) h1 h2 hprev.2 hprev.1

/-- **Pairwise Cauchy Convergence**: for any two initial pairs of sets `p₀` and `q₀`, their
`n`-step iterates under `Expansion.indraSpiralStep uA uM (some ·)` agree up to observation
depth `n`. -/
theorem spiralIter_cauchy_pairwise {A : Type u} (uA uM : A)
    {p₀ q₀ : Hyperset.{u} A × Hyperset.{u} A}
    (hp₁ : Hyperset.IsSet p₀.1) (hp₂ : Hyperset.IsSet p₀.2)
    (hq₁ : Hyperset.IsSet q₀.1) (hq₂ : Hyperset.IsSet q₀.2) :
    ∀ n : Nat,
      BisimUpTo n (spiralIter uA uM p₀ n).1 (spiralIter uA uM q₀ n).1 ∧
      BisimUpTo n (spiralIter uA uM p₀ n).2 (spiralIter uA uM q₀ n).2
  | 0 => ⟨bisimUpTo_zero_of_isSet hp₁ hq₁, bisimUpTo_zero_of_isSet hp₂ hq₂⟩
  | k + 1 =>
    let hsp := spiralIter_isSet uA uM p₀ hp₁ hp₂ k
    let hsq := spiralIter_isSet uA uM q₀ hq₁ hq₂ k
    let ih := spiralIter_cauchy_pairwise uA uM hp₁ hp₂ hq₁ hq₂ k
    indraSpiralStep_pairwise_contraction uA uM k hsp.1 hsp.2 hsq.1 hsq.2 ih.1 ih.2

end Dynamics

end Indra
