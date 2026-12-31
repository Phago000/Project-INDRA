/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Epistemic.SituationFrame
public import Indra.Hyperset.ZFAU
public import Indra.Expansion.ModalLogic

/-!
# Aczel Hyperset Common-Knowledge Situations and Barwise (1988) Summary Bundle

This module completes `M4` of Project INDRA by bridging Barwise's fixed-point view of common
knowledge with Aczel's non-well-founded set universe `Indra.Hyperset.{u} A` and Hennessy-Milner
modal logic `Indra.Expansion.HMLFormula`:

1. **Aczel Circular Common-Knowledge Situation (`aczelCommonSit`)**: For any atoms `p a b : A`,
   solves the 3-variable flat system
   - `s* = {atom p, ka, kb}`,
   - `ka = {atom a, s*}`,
   - `kb = {atom b, s*}`
   via `Hyperset.solution_exists`, proving `ka = pair (atom a) s*`, `kb = pair (atom b) s*`,
   and `¬ IsWF (aczelCommonSit p a b)`.
2. **Finite Well-Founded Truncations (`aczelTruncSit`)**: Defines
   `s_0 := {atom p}` and `s_{n+1} := {atom p, {atom a, s_n}, {atom b, s_n}}`, proving
   `IsWF (aczelTruncSit p a b n)` for all `n`.
3. **Modal Separation (`knowFormula`, `iterKnowFormula`)**: Proves that `s*` satisfies every
   finite iterated knowledge formula `iterKnowFormula p a b k`, whereas under `p ≠ a`, `p ≠ b`,
   and `a ≠ b`, truncation `s_n` satisfies `iterKnowFormula p a b k` if and only if `k ≤ n`,
   separating `s*` from every finite truncation `s_n`.
4. **Master Summary (`barwise_three_views_summary`)**: Bundles the S4 topological separation,
   the S5 opaque-situation separation, and the Aczel circular situation dominance theorem.
-/

@[expose] public section

namespace Indra

universe u

namespace Epistemic

open Hyperset Expansion

variable {A : Type u}

/-! ### Aczel Hyperset Circular Common-Knowledge Situation -/

/-- Edge relation of the 3-variable Aczel common-knowledge flat system:
`0` (`s*`) points to `1` (`ka`) and `2` (`kb`), while `1` and `2` both point back to `0`. -/
def aczelCommonEdge : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop
  | ⟨0⟩, ⟨1⟩ => True
  | ⟨0⟩, ⟨2⟩ => True
  | ⟨1⟩, ⟨0⟩ => True
  | ⟨2⟩, ⟨0⟩ => True
  | _, _ => False

/-- The 3-variable flat system encoding Barwise's shared common-knowledge situation
`s* = {atom p, ka, kb}`, `ka = {atom a, s*}`, `kb = {atom b, s*}`. -/
def aczelCommonSys (p a b : A) : FlatSystem.{u} A (ULift.{u} (Fin 3)) where
  edge := aczelCommonEdge
  Param := fun _ => PUnit.{u + 1}
  param
    | ⟨0⟩, _ => atom p
    | ⟨1⟩, _ => atom a
    | ⟨2⟩, _ => atom b

/-- Chosen solution of `aczelCommonSys p a b` provided by Aczel's Solution Lemma. -/
noncomputable def aczelCommonSol (p a b : A) : ULift.{u} (Fin 3) → Hyperset.{u} A :=
  Classical.choose (solution_exists (aczelCommonSys p a b))

private theorem aczelCommonSol_isSolution (p a b : A) :
    IsSolution (aczelCommonSys p a b) (aczelCommonSol p a b) :=
  Classical.choose_spec (solution_exists (aczelCommonSys p a b))

/-- The Aczel circular common-knowledge situation `s* = {atom p, {atom a, s*}, {atom b, s*}}`. -/
noncomputable def aczelCommonSit (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨0⟩

/-- Agent `a`'s knowledge-state node `ka = {atom a, s*}` in the circular situation system. -/
noncomputable def aczelCommonKnowA (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨1⟩

/-- Agent `b`'s knowledge-state node `kb = {atom b, s*}` in the circular situation system. -/
noncomputable def aczelCommonKnowB (p a b : A) : Hyperset.{u} A :=
  aczelCommonSol p a b ⟨2⟩

/-- `aczelCommonSit p a b` is a set (not an urelement). -/
theorem isSet_aczelCommonSit (p a b : A) : IsSet (aczelCommonSit p a b) :=
  (aczelCommonSol_isSolution p a b ⟨0⟩).1

/-- `aczelCommonKnowA p a b` equals the unordered pair `{atom a, aczelCommonSit p a b}`. -/
theorem aczelCommonKnowA_eq_pair (p a b : A) :
    aczelCommonKnowA p a b = pair (atom a) (aczelCommonSit p a b) := by
  have hsol := aczelCommonSol_isSolution p a b ⟨1⟩
  refine ext_set hsol.1 (isSet_pair _ _) fun z => ?_
  rw [show Mem z (aczelCommonKnowA p a b) ↔ _ from hsol.2 z, mem_pair_iff]
  constructor
  · rintro (⟨⟨j⟩, hj, rfl⟩ | ⟨⟨⟩, rfl⟩)
    · match j with
      | ⟨0, _⟩ => exact Or.inr rfl
      | ⟨1, _⟩ => exact hj.elim
      | ⟨2, _⟩ => exact hj.elim
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr ⟨PUnit.unit, rfl⟩
    · exact Or.inl ⟨⟨0⟩, trivial, rfl⟩

/-- `aczelCommonKnowB p a b` equals the unordered pair `{atom b, aczelCommonSit p a b}`. -/
theorem aczelCommonKnowB_eq_pair (p a b : A) :
    aczelCommonKnowB p a b = pair (atom b) (aczelCommonSit p a b) := by
  have hsol := aczelCommonSol_isSolution p a b ⟨2⟩
  refine ext_set hsol.1 (isSet_pair _ _) fun z => ?_
  rw [show Mem z (aczelCommonKnowB p a b) ↔ _ from hsol.2 z, mem_pair_iff]
  constructor
  · rintro (⟨⟨j⟩, hj, rfl⟩ | ⟨⟨⟩, rfl⟩)
    · match j with
      | ⟨0, _⟩ => exact Or.inr rfl
      | ⟨1, _⟩ => exact hj.elim
      | ⟨2, _⟩ => exact hj.elim
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr ⟨PUnit.unit, rfl⟩
    · exact Or.inl ⟨⟨0⟩, trivial, rfl⟩

/-- Membership characterization of `aczelCommonSit p a b`. -/
theorem mem_aczelCommonSit_iff (p a b : A) (z : Hyperset.{u} A) :
    Mem z (aczelCommonSit p a b) ↔
      z = atom p ∨
        z = pair (atom a) (aczelCommonSit p a b) ∨
        z = pair (atom b) (aczelCommonSit p a b) := by
  have hsol := aczelCommonSol_isSolution p a b ⟨0⟩
  rw [show Mem z (aczelCommonSit p a b) ↔ _ from hsol.2 z]
  constructor
  · rintro (⟨⟨j⟩, hj, rfl⟩ | ⟨⟨⟩, rfl⟩)
    · match j with
      | ⟨0, _⟩ => exact hj.elim
      | ⟨1, _⟩ => exact Or.inr (Or.inl (aczelCommonKnowA_eq_pair p a b))
      | ⟨2, _⟩ => exact Or.inr (Or.inr (aczelCommonKnowB_eq_pair p a b))
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨PUnit.unit, rfl⟩
    · exact Or.inl ⟨⟨1⟩, trivial, (aczelCommonKnowA_eq_pair p a b).symm⟩
    · exact Or.inl ⟨⟨2⟩, trivial, (aczelCommonKnowB_eq_pair p a b).symm⟩

/-- Full specification of the Aczel circular common-knowledge situation
`s* = {atom p, {atom a, s*}, {atom b, s*}}`. -/
theorem aczelCommonSit_spec (p a b : A) :
    IsSet (aczelCommonSit p a b) ∧
      ∀ z : Hyperset.{u} A,
        Mem z (aczelCommonSit p a b) ↔
          z = atom p ∨
            z = pair (atom a) (aczelCommonSit p a b) ∨
            z = pair (atom b) (aczelCommonSit p a b) :=
  ⟨isSet_aczelCommonSit p a b, mem_aczelCommonSit_iff p a b⟩

/-- `aczelCommonSit p a b` is non-well-founded (it sits on a 2-cycle with `{atom a, s*}`). -/
theorem aczelCommonSit_not_wf (p a b : A) : ¬ IsWF (aczelCommonSit p a b) := by
  have h1 : Mem (aczelCommonSit p a b) (pair (atom a) (aczelCommonSit p a b)) :=
    (mem_pair_iff _ _ _).mpr (Or.inr rfl)
  have h2 : Mem (pair (atom a) (aczelCommonSit p a b)) (aczelCommonSit p a b) :=
    (mem_aczelCommonSit_iff p a b _).mpr (Or.inr (Or.inl rfl))
  exact not_isWF_of_two_cycle h1 h2

/-! ### Finite Well-Founded Truncations -/

/-- The `n`-th finite well-founded truncation of `aczelCommonSit p a b`:
- `s_0 = {atom p}`,
- `s_{n+1} = {atom p, {atom a, s_n}, {atom b, s_n}}`. -/
def aczelTruncSit (p a b : A) : ℕ → Hyperset.{u} A
  | 0 => singleton (atom p)
  | n + 1 =>
    insert (atom p)
      (pair (pair (atom a) (aczelTruncSit p a b n)) (pair (atom b) (aczelTruncSit p a b n)))

/-- Every finite truncation `aczelTruncSit p a b n` is a set. -/
theorem isSet_aczelTruncSit (p a b : A) : ∀ n : ℕ, IsSet (aczelTruncSit p a b n)
  | 0 => isSet_singleton _
  | _ + 1 => isSet_insert _ _

/-- Membership characterization for the base truncation `aczelTruncSit p a b 0`. -/
theorem mem_aczelTruncSit_zero_iff (p a b : A) (z : Hyperset.{u} A) :
    Mem z (aczelTruncSit p a b 0) ↔ z = atom p :=
  mem_singleton_iff z (atom p)

/-- Membership characterization for successor truncations `aczelTruncSit p a b (n + 1)`. -/
theorem mem_aczelTruncSit_succ_iff (p a b : A) (n : ℕ) (z : Hyperset.{u} A) :
    Mem z (aczelTruncSit p a b (n + 1)) ↔
      z = atom p ∨
        z = pair (atom a) (aczelTruncSit p a b n) ∨
        z = pair (atom b) (aczelTruncSit p a b n) := by
  rw [aczelTruncSit, mem_insert_iff, mem_pair_iff]

private theorem isWF_atom (a : A) : IsWF (atom a) :=
  Acc.intro _ fun y hy => absurd hy (not_mem_atom a y)

private theorem isWF_pair {x y : Hyperset.{u} A} (hx : IsWF x) (hy : IsWF y) :
    IsWF (pair x y) := by
  refine Acc.intro _ fun z hz => ?_
  rcases (mem_pair_iff z x y).mp hz with rfl | rfl
  · exact hx
  · exact hy

/-- Every finite truncation `aczelTruncSit p a b n` is well-founded. -/
theorem aczelTruncSit_isWF (p a b : A) : ∀ n : ℕ, IsWF (aczelTruncSit p a b n)
  | 0 => isWF_pair (isWF_atom p) (isWF_atom p)
  | n + 1 => by
    refine Acc.intro _ fun z hz => ?_
    rcases (mem_aczelTruncSit_succ_iff p a b n z).mp hz with rfl | rfl | rfl
    · exact isWF_atom p
    · exact isWF_pair (isWF_atom a) (aczelTruncSit_isWF p a b n)
    · exact isWF_pair (isWF_atom b) (aczelTruncSit_isWF p a b n)

/-! ### Hennessy-Milner Iterated Knowledge Formulas -/

/-- Epistemic modality asserting that the situation contains a knowledge record `{i, z, ...}`
linking agent `i` to some state satisfying `φ`. -/
def knowFormula (i : A) (φ : HMLFormula A) : HMLFormula A :=
  .diamond (.and (.diamond (.atom i)) (.diamond φ))

/-- Semantics characterization of `knowFormula`. -/
theorem knowFormula_sat_iff (i : A) (φ : HMLFormula A) (x : Hyperset.{u} A) :
    (knowFormula i φ).sat x ↔
      ∃ y, Mem y x ∧ Mem (atom i) y ∧ ∃ z, Mem z y ∧ φ.sat z := by
  simp only [knowFormula, HMLFormula.sat_diamond, HMLFormula.sat_and, HMLFormula.sat_atom]
  constructor
  · rintro ⟨y, hy, ⟨w, hw, rfl⟩, hz⟩
    exact ⟨y, hy, hw, hz⟩
  · rintro ⟨y, hy, ha, hz⟩
    exact ⟨y, hy, ⟨atom i, ha, rfl⟩, hz⟩

/-- Finite iterated mutual-knowledge formula family for proposition `p` and agents `a, b`:
- `iterKnowFormula p a b 0 = ◇p`,
- `iterKnowFormula p a b (k + 1) = ◇p ∧ know_a (iterKnowFormula p a b k) ∧ know_b (...)`. -/
def iterKnowFormula (p a b : A) : ℕ → HMLFormula A
  | 0 => .diamond (.atom p)
  | k + 1 =>
    .and (.diamond (.atom p))
      (.and (knowFormula a (iterKnowFormula p a b k)) (knowFormula b (iterKnowFormula p a b k)))

private theorem iterKnowFormula_implies_mem_atom_p {p a b : A} {k : ℕ} {x : Hyperset.{u} A}
    (h : (iterKnowFormula p a b k).sat x) : Mem (atom p) x := by
  cases k with
  | zero =>
    rcases h with ⟨y, hy, rfl⟩
    exact hy
  | succ _ =>
    rcases h.1 with ⟨y, hy, rfl⟩
    exact hy

/-- The circular Aczel situation `aczelCommonSit p a b` satisfies every finite iterated knowledge
formula `iterKnowFormula p a b k`. -/
theorem aczelCommon_sat_all (p a b : A) :
    ∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b)
  | 0 => ⟨atom p, (mem_aczelCommonSit_iff p a b _).mpr (Or.inl rfl), rfl⟩
  | k + 1 => by
    have ih := aczelCommon_sat_all p a b k
    refine ⟨⟨atom p, (mem_aczelCommonSit_iff p a b _).mpr (Or.inl rfl), rfl⟩, ?_, ?_⟩
    · rw [knowFormula_sat_iff]
      exact ⟨pair (atom a) (aczelCommonSit p a b),
        (mem_aczelCommonSit_iff p a b _).mpr (Or.inr (Or.inl rfl)),
        (mem_pair_iff _ _ _).mpr (Or.inl rfl),
        aczelCommonSit p a b, (mem_pair_iff _ _ _).mpr (Or.inr rfl), ih⟩
    · rw [knowFormula_sat_iff]
      exact ⟨pair (atom b) (aczelCommonSit p a b),
        (mem_aczelCommonSit_iff p a b _).mpr (Or.inr (Or.inr rfl)),
        (mem_pair_iff _ _ _).mpr (Or.inl rfl),
        aczelCommonSit p a b, (mem_pair_iff _ _ _).mpr (Or.inr rfl), ih⟩

/-- Exact modal-depth characterization of the finite truncations: for pairwise distinct atoms
`p, a, b`, `aczelTruncSit p a b n` satisfies `iterKnowFormula p a b k` iff `k ≤ n`. -/
theorem aczelTrunc_sat_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n := by
  have _ : p ≠ a ∧ p ≠ b := ⟨hpa, hpb⟩
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      exact ⟨fun _ => Nat.zero_le 0,
        fun _ => ⟨atom p, (mem_aczelTruncSit_zero_iff p a b _).mpr rfl, rfl⟩⟩
    | succ k =>
      constructor
      · intro h
        have ha : (knowFormula a (iterKnowFormula p a b k)).sat (aczelTruncSit p a b 0) := h.2.1
        rw [knowFormula_sat_iff] at ha
        rcases ha with ⟨y, hy, hay, _⟩
        rw [(mem_aczelTruncSit_zero_iff p a b y).mp hy] at hay
        exact absurd hay (not_mem_atom p (atom a))
      · intro hk
        omega
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      exact ⟨fun _ => Nat.zero_le _,
        fun _ => ⟨atom p, (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inl rfl), rfl⟩⟩
    | succ k =>
      constructor
      · intro h
        have ha : (knowFormula a (iterKnowFormula p a b k)).sat (aczelTruncSit p a b (n + 1)) :=
          h.2.1
        rw [knowFormula_sat_iff] at ha
        rcases ha with ⟨y, hy, hay, z, hzy, hz⟩
        rcases (mem_aczelTruncSit_succ_iff p a b n y).mp hy with rfl | rfl | rfl
        · exact absurd hay (not_mem_atom p (atom a))
        · rcases (mem_pair_iff z (atom a) (aczelTruncSit p a b n)).mp hzy with rfl | rfl
          · exact absurd (iterKnowFormula_implies_mem_atom_p hz) (not_mem_atom a (atom p))
          · exact Nat.succ_le_succ ((ih k).mp hz)
        · rcases (mem_pair_iff (atom a) (atom b) (aczelTruncSit p a b n)).mp hay with hEq | hSet
          · exact absurd (atom_injective hEq) hab
          · exact absurd hSet (atom_ne_of_isSet (isSet_aczelTruncSit p a b n) a)
      · intro hk
        have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
        have hsat : (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) := (ih k).mpr hkn
        refine ⟨⟨atom p, (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inl rfl), rfl⟩, ?_, ?_⟩
        · rw [knowFormula_sat_iff]
          exact ⟨pair (atom a) (aczelTruncSit p a b n),
            (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inl rfl)),
            (mem_pair_iff _ _ _).mpr (Or.inl rfl),
            aczelTruncSit p a b n, (mem_pair_iff _ _ _).mpr (Or.inr rfl), hsat⟩
        · rw [knowFormula_sat_iff]
          exact ⟨pair (atom b) (aczelTruncSit p a b n),
            (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inr rfl)),
            (mem_pair_iff _ _ _).mpr (Or.inl rfl),
            aczelTruncSit p a b n, (mem_pair_iff _ _ _).mpr (Or.inr rfl), hsat⟩

/-- For pairwise distinct atoms `p, a, b`, the circular Aczel situation is distinct from every
finite truncation `aczelTruncSit p a b n`. -/
theorem aczelCommon_ne_trunc (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (n : ℕ) :
    aczelCommonSit p a b ≠ aczelTruncSit p a b n := by
  intro heq
  have hsat : (iterKnowFormula p a b (n + 1)).sat (aczelTruncSit p a b n) :=
    heq ▸ aczelCommon_sat_all p a b (n + 1)
  have hle : n + 1 ≤ n := (aczelTrunc_sat_iff p a b hpa hpb hab n (n + 1)).mp hsat
  exact Nat.not_succ_le_self n hle

/-! ### Canonical Aczel Hyperset Epistemic Frame and Semantic Bridge -/

/-- Agent tag mapping Boolean agent indices to atoms `a` (`false`) and `b` (`true`). -/
def aczelAgentTag (a b : A) : Bool → A
  | false => a
  | true => b

/-- The proposition that atom `p` holds in a hyperset situation `s`. -/
def aczelFactProp (p : A) : Set (Hyperset.{u} A) :=
  {s | Mem (atom p) s}

/-- Kripke accessibility relation extracted directly from the membership structure of a hyperset
situation: agent `i` can move from `s` to `s` itself, to any set-valued payload `t` recorded
alongside `atom (aczelAgentTag a b i)` inside some element `k ∈ s`, or (when no record for agent
`i` exists in `s`) to `Hyperset.empty`. -/
def aczelRel (a b : A) (i : Bool) (s t : Hyperset.{u} A) : Prop :=
  t = s ∨
    (∃ k, Mem k s ∧ Mem (atom (aczelAgentTag a b i)) k ∧ Mem t k ∧ IsSet t) ∨
    (¬ (∃ k, Mem k s ∧ Mem (atom (aczelAgentTag a b i)) k) ∧ t = empty)

/-- `aczelRel a b i` is reflexive. -/
theorem aczelRel_refl (a b : A) (i : Bool) (s : Hyperset.{u} A) :
    aczelRel a b i s s :=
  Or.inl rfl

/-- Canonical reflexive Kripke `SitFrame` built on the Aczel hyperset universe `Hyperset.{u} A`. -/
def aczelSitFrame (a b : A) : SitFrame Bool (Hyperset.{u} A) (Hyperset.{u} A) :=
  ofKripke (aczelRel a b) (aczelRel_refl a b)

private theorem eq_of_mem_agent_pair {a b : A} (hab : a ≠ b) (i : Bool)
    {s t k : Hyperset.{u} A} (hs : IsSet s) (ht : IsSet t)
    (hk : k = pair (atom a) s ∨ k = pair (atom b) s)
    (hak : Mem (atom (aczelAgentTag a b i)) k) (htk : Mem t k) : t = s := by
  rcases hk with rfl | rfl
  · cases i with
    | false =>
      rcases (mem_pair_iff t (atom a) s).mp htk with rfl | rfl
      · exact absurd rfl (atom_ne_of_isSet ht a)
      · rfl
    | true =>
      rcases (mem_pair_iff (atom b) (atom a) s).mp hak with hEq | hSet
      · exact absurd (atom_injective hEq).symm hab
      · exact absurd hSet (atom_ne_of_isSet hs b)
  · cases i with
    | false =>
      rcases (mem_pair_iff (atom a) (atom b) s).mp hak with hEq | hSet
      · exact absurd (atom_injective hEq) hab
      · exact absurd hSet (atom_ne_of_isSet hs a)
    | true =>
      rcases (mem_pair_iff t (atom b) s).mp htk with rfl | rfl
      · exact absurd rfl (atom_ne_of_isSet ht b)
      · rfl

/-- Exact relational characterization on `aczelCommonSit`: for pairwise distinct atoms `p, a, b`,
every agent's accessibility relation at `s*` is a self-loop. -/
theorem aczelRel_common_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (i : Bool) (t : Hyperset.{u} A) :
    aczelRel a b i (aczelCommonSit p a b) t ↔ t = aczelCommonSit p a b := by
  have _ : p ≠ a ∧ p ≠ b := ⟨hpa, hpb⟩
  constructor
  · rintro (rfl | ⟨k, hk, hak, htk, htSet⟩ | ⟨hno, _⟩)
    · rfl
    · rcases (mem_aczelCommonSit_iff p a b k).mp hk with rfl | hpair
      · exact absurd hak (not_mem_atom p _)
      · exact eq_of_mem_agent_pair hab i (isSet_aczelCommonSit p a b) htSet hpair hak htk
    · exfalso
      apply hno
      cases i with
      | false =>
        exact ⟨pair (atom a) (aczelCommonSit p a b),
          (mem_aczelCommonSit_iff p a b _).mpr (Or.inr (Or.inl rfl)),
          (mem_pair_iff _ _ _).mpr (Or.inl rfl)⟩
      | true =>
        exact ⟨pair (atom b) (aczelCommonSit p a b),
          (mem_aczelCommonSit_iff p a b _).mpr (Or.inr (Or.inr rfl)),
          (mem_pair_iff _ _ _).mpr (Or.inl rfl)⟩
  · rintro rfl
    exact aczelRel_refl a b i _

/-- At the base truncation `aczelTruncSit p a b 0 = {atom p}`, no agent has a knowledge record, so
every agent can access `Hyperset.empty`. -/
theorem aczelRel_trunc_zero (p a b : A) (i : Bool) :
    aczelRel a b i (aczelTruncSit p a b 0) empty := by
  refine Or.inr (Or.inr ⟨?_, rfl⟩)
  rintro ⟨k, hk, hak⟩
  rw [(mem_aczelTruncSit_zero_iff p a b k).mp hk] at hak
  exact not_mem_atom p _ hak

/-- Exact relational characterization on successor truncations: for pairwise distinct atoms
`p, a, b`, every agent at `s_{n+1}` accesses exactly `s_{n+1}` and `s_n`. -/
theorem aczelRel_trunc_succ_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (n : ℕ) (i : Bool) (t : Hyperset.{u} A) :
    aczelRel a b i (aczelTruncSit p a b (n + 1)) t ↔
      t = aczelTruncSit p a b (n + 1) ∨ t = aczelTruncSit p a b n := by
  have _ : p ≠ a ∧ p ≠ b := ⟨hpa, hpb⟩
  constructor
  · rintro (rfl | ⟨k, hk, hak, htk, htSet⟩ | ⟨hno, _⟩)
    · exact Or.inl rfl
    · rcases (mem_aczelTruncSit_succ_iff p a b n k).mp hk with rfl | hpair
      · exact absurd hak (not_mem_atom p _)
      · exact Or.inr (eq_of_mem_agent_pair hab i (isSet_aczelTruncSit p a b n) htSet hpair hak htk)
    · exfalso
      apply hno
      cases i with
      | false =>
        exact ⟨pair (atom a) (aczelTruncSit p a b n),
          (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inl rfl)),
          (mem_pair_iff _ _ _).mpr (Or.inl rfl)⟩
      | true =>
        exact ⟨pair (atom b) (aczelTruncSit p a b n),
          (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inr rfl)),
          (mem_pair_iff _ _ _).mpr (Or.inl rfl)⟩
  · rintro (rfl | rfl)
    · exact aczelRel_refl a b i _
    · refine Or.inr (Or.inl ⟨pair (atom (aczelAgentTag a b i)) (aczelTruncSit p a b n), ?_,
        (mem_pair_iff _ _ _).mpr (Or.inl rfl),
        (mem_pair_iff _ _ _).mpr (Or.inr rfl),
        isSet_aczelTruncSit p a b n⟩)
      cases i with
      | false => exact (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inl rfl))
      | true => exact (mem_aczelTruncSit_succ_iff p a b n _).mpr (Or.inr (Or.inr rfl))

/-- In the canonical Aczel frame `aczelSitFrame a b`, the circular situation `aczelCommonSit p a b`
satisfies all three Barwise views of common knowledge (`CK_shared`, `CK_fix`, and `CK_iter`) for
`aczelFactProp p`. -/
theorem aczelCommonSit_all_three_views (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (aczelSitFrame a b).CK_shared (aczelCommonSit p a b) (aczelFactProp p) ∧
      (aczelSitFrame a b).CK_fix (aczelCommonSit p a b) (aczelFactProp p) ∧
      (aczelSitFrame a b).CK_iter (aczelCommonSit p a b) (aczelFactProp p) := by
  let F := aczelSitFrame a b
  have hshared : F.CK_shared (aczelCommonSit p a b) (aczelFactProp p) := by
    refine ⟨aczelCommonSit p a b, Relation.ReflTransGen.refl, ?_, ?_⟩
    · intro t ht
      have hteq : t = aczelCommonSit p a b := by
        induction ht with
        | refl => rfl
        | tail _ hstep ih =>
          obtain ⟨i, hri⟩ := hstep
          rw [ih] at hri
          exact (aczelRel_common_iff p a b hpa hpb hab i _).mp hri
      rw [hteq]
      exact (mem_aczelCommonSit_iff p a b _).mpr (Or.inl rfl)
    · intro t ht
      rw [F.mem_E]
      intro i u hru
      exact Relation.ReflTransGen.tail ht ⟨i, hru⟩
  have hfix : F.CK_fix (aczelCommonSit p a b) (aczelFactProp p) :=
    F.ck_shared_implies_ck_fix _ _ hshared
  have hiter : F.CK_iter (aczelCommonSit p a b) (aczelFactProp p) :=
    F.ck_fix_implies_ck_iter _ _ hfix
  exact ⟨hshared, hfix, hiter⟩

/-- Exact iterated everyone-knows depth on finite truncations in `aczelSitFrame a b`:
`s_n ∈ E^[k] (aczelFactProp p) ↔ k ≤ n`. -/
theorem aczelTruncSit_iter_iff (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ∀ k n : ℕ, aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) ↔ k ≤ n := by
  intro k
  induction k with
  | zero =>
    intro n
    simp only [Function.iterate_zero_apply, aczelFactProp, Set.mem_ofPred_eq, Nat.zero_le, iff_true]
    cases n with
    | zero => exact (mem_aczelTruncSit_zero_iff p a b _).mpr rfl
    | succ m => exact (mem_aczelTruncSit_succ_iff p a b m _).mpr (Or.inl rfl)
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', SitFrame.mem_E]
    cases n with
    | zero =>
      constructor
      · intro h
        have hemp : empty ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) :=
          h false empty (aczelRel_trunc_zero p a b false)
        have hmem : Mem (atom p) empty :=
          (aczelSitFrame a b).E_iterate_subset (aczelFactProp p) k hemp
        exact absurd hmem (not_mem_empty _)
      · intro hk
        omega
    | succ m =>
      constructor
      · intro h
        have hm : aczelTruncSit p a b m ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) :=
          h false (aczelTruncSit p a b m)
            ((aczelRel_trunc_succ_iff p a b hpa hpb hab m false _).mpr (Or.inr rfl))
        exact Nat.succ_le_succ ((ih m).mp hm)
      · intro hk i t hrt
        rcases (aczelRel_trunc_succ_iff p a b hpa hpb hab m i t).mp hrt with rfl | rfl
        · exact (ih (m + 1)).mpr (by omega)
        · exact (ih m).mpr (by omega)

/-- No finite well-founded truncation `aczelTruncSit p a b n` achieves common knowledge of
`aczelFactProp p` under any of the three Barwise views in `aczelSitFrame a b`. -/
theorem aczelTruncSit_no_common_knowledge (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (n : ℕ) :
    ¬ (aczelSitFrame a b).CK_iter (aczelTruncSit p a b n) (aczelFactProp p) ∧
      ¬ (aczelSitFrame a b).CK_fix (aczelTruncSit p a b n) (aczelFactProp p) ∧
      ¬ (aczelSitFrame a b).CK_shared (aczelTruncSit p a b n) (aczelFactProp p) := by
  let F := aczelSitFrame a b
  have hnot_iter : ¬ F.CK_iter (aczelTruncSit p a b n) (aczelFactProp p) := by
    intro h
    have hmem : aczelTruncSit p a b n ∈ (F.E)^[n + 1] (aczelFactProp p) :=
      Set.mem_iInter.mp h (n + 1)
    have hle : n + 1 ≤ n := (aczelTruncSit_iter_iff p a b hpa hpb hab (n + 1) n).mp hmem
    exact Nat.not_succ_le_self n hle
  have hnot_fix : ¬ F.CK_fix (aczelTruncSit p a b n) (aczelFactProp p) :=
    fun h => hnot_iter (F.ck_fix_implies_ck_iter _ _ h)
  have hnot_shared : ¬ F.CK_shared (aczelTruncSit p a b n) (aczelFactProp p) :=
    fun h => hnot_fix (F.ck_shared_implies_ck_fix _ _ h)
  exact ⟨hnot_iter, hnot_fix, hnot_shared⟩

/-- Exact syntax-to-frame-semantics bridge between `iterKnowFormula p a b k` (HML syntax) and the
iterated everyone-knows operator `((aczelSitFrame a b).E)^[k] (aczelFactProp p)` on both `s*` and
every finite truncation `s_n`. -/
theorem aczelSitFrame_hml_semantic_bridge (p a b : A) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b) ↔
        aczelCommonSit p a b ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) ∧
      (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔
        aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) := by
  refine ⟨fun k => ?_, fun n k => ?_⟩
  · exact ⟨fun _ => Set.mem_iInter.mp (aczelCommonSit_all_three_views p a b hpa hpb hab).2.2 k,
      fun _ => aczelCommon_sat_all p a b k⟩
  · rw [aczelTrunc_sat_iff p a b hpa hpb hab n k,
      aczelTruncSit_iter_iff p a b hpa hpb hab k n]

/-! ### Master Summary Theorem -/

/-- **Master Summary of Barwise (1988) Three Views of Common Knowledge**:
bundles
1. Strict separation `CK_fix ⊊ CK_iter` in the full 2-agent S4 topological interior frame
   `s4CounterFrame` at `w = none`,
2. Strict separation `CK_shared ⊊ CK_fix` in the full S5 frame `s5OpaqueFrame` with opaque
   singleton situations,
3. Dominance of the non-well-founded Aczel circular situation `aczelCommonSit p a b` over every
   finite well-founded truncation `aczelTruncSit p a b n` along `iterKnowFormula p a b`. -/
theorem barwise_three_views_summary {p a b : A} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    (s4CounterFrame.IsS4Frame ∧
        s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop) ∧
      (s5OpaqueFrame.IsS5Frame ∧
        ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ) ∧
      (¬ IsWF (aczelCommonSit p a b) ∧
        (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n) ∧
        (∀ n : ℕ, IsWF (aczelTruncSit p a b n)) ∧
        (∀ n : ℕ, aczelCommonSit p a b ≠ aczelTruncSit p a b n)) :=
  ⟨⟨s4CounterFrame_isS4, ck_fix_ssubset_ck_iter_S4⟩,
   ⟨s5OpaqueFrame_isS5, ck_shared_ssubset_ck_fix_S5⟩,
   ⟨aczelCommonSit_not_wf p a b,
    aczelCommon_sat_all p a b,
    aczelTrunc_sat_iff p a b hpa hpb hab,
    aczelTruncSit_isWF p a b,
    aczelCommon_ne_trunc p a b hpa hpb hab⟩⟩

/-- **Bridged Master Summary of Barwise (1988) Three Views of Common Knowledge**:
extends `barwise_three_views_summary` with the semantic bridge connecting Aczel hypersets
(`aczelCommonSit`, `aczelTruncSit`) directly to the canonical reflexive Kripke `SitFrame`
`aczelSitFrame a b` and its three common-knowledge views (`CK_shared`, `CK_fix`, `CK_iter`). -/
theorem barwise_three_views_bridged_summary {p a b : A}
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    ((s4CounterFrame.IsS4Frame ∧
        s4CounterFrame.CK_iter none s4Prop ∧ ¬ s4CounterFrame.CK_fix none s4Prop) ∧
      (s5OpaqueFrame.IsS5Frame ∧
        ∀ w : Bool, s5OpaqueFrame.CK_fix w Set.univ ∧ ¬ s5OpaqueFrame.CK_shared w Set.univ) ∧
      (¬ IsWF (aczelCommonSit p a b) ∧
        (∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔ k ≤ n) ∧
        (∀ n : ℕ, IsWF (aczelTruncSit p a b n)) ∧
        (∀ n : ℕ, aczelCommonSit p a b ≠ aczelTruncSit p a b n))) ∧
      ((aczelSitFrame a b).CK_shared (aczelCommonSit p a b) (aczelFactProp p) ∧
        (aczelSitFrame a b).CK_fix (aczelCommonSit p a b) (aczelFactProp p) ∧
        (aczelSitFrame a b).CK_iter (aczelCommonSit p a b) (aczelFactProp p)) ∧
      (∀ k n : ℕ,
        aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p) ↔ k ≤ n) ∧
      (∀ n : ℕ,
        ¬ (aczelSitFrame a b).CK_iter (aczelTruncSit p a b n) (aczelFactProp p) ∧
        ¬ (aczelSitFrame a b).CK_fix (aczelTruncSit p a b n) (aczelFactProp p) ∧
        ¬ (aczelSitFrame a b).CK_shared (aczelTruncSit p a b n) (aczelFactProp p)) ∧
      ((∀ k : ℕ, (iterKnowFormula p a b k).sat (aczelCommonSit p a b) ↔
          aczelCommonSit p a b ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p)) ∧
        (∀ n k : ℕ, (iterKnowFormula p a b k).sat (aczelTruncSit p a b n) ↔
          aczelTruncSit p a b n ∈ ((aczelSitFrame a b).E)^[k] (aczelFactProp p))) :=
  ⟨barwise_three_views_summary hpa hpb hab,
   aczelCommonSit_all_three_views p a b hpa hpb hab,
   aczelTruncSit_iter_iff p a b hpa hpb hab,
   aczelTruncSit_no_common_knowledge p a b hpa hpb hab,
   aczelSitFrame_hml_semantic_bridge p a b hpa hpb hab⟩

end Epistemic

end Indra
