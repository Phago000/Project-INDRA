/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Dynamics.SeveringWF
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic

/-!
# Winskel Prime Event Structures and Concurrent Causal Spiral

This module formalizes Winskel (1986) prime event structures and constructs a 1-bounded-skew
(barrier-synchronized) concurrent causal partial order `spiralEventNet` on `Bool × ℕ`, together
with an explicit conflict-branching structure `branchingEventNet` on `Option (Bool × ℕ)`, and an
injective semantic bridge into `Hyperset`, `HMLFormula`, `indraSpiral`, and `MarkedGraph.sever`.

1. **General Prime Event Structures**: `PrimeEventStructure`, `Concurrent`, `IsConfig`,
   `FinConfig`, `principalCause`, `ConfigStep`, `PrimeEventStructure.Enabled`, complete
   join-primeness of principal causes (`principalCause_complete_join_prime`), step/enablement
   equivalence (`configStep_iff_enabled`), and hereditary conflict exclusion
   (`conflict_excludes_future_cone`).
2. **Concurrent Causal Spiral & Branching**: `spiralEventNet` with genuine concurrent events
   (`spiralEventNet_concurrent`, `spiralEventNet_not_linear`), exhaustive 4-case classification of
   finite configurations (`spiralEventNet_finConfig_classification`), asynchronous half-beat
   concurrency diamonds (`spiralEventNet_concurrency_diamond`), and conflict-induced maximal
   configuration divergence (`branchingEventNet_maximal_configs`).
3. **Uniform Causal-Graph Hyperset Semantics**: `configGraph`, `configHyp`, `concurrentEdges`,
   and `causalGraph := (configGraph).sever (concurrentEdges)`, proving exact recovery of
   `Expansion.indraSpiral` (`configEvent_recovers_indraSpiral`), global injectivity via modal
   depth and `(◇◇uA, ◇◇uM)` separation (`configHyp_injective`), non-well-foundedness of balanced
   configurations (`balanced_configHyp_not_wf`), and global well-foundedness after severing
   concurrent edges (`causalGraph_isWF`).
4. **Winskel (1986) Full Representation Theorem**: `Config`, `Compat`, `PairwiseCompat`,
   `PrimeAlgebraicDomain`, `EventStructureIso`, `configDomain`,
   `configDomain_isCompletePrime_iff`, `domainToES`, `winskel_domain_representation`, and
   `winskel_eventStructure_representation`.
-/

@[expose] public section

namespace Indra

universe u

namespace Extensions

open Hyperset Expansion Dynamics

/-! ## 1. General Winskel Prime Event Structures -/

/-- A Winskel (1986) prime event structure on event type `E`:
a partial order `le` with finite principal downward cones (`finite_causes`) and an irreflexive,
symmetric, hereditary conflict relation `conflict`. -/
structure PrimeEventStructure (E : Type u) where
  /-- Causal dependency partial order. -/
  le : E → E → Prop
  /-- Reflexivity of causal dependency. -/
  le_refl : ∀ e, le e e
  /-- Transitivity of causal dependency. -/
  le_trans : ∀ e₁ e₂ e₃, le e₁ e₂ → le e₂ e₃ → le e₁ e₃
  /-- Antisymmetry of causal dependency. -/
  le_antisymm : ∀ e₁ e₂, le e₁ e₂ → le e₂ e₁ → e₁ = e₂
  /-- Symmetric conflict (mutual exclusion) relation. -/
  conflict : E → E → Prop
  /-- Conflict is irreflexive. -/
  conflict_irrefl : ∀ e, ¬ conflict e e
  /-- Conflict is symmetric. -/
  conflict_symm : ∀ e₁ e₂, conflict e₁ e₂ → conflict e₂ e₁
  /-- Every event has finitely many causal predecessors (principle of finite causes). -/
  finite_causes : ∀ e : E, {d : E | le d e}.Finite
  /-- Conflict propagates upward along causal dependency. -/
  conflict_hereditary : ∀ e₁ e₂ e₃, conflict e₁ e₂ → le e₂ e₃ → conflict e₁ e₃

variable {E : Type u}

/-- Two events are concurrent if they are causally incomparable and conflict-free. -/
def Concurrent (ES : PrimeEventStructure E) (e₁ e₂ : E) : Prop :=
  ¬ ES.le e₁ e₂ ∧ ¬ ES.le e₂ e₁ ∧ ¬ ES.conflict e₁ e₂

/-- A configuration is a downward-closed, conflict-free set of events. -/
def IsConfig (ES : PrimeEventStructure E) (C : Set E) : Prop :=
  (∀ e ∈ C, ∀ d, ES.le d e → d ∈ C) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, ¬ ES.conflict e₁ e₂)

/-- The type of finite configurations of a prime event structure. -/
abbrev FinConfig (ES : PrimeEventStructure E) : Type u :=
  {C : Set E // IsConfig ES C ∧ C.Finite}

/-- The principal causal cone (downward closure) of an event `e`. -/
def principalCause (ES : PrimeEventStructure E) (e : E) : Set E :=
  {d : E | ES.le d e}

/-- A single-event configuration extension step from `C` to `C'` by executing `e`. -/
def ConfigStep (ES : PrimeEventStructure E) (C C' : FinConfig ES) (e : E) : Prop :=
  e ∉ C.val ∧ C'.val = insert e C.val

/-- An event `e` is enabled at `C` if it has not yet occurred, all its strict causal predecessors
are in `C`, and it does not conflict with any event already in `C`. -/
def PrimeEventStructure.Enabled (ES : PrimeEventStructure E) (C : FinConfig ES) (e : E) : Prop :=
  e ∉ C.val ∧
  (∀ d, ES.le d e → d ≠ e → d ∈ C.val) ∧
  (∀ c ∈ C.val, ¬ ES.conflict c e)

/-- Every principal cause `principalCause ES e` is a configuration. -/
theorem principalCause_isConfig (ES : PrimeEventStructure E) (e : E) :
    IsConfig ES (principalCause ES e) := by
  refine ⟨fun x hx d hdx => ES.le_trans d x e hdx hx, fun e₁ h₁ e₂ h₂ hc => ?_⟩
  have h1e : ES.conflict e₁ e := ES.conflict_hereditary e₁ e₂ e hc h₂
  have hee : ES.conflict e e :=
    ES.conflict_hereditary e e₁ e (ES.conflict_symm e₁ e h1e) h₁
  exact ES.conflict_irrefl e hee

/-- Every principal cause `principalCause ES e` is a finite configuration. -/
theorem principalCause_mem_finConfig (ES : PrimeEventStructure E) (e : E) :
    IsConfig ES (principalCause ES e) ∧ (principalCause ES e).Finite :=
  ⟨principalCause_isConfig ES e, ES.finite_causes e⟩

/-- Every principal cause is completely join-prime in the poset of finite configurations:
if it is contained in an arbitrary indexed union of finite configurations, it is contained in
at least one member of the family. -/
theorem principalCause_complete_join_prime (ES : PrimeEventStructure E) {ι : Sort*}
    (F : ι → FinConfig ES) (e : E)
    (hsub : principalCause ES e ⊆ ⋃ i, (F i).val) :
    ∃ i, principalCause ES e ⊆ (F i).val := by
  have he : e ∈ ⋃ i, (F i).val := hsub (ES.le_refl e)
  rcases Set.mem_iUnion.mp he with ⟨i, hi⟩
  exact ⟨i, fun d hd => (F i).property.1.1 e hi d hd⟩

/-- A finite configuration can step by event `e` if and only if `e` is enabled at `C`. -/
theorem configStep_iff_enabled (ES : PrimeEventStructure E) (C : FinConfig ES) (e : E) :
    (∃ C', ConfigStep ES C C' e) ↔ ES.Enabled C e := by
  constructor
  · rintro ⟨C', he, hC'⟩
    refine ⟨he, ?_, ?_⟩
    · intro d hde hne
      have he' : e ∈ C'.val := by rw [hC']; exact Set.mem_insert e C.val
      have hd' : d ∈ C'.val := C'.property.1.1 e he' d hde
      rw [hC'] at hd'
      exact hd'.resolve_left hne
    · intro c hc
      have hc' : c ∈ C'.val := by rw [hC']; exact Set.mem_insert_of_mem e hc
      have he' : e ∈ C'.val := by rw [hC']; exact Set.mem_insert e C.val
      exact C'.property.1.2 c hc' e he'
  · rintro ⟨he, hpred, hnc⟩
    have hcfg : IsConfig ES (insert e C.val) := by
      refine ⟨?_, ?_⟩
      · intro x hx d hdx
        rcases Set.mem_insert_iff.mp hx with hxe | hxC
        · subst hxe
          by_cases hde : d = x
          · subst hde; exact Set.mem_insert d C.val
          · exact Set.mem_insert_of_mem x (hpred d hdx hde)
        · exact Set.mem_insert_of_mem e (C.property.1.1 x hxC d hdx)
      · intro e₁ h₁ e₂ h₂
        rcases Set.mem_insert_iff.mp h₁ with h1e | h₁C <;>
        rcases Set.mem_insert_iff.mp h₂ with h2e | h₂C
        · rw [h1e, h2e]; exact ES.conflict_irrefl e
        · rw [h1e]; exact fun hc => hnc e₂ h₂C (ES.conflict_symm e e₂ hc)
        · rw [h2e]; exact hnc e₁ h₁C
        · exact C.property.1.2 e₁ h₁C e₂ h₂C
    exact ⟨⟨insert e C.val, hcfg, C.property.2.insert e⟩, he, rfl⟩

/-- Any event conflicting with an element of `C` excludes its entire causal future cone from
`C`. -/
theorem conflict_excludes_future_cone (ES : PrimeEventStructure E) {C : FinConfig ES}
    {e₁ e₂ : E} (hc : ES.conflict e₁ e₂) (he₁ : e₁ ∈ C.val) :
    ∀ e₃, ES.le e₂ e₃ → e₃ ∉ C.val :=
  fun e₃ h23 he₃ => C.property.1.2 e₁ he₁ e₃ he₃ (ES.conflict_hereditary e₁ e₂ e₃ hc h23)

/-! ## 2. Concrete Concurrent Causal Spiral and Conflict-Branching Event Structures -/

/-- The 1-bounded-skew (barrier-synchronized) concurrent causal partial order on `Bool × ℕ`:
within each track `b ∈ {false, true}`, events are linearly ordered by `ℕ`; across distinct
tracks, `(b₁, k)` strictly precedes `(b₂, n)` whenever `k < n`. Events at the same stage
`(false, n)` and `(true, n)` are concurrent. -/
def spiralEventNet : PrimeEventStructure (Bool × ℕ) where
  le e₁ e₂ := (e₁.1 = e₂.1 ∧ e₁.2 ≤ e₂.2) ∨ (e₁.1 ≠ e₂.1 ∧ e₁.2 < e₂.2)
  le_refl e := Or.inl ⟨rfl, Nat.le_refl e.2⟩
  le_trans e₁ e₂ e₃ h12 h23 := by
    rcases h12 with ⟨hb1, hk1⟩ | ⟨hb1, hk1⟩ <;> rcases h23 with ⟨hb2, hk2⟩ | ⟨hb2, hk2⟩
    · exact Or.inl ⟨hb1.trans hb2, Nat.le_trans hk1 hk2⟩
    · exact Or.inr ⟨hb1 ▸ hb2, Nat.lt_of_le_of_lt hk1 hk2⟩
    · exact Or.inr ⟨hb2 ▸ hb1, Nat.lt_of_lt_of_le hk1 hk2⟩
    · have hb13 : e₁.1 = e₃.1 := by
        cases h1 : e₁.1 <;> cases h2 : e₂.1 <;> cases h3 : e₃.1 <;> simp_all
      exact Or.inl ⟨hb13, Nat.le_of_lt (Nat.lt_trans hk1 hk2)⟩
  le_antisymm e₁ e₂ h12 h21 := by
    rcases e₁ with ⟨b₁, k₁⟩
    rcases e₂ with ⟨b₂, k₂⟩
    rcases h12 with ⟨hb, hk1⟩ | ⟨hb, hk1⟩
    · rcases h21 with ⟨_, hk2⟩ | ⟨hb', _⟩
      · exact Prod.ext hb (Nat.le_antisymm hk1 hk2)
      · exact absurd hb.symm hb'
    · rcases h21 with ⟨hb', _⟩ | ⟨_, hk2⟩
      · exact absurd hb'.symm hb
      · dsimp only at hk1 hk2; omega
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm _ _ h := h
  finite_causes e := by
    have hfin : {x : Bool × ℕ | x.2 ≤ e.2}.Finite :=
      (Set.finite_univ.image (fun p : Bool × Fin (e.2 + 1) => (p.1, p.2.val))).subset
        fun ⟨b, k⟩ hk => ⟨(b, ⟨k, Nat.lt_succ_of_le hk⟩), Set.mem_univ _, rfl⟩
    exact hfin.subset fun ⟨_, k⟩ h => by
      change k ≤ e.2
      rcases h with ⟨_, hk⟩ | ⟨_, hk⟩ <;> dsimp only at hk <;> omega
  conflict_hereditary _ _ _ h _ := h

/-- At every stage `n`, the two track events `(false, n)` and `(true, n)` are concurrent. -/
theorem spiralEventNet_concurrent (n : ℕ) :
    Concurrent spiralEventNet (false, n) (true, n) := by
  refine ⟨?_, ?_, id⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · cases h
    · exact Nat.lt_irrefl n h
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · cases h
    · exact Nat.lt_irrefl n h

/-- The concurrent causal spiral `spiralEventNet` is not linearly ordered. -/
theorem spiralEventNet_not_linear :
    ¬ ∀ e₁ e₂ : Bool × ℕ, spiralEventNet.le e₁ e₂ ∨ spiralEventNet.le e₂ e₁ := by
  intro hlin
  have hc := spiralEventNet_concurrent 0
  rcases hlin (false, 0) (true, 0) with h | h
  · exact hc.1 h
  · exact hc.2.1 h

/-- The empty configuration of `spiralEventNet`. -/
def emptyConfig : FinConfig spiralEventNet :=
  ⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩

/-- The balanced configuration `{(false, k) | k ≤ n} ∪ {(true, k) | k ≤ n}`. -/
def balancedConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | e.2 ≤ n},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      change k ≤ n at hk
      change j ≤ n
      rcases hle with ⟨_, hj⟩ | ⟨_, hj⟩ <;> (dsimp only at hj; omega),
     fun _ _ _ _ h => h⟩,
    (Set.finite_univ.image (fun p : Bool × Fin (n + 1) => (p.1, p.2.val))).subset
      fun ⟨b, k⟩ hk => ⟨(b, ⟨k, Nat.lt_succ_of_le hk⟩), Set.mem_univ _, rfl⟩⟩

/-- The agent-ahead half-beat configuration `{(false, k) | k ≤ n} ∪ {(true, k) | k < n}`. -/
def agentAheadConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | (e.1 = false ∧ e.2 ≤ n) ∨ (e.1 = true ∧ e.2 < n)},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      rcases hle with ⟨hb, hj⟩ | ⟨hb, hj⟩ <;>
        (cases b <;> cases b' <;>
          simp only [Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false, false_and,
            true_and, or_false, false_or] at hk hb ⊢ <;>
          dsimp only at hj <;>
          first | exact absurd rfl hb | omega),
     fun _ _ _ _ h => h⟩,
    (balancedConfig n).property.2.subset fun ⟨_, k⟩ hk => by
      change k ≤ n
      rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp only at h <;> omega⟩

/-- The macro-ahead half-beat configuration `{(false, k) | k < n} ∪ {(true, k) | k ≤ n}`. -/
def macroAheadConfig (n : ℕ) : FinConfig spiralEventNet :=
  ⟨{e : Bool × ℕ | (e.1 = false ∧ e.2 < n) ∨ (e.1 = true ∧ e.2 ≤ n)},
    ⟨by
      rintro ⟨b, k⟩ hk ⟨b', j⟩ hle
      rcases hle with ⟨hb, hj⟩ | ⟨hb, hj⟩ <;>
        (cases b <;> cases b' <;>
          simp only [Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false, false_and,
            true_and, or_false, false_or] at hk hb ⊢ <;>
          dsimp only at hj <;>
          first | exact absurd rfl hb | omega),
     fun _ _ _ _ h => h⟩,
    (balancedConfig n).property.2.subset fun ⟨_, k⟩ hk => by
      change k ≤ n
      rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp only at h <;> omega⟩

@[simp] theorem mem_emptyConfig_iff (e : Bool × ℕ) : e ∈ emptyConfig.val ↔ False := Iff.rfl

@[simp] theorem mem_balancedConfig_iff (n : ℕ) (e : Bool × ℕ) :
    e ∈ (balancedConfig n).val ↔ e.2 ≤ n := Iff.rfl

@[simp] theorem mem_agentAheadConfig_iff (n : ℕ) (e : Bool × ℕ) :
    e ∈ (agentAheadConfig n).val ↔ (e.1 = false ∧ e.2 ≤ n) ∨ (e.1 = true ∧ e.2 < n) := Iff.rfl

@[simp] theorem mem_macroAheadConfig_iff (n : ℕ) (e : Bool × ℕ) :
    e ∈ (macroAheadConfig n).val ↔ (e.1 = false ∧ e.2 < n) ∨ (e.1 = true ∧ e.2 ≤ n) := Iff.rfl

private theorem track_finset_max (C : FinConfig spiralEventNet) (b : Bool)
    (hne : ∃ k, (b, k) ∈ C.val) :
    ∃ m, (b, m) ∈ C.val ∧ ∀ k, (b, k) ∈ C.val ↔ k ≤ m := by
  let S : Set ℕ := {k : ℕ | (b, k) ∈ C.val}
  have hSfin : S.Finite := C.property.2.preimage (fun _ _ _ _ h => (Prod.mk.inj h).2)
  let fs : Finset ℕ := hSfin.toFinset
  have hfs_ne : fs.Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨k, hSfin.mem_toFinset.mpr hk⟩
  let m := fs.max' hfs_ne
  have hm_mem : (b, m) ∈ C.val := hSfin.mem_toFinset.mp (Finset.max'_mem fs hfs_ne)
  refine ⟨m, hm_mem, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    exact Finset.le_max' fs k (hSfin.mem_toFinset.mpr hk)
  · intro hle
    exact C.property.1.1 (b, m) hm_mem (b, k) (Or.inl ⟨rfl, hle⟩)

/-- Exhaustive 4-case classification of all finite configurations of `spiralEventNet`. -/
theorem spiralEventNet_finConfig_classification (C : FinConfig spiralEventNet) :
    C = emptyConfig ∨
    (∃ n, C = balancedConfig n) ∨
    (∃ n, C = agentAheadConfig n) ∨
    (∃ n, C = macroAheadConfig n) := by
  by_cases hf : ∃ k, (false, k) ∈ C.val <;> by_cases ht : ∃ k, (true, k) ∈ C.val
  · rcases track_finset_max C false hf with ⟨nf, hnf, hiff_f⟩
    rcases track_finset_max C true ht with ⟨nt, hnt, hiff_t⟩
    have hft : nf ≤ nt + 1 := by
      by_cases h0 : nf = 0
      · omega
      · have hmem : (true, nf - 1) ∈ C.val :=
          C.property.1.1 (false, nf) hnf (true, nf - 1) (Or.inr ⟨by simp, by dsimp; omega⟩)
        have hle : nf - 1 ≤ nt := (hiff_t (nf - 1)).mp hmem
        omega
    have htf : nt ≤ nf + 1 := by
      by_cases h0 : nt = 0
      · omega
      · have hmem : (false, nt - 1) ∈ C.val :=
          C.property.1.1 (true, nt) hnt (false, nt - 1) (Or.inr ⟨by simp, by dsimp; omega⟩)
        have hle : nt - 1 ≤ nf := (hiff_f (nt - 1)).mp hmem
        omega
    by_cases heq : nf = nt
    · right; left; refine ⟨nf, Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)⟩
      cases b with
      | false => exact hiff_f k
      | true => rw [hiff_t k, ← heq]; rfl
    · by_cases hlt : nt < nf
      · have hnf_eq : nf = nt + 1 := by omega
        right; right; left; refine ⟨nf, Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)⟩
        cases b with
        | false => simp [hiff_f k]
        | true => simp [hiff_t k]; omega
      · have hnt_eq : nt = nf + 1 := by omega
        right; right; right; refine ⟨nt, Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)⟩
        cases b with
        | false => simp [hiff_f k]; omega
        | true => simp [hiff_t k]
  · rcases track_finset_max C false hf with ⟨nf, hnf, hiff_f⟩
    have hnf0 : nf = 0 := by
      by_contra hne
      have hmem : (true, 0) ∈ C.val :=
        C.property.1.1 (false, nf) hnf (true, 0) (Or.inr ⟨by simp, by dsimp; omega⟩)
      exact ht ⟨0, hmem⟩
    subst hnf0
    right; right; left; refine ⟨0, Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)⟩
    cases b with
    | false => simp [hiff_f k]
    | true => simp [show ¬ (true, k) ∈ C.val from fun hk => ht ⟨k, hk⟩]
  · rcases track_finset_max C true ht with ⟨nt, hnt, hiff_t⟩
    have hnt0 : nt = 0 := by
      by_contra hne
      have hmem : (false, 0) ∈ C.val :=
        C.property.1.1 (true, nt) hnt (false, 0) (Or.inr ⟨by simp, by dsimp; omega⟩)
      exact hf ⟨0, hmem⟩
    subst hnt0
    right; right; right; refine ⟨0, Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)⟩
    cases b with
    | false => simp [show ¬ (false, k) ∈ C.val from fun hk => hf ⟨k, hk⟩]
    | true => simp [hiff_t k]
  · left
    refine Subtype.ext (Set.ext fun ⟨b, k⟩ => ?_)
    cases b with
    | false => simp [show ¬ (false, k) ∈ C.val from fun hk => hf ⟨k, hk⟩]
    | true => simp [show ¬ (true, k) ∈ C.val from fun hk => ht ⟨k, hk⟩]

/-- Asynchronous half-beat concurrency diamond: from `emptyConfig` (for `n = 0`) and from
`balancedConfig k` (for `n = k + 1`), both `(false, n)` and `(true, n)` are simultaneously
enabled, yielding two distinct half-beat configurations that reconverge at `balancedConfig n`. -/
theorem spiralEventNet_concurrency_diamond :
    (spiralEventNet.Enabled emptyConfig (false, 0) ∧
      spiralEventNet.Enabled emptyConfig (true, 0) ∧
      ConfigStep spiralEventNet emptyConfig (agentAheadConfig 0) (false, 0) ∧
      ConfigStep spiralEventNet emptyConfig (macroAheadConfig 0) (true, 0) ∧
      agentAheadConfig 0 ≠ macroAheadConfig 0 ∧
      ConfigStep spiralEventNet (agentAheadConfig 0) (balancedConfig 0) (true, 0) ∧
      ConfigStep spiralEventNet (macroAheadConfig 0) (balancedConfig 0) (false, 0)) ∧
    ∀ k : ℕ,
      spiralEventNet.Enabled (balancedConfig k) (false, k + 1) ∧
      spiralEventNet.Enabled (balancedConfig k) (true, k + 1) ∧
      ConfigStep spiralEventNet (balancedConfig k) (agentAheadConfig (k + 1)) (false, k + 1) ∧
      ConfigStep spiralEventNet (balancedConfig k) (macroAheadConfig (k + 1)) (true, k + 1) ∧
      agentAheadConfig (k + 1) ≠ macroAheadConfig (k + 1) ∧
      ConfigStep spiralEventNet (agentAheadConfig (k + 1)) (balancedConfig (k + 1)) (true, k + 1) ∧
      ConfigStep spiralEventNet (macroAheadConfig (k + 1))
        (balancedConfig (k + 1)) (false, k + 1) := by
  refine ⟨?_, ?_⟩
  · have hstepA : ConfigStep spiralEventNet emptyConfig (agentAheadConfig 0) (false, 0) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]
    have hstepM : ConfigStep spiralEventNet emptyConfig (macroAheadConfig 0) (true, 0) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]
    have hne : agentAheadConfig 0 ≠ macroAheadConfig 0 := by
      intro h
      have hmem : (false, 0) ∈ (agentAheadConfig 0).val := by simp
      rw [h] at hmem
      simp at hmem
    have hjoinA : ConfigStep spiralEventNet (agentAheadConfig 0) (balancedConfig 0) (true, 0) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]
    have hjoinM : ConfigStep spiralEventNet (macroAheadConfig 0) (balancedConfig 0) (false, 0) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]
    exact ⟨(configStep_iff_enabled _ _ _).mp ⟨_, hstepA⟩,
      (configStep_iff_enabled _ _ _).mp ⟨_, hstepM⟩,
      hstepA, hstepM, hne, hjoinA, hjoinM⟩
  · intro k
    have hstepA : ConfigStep spiralEventNet (balancedConfig k)
        (agentAheadConfig (k + 1)) (false, k + 1) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq] <;> omega
    have hstepM : ConfigStep spiralEventNet (balancedConfig k)
        (macroAheadConfig (k + 1)) (true, k + 1) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq] <;> omega
    have hne : agentAheadConfig (k + 1) ≠ macroAheadConfig (k + 1) := by
      intro h
      have hmem : (false, k + 1) ∈ (agentAheadConfig (k + 1)).val := by simp
      rw [h] at hmem
      simp at hmem
    have hjoinA : ConfigStep spiralEventNet (agentAheadConfig (k + 1))
        (balancedConfig (k + 1)) (true, k + 1) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]; omega
    have hjoinM : ConfigStep spiralEventNet (macroAheadConfig (k + 1))
        (balancedConfig (k + 1)) (false, k + 1) := by
      refine ⟨by simp, Set.ext fun ⟨b, j⟩ => ?_⟩
      cases b <;> simp [Prod.mk.injEq]; omega
    exact ⟨(configStep_iff_enabled _ _ _).mp ⟨_, hstepA⟩,
      (configStep_iff_enabled _ _ _).mp ⟨_, hstepM⟩,
      hstepA, hstepM, hne, hjoinA, hjoinM⟩

/-- A conflict-branching prime event structure on `Option (Bool × ℕ)` extending `spiralEventNet`
with a stopping event `none` that depends on stage `0` and conflicts with all events at stage
`k ≥ 1`. -/
def branchingEventNet : PrimeEventStructure (Option (Bool × ℕ)) where
  le
    | some e₁, some e₂ => spiralEventNet.le e₁ e₂
    | some (_, k), none => k = 0
    | none, none => True
    | none, some _ => False
  le_refl
    | some e => spiralEventNet.le_refl e
    | none => trivial
  le_trans
    | some e₁, some e₂, some e₃, h12, h23 => spiralEventNet.le_trans e₁ e₂ e₃ h12 h23
    | some (_, k₁), some (_, k₂), none, h12, h23 => by
      dsimp only at h23; subst h23
      rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp only at h; omega)
    | some _, none, none, h12, _ => h12
    | none, none, none, _, _ => trivial
    | none, some _, _, h, _ => h.elim
    | some _, none, some _, _, h => h.elim
    | none, none, some _, _, h => h.elim
  le_antisymm
    | some e₁, some e₂, h12, h21 => congrArg some (spiralEventNet.le_antisymm e₁ e₂ h12 h21)
    | none, none, _, _ => rfl
    | some _, none, _, h => h.elim
    | none, some _, h, _ => h.elim
  conflict
    | none, some (_, k) => 1 ≤ k
    | some (_, k), none => 1 ≤ k
    | _, _ => False
  conflict_irrefl
    | some _ => id
    | none => id
  conflict_symm
    | none, some _, h => h
    | some _, none, h => h
    | some _, some _, h => h
    | none, none, h => h
  finite_causes
    | some e =>
      ((spiralEventNet.finite_causes e).image some).subset fun d hd => by
        cases d with
        | none => exact hd.elim
        | some e₁ => exact ⟨e₁, hd, rfl⟩
    | none =>
      (Set.toFinite ({none, some (false, 0), some (true, 0)} : Set _)).subset fun d hd => by
        cases d with
        | none => exact Set.mem_insert none _
        | some p =>
          rcases p with ⟨b, k⟩
          have hk : k = 0 := hd
          subst hk
          cases b <;> simp
  conflict_hereditary
    | none, some (_, k₂), some (_, k₃), hc, h23 => by
      dsimp only at hc ⊢
      rcases h23 with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp only at h; omega)
    | none, some _, none, hc, h23 => by
      dsimp only at hc h23
      omega
    | some (_, k), none, none, hc, _ => hc
    | some _, none, some _, _, h => h.elim
    | some _, some _, _, hc, _ => hc.elim
    | none, none, _, hc, _ => hc.elim

/-- The infinite spiral configuration `Set.range some` of `branchingEventNet`. -/
def branchingSpiralConfig : Set (Option (Bool × ℕ)) :=
  Set.range some

/-- The terminating configuration `{some (false, 0), some (true, 0), none}` of
`branchingEventNet`. -/
def branchingStopConfig : Set (Option (Bool × ℕ)) :=
  {none, some (false, 0), some (true, 0)}

/-- Both `branchingSpiralConfig` and `branchingStopConfig` are distinct maximal configurations of
`branchingEventNet`, share the initial past `(balancedConfig 0).1.image some`, and have an
incompatible (conflicting) union. -/
theorem branchingEventNet_maximal_configs :
    IsConfig branchingEventNet branchingSpiralConfig ∧
    IsConfig branchingEventNet branchingStopConfig ∧
    branchingSpiralConfig ≠ branchingStopConfig ∧
    (balancedConfig 0).val.image some ⊆ branchingSpiralConfig ∩ branchingStopConfig ∧
    (∀ D, IsConfig branchingEventNet D → branchingSpiralConfig ⊆ D →
      D = branchingSpiralConfig) ∧
    (∀ D, IsConfig branchingEventNet D → branchingStopConfig ⊆ D →
      D = branchingStopConfig) ∧
    ¬ IsConfig branchingEventNet (branchingSpiralConfig ∪ branchingStopConfig) := by
  have hsp : IsConfig branchingEventNet branchingSpiralConfig := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, rfl⟩ (⟨⟩ | d) hle
      · exact hle.elim
      · exact ⟨d, rfl⟩
    · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hc
      exact hc
  have hst : IsConfig branchingEventNet branchingStopConfig := by
    refine ⟨?_, ?_⟩
    · intro e he d hde
      simp only [branchingStopConfig, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
      rcases he with rfl | rfl | rfl
      · cases d with
        | none => exact Or.inl rfl
        | some p =>
          rcases p with ⟨b, k⟩
          have hk : k = 0 := hde
          subst hk
          cases b <;> simp
      · cases d with
        | none => exact hde.elim
        | some p =>
          rcases p with ⟨b, k⟩
          rcases hde with ⟨_, hk⟩ | ⟨_, hk⟩
          · dsimp only at hk
            have hk0 : k = 0 := by omega
            subst hk0
            cases b <;> simp
          · dsimp only at hk; omega
      · cases d with
        | none => exact hde.elim
        | some p =>
          rcases p with ⟨b, k⟩
          rcases hde with ⟨_, hk⟩ | ⟨_, hk⟩
          · dsimp only at hk
            have hk0 : k = 0 := by omega
            subst hk0
            cases b <;> simp
          · dsimp only at hk; omega
    · intro e₁ h₁ e₂ h₂ hc
      simp only [branchingStopConfig, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | exact hc | (change 1 ≤ 0 at hc; omega)
  have hne : branchingSpiralConfig ≠ branchingStopConfig := by
    intro h
    have hmem : (none : Option (Bool × ℕ)) ∈ branchingStopConfig := by
      simp [branchingStopConfig]
    rw [← h] at hmem
    rcases hmem with ⟨_, hcontra⟩
    cases hcontra
  have hshare :
      (balancedConfig 0).val.image some ⊆ branchingSpiralConfig ∩ branchingStopConfig := by
    rintro _ ⟨⟨b, k⟩, hk, rfl⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    refine ⟨⟨(b, 0), rfl⟩, ?_⟩
    cases b <;> simp [branchingStopConfig]
  have hmax_sp : ∀ D, IsConfig branchingEventNet D → branchingSpiralConfig ⊆ D →
      D = branchingSpiralConfig := by
    intro D hD hsub
    refine Set.Subset.antisymm ?_ hsub
    intro e he
    cases e with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have h1 : some (false, 1) ∈ D := hsub ⟨(false, 1), rfl⟩
      exact absurd (Nat.le_refl 1 : branchingEventNet.conflict none (some (false, 1)))
        (hD.2 none he (some (false, 1)) h1)
  have hmax_st : ∀ D, IsConfig branchingEventNet D → branchingStopConfig ⊆ D →
      D = branchingStopConfig := by
    intro D hD hsub
    refine Set.Subset.antisymm ?_ hsub
    intro e he
    have hn : (none : Option (Bool × ℕ)) ∈ D := hsub (by simp [branchingStopConfig])
    cases e with
    | none => simp [branchingStopConfig]
    | some p =>
      rcases p with ⟨b, k⟩
      cases k with
      | zero => cases b <;> simp [branchingStopConfig]
      | succ m =>
        have hc : branchingEventNet.conflict none (some (b, m + 1)) := by
          change 1 ≤ m + 1; omega
        exact absurd hc (hD.2 none hn (some (b, m + 1)) he)
  have hinc : ¬ IsConfig branchingEventNet (branchingSpiralConfig ∪ branchingStopConfig) := by
    intro hu
    have h1 : (none : Option (Bool × ℕ)) ∈ branchingSpiralConfig ∪ branchingStopConfig :=
      Or.inr (by simp [branchingStopConfig])
    have h2 : some (false, 1) ∈ branchingSpiralConfig ∪ branchingStopConfig :=
      Or.inl ⟨(false, 1), rfl⟩
    exact hu.2 none h1 (some (false, 1)) h2 (Nat.le_refl 1)
  exact ⟨hsp, hst, hne, hshare, hmax_sp, hmax_st, hinc⟩

/-! ## 3. Uniform Causal-Graph Hyperset Semantics and `M0`/`M2`/`M3` Bridge -/

/-- Same-track immediate predecessor (covering) relation inside a finite configuration `C`. -/
def SameTrackCover (C : FinConfig spiralEventNet) (e' e : Bool × ℕ) : Prop :=
  e' ∈ C.val ∧ e ∈ C.val ∧ e'.1 = e.1 ∧ spiralEventNet.le e' e ∧ e' ≠ e ∧
    ¬ ∃ m ∈ C.val, m.1 = e.1 ∧ spiralEventNet.le e' m ∧ e' ≠ m ∧ spiralEventNet.le m e ∧ m ≠ e

/-- Maximal element predicate inside a finite configuration `C`. -/
def IsMaxIn (C : FinConfig spiralEventNet) (e : Bool × ℕ) : Prop :=
  e ∈ C.val ∧ ∀ e' ∈ C.val, spiralEventNet.le e e' → e' = e

/-- Vertex type for `configGraph uA uM C`, lifted to universe `u`. -/
abbrev ConfigNode (C : FinConfig spiralEventNet) : Type u :=
  ULift.{u} (Option (Bool ⊕ {e : Bool × ℕ // e ∈ C.val}))

/-- Uniform `ULift.{u}`-lifted `MarkedGraph.{u} A` induced by any finite configuration `C` of
`spiralEventNet` (including `emptyConfig`, whose root has no outgoing edges and thus yields the
empty hyperset). -/
def configGraph {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : MarkedGraph.{u} A where
  Node := ConfigNode.{u} C
  edge
    | ⟨none⟩, ⟨some (Sum.inr e)⟩ => IsMaxIn C e.val
    | ⟨some (Sum.inr e)⟩, ⟨some (Sum.inl b)⟩ => b = e.val.1
    | ⟨some (Sum.inr e)⟩, ⟨some (Sum.inr e')⟩ =>
        SameTrackCover C e'.val e.val ∨ Concurrent spiralEventNet e.val e'.val
    | _, _ => False
  label
    | ⟨none⟩ => none
    | ⟨some (Sum.inl false)⟩ => some uA
    | ⟨some (Sum.inl true)⟩ => some uM
    | ⟨some (Sum.inr _)⟩ => none
  root := ⟨none⟩

/-- Hyperset semantics of a finite configuration of `spiralEventNet`. -/
def configHyp {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : Hyperset.{u} A :=
  Hyperset.mk (configGraph uA uM C)

/-- The set of directed edges connecting mutually concurrent event nodes in `configGraph`. -/
def concurrentEdges {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) :
    Set ((configGraph uA uM C).Node × (configGraph uA uM C).Node) :=
  {p | ∃ e₁ e₂ : {e : Bool × ℕ // e ∈ C.val},
    p = (⟨some (Sum.inr e₁)⟩, ⟨some (Sum.inr e₂)⟩) ∧ Concurrent spiralEventNet e₁.val e₂.val}

/-- The acyclic causal graph obtained by severing all concurrent mutual-inclusion edges via
frozen `MarkedGraph.sever`. -/
def causalGraph {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet) : MarkedGraph.{u} A :=
  (configGraph uA uM C).sever (concurrentEdges uA uM C)

/-! ### Helper Lemmas on `SameTrackCover`, `Concurrent`, and `IsMaxIn` -/

private theorem concurrent_spiral_iff (e₁ e₂ : Bool × ℕ) :
    Concurrent spiralEventNet e₁ e₂ ↔ e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2 := by
  constructor
  · rintro ⟨h12, h21, _⟩
    have hne : e₁.1 ≠ e₂.1 := by
      intro hbeq
      rcases Nat.le_total e₁.2 e₂.2 with h | h
      · exact h12 (Or.inl ⟨hbeq, h⟩)
      · exact h21 (Or.inl ⟨hbeq.symm, h⟩)
    refine ⟨hne, ?_⟩
    rcases Nat.lt_trichotomy e₁.2 e₂.2 with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hne, hlt⟩) h12
    · exact heq
    · exact absurd (Or.inr ⟨hne.symm, hgt⟩) h21
  · rintro ⟨hbne, hkeq⟩
    refine ⟨?_, ?_, id⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hbne h
      · omega
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hbne h.symm
      · omega

private theorem sameTrackCover_spiral_iff {C : FinConfig spiralEventNet} {e' e : Bool × ℕ}
    (he : e ∈ C.val) :
    SameTrackCover C e' e ↔ e'.1 = e.1 ∧ e'.2 + 1 = e.2 := by
  constructor
  · rintro ⟨_, _, hbeq, hle, hne, hnomid⟩
    have hlt : e'.2 < e.2 := by
      rcases hle with ⟨_, h⟩ | ⟨hb, _⟩
      · have hne2 : e'.2 ≠ e.2 := fun h2 => hne (Prod.ext hbeq h2)
        omega
      · exact absurd hbeq hb
    refine ⟨hbeq, ?_⟩
    by_contra hnsucc
    have hmid_le : e'.2 + 1 < e.2 := by omega
    have hmid_mem : (e.1, e'.2 + 1) ∈ C.val :=
      C.property.1.1 e he (e.1, e'.2 + 1) (Or.inl ⟨rfl, Nat.le_of_lt hmid_le⟩)
    refine hnomid ⟨(e.1, e'.2 + 1), hmid_mem, rfl, ?_, ?_, ?_, ?_⟩
    · exact Or.inl ⟨hbeq, Nat.le_succ e'.2⟩
    · intro h; have := congrArg Prod.snd h; dsimp only at this; omega
    · exact Or.inl ⟨rfl, Nat.le_of_lt hmid_le⟩
    · intro h; have := congrArg Prod.snd h; dsimp only at this; omega
  · rintro ⟨hbeq, hsucc⟩
    have hle : spiralEventNet.le e' e := Or.inl ⟨hbeq, by omega⟩
    refine ⟨C.property.1.1 e he e' hle, he, hbeq, hle, ?_, ?_⟩
    · intro h; have := congrArg Prod.snd h; omega
    · rintro ⟨⟨mb, mk⟩, _, hmb, h1, hne1, h2, hne2⟩
      dsimp only at hmb
      have hlt1 : e'.2 < mk := by
        rcases h1 with ⟨_, h⟩ | ⟨hb, _⟩
        · have : e'.2 ≠ mk := fun heq => hne1 (Prod.ext (hbeq.trans hmb.symm) heq)
          dsimp only at h; omega
        · exact absurd (hbeq.trans hmb.symm) hb
      have hlt2 : mk < e.2 := by
        rcases h2 with ⟨_, h⟩ | ⟨hb, _⟩
        · have : mk ≠ e.2 := fun heq => hne2 (Prod.ext hmb heq)
          dsimp only at h; omega
        · exact absurd hmb hb
      omega

private theorem isMaxIn_balancedConfig_iff (n : ℕ) (e : Bool × ℕ) :
    IsMaxIn (balancedConfig n) e ↔ e.2 = n := by
  constructor
  · rintro ⟨he, hmax⟩
    change e.2 ≤ n at he
    have heq := hmax (e.1, n) (show n ≤ n from Nat.le_refl n) (Or.inl ⟨rfl, he⟩)
    exact (congrArg Prod.snd heq).symm
  · intro h
    refine ⟨Nat.le_of_eq h, fun e' he' hle => ?_⟩
    change e'.2 ≤ n at he'
    rcases hle with ⟨hb, hle'⟩ | ⟨_, hlt'⟩
    · exact Prod.ext hb.symm (by omega)
    · omega

private theorem isMaxIn_agentAheadConfig_iff (n : ℕ) (e : Bool × ℕ) :
    IsMaxIn (agentAheadConfig n) e ↔ e = (false, n) := by
  constructor
  · rintro ⟨he, hmax⟩
    rcases e with ⟨b, k⟩
    cases b with
    | false =>
      simp only [mem_agentAheadConfig_iff, true_and, Bool.false_eq_true, false_and, or_false] at he
      have hfn : (false, n) ∈ (agentAheadConfig n).val := by simp
      exact (hmax (false, n) hfn (Or.inl ⟨rfl, he⟩)).symm
    | true =>
      simp only [mem_agentAheadConfig_iff, Bool.true_eq_false, false_and, true_and, false_or] at he
      have hfn : (false, n) ∈ (agentAheadConfig n).val := by simp
      have heq := hmax (false, n) hfn (Or.inr ⟨by simp, he⟩)
      cases congrArg Prod.fst heq
  · rintro rfl
    refine ⟨by simp, fun ⟨b, k⟩ he hle => ?_⟩
    cases b with
    | false =>
      simp only [mem_agentAheadConfig_iff, true_and, Bool.false_eq_true, false_and, or_false] at he
      rcases hle with ⟨_, h⟩ | ⟨hb, _⟩
      · dsimp only at h; exact Prod.ext rfl (by omega)
      · exact absurd rfl hb
    | true =>
      simp only [mem_agentAheadConfig_iff, Bool.true_eq_false, false_and, true_and, false_or] at he
      rcases hle with ⟨hb, _⟩ | ⟨_, h⟩
      · cases hb
      · dsimp only at h; omega

private theorem isMaxIn_macroAheadConfig_iff (n : ℕ) (e : Bool × ℕ) :
    IsMaxIn (macroAheadConfig n) e ↔ e = (true, n) := by
  constructor
  · rintro ⟨he, hmax⟩
    rcases e with ⟨b, k⟩
    cases b with
    | true =>
      simp only [mem_macroAheadConfig_iff, Bool.true_eq_false, false_and, true_and, false_or] at he
      have htn : (true, n) ∈ (macroAheadConfig n).val := by simp
      exact (hmax (true, n) htn (Or.inl ⟨rfl, he⟩)).symm
    | false =>
      simp only [mem_macroAheadConfig_iff, true_and, Bool.false_eq_true, false_and, or_false] at he
      have htn : (true, n) ∈ (macroAheadConfig n).val := by simp
      have heq := hmax (true, n) htn (Or.inr ⟨by simp, he⟩)
      cases congrArg Prod.fst heq
  · rintro rfl
    refine ⟨by simp, fun ⟨b, k⟩ he hle => ?_⟩
    cases b with
    | true =>
      simp only [mem_macroAheadConfig_iff, Bool.true_eq_false, false_and, true_and, false_or] at he
      rcases hle with ⟨_, h⟩ | ⟨hb, _⟩
      · dsimp only at h; exact Prod.ext rfl (by omega)
      · exact absurd rfl hb
    | false =>
      simp only [mem_macroAheadConfig_iff, true_and, Bool.false_eq_true, false_and, or_false] at he
      rcases hle with ⟨hb, _⟩ | ⟨_, h⟩
      · cases hb
      · dsimp only at h; omega

/-! ### Unified `indraSpiral` Recovery for Any Configuration Containing Stages `0..m` -/

private def eventSysParam {A : Type u} (uA uM : A)
    (prev : Option (Hyperset.{u} A × Hyperset.{u} A))
    (i : ULift.{u} Bool) (p : ULift.{u} (Option Unit)) : Hyperset.{u} A :=
  match i.down, p.down, prev with
  | false, none, _ => Hyperset.atom uA
  | true, none, _ => Hyperset.atom uM
  | false, some (), none => Hyperset.atom uA
  | true, some (), none => Hyperset.atom uM
  | false, some (), some (prevA, _) => prevA
  | true, some (), some (_, prevM) => prevM

private theorem eventPair_eq_step {A : Type u} (uA uM : A)
    (aS mS : Hyperset.{u} A)
    (prev : Option (Hyperset.{u} A × Hyperset.{u} A))
    (haSet : Hyperset.IsSet aS) (hmSet : Hyperset.IsSet mS)
    (haMem : ∀ z, Hyperset.Mem z aS ↔
      z = mS ∨ z = Hyperset.atom uA ∨ ∃ p, prev = some p ∧ z = p.1)
    (hmMem : ∀ z, Hyperset.Mem z mS ↔
      z = aS ∨ z = Hyperset.atom uM ∨ ∃ p, prev = some p ∧ z = p.2) :
    (aS, mS) = Expansion.indraSpiralStep uA uM prev := by
  let sys : Hyperset.FlatSystem.{u} A (ULift.{u} Bool) :=
    { edge := fun i j => i.down ≠ j.down
      Param := fun _ => ULift.{u} (Option Unit)
      param := eventSysParam uA uM prev }
  let s₁ : ULift.{u} Bool → Hyperset.{u} A := fun i => if i.down then mS else aS
  let sp := Expansion.indraSpiralStep uA uM prev
  let s₂ : ULift.{u} Bool → Hyperset.{u} A := fun i => if i.down then sp.2 else sp.1
  have hs_spec := Expansion.indraSpiralStep_spec uA uM prev
  change Hyperset.IsSet sp.1 ∧ Hyperset.IsSet sp.2 ∧
    (∀ z, Hyperset.Mem z sp.1 ↔ z = sp.2 ∨ z = Hyperset.atom uA ∨ ∃ p, prev = some p ∧ z = p.1) ∧
    (∀ z, Hyperset.Mem z sp.2 ↔ z = sp.1 ∨ z = Hyperset.atom uM ∨ ∃ p, prev = some p ∧ z = p.2)
    at hs_spec
  have hsol₁ : Hyperset.IsSolution sys s₁ := by
    rintro ⟨b⟩
    cases b with
    | false =>
      refine ⟨haSet, fun z => ?_⟩
      change Hyperset.Mem z aS ↔ _
      rw [haMem z]
      constructor
      · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
        · exact Or.inl ⟨⟨true⟩, by simp [sys], rfl⟩
        · exact Or.inr ⟨⟨none⟩, rfl⟩
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, eventSysParam]; rw [hprev]⟩
      · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
        · cases j with
          | false => exact absurd rfl hij
          | true => exact Or.inl rfl
        · cases p with
          | none => exact Or.inr (Or.inl rfl)
          | some _ =>
            cases prev with
            | none => exact Or.inr (Or.inl rfl)
            | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
    | true =>
      refine ⟨hmSet, fun z => ?_⟩
      change Hyperset.Mem z mS ↔ _
      rw [hmMem z]
      constructor
      · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
        · exact Or.inl ⟨⟨false⟩, by simp [sys], rfl⟩
        · exact Or.inr ⟨⟨none⟩, rfl⟩
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, eventSysParam]; rw [hprev]⟩
      · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
        · cases j with
          | false => exact Or.inl rfl
          | true => exact absurd rfl hij
        · cases p with
          | none => exact Or.inr (Or.inl rfl)
          | some _ =>
            cases prev with
            | none => exact Or.inr (Or.inl rfl)
            | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
  have hsol₂ : Hyperset.IsSolution sys s₂ := by
    rintro ⟨b⟩
    cases b with
    | false =>
      refine ⟨hs_spec.1, fun z => ?_⟩
      change Hyperset.Mem z sp.1 ↔ _
      rw [hs_spec.2.2.1 z]
      constructor
      · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
        · exact Or.inl ⟨⟨true⟩, by simp [sys], rfl⟩
        · exact Or.inr ⟨⟨none⟩, rfl⟩
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, eventSysParam]; rw [hprev]⟩
      · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
        · cases j with
          | false => exact absurd rfl hij
          | true => exact Or.inl rfl
        · cases p with
          | none => exact Or.inr (Or.inl rfl)
          | some _ =>
            cases prev with
            | none => exact Or.inr (Or.inl rfl)
            | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
    | true =>
      refine ⟨hs_spec.2.1, fun z => ?_⟩
      change Hyperset.Mem z sp.2 ↔ _
      rw [hs_spec.2.2.2 z]
      constructor
      · rintro (rfl | rfl | ⟨pr, hprev, rfl⟩)
        · exact Or.inl ⟨⟨false⟩, by simp [sys], rfl⟩
        · exact Or.inr ⟨⟨none⟩, rfl⟩
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, eventSysParam]; rw [hprev]⟩
      · rintro (⟨⟨j⟩, hij, rfl⟩ | ⟨⟨p⟩, rfl⟩)
        · cases j with
          | false => exact Or.inl rfl
          | true => exact absurd rfl hij
        · cases p with
          | none => exact Or.inr (Or.inl rfl)
          | some _ =>
            cases prev with
            | none => exact Or.inr (Or.inl rfl)
            | some pr => exact Or.inr (Or.inr ⟨pr, rfl, rfl⟩)
  have heq : s₁ = s₂ := Hyperset.solution_unique hsol₁ hsol₂
  exact Prod.ext (congrFun heq ⟨false⟩) (congrFun heq ⟨true⟩)

private theorem config_event_mem_iff {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet)
    (b : Bool) (k : ℕ) (hk : (b, k) ∈ C.val) (hk' : (!b, k) ∈ C.val) (z : Hyperset.{u} A) :
    Hyperset.Mem z (Hyperset.mk ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(b, k), hk⟩)⟩)) ↔
      z = Hyperset.mk ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(!b, k), hk'⟩)⟩) ∨
      z = Hyperset.atom (if b then uM else uA) ∨
      ∃ (j : ℕ) (hj : (b, j) ∈ C.val), j + 1 = k ∧
        z = Hyperset.mk ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(b, j), hj⟩)⟩) := by
  rw [Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl b' =>
        change b' = b at he
        subst he
        refine Or.inr (Or.inl ?_)
        cases b' <;> exact Hyperset.mk_eq_atom_iff.mpr rfl
      | inr e' =>
        rcases e' with ⟨⟨b', j⟩, hj⟩
        rcases he with hcov | hconc
        · rcases (sameTrackCover_spiral_iff hk).mp hcov with ⟨rfl, hsucc⟩
          exact Or.inr (Or.inr ⟨j, hj, hsucc, rfl⟩)
        · rcases (concurrent_spiral_iff (b, k) (b', j)).mp hconc with ⟨hbne, hkeq⟩
          have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
          subst hb'; subst hkeq
          exact Or.inl rfl
  · rintro (rfl | rfl | ⟨j, hj, hsucc, rfl⟩)
    · refine ⟨⟨some (Sum.inr ⟨(!b, k), hk'⟩)⟩, ⟨rfl, Or.inr ?_⟩, rfl⟩
      rw [concurrent_spiral_iff]
      exact ⟨by cases b <;> simp, rfl⟩
    · refine ⟨⟨some (Sum.inl b)⟩, ⟨rfl, rfl⟩, ?_⟩
      cases b <;> exact (Hyperset.mk_eq_atom_iff.mpr rfl).symm
    · refine ⟨⟨some (Sum.inr ⟨(b, j), hj⟩)⟩, ⟨rfl, Or.inl ?_⟩, rfl⟩
      rw [sameTrackCover_spiral_iff hk]
      exact ⟨rfl, hsucc⟩

private theorem config_recovers_indraSpiral_of_balanced_le {A : Type u} (uA uM : A)
    (C : FinConfig spiralEventNet) (k : ℕ)
    (hcov : ∀ j ≤ k, (false, j) ∈ C.val ∧ (true, j) ∈ C.val) :
    Hyperset.mk
      ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(false, k), (hcov k (Nat.le_refl k)).1⟩)⟩) =
      (Expansion.indraSpiral uA uM k).1 ∧
    Hyperset.mk
      ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(true, k), (hcov k (Nat.le_refl k)).2⟩)⟩) =
      (Expansion.indraSpiral uA uM k).2 := by
  have aux : ∀ m (hm : m ≤ k),
      (Hyperset.mk ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(false, m), (hcov m hm).1⟩)⟩),
       Hyperset.mk ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(true, m), (hcov m hm).2⟩)⟩)) =
      Expansion.indraSpiral uA uM m := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine eventPair_eq_step uA uM _ _ none rfl rfl ?_ ?_
      · intro z
        rw [config_event_mem_iff uA uM C false 0 (hcov 0 hm).1 (hcov 0 hm).2 z]
        simp
      · intro z
        rw [config_event_mem_iff uA uM C true 0 (hcov 0 hm).2 (hcov 0 hm).1 z]
        simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := by omega
      have hprev := ih hm'
      have h1 : Hyperset.mk
          ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(false, m), (hcov m hm').1⟩)⟩) =
          (Expansion.indraSpiral uA uM m).1 := congrArg Prod.fst hprev
      have h2 : Hyperset.mk
          ((configGraph uA uM C).shift ⟨some (Sum.inr ⟨(true, m), (hcov m hm').2⟩)⟩) =
          (Expansion.indraSpiral uA uM m).2 := congrArg Prod.snd hprev
      refine eventPair_eq_step uA uM _ _ (some (Expansion.indraSpiral uA uM m)) rfl rfl ?_ ?_
      · intro z
        rw [config_event_mem_iff uA uM C false (m + 1) (hcov (m + 1) hm).1 (hcov (m + 1) hm).2 z]
        constructor
        · rintro (h | h | ⟨j, hj, hsucc, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hjm : j = m := by omega
            subst hjm
            exact Or.inr (Or.inr ⟨_, rfl, h.trans h1⟩)
        · rintro (h | h | ⟨p, hp, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · cases hp
            exact Or.inr (Or.inr ⟨m, (hcov m hm').1, rfl, h.trans h1.symm⟩)
      · intro z
        rw [config_event_mem_iff uA uM C true (m + 1) (hcov (m + 1) hm).2 (hcov (m + 1) hm).1 z]
        constructor
        · rintro (h | h | ⟨j, hj, hsucc, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hjm : j = m := by omega
            subst hjm
            exact Or.inr (Or.inr ⟨_, rfl, h.trans h2⟩)
        · rintro (h | h | ⟨p, hp, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · cases hp
            exact Or.inr (Or.inr ⟨m, (hcov m hm').2, rfl, h.trans h2.symm⟩)
  have h := aux k (Nat.le_refl k)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Exact recovery of `Expansion.indraSpiral`: on `balancedConfig n`, shifting
`configGraph uA uM (balancedConfig n)` to `(false, n)` and `(true, n)` yields exact equality
with `(Expansion.indraSpiral uA uM n).1` and `.2`. -/
theorem configEvent_recovers_indraSpiral {A : Type u} (uA uM : A) (n : ℕ) :
    Hyperset.mk
      ((configGraph uA uM (balancedConfig n)).shift
        ⟨some (Sum.inr ⟨(false, n), Nat.le_refl n⟩)⟩) =
      (Expansion.indraSpiral uA uM n).1 ∧
    Hyperset.mk
      ((configGraph uA uM (balancedConfig n)).shift
        ⟨some (Sum.inr ⟨(true, n), Nat.le_refl n⟩)⟩) =
      (Expansion.indraSpiral uA uM n).2 :=
  config_recovers_indraSpiral_of_balanced_le uA uM (balancedConfig n) n fun _ hj => ⟨hj, hj⟩

/-! ### Exact Modal-Formula Separation and Injectivity of `configHyp` -/

private theorem emptyConfig_mem_iff {A : Type u} (uA uM : A) (z : Hyperset.{u} A) :
    ¬ Hyperset.Mem z (configHyp uA uM emptyConfig) := by
  rw [configHyp, Hyperset.mem_mk_iff]
  rintro ⟨⟨w⟩, ⟨_, he⟩, _⟩
  cases w with
  | none => exact he.elim
  | some s =>
    cases s with
    | inl _ => exact he.elim
    | inr e => exact e.property.elim

private theorem balancedConfig_mem_iff {A : Type u} (uA uM : A) (n : ℕ) (z : Hyperset.{u} A) :
    Hyperset.Mem z (configHyp uA uM (balancedConfig n)) ↔
      z = (Expansion.indraSpiral uA uM n).1 ∨ z = (Expansion.indraSpiral uA uM n).2 := by
  have ⟨hF, hT⟩ := configEvent_recovers_indraSpiral uA uM n
  rw [configHyp, Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl _ => exact he.elim
      | inr e =>
        rcases e with ⟨⟨b, k⟩, hk⟩
        have hkn : k = n := (isMaxIn_balancedConfig_iff n (b, k)).mp he
        subst hkn
        cases b with
        | false => exact Or.inl hF
        | true => exact Or.inr hT
  · rintro (rfl | rfl)
    · exact ⟨⟨some (Sum.inr ⟨(false, n), Nat.le_refl n⟩)⟩,
        ⟨rfl, (isMaxIn_balancedConfig_iff n (false, n)).mpr rfl⟩, hF.symm⟩
    · exact ⟨⟨some (Sum.inr ⟨(true, n), Nat.le_refl n⟩)⟩,
        ⟨rfl, (isMaxIn_balancedConfig_iff n (true, n)).mpr rfl⟩, hT.symm⟩

private theorem agentAhead_top_mem_iff {A : Type u} (uA uM : A) (n : ℕ) (z : Hyperset.{u} A) :
    Hyperset.Mem z (Hyperset.mk ((configGraph uA uM (agentAheadConfig n)).shift
      ⟨some (Sum.inr ⟨(false, n), Or.inl ⟨rfl, Nat.le_refl n⟩⟩)⟩)) ↔
      z = Hyperset.atom uA ∨ ∃ m, n = m + 1 ∧ z = (Expansion.indraSpiral uA uM m).1 := by
  rw [Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl b =>
        change b = false at he; subst he
        exact Or.inl (Hyperset.mk_eq_atom_iff.mpr rfl)
      | inr e' =>
        rcases e' with ⟨⟨b', j⟩, hj⟩
        rcases he with hcov | hconc
        · rcases (sameTrackCover_spiral_iff (C := agentAheadConfig n)
            (Or.inl ⟨rfl, Nat.le_refl n⟩)).mp hcov with ⟨rfl, hsucc⟩
          dsimp only at hsucc
          have hsub := config_recovers_indraSpiral_of_balanced_le uA uM (agentAheadConfig n) j
            fun i hi => ⟨Or.inl ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
          exact Or.inr ⟨j, hsucc.symm, hsub.1⟩
        · rcases (concurrent_spiral_iff (false, n) (b', j)).mp hconc with ⟨hbne, hkeq⟩
          cases b' with
          | false => exact absurd rfl hbne
          | true =>
            have hjn : j = n := hkeq.symm
            subst hjn
            simp at hj
  · rintro (rfl | ⟨m, rfl, rfl⟩)
    · exact ⟨⟨some (Sum.inl false)⟩, ⟨rfl, rfl⟩, (Hyperset.mk_eq_atom_iff.mpr rfl).symm⟩
    · have hsub := config_recovers_indraSpiral_of_balanced_le uA uM (agentAheadConfig (m + 1)) m
        fun i hi => ⟨Or.inl ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
      refine ⟨⟨some (Sum.inr ⟨(false, m), Or.inl ⟨rfl, by omega⟩⟩)⟩, ⟨rfl, Or.inl ?_⟩, hsub.1.symm⟩
      rw [sameTrackCover_spiral_iff (C := agentAheadConfig (m + 1)) (Or.inl ⟨rfl, Nat.le_refl _⟩)]
      exact ⟨rfl, rfl⟩

private theorem macroAhead_top_mem_iff {A : Type u} (uA uM : A) (n : ℕ) (z : Hyperset.{u} A) :
    Hyperset.Mem z (Hyperset.mk ((configGraph uA uM (macroAheadConfig n)).shift
      ⟨some (Sum.inr ⟨(true, n), Or.inr ⟨rfl, Nat.le_refl n⟩⟩)⟩)) ↔
      z = Hyperset.atom uM ∨ ∃ m, n = m + 1 ∧ z = (Expansion.indraSpiral uA uM m).2 := by
  rw [Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl b =>
        change b = true at he; subst he
        exact Or.inl (Hyperset.mk_eq_atom_iff.mpr rfl)
      | inr e' =>
        rcases e' with ⟨⟨b', j⟩, hj⟩
        rcases he with hcov | hconc
        · rcases (sameTrackCover_spiral_iff (C := macroAheadConfig n)
            (Or.inr ⟨rfl, Nat.le_refl n⟩)).mp hcov with ⟨rfl, hsucc⟩
          dsimp only at hsucc
          have hsub := config_recovers_indraSpiral_of_balanced_le uA uM (macroAheadConfig n) j
            fun i hi => ⟨Or.inl ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
          exact Or.inr ⟨j, hsucc.symm, hsub.2⟩
        · rcases (concurrent_spiral_iff (true, n) (b', j)).mp hconc with ⟨hbne, hkeq⟩
          cases b' with
          | true => exact absurd rfl hbne
          | false =>
            have hjn : j = n := hkeq.symm
            subst hjn
            simp at hj
  · rintro (rfl | ⟨m, rfl, rfl⟩)
    · exact ⟨⟨some (Sum.inl true)⟩, ⟨rfl, rfl⟩, (Hyperset.mk_eq_atom_iff.mpr rfl).symm⟩
    · have hsub := config_recovers_indraSpiral_of_balanced_le uA uM (macroAheadConfig (m + 1)) m
        fun i hi => ⟨Or.inl ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
      refine ⟨⟨some (Sum.inr ⟨(true, m), Or.inr ⟨rfl, by omega⟩⟩)⟩, ⟨rfl, Or.inl ?_⟩, hsub.2.symm⟩
      rw [sameTrackCover_spiral_iff (C := macroAheadConfig (m + 1)) (Or.inr ⟨rfl, Nat.le_refl _⟩)]
      exact ⟨rfl, rfl⟩

private theorem agentAhead_mem_iff {A : Type u} (uA uM : A) (n : ℕ) (z : Hyperset.{u} A) :
    Hyperset.Mem z (configHyp uA uM (agentAheadConfig n)) ↔
      z = Hyperset.mk ((configGraph uA uM (agentAheadConfig n)).shift
        ⟨some (Sum.inr ⟨(false, n), Or.inl ⟨rfl, Nat.le_refl n⟩⟩)⟩) := by
  rw [configHyp, Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl _ => exact he.elim
      | inr e =>
        rcases e with ⟨p, hp⟩
        have hpeq : p = (false, n) := (isMaxIn_agentAheadConfig_iff n p).mp he
        subst hpeq
        rfl
  · rintro rfl
    exact ⟨⟨some (Sum.inr ⟨(false, n), Or.inl ⟨rfl, Nat.le_refl n⟩⟩)⟩,
      ⟨rfl, (isMaxIn_agentAheadConfig_iff n (false, n)).mpr rfl⟩, rfl⟩

private theorem macroAhead_mem_iff {A : Type u} (uA uM : A) (n : ℕ) (z : Hyperset.{u} A) :
    Hyperset.Mem z (configHyp uA uM (macroAheadConfig n)) ↔
      z = Hyperset.mk ((configGraph uA uM (macroAheadConfig n)).shift
        ⟨some (Sum.inr ⟨(true, n), Or.inr ⟨rfl, Nat.le_refl n⟩⟩)⟩) := by
  rw [configHyp, Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | none => exact he.elim
    | some s =>
      cases s with
      | inl _ => exact he.elim
      | inr e =>
        rcases e with ⟨p, hp⟩
        have hpeq : p = (true, n) := (isMaxIn_macroAheadConfig_iff n p).mp he
        subst hpeq
        rfl
  · rintro rfl
    exact ⟨⟨some (Sum.inr ⟨(true, n), Or.inr ⟨rfl, Nat.le_refl n⟩⟩)⟩,
      ⟨rfl, (isMaxIn_macroAheadConfig_iff n (true, n)).mpr rfl⟩, rfl⟩

private theorem agentAhead_depth_iff {A : Type u} {uA uM : A} (hne : uA ≠ uM) (n k : ℕ) :
    (HMLFormula.diamond (Expansion.depthFormula uA k)).sat
      (configHyp uA uM (agentAheadConfig n)) ↔ k ≤ n := by
  constructor
  · rintro ⟨y, hy, hmd⟩
    rw [(agentAhead_mem_iff uA uM n y).mp hy] at hmd
    cases k with
    | zero => exact Nat.zero_le n
    | succ k' =>
      rcases hmd.2 with ⟨z, hz, hzk⟩
      rcases (agentAhead_top_mem_iff uA uM n z).mp hz with rfl | ⟨m, rfl, rfl⟩
      · exact absurd (Expansion.depthFormula_implies_mem_atom hzk) (Hyperset.not_mem_atom uA _)
      · exact Nat.succ_le_succ ((Expansion.indraSpiral_modalDepth_iff hne m k').mp hzk)
  · intro hle
    refine ⟨_, (agentAhead_mem_iff uA uM n _).mpr rfl, ?_⟩
    cases k with
    | zero =>
      exact ⟨Hyperset.atom uA, (agentAhead_top_mem_iff uA uM n _).mpr (Or.inl rfl), rfl⟩
    | succ k' =>
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero k')
      | succ m =>
        refine ⟨⟨Hyperset.atom uA, (agentAhead_top_mem_iff uA uM (m + 1) _).mpr (Or.inl rfl), rfl⟩,
          (Expansion.indraSpiral uA uM m).1,
          (agentAhead_top_mem_iff uA uM (m + 1) _).mpr (Or.inr ⟨m, rfl, rfl⟩),
          (Expansion.indraSpiral_modalDepth_iff hne m k').mpr (Nat.le_of_succ_le_succ hle)⟩

private theorem macroAhead_depth_iff {A : Type u} {uA uM : A} (hne : uA ≠ uM) (n k : ℕ) :
    (HMLFormula.diamond (Expansion.depthFormula uM k)).sat
      (configHyp uA uM (macroAheadConfig n)) ↔ k ≤ n := by
  constructor
  · rintro ⟨y, hy, hmd⟩
    rw [(macroAhead_mem_iff uA uM n y).mp hy] at hmd
    cases k with
    | zero => exact Nat.zero_le n
    | succ k' =>
      rcases hmd.2 with ⟨z, hz, hzk⟩
      rcases (macroAhead_top_mem_iff uA uM n z).mp hz with rfl | ⟨m, rfl, rfl⟩
      · exact absurd (Expansion.depthFormula_implies_mem_atom hzk) (Hyperset.not_mem_atom uM _)
      · exact Nat.succ_le_succ ((Expansion.indraSpiral_macro_modalDepth_iff hne m k').mp hzk)
  · intro hle
    refine ⟨_, (macroAhead_mem_iff uA uM n _).mpr rfl, ?_⟩
    cases k with
    | zero =>
      exact ⟨Hyperset.atom uM, (macroAhead_top_mem_iff uA uM n _).mpr (Or.inl rfl), rfl⟩
    | succ k' =>
      cases n with
      | zero => exact absurd hle (Nat.not_succ_le_zero k')
      | succ m =>
        refine ⟨⟨Hyperset.atom uM, (macroAhead_top_mem_iff uA uM (m + 1) _).mpr (Or.inl rfl), rfl⟩,
          (Expansion.indraSpiral uA uM m).2,
          (macroAhead_top_mem_iff uA uM (m + 1) _).mpr (Or.inr ⟨m, rfl, rfl⟩),
          (Expansion.indraSpiral_macro_modalDepth_iff hne m k').mpr (Nat.le_of_succ_le_succ hle)⟩

/-- For distinct atoms `uA ≠ uM`, `configHyp uA uM` is globally injective across all finite
configurations of `spiralEventNet`. Separated into 4 disjoint quadrants by `(◇◇uA, ◇◇uM)` and
within each infinite family by `◇(depthFormula uA k)` / `◇(depthFormula uM k)`. -/
theorem configHyp_injective {A : Type u} {uA uM : A} (hne : uA ≠ uM) :
    Function.Injective (configHyp uA uM) := by
  have hEF : ¬ (HMLFormula.diamond (HMLFormula.diamond (.atom uA))).sat
      (configHyp uA uM emptyConfig) := fun ⟨y, hy, _⟩ => emptyConfig_mem_iff uA uM y hy
  have hEM : ¬ (HMLFormula.diamond (HMLFormula.diamond (.atom uM))).sat
      (configHyp uA uM emptyConfig) := fun ⟨y, hy, _⟩ => emptyConfig_mem_iff uA uM y hy
  have hBA : ∀ n, (HMLFormula.diamond (HMLFormula.diamond (.atom uA))).sat
      (configHyp uA uM (balancedConfig n)) := fun n =>
    ⟨(Expansion.indraSpiral uA uM n).1, (balancedConfig_mem_iff uA uM n _).mpr (Or.inl rfl),
      (Expansion.indraSpiral_modalDepth_iff hne n 0).mpr (Nat.zero_le n)⟩
  have hBM : ∀ n, (HMLFormula.diamond (HMLFormula.diamond (.atom uM))).sat
      (configHyp uA uM (balancedConfig n)) := fun n =>
    ⟨(Expansion.indraSpiral uA uM n).2, (balancedConfig_mem_iff uA uM n _).mpr (Or.inr rfl),
      (Expansion.indraSpiral_macro_modalDepth_iff hne n 0).mpr (Nat.zero_le n)⟩
  have hAA : ∀ n, (HMLFormula.diamond (HMLFormula.diamond (.atom uA))).sat
      (configHyp uA uM (agentAheadConfig n)) := fun n =>
    ⟨_, (agentAhead_mem_iff uA uM n _).mpr rfl,
      ⟨Hyperset.atom uA, (agentAhead_top_mem_iff uA uM n _).mpr (Or.inl rfl), rfl⟩⟩
  have hAM : ∀ n, ¬ (HMLFormula.diamond (HMLFormula.diamond (.atom uM))).sat
      (configHyp uA uM (agentAheadConfig n)) := by
    rintro n ⟨y, hy, z, hz, hza⟩
    rw [(agentAhead_mem_iff uA uM n y).mp hy] at hz
    change z = Hyperset.atom uM at hza; subst hza
    rcases (agentAhead_top_mem_iff uA uM n _).mp hz with h1 | ⟨m, _, h2⟩
    · exact hne.symm (Hyperset.atom_injective h1)
    · exact Hyperset.atom_ne_of_isSet (Expansion.indraSpiral_isSet uA uM m).1 uM h2
  have hMA : ∀ n, ¬ (HMLFormula.diamond (HMLFormula.diamond (.atom uA))).sat
      (configHyp uA uM (macroAheadConfig n)) := by
    rintro n ⟨y, hy, z, hz, hza⟩
    rw [(macroAhead_mem_iff uA uM n y).mp hy] at hz
    change z = Hyperset.atom uA at hza; subst hza
    rcases (macroAhead_top_mem_iff uA uM n _).mp hz with h1 | ⟨m, _, h2⟩
    · exact hne (Hyperset.atom_injective h1)
    · exact Hyperset.atom_ne_of_isSet (Expansion.indraSpiral_isSet uA uM m).2 uA h2
  have hMM : ∀ n, (HMLFormula.diamond (HMLFormula.diamond (.atom uM))).sat
      (configHyp uA uM (macroAheadConfig n)) := fun n =>
    ⟨_, (macroAhead_mem_iff uA uM n _).mpr rfl,
      ⟨Hyperset.atom uM, (macroAhead_top_mem_iff uA uM n _).mpr (Or.inl rfl), rfl⟩⟩
  intro C₁ C₂ heq
  rcases spiralEventNet_finConfig_classification C₁ with
    rfl | ⟨n₁, rfl⟩ | ⟨n₁, rfl⟩ | ⟨n₁, rfl⟩ <;>
  rcases spiralEventNet_finConfig_classification C₂ with
    rfl | ⟨n₂, rfl⟩ | ⟨n₂, rfl⟩ | ⟨n₂, rfl⟩
  · rfl
  · exact absurd (heq ▸ hBA n₂) hEF
  · exact absurd (heq ▸ hAA n₂) hEF
  · exact absurd (heq ▸ hMM n₂) hEM
  · exact absurd (heq ▸ hBA n₁) hEF
  · have hsat : ∀ k, k ≤ n₁ ↔ k ≤ n₂ := by
      intro k
      have hiff : ∀ n, (HMLFormula.diamond (Expansion.depthFormula uA k)).sat
          (configHyp uA uM (balancedConfig n)) ↔ k ≤ n := by
        intro n
        constructor
        · rintro ⟨y, hy, hmd⟩
          rcases (balancedConfig_mem_iff uA uM n y).mp hy with rfl | rfl
          · exact (Expansion.indraSpiral_modalDepth_iff hne n k).mp hmd
          · exact absurd (Expansion.depthFormula_implies_mem_atom hmd)
              (Expansion.not_mem_atom_macro hne n)
        · intro hle
          exact ⟨(Expansion.indraSpiral uA uM n).1,
            (balancedConfig_mem_iff uA uM n _).mpr (Or.inl rfl),
            (Expansion.indraSpiral_modalDepth_iff hne n k).mpr hle⟩
      rw [← hiff n₁, heq, hiff n₂]
    have : n₁ = n₂ := Nat.le_antisymm ((hsat n₁).mp (Nat.le_refl n₁))
      ((hsat n₂).mpr (Nat.le_refl n₂))
    subst this; rfl
  · exact absurd (heq ▸ hBM n₁) (hAM n₂)
  · exact absurd (heq ▸ hBA n₁) (hMA n₂)
  · exact absurd (heq ▸ hAA n₁) hEF
  · exact absurd (heq ▸ hBM n₂) (hAM n₁)
  · have hsat : ∀ k, k ≤ n₁ ↔ k ≤ n₂ := fun k => by
      rw [← agentAhead_depth_iff hne n₁ k, heq, agentAhead_depth_iff hne n₂ k]
    have : n₁ = n₂ := Nat.le_antisymm ((hsat n₁).mp (Nat.le_refl n₁))
      ((hsat n₂).mpr (Nat.le_refl n₂))
    subst this; rfl
  · exact absurd (heq ▸ hAA n₁) (hMA n₂)
  · exact absurd (heq ▸ hMM n₁) hEM
  · exact absurd (heq ▸ hBA n₂) (hMA n₁)
  · exact absurd (heq ▸ hAA n₂) (hMA n₁)
  · have hsat : ∀ k, k ≤ n₁ ↔ k ≤ n₂ := fun k => by
      rw [← macroAhead_depth_iff hne n₁ k, heq, macroAhead_depth_iff hne n₂ k]
    have : n₁ = n₂ := Nat.le_antisymm ((hsat n₁).mp (Nat.le_refl n₁))
      ((hsat n₂).mpr (Nat.le_refl n₂))
    subst this; rfl

/-- Every balanced configuration yields a non-well-founded hyperset. -/
theorem balanced_configHyp_not_wf {A : Type u} (uA uM : A) (n : ℕ) :
    ¬ Hyperset.IsWF (configHyp uA uM (balancedConfig n)) := by
  intro hwf
  have hmem : Hyperset.Mem (Expansion.indraSpiral uA uM n).1
      (configHyp uA uM (balancedConfig n)) :=
    (balancedConfig_mem_iff uA uM n _).mpr (Or.inl rfl)
  exact (Expansion.indraSpiral_not_wf uA uM n).1 (hwf.inv hmem)

/-- `WithTop ℕ` rank decreasing strictly along every remaining `MemStep` of `causalGraph`. -/
private def configNodeRank {C : FinConfig spiralEventNet} : ConfigNode.{u} C → WithTop ℕ
  | ⟨none⟩ => ⊤
  | ⟨some (Sum.inl _)⟩ => ((0 : ℕ) : WithTop ℕ)
  | ⟨some (Sum.inr e)⟩ => ((e.val.2 + 1 : ℕ) : WithTop ℕ)

private theorem configNodeRank_lt_of_remaining {A : Type u} (uA uM : A)
    (C : FinConfig spiralEventNet) {x y : ConfigNode.{u} C}
    (hstep : (configGraph uA uM C).MemStep x y)
    (hnf : (x, y) ∉ concurrentEdges uA uM C) :
    configNodeRank y < configNodeRank x := by
  rcases hstep with ⟨hl, he⟩
  cases x with
  | up xu =>
    cases xu with
    | none =>
      cases y with
      | up yu =>
        cases yu with
        | none => exact he.elim
        | some ys =>
          cases ys with
          | inl _ => exact he.elim
          | inr e => exact WithTop.coe_lt_top (e.val.2 + 1)
    | some xs =>
      cases xs with
      | inl xb => cases xb <;> cases hl
      | inr e₁ =>
        cases y with
        | up yu =>
          cases yu with
          | none => exact he.elim
          | some ys =>
            cases ys with
            | inl _ => exact WithTop.coe_lt_coe.mpr (Nat.zero_lt_succ e₁.val.2)
            | inr e₂ =>
              rcases he with hcov | hconc
              · rcases (sameTrackCover_spiral_iff e₁.property).mp hcov with ⟨_, hsucc⟩
                exact WithTop.coe_lt_coe.mpr (by omega)
              · exact absurd ⟨e₁, e₂, rfl, hconc⟩ hnf

private theorem configNodeRank_lt_of_transGen {A : Type u} (uA uM : A)
    (C : FinConfig spiralEventNet) {x y : ConfigNode.{u} C}
    (h : Relation.TransGen
      (fun a b => (configGraph uA uM C).MemStep a b ∧ (a, b) ∉ concurrentEdges uA uM C) x y) :
    configNodeRank y < configNodeRank x := by
  induction h with
  | single hxy => exact configNodeRank_lt_of_remaining uA uM C hxy.1 hxy.2
  | tail _ hyz ih => exact lt_trans (configNodeRank_lt_of_remaining uA uM C hyz.1 hyz.2) ih

/-- Severing `concurrentEdges uA uM C` via `MarkedGraph.sever` eliminates all directed cycles
and lands every vertex decoration of `causalGraph uA uM C` in `Hyperset.WFPart.{u} A`. -/
theorem causalGraph_isWF {A : Type u} (uA uM : A) (C : FinConfig spiralEventNet)
    (v : (causalGraph uA uM C).Node) :
    Hyperset.IsWF (Hyperset.mk ((causalGraph uA uM C).shift v)) := by
  classical
  have hfinC : Fintype {e : Bool × ℕ // e ∈ C.val} := C.property.2.fintype
  have hfinSum : Fintype (Bool ⊕ {e : Bool × ℕ // e ∈ C.val}) := @instFintypeSum _ _ _ hfinC
  have hfinOpt : Finite (Option (Bool ⊕ {e : Bool × ℕ // e ∈ C.val})) :=
    @Finite.of_equiv _ _ (@Finite.of_fintype _ (@instFintypeSum _ _ hfinSum _))
      (Equiv.optionEquivSumPUnit.{0, 0} _).symm
  have hfinNode : Finite (configGraph uA uM C).Node :=
    @Finite.of_equiv _ _ hfinOpt Equiv.ulift.symm
  refine (@Dynamics.global_sever_isWF_iff A (configGraph uA uM C) hfinNode
    (concurrentEdges uA uM C)).mpr ?_ v
  intro w hcyc
  exact lt_irrefl _ (configNodeRank_lt_of_transGen uA uM C hcyc)

/-! ## 4. Winskel (1986) Full Representation Theorem -/

/-- The poset of all (finite or infinite) configurations of a prime event structure, ordered by
set inclusion. -/
abbrev Config (ES : PrimeEventStructure E) : Type u :=
  {C : Set E // IsConfig ES C}

/-- Two elements of a poset are compatible (consistent) if they share an upper bound. -/
def Compat {D : Type u} [PartialOrder D] (x y : D) : Prop :=
  ∃ u : D, x ≤ u ∧ y ≤ u

/-- A subset of a poset is pairwise compatible (consistent) if every pair of its elements is
compatible. -/
def PairwiseCompat {D : Type u} [PartialOrder D] (X : Set D) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Compat x y

/-- Complete primeness predicate with respect to a given compatible-supremum operation `sup`. -/
def IsCompletePrimeWith {D : Type u} [PartialOrder D]
    (sup : (X : Set D) → PairwiseCompat X → D) (p : D) : Prop :=
  ∀ (X : Set D) (hX : PairwiseCompat X), p ≤ sup X hX → ∃ x ∈ X, p ≤ x

/-- A coherent finitary prime algebraic domain (Winskel 1986): a poset in which every
pairwise-compatible subset has a least upper bound `sup`, every element is the supremum of the
complete primes below it (`prime_algebraic`), and every complete prime dominates only finitely
many complete primes (`finitary`). Note that `⊥ = sup ∅ _` is automatically not complete prime
because `X = ∅` contains no witness `x ∈ ∅`. -/
structure PrimeAlgebraicDomain (D : Type u) [PartialOrder D] where
  /-- Least upper bound of any pairwise-compatible subset. -/
  sup : (X : Set D) → PairwiseCompat X → D
  /-- Universal property characterizing `sup` as the least upper bound. -/
  sup_le_iff : ∀ (X : Set D) (hX : PairwiseCompat X) (z : D),
    sup X hX ≤ z ↔ ∀ x ∈ X, x ≤ z
  /-- Every element is the supremum of the complete primes below it. -/
  prime_algebraic : ∀ x : D,
    x = sup {p : D | IsCompletePrimeWith sup p ∧ p ≤ x}
      (fun _ hp _ hq => ⟨x, hp.2, hq.2⟩)
  /-- Every complete prime dominates only finitely many complete primes. -/
  finitary : ∀ p : D, IsCompletePrimeWith sup p →
    {q : D | IsCompletePrimeWith sup q ∧ q ≤ p}.Finite

/-- An element `p` of a prime algebraic domain is completely prime if whenever `p ≤ sup X hX`
for a pairwise-compatible set `X`, there exists `x ∈ X` with `p ≤ x`. -/
def PrimeAlgebraicDomain.IsCompletePrime {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) (p : D) : Prop :=
  IsCompletePrimeWith dom.sup p

/-- Every member of a pairwise-compatible subset lies below its supremum. -/
theorem PrimeAlgebraicDomain.le_sup {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) {X : Set D} (hX : PairwiseCompat X)
    {x : D} (hx : x ∈ X) : x ≤ dom.sup X hX :=
  (dom.sup_le_iff X hX (dom.sup X hX)).mp le_rfl x hx

/-- The bottom element `sup ∅ _` of a prime algebraic domain is never completely prime. -/
theorem PrimeAlgebraicDomain.not_isCompletePrime_bot {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) :
    ¬ dom.IsCompletePrime (dom.sup ∅ fun _ h => h.elim) := by
  intro h
  rcases h ∅ (fun _ h => h.elim) le_rfl with ⟨_, hx, _⟩
  exact hx

/-- Isomorphism of Winskel prime event structures: a bijection preserving and reflecting both
causal dependency and conflict. -/
structure EventStructureIso {E₁ E₂ : Type u}
    (ES₁ : PrimeEventStructure E₁) (ES₂ : PrimeEventStructure E₂) where
  /-- Underlying bijection on events. -/
  toEquiv : E₁ ≃ E₂
  /-- Preservation and reflection of causal dependency. -/
  map_le_iff : ∀ x y, ES₂.le (toEquiv x) (toEquiv y) ↔ ES₁.le x y
  /-- Preservation and reflection of conflict. -/
  map_conflict_iff : ∀ x y, ES₂.conflict (toEquiv x) (toEquiv y) ↔ ES₁.conflict x y

/-- The coherent finitary prime algebraic domain of configurations of a prime event structure. -/
def configDomain (ES : PrimeEventStructure E) : PrimeAlgebraicDomain (Config ES) where
  sup X hX :=
    ⟨{e | ∃ C ∈ X, e ∈ C.val},
      ⟨by
        rintro e ⟨C, hCX, heC⟩ d hde
        exact ⟨C, hCX, C.property.1 e heC d hde⟩,
       by
        rintro e₁ ⟨C₁, hC₁, he₁⟩ e₂ ⟨C₂, hC₂, he₂⟩
        rcases hX C₁ hC₁ C₂ hC₂ with ⟨U, h1U, h2U⟩
        exact U.property.2 e₁ (h1U he₁) e₂ (h2U he₂)⟩⟩
  sup_le_iff _ _ _ := by
    constructor
    · intro hsub C hCX e he
      exact hsub ⟨C, hCX, he⟩
    · rintro h e ⟨C, hCX, he⟩
      exact h C hCX he
  prime_algebraic C := by
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro e he
      refine ⟨⟨principalCause ES e, principalCause_isConfig ES e⟩, ?_, ES.le_refl e⟩
      refine ⟨?_, fun d hd => C.property.1 e he d hd⟩
      intro X hX hsub
      rcases hsub (ES.le_refl e) with ⟨D, hDX, heD⟩
      exact ⟨D, hDX, fun d hd => D.property.1 e heD d hd⟩
    · rintro e ⟨_, ⟨_, hPC⟩, heP⟩
      exact hPC heP
  finitary P hP := by
    let X : Set (Config ES) := {D : Config ES | ∃ e ∈ P.val, D.val = principalCause ES e}
    have hX : PairwiseCompat X := by
      rintro D₁ ⟨e₁, he₁, hD₁⟩ D₂ ⟨e₂, he₂, hD₂⟩
      refine ⟨P, ?_, ?_⟩
      · intro d hd; rw [hD₁] at hd; exact P.property.1 e₁ he₁ d hd
      · intro d hd; rw [hD₂] at hd; exact P.property.1 e₂ he₂ d hd
    have hsub : P ≤ ⟨{e | ∃ D ∈ X, e ∈ D.val}, by
        refine ⟨?_, ?_⟩
        · rintro e ⟨D, hDX, heD⟩ d hde
          exact ⟨D, hDX, D.property.1 e heD d hde⟩
        · rintro e₁ ⟨D₁, hD₁, he₁⟩ e₂ ⟨D₂, hD₂, he₂⟩
          rcases hX D₁ hD₁ D₂ hD₂ with ⟨U, h1U, h2U⟩
          exact U.property.2 e₁ (h1U he₁) e₂ (h2U he₂)⟩ :=
      fun e he => ⟨⟨principalCause ES e, principalCause_isConfig ES e⟩, ⟨e, he, rfl⟩, ES.le_refl e⟩
    rcases hP X hX hsub with ⟨D, ⟨e, he, hD⟩, hPD⟩
    have hPe : P.val = principalCause ES e :=
      Set.Subset.antisymm (fun x hx => by rw [← hD]; exact hPD hx)
        (fun d hd => P.property.1 e he d hd)
    refine ((ES.finite_causes e).image
      (fun d : E => (⟨principalCause ES d, principalCause_isConfig ES d⟩ : Config ES))).subset ?_
    rintro Q ⟨hQ, hQP⟩
    let Y : Set (Config ES) := {R : Config ES | ∃ d ∈ Q.val, R.val = principalCause ES d}
    have hY : PairwiseCompat Y := by
      rintro R₁ ⟨d₁, hd₁, hR₁⟩ R₂ ⟨d₂, hd₂, hR₂⟩
      refine ⟨Q, ?_, ?_⟩
      · intro x hx; rw [hR₁] at hx; exact Q.property.1 d₁ hd₁ x hx
      · intro x hx; rw [hR₂] at hx; exact Q.property.1 d₂ hd₂ x hx
    have hsubQ : Q ≤ ⟨{x | ∃ R ∈ Y, x ∈ R.val}, by
        refine ⟨?_, ?_⟩
        · rintro x ⟨R, hRY, hxR⟩ y hyx
          exact ⟨R, hRY, R.property.1 x hxR y hyx⟩
        · rintro x₁ ⟨R₁, hR₁, hx₁⟩ x₂ ⟨R₂, hR₂, hx₂⟩
          rcases hY R₁ hR₁ R₂ hR₂ with ⟨U, h1U, h2U⟩
          exact U.property.2 x₁ (h1U hx₁) x₂ (h2U hx₂)⟩ :=
      fun x hx => ⟨⟨principalCause ES x, principalCause_isConfig ES x⟩, ⟨x, hx, rfl⟩, ES.le_refl x⟩
    rcases hQ Y hY hsubQ with ⟨R, ⟨d, hd, hR⟩, hQR⟩
    have hQd : Q.val = principalCause ES d :=
      Set.Subset.antisymm (fun x hx => by rw [← hR]; exact hQR hx)
        (fun x hx => Q.property.1 d hd x hx)
    have hde : d ∈ principalCause ES e := by
      rw [← hPe]
      exact hQP (by rw [hQd]; exact ES.le_refl d)
    exact ⟨d, hde, Subtype.ext hQd.symm⟩

/-- The completely prime configurations of `configDomain ES` are precisely the principal causal
cones `principalCause ES e`. -/
theorem configDomain_isCompletePrime_iff (ES : PrimeEventStructure E) (C : Config ES) :
    (configDomain ES).IsCompletePrime C ↔ ∃ e : E, C.val = principalCause ES e := by
  constructor
  · intro hp
    let X : Set (Config ES) := {D : Config ES | ∃ e ∈ C.val, D.val = principalCause ES e}
    have hX : PairwiseCompat X := by
      rintro D₁ ⟨e₁, he₁, hD₁⟩ D₂ ⟨e₂, he₂, hD₂⟩
      refine ⟨C, ?_, ?_⟩
      · intro d hd; rw [hD₁] at hd; exact C.property.1 e₁ he₁ d hd
      · intro d hd; rw [hD₂] at hd; exact C.property.1 e₂ he₂ d hd
    have hsub : C ≤ (configDomain ES).sup X hX :=
      fun e he => ⟨⟨principalCause ES e, principalCause_isConfig ES e⟩, ⟨e, he, rfl⟩, ES.le_refl e⟩
    rcases hp X hX hsub with ⟨D, ⟨e, he, hD⟩, hCD⟩
    refine ⟨e, Set.Subset.antisymm ?_ (fun d hd => C.property.1 e he d hd)⟩
    intro x hx
    rw [← hD]
    exact hCD hx
  · rintro ⟨e, hC⟩ X hX hsub
    have he : e ∈ ((configDomain ES).sup X hX).val := hsub (by rw [hC]; exact ES.le_refl e)
    rcases he with ⟨D, hDX, heD⟩
    refine ⟨D, hDX, ?_⟩
    change C.val ⊆ D.val
    rw [hC]
    exact fun d hd => D.property.1 e heD d hd

/-- The prime event structure extracted from the complete primes of a coherent finitary prime
algebraic domain. -/
def domainToES {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) :
    PrimeEventStructure {p : D // dom.IsCompletePrime p} where
  le p q := p.val ≤ q.val
  le_refl p := le_refl p.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  conflict p q := ¬ Compat p.val q.val
  conflict_irrefl p h := h ⟨p.val, le_refl p.val, le_refl p.val⟩
  conflict_symm _ _ h := fun ⟨u, h1, h2⟩ => h ⟨u, h2, h1⟩
  finite_causes p :=
    ((dom.finitary p.val p.property).preimage Subtype.val_injective.injOn).subset
      fun q hq => ⟨q.property, hq⟩
  conflict_hereditary _ _ _ hc hqr := fun ⟨u, hp, hr⟩ => hc ⟨u, hp, le_trans hqr hr⟩

/-- **Winskel (1986) Domain Representation Theorem**: every coherent finitary prime algebraic
domain `D` is order-isomorphic to the configuration domain of its complete-prime event structure
`domainToES dom`. -/
def winskel_domain_representation {D : Type u} [PartialOrder D]
    (dom : PrimeAlgebraicDomain D) :
    Config (domainToES dom) ≃o D where
  toFun C := dom.sup (Subtype.val '' C.val) (by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    exact Classical.not_not.mp (C.property.2 p₁ hp₁ p₂ hp₂))
  invFun x :=
    ⟨{p : {p : D // dom.IsCompletePrime p} | p.val ≤ x},
      ⟨fun _ hp _ hqp => le_trans hqp hp,
       fun _ hp₁ _ hp₂ hc => hc ⟨x, hp₁, hp₂⟩⟩⟩
  left_inv C := by
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      rcases p.property (Subtype.val '' C.val) _ hp with ⟨_, ⟨q, hqC, rfl⟩, hpq⟩
      exact C.property.1 q hqC p hpq
    · intro hp
      exact dom.le_sup _ ⟨p, hp, rfl⟩
  right_inv x := by
    have hset : Subtype.val '' {p : {p : D // dom.IsCompletePrime p} | p.val ≤ x} =
        {p : D | IsCompletePrimeWith dom.sup p ∧ p ≤ x} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.property, hp⟩
      · rintro ⟨hp, hyx⟩
        exact ⟨⟨y, hp⟩, hyx, rfl⟩
    refine le_antisymm ?_ ?_
    · exact (dom.sup_le_iff _ _ x).mpr fun _ ⟨_, hp, h⟩ => h ▸ hp
    · exact le_of_eq_of_le (dom.prime_algebraic x)
        ((dom.sup_le_iff _ _ _).mpr fun y hy => dom.le_sup _ (hset.symm ▸ hy))
  map_rel_iff' {C₁ C₂} := by
    constructor
    · intro hle p hp
      have hcompat₁ : PairwiseCompat (Subtype.val '' C₁.val) := by
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
        exact Classical.not_not.mp (C₁.property.2 q₁ hq₁ q₂ hq₂)
      have hp1 : p.val ≤ dom.sup (Subtype.val '' C₁.val) hcompat₁ :=
        dom.le_sup hcompat₁ ⟨p, hp, rfl⟩
      have hp2 : p.val ≤ dom.sup (Subtype.val '' C₂.val) (by
          rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
          exact Classical.not_not.mp (C₂.property.2 q₁ hq₁ q₂ hq₂)) := le_trans hp1 hle
      rcases p.property (Subtype.val '' C₂.val) _ hp2 with ⟨_, ⟨q, hqC, rfl⟩, hpq⟩
      exact C₂.property.1 q hqC p hpq
    · intro hsub
      exact (dom.sup_le_iff _ _ _).mpr fun _ ⟨p, hp, h⟩ =>
        h ▸ dom.le_sup _ ⟨p, hsub hp, rfl⟩

/-- **Winskel (1986) Event Structure Representation Theorem**: every prime event structure `ES`
is isomorphic to the event structure of complete primes of its configuration domain
`domainToES (configDomain ES)`, preserving and reflecting both causal dependency and conflict. -/
noncomputable def winskel_eventStructure_representation (ES : PrimeEventStructure E) :
    EventStructureIso ES (domainToES (configDomain ES)) where
  toEquiv :=
    { toFun := fun e =>
        ⟨⟨principalCause ES e, principalCause_isConfig ES e⟩,
          (configDomain_isCompletePrime_iff ES _).mpr ⟨e, rfl⟩⟩
      invFun := fun p =>
        Classical.choose ((configDomain_isCompletePrime_iff ES p.val).mp p.property)
      left_inv := fun e => by
        have hspec : principalCause ES e =
            principalCause ES (Classical.choose
              ((configDomain_isCompletePrime_iff ES
                ⟨principalCause ES e, principalCause_isConfig ES e⟩).mp
                ((configDomain_isCompletePrime_iff ES _).mpr ⟨e, rfl⟩))) :=
          Classical.choose_spec
            ((configDomain_isCompletePrime_iff ES
              ⟨principalCause ES e, principalCause_isConfig ES e⟩).mp
              ((configDomain_isCompletePrime_iff ES _).mpr ⟨e, rfl⟩))
        set e' := Classical.choose
          ((configDomain_isCompletePrime_iff ES
            ⟨principalCause ES e, principalCause_isConfig ES e⟩).mp
            ((configDomain_isCompletePrime_iff ES _).mpr ⟨e, rfl⟩))
        have h1 : ES.le e e' := by
          change e ∈ principalCause ES e'
          rw [← hspec]
          exact ES.le_refl e
        have h2 : ES.le e' e := by
          change e' ∈ principalCause ES e
          rw [hspec]
          exact ES.le_refl e'
        exact ES.le_antisymm e' e h2 h1
      right_inv := fun p =>
        Subtype.ext (Subtype.ext
          (Classical.choose_spec
            ((configDomain_isCompletePrime_iff ES p.val).mp p.property)).symm) }
  map_le_iff x y := by
    change principalCause ES x ⊆ principalCause ES y ↔ ES.le x y
    constructor
    · intro hsub
      exact hsub (ES.le_refl x)
    · intro hxy d hdx
      exact ES.le_trans d x y hdx hxy
  map_conflict_iff x y := by
    change ¬ Compat (⟨principalCause ES x, principalCause_isConfig ES x⟩ : Config ES)
      ⟨principalCause ES y, principalCause_isConfig ES y⟩ ↔ ES.conflict x y
    rw [not_iff_comm]
    constructor
    · intro hnc
      have hcfg : IsConfig ES (principalCause ES x ∪ principalCause ES y) := by
        refine ⟨?_, ?_⟩
        · intro e he d hde
          rcases he with hx | hy
          · exact Or.inl (ES.le_trans d e x hde hx)
          · exact Or.inr (ES.le_trans d e y hde hy)
        · intro e₁ h₁ e₂ h₂ hc
          rcases h₁ with hx₁ | hy₁ <;> rcases h₂ with hx₂ | hy₂
          · exact (principalCause_isConfig ES x).2 e₁ hx₁ e₂ hx₂ hc
          · have h1y : ES.conflict e₁ y := ES.conflict_hereditary e₁ e₂ y hc hy₂
            have hyx : ES.conflict y x :=
              ES.conflict_hereditary y e₁ x (ES.conflict_symm e₁ y h1y) hx₁
            exact hnc (ES.conflict_symm y x hyx)
          · have h1x : ES.conflict e₁ x := ES.conflict_hereditary e₁ e₂ x hc hx₂
            have hxy : ES.conflict x y :=
              ES.conflict_hereditary x e₁ y (ES.conflict_symm e₁ x h1x) hy₁
            exact hnc hxy
          · exact (principalCause_isConfig ES y).2 e₁ hy₁ e₂ hy₂ hc
      exact ⟨⟨principalCause ES x ∪ principalCause ES y, hcfg⟩,
        Set.subset_union_left, Set.subset_union_right⟩
    · rintro ⟨U, hxU, hyU⟩ hc
      exact U.property.2 x (hxU (ES.le_refl x)) y (hyU (ES.le_refl y)) hc

end Extensions

end Indra
