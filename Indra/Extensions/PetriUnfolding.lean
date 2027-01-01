/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions.FiveElementDamping
public import Indra.Extensions.WinskelCategory
public import Mathlib.Data.Set.Card

/-!
# Occurrence Nets, Engelfriet (1991) Petri Unfolding, and Event-Structure Bridge

This module connects 1-safe Petri nets (`Indra.Extensions.FiveElementDamping`), Winskel prime
event structures (`Indra.Extensions.PrimeEventNet`), and the category-level Winskel equivalence
(`Indra.Extensions.WinskelCategory`) in three layers:

1. **Occurrence Nets ⇄ Prime Event Structures**: `IsOrdinary`, `IsOneSafe`, `OccurrenceNet`,
   `occNetToPES`, `OccCond`, `pesToOccNet`, and the exact round-trip isomorphism
   `occNetToPES_pesToOccNet_iso`.
2. **Canonical Branching-Process Unfolding (Engelfriet 1991)**: for arbitrary finite-place
   1-safe Petri nets (`[Finite P]`, arbitrary transition type `T`), constructs the syntactic
   unfolding trees `RawCond`/`RawEvent`, exact Engelfriet condition order `rawCondLe`, conflict
   `rawCondConflict`, concurrency `rawCo`, validity predicates `IsValidCond`/`IsValidEvent`,
   occurrence net `unfoldOccNet`, prime event structure `unfoldPES`, finite cuts `cutConds`,
   markings `cutMarking`, single-step soundness (`unfold_soundness_step`), reachability soundness
   (`unfold_soundness_reachable`), and unconditional marking completeness
   (`unfold_completeness_reachable`).
3. **Concrete Instantiations**: `fivePhaseNet` with two-token initial marking
   (`fivePhaseTwoTokenInit`, `fivePhaseNet_twoToken_oneSafe_and_live`) yielding an explicit
   infinite cyclic causal chain lifted into `PrimeAlgDomCat` via `configFunctor`, together with
   `concurrentDiamondNet` (genuine concurrency) and `choiceConflictNet` (genuine conflict).
-/

@[expose] public section

namespace Indra

namespace Extensions

universe u

/-!
## Layer 1: 1-Safe Petri Nets and Occurrence Nets ⇄ Prime Event Structures
-/

/-- A Petri net is ordinary when every preset and postset arc has multiplicity at most `1`. -/
def IsOrdinary {P T : Type*} (N : PetriNet P T) : Prop :=
  ∀ t p, N.pre t p ≤ 1 ∧ N.post t p ≤ 1

/-- A marked Petri net `(N, m₀)` is 1-safe when `N` is ordinary and every reachable marking puts
at most one token in each place. -/
def IsOneSafe {P T : Type*} (N : PetriNet P T) (m₀ : Marking P) : Prop :=
  IsOrdinary N ∧ ∀ m, Reachable N m₀ m → ∀ p, m p ≤ 1

/-- Immediate causal dependency between events via a shared intermediate condition. -/
def OccCausalStep {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  ∃ b, b ∈ postCond e₁ ∧ b ∈ preCond e₂

/-- Reflexive-transitive causal dependency on events of an occurrence net. -/
def OccLe {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  Relation.ReflTransGen (OccCausalStep preCond postCond) e₁ e₂

/-- Immediate conflict between two distinct events sharing a precondition. -/
def OccImmConflict {B E : Type u} (preCond : E → Set B) (e₁ e₂ : E) : Prop :=
  e₁ ≠ e₂ ∧ ∃ b, b ∈ preCond e₁ ∧ b ∈ preCond e₂

/-- Hereditary conflict induced by causal propagation of immediate conflicts. -/
def OccConflict {B E : Type u} (preCond postCond : E → Set B) (e₁ e₂ : E) : Prop :=
  ∃ d₁ d₂, OccLe preCond postCond d₁ e₁ ∧ OccLe preCond postCond d₂ e₂ ∧
    OccImmConflict preCond d₁ d₂

/-- An occurrence net (Winskel 1986; Engelfriet 1991) with conditions `B` and events `E`. -/
structure OccurrenceNet (B E : Type u) where
  /-- Precondition set of each event. -/
  preCond : E → Set B
  /-- Postcondition set of each event. -/
  postCond : E → Set B
  /-- No backward branching: each condition is produced by at most one event. -/
  no_backward_branching : ∀ b e₁ e₂, b ∈ postCond e₁ → b ∈ postCond e₂ → e₁ = e₂
  /-- Acyclicity of the immediate causal step relation. -/
  acyclic : ∀ e, ¬ Relation.TransGen (OccCausalStep preCond postCond) e e
  /-- Every event has finitely many causal predecessors. -/
  finite_causes : ∀ e, {d : E | OccLe preCond postCond d e}.Finite
  /-- No event is in self-conflict. -/
  no_self_conflict : ∀ e, ¬ OccConflict preCond postCond e e

/-- Extract the Winskel prime event structure induced by an occurrence net. -/
def occNetToPES {B E : Type u} (O : OccurrenceNet B E) : PrimeEventStructure E where
  le := OccLe O.preCond O.postCond
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm e₁ e₂ h12 h21 := by
    by_contra hne
    have ht12 : Relation.TransGen (OccCausalStep O.preCond O.postCond) e₁ e₂ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h12).resolve_left (Ne.symm hne)
    have ht21 : Relation.TransGen (OccCausalStep O.preCond O.postCond) e₂ e₁ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h21).resolve_left hne
    exact O.acyclic e₁ (ht12.trans ht21)
  conflict := OccConflict O.preCond O.postCond
  conflict_irrefl := O.no_self_conflict
  conflict_symm _ _ := by
    rintro ⟨d₁, d₂, h₁, h₂, hne, b, hb₁, hb₂⟩
    exact ⟨d₂, d₁, h₂, h₁, hne.symm, b, hb₂, hb₁⟩
  finite_causes := O.finite_causes
  conflict_hereditary _ _ _ := by
    rintro ⟨d₁, d₂, h₁, h₂, hc⟩ h23
    exact ⟨d₁, d₂, h₁, h₂.trans h23, hc⟩

/-- Conditions of the canonical occurrence net associated to a prime event structure:
causal pairs `(e₁, e₂)` with `e₁ < e₂`, and unordered conflict pairs `{e₁, e₂}`. -/
def OccCond {E : Type u} (ES : PrimeEventStructure E) : Type u :=
  {p : E × E // ES.le p.1 p.2 ∧ p.1 ≠ p.2} ⊕
    {s : Set E // ∃ e₁ e₂, ES.conflict e₁ e₂ ∧ s = {e₁, e₂}}

abbrev pesPre {E : Type u} (ES : PrimeEventStructure E) (e : E) : Set (OccCond ES) :=
  {b | (∃ p, b = Sum.inl p ∧ p.val.2 = e) ∨ (∃ s, b = Sum.inr s ∧ e ∈ s.val)}

abbrev pesPost {E : Type u} (ES : PrimeEventStructure E) (e : E) : Set (OccCond ES) :=
  {b | ∃ p, b = Sum.inl p ∧ p.val.1 = e}

lemma pesToOccNet_step_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccCausalStep (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.le e₁ e₂ ∧ e₁ ≠ e₂ := by
  constructor
  · rintro ⟨_, ⟨p, rfl, hp1⟩, ⟨q, hq, hq2⟩ | ⟨s, hs, _⟩⟩
    · cases hq
      exact ⟨hp1 ▸ hq2 ▸ p.property.1, hp1 ▸ hq2 ▸ p.property.2⟩
    · cases hs
  · intro h
    exact ⟨Sum.inl ⟨(e₁, e₂), h⟩, ⟨⟨(e₁, e₂), h⟩, rfl, rfl⟩,
      Or.inl ⟨⟨(e₁, e₂), h⟩, rfl, rfl⟩⟩

lemma pesToOccNet_transGen_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    Relation.TransGen (OccCausalStep (pesPre ES) (pesPost ES)) e₁ e₂ ↔
    ES.le e₁ e₂ ∧ e₁ ≠ e₂ := by
  constructor
  · intro ht
    have haux : ∀ {x y : E},
        Relation.TransGen (OccCausalStep (pesPre ES) (pesPost ES)) x y →
        ES.le x y ∧ x ≠ y := by
      intro x y hxy
      induction hxy with
      | single h => exact (pesToOccNet_step_iff ES _ _).mp h
      | @tail b c _ hbc ih =>
        have ⟨hbc_le, hbc_ne⟩ := (pesToOccNet_step_iff ES b c).mp hbc
        refine ⟨ES.le_trans x b c ih.1 hbc_le, ?_⟩
        rintro rfl
        exact hbc_ne (ES.le_antisymm b x hbc_le ih.1)
    exact haux ht
  · intro h
    exact Relation.TransGen.single ((pesToOccNet_step_iff ES e₁ e₂).mpr h)

lemma pesToOccNet_le_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccLe (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.le e₁ e₂ := by
  rw [OccLe, Relation.reflTransGen_iff_eq_or_transGen, pesToOccNet_transGen_iff]
  constructor
  · rintro (rfl | ⟨hle, _⟩)
    · exact ES.le_refl e₂
    · exact hle
  · intro hle
    by_cases h : e₁ = e₂
    · exact Or.inl h.symm
    · exact Or.inr ⟨hle, h⟩

lemma pesToOccNet_conflict_iff {E : Type u} (ES : PrimeEventStructure E) (e₁ e₂ : E) :
    OccConflict (pesPre ES) (pesPost ES) e₁ e₂ ↔ ES.conflict e₁ e₂ := by
  constructor
  · rintro ⟨d₁, d₂, h1, h2, hne, b, hb1, hb2⟩
    have hd1 : ES.le d₁ e₁ := (pesToOccNet_le_iff ES d₁ e₁).mp h1
    have hd2 : ES.le d₂ e₂ := (pesToOccNet_le_iff ES d₂ e₂).mp h2
    have hcd : ES.conflict d₁ d₂ := by
      rcases hb1 with ⟨p, rfl, hp⟩ | ⟨s, rfl, hs1⟩
      · rcases hb2 with ⟨q, hq, hq2⟩ | ⟨_, hs, _⟩
        · cases hq; exact absurd (hp.symm.trans hq2) hne
        · cases hs
      · rcases hb2 with ⟨_, hq, _⟩ | ⟨t, ht, ht2⟩
        · cases hq
        · cases ht
          rcases s.property with ⟨a, c, hac, hs⟩
          rw [hs] at hs1 ht2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs1 ht2
          rcases hs1 with h1a | h1c <;> rcases ht2 with h2a | h2c
          · exact absurd (h1a.trans h2a.symm) hne
          · exact h1a ▸ h2c ▸ hac
          · exact h1c ▸ h2a ▸ ES.conflict_symm a c hac
          · exact absurd (h1c.trans h2c.symm) hne
    have h12 : ES.conflict d₁ e₂ := ES.conflict_hereditary d₁ d₂ e₂ hcd hd2
    have h21 : ES.conflict e₂ d₁ := ES.conflict_symm d₁ e₂ h12
    exact ES.conflict_symm e₂ e₁ (ES.conflict_hereditary e₂ d₁ e₁ h21 hd1)
  · intro hc
    have hne : e₁ ≠ e₂ := fun heq => ES.conflict_irrefl e₁ (heq ▸ hc)
    let s : {s : Set E // ∃ a c, ES.conflict a c ∧ s = {a, c}} :=
      ⟨{e₁, e₂}, e₁, e₂, hc, rfl⟩
    exact ⟨e₁, e₂, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hne, Sum.inr s,
      Or.inr ⟨s, rfl, by simp [s]⟩, Or.inr ⟨s, rfl, by simp [s]⟩⟩

/-- Canonical occurrence net constructed from a prime event structure. -/
def pesToOccNet {E : Type u} (ES : PrimeEventStructure E) : OccurrenceNet (OccCond ES) E where
  preCond := pesPre ES
  postCond := pesPost ES
  no_backward_branching _ _ _ := by
    rintro ⟨p, rfl, hp1⟩ ⟨q, hq, hq1⟩
    cases hq
    exact hp1.symm.trans hq1
  acyclic e ht := ((pesToOccNet_transGen_iff ES e e).mp ht).2 rfl
  finite_causes e := by
    have heq : {d : E | OccLe (pesPre ES) (pesPost ES) d e} = {d : E | ES.le d e} :=
      Set.ext fun d => pesToOccNet_le_iff ES d e
    rw [heq]
    exact ES.finite_causes e
  no_self_conflict e hc :=
    ES.conflict_irrefl e ((pesToOccNet_conflict_iff ES e e).mp hc)

/-- Exact object-level round-trip isomorphism `ES ≅ occNetToPES (pesToOccNet ES)`. -/
def occNetToPES_pesToOccNet_iso {E : Type u} (ES : PrimeEventStructure E) :
    EventStructureIso ES (occNetToPES (pesToOccNet ES)) where
  toEquiv := Equiv.refl E
  map_le_iff x y := pesToOccNet_le_iff ES x y
  map_conflict_iff x y := pesToOccNet_conflict_iff ES x y

/-!
## Layer 2: Engelfriet (1991) Canonical Branching-Process Unfolding
-/

mutual
  /-- Syntactic condition node in the canonical unfolding tree of a Petri net. -/
  inductive RawCond {P T : Type u} (N : PetriNet P T) : Type u
    | init (p : P) : RawCond N
    | post (e : RawEvent N) (p : P) : RawCond N

  /-- Syntactic event node in the canonical unfolding tree of a Petri net. -/
  inductive RawEvent {P T : Type u} (N : PetriNet P T) : Type u
    | mk (t : T) (preMap : {p : P // N.pre t p = 1} → RawCond N) : RawEvent N
end

/-- Place label of a syntactic condition. -/
def rawCondPlace {P T : Type u} {N : PetriNet P T} : RawCond N → P
  | .init p => p
  | .post _ p => p

/-- Transition label of a syntactic event. -/
def rawEventTrans {P T : Type u} {N : PetriNet P T} : RawEvent N → T
  | .mk t _ => t

/-- Preset condition set of a syntactic event. -/
def rawPre {P T : Type u} {N : PetriNet P T} : RawEvent N → Set (RawCond N)
  | .mk _ preMap => Set.range preMap

/-- Immediate causal predecessor relation on syntactic events. -/
def rawEventStep {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  ∃ p, RawCond.post e₁ p ∈ rawPre e₂

/-- Reflexive-transitive causal order on syntactic events. -/
def rawEventLe {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  Relation.ReflTransGen rawEventStep e₁ e₂

/-- Immediate conflict between distinct syntactic events sharing a precondition. -/
def rawEventImmConflict {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  e₁ ≠ e₂ ∧ ∃ c, c ∈ rawPre e₁ ∧ c ∈ rawPre e₂

/-- Hereditary conflict on syntactic events. -/
def rawEventConflict {P T : Type u} {N : PetriNet P T} (e₁ e₂ : RawEvent N) : Prop :=
  ∃ d₁ d₂, rawEventLe d₁ e₁ ∧ rawEventLe d₂ e₂ ∧ rawEventImmConflict d₁ d₂

/-- Engelfriet (1991) causal order on syntactic conditions. -/
def rawCondLe {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  c₁ = c₂ ∨ ∃ e₂ p₂, c₂ = .post e₂ p₂ ∧ ∃ e', rawEventLe e' e₂ ∧ c₁ ∈ rawPre e'

/-- Engelfriet (1991) conflict relation on syntactic conditions. -/
def rawCondConflict {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  ∃ e₁ p₁ e₂ p₂, c₁ = .post e₁ p₁ ∧ c₂ = .post e₂ p₂ ∧ rawEventConflict e₁ e₂

/-- Engelfriet (1991) concurrency relation on syntactic conditions. -/
def rawCo {P T : Type u} {N : PetriNet P T} (c₁ c₂ : RawCond N) : Prop :=
  ¬ rawCondLe c₁ c₂ ∧ ¬ rawCondLe c₂ c₁ ∧ ¬ rawCondConflict c₁ c₂

/-- Well-foundedness of `rawEventStep`, proved directly by `RawEvent.rec`. -/
theorem rawEventStep_wf {P T : Type u} {N : PetriNet P T} :
    WellFounded (rawEventStep (N := N)) := by
  refine ⟨fun e => ?_⟩
  let motiveCond (c : RawCond N) : Prop :=
    ∀ d p, c = .post d p → Acc rawEventStep d
  let motiveEvent (e : RawEvent N) : Prop := Acc rawEventStep e
  refine RawEvent.rec (motive_1 := motiveCond) (motive_2 := motiveEvent) ?_ ?_ ?_ e
  · intro _ _ _ h; cases h
  · intro _ _ ih _ _ h; cases h; exact ih
  · intro _ preMap ih
    refine Acc.intro _ fun d ⟨p, hp⟩ => ?_
    rcases hp with ⟨q, hq⟩
    exact ih q d p hq

/-- Acyclicity of `rawEventStep`. -/
theorem rawEventStep_acyclic {P T : Type u} {N : PetriNet P T} (e : RawEvent N) :
    ¬ Relation.TransGen rawEventStep e e :=
  haveI : Std.Irrefl (Relation.TransGen (rawEventStep (N := N))) :=
    (rawEventStep_wf (N := N)).transGen.irrefl
  Std.Irrefl.irrefl e

/-- Antisymmetry of `rawEventLe`. -/
theorem rawEventLe_antisymm {P T : Type u} {N : PetriNet P T} {e₁ e₂ : RawEvent N}
    (h12 : rawEventLe e₁ e₂) (h21 : rawEventLe e₂ e₁) : e₁ = e₂ := by
  by_contra hne
  have ht12 : Relation.TransGen rawEventStep e₁ e₂ :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp h12).resolve_left (Ne.symm hne)
  have ht21 : Relation.TransGen rawEventStep e₂ e₁ :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp h21).resolve_left hne
  exact rawEventStep_acyclic e₁ (ht12.trans ht21)

lemma rawEvent_finite_causes {P T : Type u} [Finite P] {N : PetriNet P T}
    (e : RawEvent N) : {d : RawEvent N | rawEventLe d e}.Finite := by
  let motiveCond (c : RawCond N) : Prop :=
    ∀ d p, c = .post d p → {x : RawEvent N | rawEventLe x d}.Finite
  let motiveEvent (e : RawEvent N) : Prop := {x : RawEvent N | rawEventLe x e}.Finite
  refine RawEvent.rec (motive_1 := motiveCond) (motive_2 := motiveEvent) ?_ ?_ ?_ e
  · intro _ _ _ h; cases h
  · intro _ _ ih _ _ h; cases h; exact ih
  · intro t preMap ih
    let F : {p : P // N.pre t p = 1} → Set (RawEvent N) :=
      fun p => match preMap p with
        | .init _ => ∅
        | .post d _ => {x : RawEvent N | rawEventLe x d}
    have hF : ∀ p, (F p).Finite := fun p => by
      dsimp only [F]
      cases h : preMap p with
      | init _ => exact Set.finite_empty
      | post d q => exact ih p d q h
    refine ((Set.finite_iUnion hF).insert (.mk t preMap)).subset fun x hx => ?_
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, hxy, hy⟩
    · exact Set.mem_insert _ _
    · rcases hy with ⟨q, p, hp⟩
      refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨p, ?_⟩)
      dsimp only [F]
      rw [hp]
      exact hxy

/-- Symmetry of `rawEventConflict`. -/
theorem rawEventConflict_symm {P T : Type u} {N : PetriNet P T} {e₁ e₂ : RawEvent N}
    (h : rawEventConflict e₁ e₂) : rawEventConflict e₂ e₁ := by
  rcases h with ⟨d₁, d₂, h1, h2, hne, c, hc1, hc2⟩
  exact ⟨d₂, d₁, h2, h1, hne.symm, c, hc2, hc1⟩

/-- Symmetry of `rawCo`. -/
theorem rawCo_symm {P T : Type u} {N : PetriNet P T} {c₁ c₂ : RawCond N}
    (h : rawCo c₁ c₂) : rawCo c₂ c₁ :=
  ⟨h.2.1, h.1, fun ⟨e₁, p₁, e₂, p₂, h1, h2, hc⟩ =>
    h.2.2 ⟨e₂, p₂, e₁, p₁, h2, h1, rawEventConflict_symm hc⟩⟩

mutual
  /-- Validity predicate for syntactic conditions relative to net `N` and initial marking `m₀`. -/
  inductive IsValidCond {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) :
      RawCond N → Prop
    | init (p : P) (hm : m₀ p = 1) : IsValidCond N m₀ (.init p)
    | post (e : RawEvent N) (p : P) (he : IsValidEvent N m₀ e)
        (hp : N.post (rawEventTrans e) p = 1) : IsValidCond N m₀ (.post e p)

  /-- Validity predicate for syntactic events relative to net `N` and initial marking `m₀`. -/
  inductive IsValidEvent {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) :
      RawEvent N → Prop
    | mk (t : T) (preMap : {p : P // N.pre t p = 1} → RawCond N)
        (hvalid : ∀ p, IsValidCond N m₀ (preMap p))
        (hplace : ∀ p, rawCondPlace (preMap p) = p.val)
        (hco : ∀ p₁ p₂, p₁ ≠ p₂ → rawCo (preMap p₁) (preMap p₂)) :
        IsValidEvent N m₀ (.mk t preMap)
end

/-- Type of valid conditions in the canonical unfolding of `(N, m₀)`. -/
abbrev ValidCond {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) : Type u :=
  {c : RawCond N // IsValidCond N m₀ c}

/-- Type of valid events in the canonical unfolding of `(N, m₀)`. -/
abbrev ValidEvent {P T : Type u} (N : PetriNet P T) (m₀ : Marking P) : Type u :=
  {e : RawEvent N // IsValidEvent N m₀ e}

lemma isValidEvent_of_step {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e₁ e₂ : RawEvent N} (hstep : rawEventStep e₁ e₂) (he₂ : IsValidEvent N m₀ e₂) :
    IsValidEvent N m₀ e₁ := by
  cases he₂ with
  | mk _ _ hvalid _ _ =>
    rcases hstep with ⟨p, q, hq⟩
    have hv := hvalid q
    rw [hq] at hv
    cases hv with
    | post _ _ he₁ _ => exact he₁

lemma isValidEvent_of_le {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e₁ e₂ : RawEvent N} (hle : rawEventLe e₁ e₂) (he₂ : IsValidEvent N m₀ e₂) :
    IsValidEvent N m₀ e₁ := by
  induction hle with
  | refl => exact he₂
  | @tail b c _ hbc ih => exact ih (isValidEvent_of_step hbc he₂)

lemma isValidCond_of_mem_rawPre {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e : RawEvent N} {c : RawCond N} (hc : c ∈ rawPre e) (he : IsValidEvent N m₀ e) :
    IsValidCond N m₀ c := by
  cases he with
  | mk _ _ hvalid _ _ =>
    rcases hc with ⟨q, rfl⟩
    exact hvalid q

lemma isValidEvent_co_of_ne {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    {e : RawEvent N} (he : IsValidEvent N m₀ e) {c₁ c₂ : RawCond N}
    (hc1 : c₁ ∈ rawPre e) (hc2 : c₂ ∈ rawPre e) (hne : c₁ ≠ c₂) :
    rawCo c₁ c₂ := by
  cases he with
  | mk _ preMap _ _ hco =>
    rcases hc1 with ⟨p₁, rfl⟩
    rcases hc2 with ⟨p₂, rfl⟩
    exact hco p₁ p₂ (fun h => hne (congrArg preMap h))

lemma rawEvent_no_self_conflict {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : RawEvent N) (he : IsValidEvent N m₀ e) : ¬ rawEventConflict e e := by
  refine (rawEventStep_wf (N := N)).induction
    (C := fun x => IsValidEvent N m₀ x → ¬ rawEventConflict x x) e ?_ he
  intro e ih he ⟨d₁, d₂, h1, h2, hne, c, hc1, hc2⟩
  rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨e₁', h1', hs1⟩ <;>
  rcases Relation.ReflTransGen.cases_tail h2 with h2eq | ⟨e₂', h2', hs2⟩
  · exact hne h2eq
  · rcases hs2 with ⟨p₂, hp₂⟩
    have hcne : c ≠ .post e₂' p₂ := by
      rintro rfl
      have hst : rawEventStep e₂' d₂ := ⟨p₂, hc2⟩
      exact rawEventStep_acyclic e₂' (Relation.TransGen.head' hst h2')
    have hco := isValidEvent_co_of_ne he hc1 hp₂ hcne
    exact hco.1 (Or.inr ⟨e₂', p₂, rfl, d₂, h2', hc2⟩)
  · subst h2eq
    rcases hs1 with ⟨p₁, hp₁⟩
    have hcne : c ≠ .post e₁' p₁ := by
      rintro rfl
      have hst : rawEventStep e₁' d₁ := ⟨p₁, hc1⟩
      exact rawEventStep_acyclic e₁' (Relation.TransGen.head' hst h1')
    have hco := isValidEvent_co_of_ne he hc2 hp₁ hcne
    exact hco.1 (Or.inr ⟨e₁', p₁, rfl, d₁, h1', hc1⟩)
  · by_cases hsame : e₁' = e₂'
    · subst hsame
      exact ih e₁' hs1 (isValidEvent_of_step hs1 he) ⟨d₁, d₂, h1', h2', hne, c, hc1, hc2⟩
    · rcases hs1 with ⟨p₁, hp₁⟩
      rcases hs2 with ⟨p₂, hp₂⟩
      have hcne : (RawCond.post e₁' p₁ : RawCond N) ≠ .post e₂' p₂ := fun h => by
        cases h; exact hsame rfl
      have hco := isValidEvent_co_of_ne he hp₁ hp₂ hcne
      exact hco.2.2 ⟨e₁', p₁, e₂', p₂, rfl, rfl, d₁, d₂, h1', h2', hne, c, hc1, hc2⟩

abbrev unfoldPre {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : ValidEvent N m₀) : Set (ValidCond N m₀) :=
  {c | c.val ∈ rawPre e.val}

abbrev unfoldPost {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e : ValidEvent N m₀) : Set (ValidCond N m₀) :=
  {c | ∃ p, c.val = .post e.val p}

lemma unfold_step_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccCausalStep unfoldPre unfoldPost e₁ e₂ ↔ rawEventStep e₁.val e₂.val := by
  constructor
  · rintro ⟨c, ⟨p, hp⟩, hc2⟩
    exact ⟨p, hp ▸ hc2⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨.post e₁.val p, isValidCond_of_mem_rawPre hp e₂.property⟩, ⟨p, rfl⟩, hp⟩

lemma unfold_le_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccLe unfoldPre unfoldPost e₁ e₂ ↔ rawEventLe e₁.val e₂.val := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact ih.tail ((unfold_step_iff b c).mp hbc)
  · intro h
    have hval : ∀ {x y : RawEvent N} (hxy : rawEventLe x y)
        (hy : IsValidEvent N m₀ y),
        OccLe unfoldPre unfoldPost ⟨x, isValidEvent_of_le hxy hy⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro hy
        exact Relation.ReflTransGen.refl
      | @tail b c hxb hbc ih =>
        intro hy
        have hb : IsValidEvent N m₀ b := isValidEvent_of_step hbc hy
        exact (ih hb).tail ((unfold_step_iff ⟨b, hb⟩ ⟨c, hy⟩).mpr hbc)
    exact hval h e₂.property

lemma unfold_conflict_iff {P T : Type u} {N : PetriNet P T} {m₀ : Marking P}
    (e₁ e₂ : ValidEvent N m₀) :
    OccConflict unfoldPre unfoldPost e₁ e₂ ↔ rawEventConflict e₁.val e₂.val := by
  constructor
  · rintro ⟨d₁, d₂, h1, h2, hne, c, hc1, hc2⟩
    exact ⟨d₁.val, d₂.val, (unfold_le_iff d₁ e₁).mp h1, (unfold_le_iff d₂ e₂).mp h2,
      fun heq => hne (Subtype.ext heq), c.val, hc1, hc2⟩
  · rintro ⟨d₁, d₂, h1, h2, hne, c, hc1, hc2⟩
    have hd1 : IsValidEvent N m₀ d₁ := isValidEvent_of_le h1 e₁.property
    have hd2 : IsValidEvent N m₀ d₂ := isValidEvent_of_le h2 e₂.property
    exact ⟨⟨d₁, hd1⟩, ⟨d₂, hd2⟩, (unfold_le_iff ⟨d₁, hd1⟩ e₁).mpr h1,
      (unfold_le_iff ⟨d₂, hd2⟩ e₂).mpr h2, fun heq => hne (congrArg Subtype.val heq),
      ⟨c, isValidCond_of_mem_rawPre hc1 hd1⟩, hc1, hc2⟩

/-- Canonical Engelfriet (1991) branching-process occurrence net of a finite-place Petri net. -/
def unfoldOccNet {P T : Type u} [Finite P] (N : PetriNet P T) (m₀ : Marking P) :
    OccurrenceNet (ValidCond N m₀) (ValidEvent N m₀) where
  preCond := unfoldPre
  postCond := unfoldPost
  no_backward_branching _ e₁ e₂ := by
    rintro ⟨p₁, h1⟩ ⟨p₂, h2⟩
    have heq : (RawCond.post e₁.val p₁ : RawCond N) = .post e₂.val p₂ := h1.symm.trans h2
    exact Subtype.ext (RawCond.post.inj heq).1
  acyclic e ht := by
    have hraw : ∀ {a b : ValidEvent N m₀},
        Relation.TransGen (OccCausalStep unfoldPre unfoldPost) a b →
        Relation.TransGen rawEventStep a.val b.val := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single ((unfold_step_iff a _).mp h)
      | @tail _ c _ hbc ih => exact ih.tail ((unfold_step_iff _ c).mp hbc)
    exact rawEventStep_acyclic e.val (hraw ht)
  finite_causes e := by
    have hsub : Subtype.val '' {d : ValidEvent N m₀ | OccLe unfoldPre unfoldPost d e} ⊆
      {x : RawEvent N | rawEventLe x e.val} := by
      rintro _ ⟨d, hd, rfl⟩
      exact (unfold_le_iff d e).mp hd
    exact ((rawEvent_finite_causes e.val).subset hsub).of_finite_image Subtype.val_injective.injOn
  no_self_conflict e hc :=
    rawEvent_no_self_conflict e.val e.property ((unfold_conflict_iff e e).mp hc)

/-- Canonical Engelfriet (1991) prime event structure unfolding of a finite-place Petri net. -/
def unfoldPES {P T : Type u} [Finite P] (N : PetriNet P T) (m₀ : Marking P) :
    PrimeEventStructure (ValidEvent N m₀) :=
  occNetToPES (unfoldOccNet N m₀)

/-- Conditions produced before or by events in a finite configuration `C`. -/
def producedConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  {c | (∃ p, c.val = .init p ∧ m₀ p = 1) ∨
       (∃ e ∈ C.val, ∃ p, c.val = .post e.val p ∧ N.post (rawEventTrans e.val) p = 1)}

/-- Conditions consumed by events in a finite configuration `C`. -/
def consumedConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  {c | ∃ e ∈ C.val, c.val ∈ rawPre e.val}

/-- The cut (set of currently live tokens/conditions) of a finite configuration `C`. -/
def cutConds {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Set (ValidCond N m₀) :=
  producedConds C \ consumedConds C

/-- Every cut of a finite configuration in the unfolding of a finite-place net is finite. -/
theorem cutConds_finite {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : (cutConds C).Finite := by
  have hinit : {c : ValidCond N m₀ | ∃ p, c.val = .init p ∧ m₀ p = 1}.Finite :=
    Set.Finite.of_finite_image (f := fun c => rawCondPlace c.val)
      (Set.toFinite _) (fun c₁ h₁ c₂ h₂ heq => by
        rcases h₁ with ⟨p₁, hp₁, _⟩
        rcases h₂ with ⟨p₂, hp₂, _⟩
        apply Subtype.ext
        dsimp only at heq
        rw [hp₁, hp₂] at heq ⊢
        exact congrArg RawCond.init heq)
  have hpost : ∀ e ∈ C.val,
      {c : ValidCond N m₀ |
        ∃ p, c.val = .post e.val p ∧ N.post (rawEventTrans e.val) p = 1}.Finite :=
    fun e _ =>
      Set.Finite.of_finite_image (f := fun c => rawCondPlace c.val)
        (Set.toFinite _) (fun c₁ h₁ c₂ h₂ heq => by
          rcases h₁ with ⟨p₁, hp₁, _⟩
          rcases h₂ with ⟨p₂, hp₂, _⟩
          apply Subtype.ext
          dsimp only at heq
          rw [hp₁, hp₂] at heq ⊢
          exact congrArg (RawCond.post e.val) heq)
  refine (hinit.union (C.property.2.biUnion hpost)).subset fun c hc => ?_
  rcases hc.1 with h1 | ⟨e, he, p, hp, hpost1⟩
  · exact Or.inl h1
  · exact Or.inr (Set.mem_biUnion he ⟨p, hp, hpost1⟩)

/-- Marking represented by the cut `cutConds C` of a finite configuration `C`. -/
noncomputable def cutMarking {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) : Marking P :=
  fun p => (cutConds C ∩ {c | rawCondPlace c.val = p}).ncard

private lemma rawPre_validCond_mem_produced {P T : Type u} [Finite P]
    {N : PetriNet P T} {m₀ : Marking P} {C : FinConfig (unfoldPES N m₀)}
    {e : ValidEvent N m₀} (hpred : ∀ d, (unfoldPES N m₀).le d e → d ≠ e → d ∈ C.val)
    {c : ValidCond N m₀} (hc : c.val ∈ rawPre e.val) :
    c ∈ producedConds C := by
  cases hv : c.val with
  | init p =>
    have hcv := c.property
    rw [hv] at hcv
    cases hcv with
    | init _ hm => exact Or.inl ⟨p, hv, hm⟩
  | post e' p =>
    have hcv := c.property
    rw [hv] at hcv
    cases hcv with
    | post _ _ he' hp =>
      have hst : rawEventStep e' e.val := ⟨p, hv ▸ hc⟩
      have hne : (⟨e', he'⟩ : ValidEvent N m₀) ≠ e := fun heq =>
        rawEventStep_acyclic e.val (Relation.TransGen.single (congrArg Subtype.val heq ▸ hst))
      have hle : (unfoldPES N m₀).le ⟨e', he'⟩ e :=
        (unfold_le_iff ⟨e', he'⟩ e).mpr (Relation.ReflTransGen.single hst)
      exact Or.inr ⟨⟨e', he'⟩, hpred ⟨e', he'⟩ hle hne, p, hv, hp⟩

private lemma cutConds_pairwise_rawCo {P T : Type u} [Finite P]
    {N : PetriNet P T} {m₀ : Marking P} {C : FinConfig (unfoldPES N m₀)}
    {c₁ c₂ : ValidCond N m₀} (h1 : c₁ ∈ cutConds C) (h2 : c₂ ∈ cutConds C) (hne : c₁ ≠ c₂) :
    rawCo c₁.val c₂.val := by
  have hnot_le : ∀ {a b : ValidCond N m₀},
      a ∈ cutConds C → b ∈ cutConds C → a ≠ b → ¬ rawCondLe a.val b.val := by
    intro a b ha hb hab hle
    rcases hle with heq | ⟨e₂, p₂, hbpost, e', he'le, hae'⟩
    · exact hab (Subtype.ext heq)
    · rcases hb.1 with ⟨_, hbi, _⟩ | ⟨e₂', he₂'C, p₂', hbpost', _⟩
      · rw [hbpost] at hbi; cases hbi
      · rw [hbpost] at hbpost'; cases hbpost'
        have he'v : IsValidEvent N m₀ e' := isValidEvent_of_le he'le e₂'.property
        have he'le' : (unfoldPES N m₀).le ⟨e', he'v⟩ e₂' :=
          (unfold_le_iff ⟨e', he'v⟩ e₂').mpr he'le
        exact ha.2 ⟨⟨e', he'v⟩, C.property.1.1 e₂' he₂'C ⟨e', he'v⟩ he'le', hae'⟩
  refine ⟨hnot_le h1 h2 hne, hnot_le h2 h1 hne.symm, ?_⟩
  rintro ⟨e₁, p₁, e₂, p₂, h1p, h2p, hconf⟩
  rcases h1.1 with ⟨_, h1i, _⟩ | ⟨e₁', he₁'C, _, h1p', _⟩
  · rw [h1p] at h1i; cases h1i
  · rcases h2.1 with ⟨_, h2i, _⟩ | ⟨e₂', he₂'C, _, h2p', _⟩
    · rw [h2p] at h2i; cases h2i
    · rw [h1p] at h1p'; cases h1p'
      rw [h2p] at h2p'; cases h2p'
      exact C.property.1.2 e₁' he₁'C e₂' he₂'C ((unfold_conflict_iff e₁' e₂').mpr hconf)

private lemma rawPre_card_eq {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hord : IsOrdinary N) (e : ValidEvent N m₀) (p : P) :
    ({c : ValidCond N m₀ | c.val ∈ rawPre e.val} ∩ {c | rawCondPlace c.val = p}).ncard =
      N.pre (rawEventTrans e.val) p := by
  cases hev : e.val with
  | mk t preMap =>
    have hval := e.property
    rw [hev] at hval
    cases hval with
    | mk _ _ hvalid hplace _ =>
      have hle : N.pre t p ≤ 1 := (hord t p).1
      change ({c : ValidCond N m₀ | c.val ∈ rawPre (.mk t preMap)} ∩
        {c | rawCondPlace c.val = p}).ncard = N.pre t p
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · rw [h0]
        have hempty : ({c : ValidCond N m₀ | c.val ∈ rawPre (.mk t preMap)} ∩
            {c | rawCondPlace c.val = p}) = ∅ := by
          ext c
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨q, hq⟩, hcpl⟩
          have hpq : q.val = p := (hplace q).symm.trans (by rw [hq]; exact hcpl)
          have hqp : N.pre t p = 1 := hpq ▸ q.property
          omega
        rw [hempty, Set.ncard_empty]
      · rw [h1]
        let c₀ : ValidCond N m₀ := ⟨preMap ⟨p, h1⟩, hvalid ⟨p, h1⟩⟩
        have hsing : ({c : ValidCond N m₀ | c.val ∈ rawPre (.mk t preMap)} ∩
            {c | rawCondPlace c.val = p}) = {c₀} := by
          ext c
          constructor
          · rintro ⟨⟨q, hq⟩, hcpl⟩
            have hpq : q = ⟨p, h1⟩ := Subtype.ext ((hplace q).symm.trans (by rw [hq]; exact hcpl))
            exact Subtype.ext (by rw [← hq, hpq])
          · rintro rfl
            exact ⟨⟨⟨p, h1⟩, rfl⟩, hplace ⟨p, h1⟩⟩
        rw [hsing, Set.ncard_singleton]

private lemma rawPost_card_eq {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hord : IsOrdinary N) (e : ValidEvent N m₀) (p : P) :
    ({c : ValidCond N m₀ | ∃ q, c.val = .post e.val q ∧ N.post (rawEventTrans e.val) q = 1} ∩
      {c | rawCondPlace c.val = p}).ncard = N.post (rawEventTrans e.val) p := by
  have hle : N.post (rawEventTrans e.val) p ≤ 1 := (hord (rawEventTrans e.val) p).2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0]
    have hempty : ({c : ValidCond N m₀ |
        ∃ q, c.val = .post e.val q ∧ N.post (rawEventTrans e.val) q = 1} ∩
        {c | rawCondPlace c.val = p}) = ∅ := by
      ext c
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨q, hq, hq1⟩, hcpl⟩
      have hqp : q = p := by rw [hq] at hcpl; exact hcpl
      rw [hqp] at hq1; omega
    rw [hempty, Set.ncard_empty]
  · rw [h1]
    let c₀ : ValidCond N m₀ := ⟨.post e.val p, IsValidCond.post e.val p e.property h1⟩
    have hsing : ({c : ValidCond N m₀ |
        ∃ q, c.val = .post e.val q ∧ N.post (rawEventTrans e.val) q = 1} ∩
        {c | rawCondPlace c.val = p}) = {c₀} := by
      ext c
      constructor
      · rintro ⟨⟨q, hq, _⟩, hcpl⟩
        change rawCondPlace c.val = p at hcpl
        have hqp : q = p := by rw [hq] at hcpl; exact hcpl
        exact Subtype.ext (by rw [hq, hqp])
      · rintro rfl
        exact ⟨⟨p, rfl, h1⟩, rfl⟩
    rw [hsing, Set.ncard_singleton]

/-- Single-step simulation soundness: every event step in `unfoldPES` corresponds to an enabled
transition firing on `cutMarking`. -/
theorem unfold_soundness_step {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) {C C' : FinConfig (unfoldPES N m₀)} {e : ValidEvent N m₀}
    (hstep : ConfigStep (unfoldPES N m₀) C C' e) :
    N.Enabled (cutMarking C) (rawEventTrans e.val) ∧
    cutMarking C' = fire N (cutMarking C) (rawEventTrans e.val) := by
  have hen := (configStep_iff_enabled (unfoldPES N m₀) C e).mp ⟨C', hstep⟩
  let preSet : Set (ValidCond N m₀) := {c | c.val ∈ rawPre e.val}
  let postSet : Set (ValidCond N m₀) :=
    {c | ∃ q, c.val = .post e.val q ∧ N.post (rawEventTrans e.val) q = 1}
  have hpre_sub : preSet ⊆ cutConds C := by
    intro c hc
    refine ⟨rawPre_validCond_mem_produced hen.2.1 hc, ?_⟩
    rintro ⟨d, hdC, hcd⟩
    have hne : d ≠ e := fun heq => hen.1 (heq ▸ hdC)
    exact hen.2.2 d hdC ((unfold_conflict_iff d e).mpr
      ⟨d.val, e.val, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
        fun heq => hne (Subtype.ext heq), c.val, hcd, hc⟩)
  have hpost_disj_cut : Disjoint postSet (cutConds C) :=
    Set.disjoint_left.mpr fun c hcpost hccut => by
      rcases hcpost with ⟨q, hq, _⟩
      rcases hccut.1 with ⟨_, hci, _⟩ | ⟨d, hdC, _, hcd, _⟩
      · rw [hq] at hci; cases hci
      · rw [hq] at hcd
        have hde : d = e := Subtype.ext (RawCond.post.inj hcd).1.symm
        exact hen.1 (hde ▸ hdC)
  have hpost_disj_cons : Disjoint postSet (consumedConds C) :=
    Set.disjoint_left.mpr fun c hcpost hccons => by
      rcases hcpost with ⟨q, hq, _⟩
      rcases hccons with ⟨d, hdC, hcd⟩
      have hst : rawEventStep e.val d.val := ⟨q, hq ▸ hcd⟩
      exact hen.1 (C.property.1.1 d hdC e
        ((unfold_le_iff e d).mpr (Relation.ReflTransGen.single hst)))
  have hcut_eq : cutConds C' = (cutConds C \ preSet) ∪ postSet := by
    ext c
    simp only [cutConds, producedConds, consumedConds, Set.mem_sdiff, Set.mem_union,
      Set.mem_ofPred_eq, hstep.2, Set.mem_insert_iff]
    constructor
    · rintro ⟨hinit | ⟨d, rfl | hdC, q, hq, hq1⟩, hnotcons⟩
      · left
        exact ⟨⟨Or.inl hinit, fun ⟨d, hdC, hcd⟩ => hnotcons ⟨d, Or.inr hdC, hcd⟩⟩,
          fun hcpre => hnotcons ⟨e, Or.inl rfl, hcpre⟩⟩
      · exact Or.inr ⟨q, hq, hq1⟩
      · left
        exact ⟨⟨Or.inr ⟨d, hdC, q, hq, hq1⟩,
          fun ⟨x, hxC, hcx⟩ => hnotcons ⟨x, Or.inr hxC, hcx⟩⟩,
          fun hcpre => hnotcons ⟨e, Or.inl rfl, hcpre⟩⟩
    · rintro (⟨⟨hprod, hnotcons⟩, hnotpre⟩ | hcpost)
      · refine ⟨?_, ?_⟩
        · rcases hprod with hinit | ⟨d, hdC, q, hq, hq1⟩
          · exact Or.inl hinit
          · exact Or.inr ⟨d, Or.inr hdC, q, hq, hq1⟩
        · rintro ⟨d, rfl | hdC, hcd⟩
          · exact hnotpre hcd
          · exact hnotcons ⟨d, hdC, hcd⟩
      · refine ⟨?_, ?_⟩
        · rcases hcpost with ⟨q, hq, hq1⟩
          exact Or.inr ⟨e, Or.inl rfl, q, hq, hq1⟩
        · rintro ⟨d, hde | hdC, hcd⟩
          · subst hde
            rcases hcpost with ⟨q, hq, _⟩
            exact rawEventStep_acyclic d.val (Relation.TransGen.single ⟨q, hq ▸ hcd⟩)
          · exact Set.disjoint_left.mp hpost_disj_cons hcpost ⟨d, hdC, hcd⟩
  have hfib_card : ∀ p : P, cutMarking C' p =
      cutMarking C p - N.pre (rawEventTrans e.val) p + N.post (rawEventTrans e.val) p := by
    intro p
    let fib : Set (ValidCond N m₀) := {c | rawCondPlace c.val = p}
    have hEq : cutConds C' ∩ fib = ((cutConds C ∩ fib) \ (preSet ∩ fib)) ∪ (postSet ∩ fib) := by
      rw [hcut_eq]
      ext c
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint ((cutConds C ∩ fib) \ (preSet ∩ fib)) (postSet ∩ fib) :=
      Set.disjoint_left.mpr fun c hc1 hc2 =>
        Set.disjoint_left.mp hpost_disj_cut hc2.1 hc1.1.1
    have hfinC : (cutConds C ∩ fib).Finite := (cutConds_finite C).subset Set.inter_subset_left
    have hfinPost : (postSet ∩ fib).Finite :=
      (cutConds_finite C').subset fun c hc => by
        rw [hcut_eq]; exact Or.inr hc.1
    dsimp only [cutMarking]
    have hpre_sub' := Set.inter_subset_inter_left fib hpre_sub
    rw [hEq, Set.ncard_union_eq hdisj (hfinC.subset Set.sdiff_subset) hfinPost,
      Set.ncard_sdiff hpre_sub' (hfinC.subset hpre_sub'),
      rawPre_card_eq hsafe.1 e p, rawPost_card_eq hsafe.1 e p]
  refine ⟨fun p => ?_, funext hfib_card⟩
  have hsub : preSet ∩ {c | rawCondPlace c.val = p} ⊆ cutConds C ∩ {c | rawCondPlace c.val = p} :=
    Set.inter_subset_inter_left _ hpre_sub
  have hfin : (cutConds C ∩ {c | rawCondPlace c.val = p}).Finite :=
    (cutConds_finite C).subset Set.inter_subset_left
  rw [← rawPre_card_eq hsafe.1 e p]
  exact Set.ncard_le_ncard hsub hfin

private lemma cutMarking_empty {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) :
    cutMarking (⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩ :
      FinConfig (unfoldPES N m₀)) = m₀ := by
  funext p
  have hle : m₀ p ≤ 1 := hsafe.2 m₀ (Reachable.refl m₀) p
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0]
    have hempty : cutConds
        (⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩ :
          FinConfig (unfoldPES N m₀)) ∩ {c | rawCondPlace c.val = p} = ∅ := by
      ext c
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨q, hq, hmq⟩ | ⟨_, h, _⟩, _⟩, hcpl⟩
      · change rawCondPlace c.val = p at hcpl
        have hqp : q = p := by rw [hq] at hcpl; exact hcpl
        rw [hqp] at hmq; omega
      · exact h
    simp [cutMarking, hempty]
  · rw [h1]
    let c₀ : ValidCond N m₀ := ⟨.init p, IsValidCond.init p h1⟩
    have hsing : cutConds
        (⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩ :
          FinConfig (unfoldPES N m₀)) ∩ {c | rawCondPlace c.val = p} = {c₀} := by
      ext c
      constructor
      · rintro ⟨⟨⟨q, hq, _⟩ | ⟨_, h, _⟩, _⟩, hcpl⟩
        · change rawCondPlace c.val = p at hcpl
          have hqp : q = p := by rw [hq] at hcpl; exact hcpl
          exact Subtype.ext (by rw [hq, hqp])
        · exact h.elim
      · rintro rfl
        exact ⟨⟨Or.inl ⟨p, rfl, h1⟩, fun ⟨_, h, _⟩ => h⟩, rfl⟩
    simp [cutMarking, hsing]

private lemma finConfig_exists_max {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (C : FinConfig (unfoldPES N m₀)) (hne : C.val.Nonempty) :
    ∃ e ∈ C.val, ∀ d ∈ C.val, (unfoldPES N m₀).le e d → d = e := by
  classical
  have hfs_ne : C.property.2.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, C.property.2.mem_toFinset.mpr hx⟩
  have hfin : ∀ (s : Finset (ValidEvent N m₀)), s.Nonempty →
      ∃ m ∈ s, ∀ x ∈ s, (unfoldPES N m₀).le m x → x = m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a t _ ih =>
      intro _
      by_cases ht : t.Nonempty
      · obtain ⟨m, hm, hmax⟩ := ih ht
        by_cases hle : (unfoldPES N m₀).le m a
        · refine ⟨a, Finset.mem_insert_self a t, fun x hx hax => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · rfl
          · have hmx : (unfoldPES N m₀).le m x := (unfoldPES N m₀).le_trans m a x hle hax
            have hxm : x = m := hmax x hxt hmx
            rw [hxm] at hax ⊢
            exact (unfoldPES N m₀).le_antisymm m a hle hax
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hmx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact absurd hmx hle
          · exact hmax x hxt hmx
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        refine ⟨a, by simp, fun x hx _ => ?_⟩
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        exact hx
  obtain ⟨e, he_mem, hmax⟩ := hfin C.property.2.toFinset hfs_ne
  exact ⟨e, C.property.2.mem_toFinset.mp he_mem, fun d hdC hed =>
    hmax d (C.property.2.mem_toFinset.mpr hdC) hed⟩

/-- Reachability simulation soundness: the marking of every finite configuration cut in
`unfoldPES` is reachable from `m₀` (and hence 1-bounded under `IsOneSafe`). -/
theorem unfold_soundness_reachable {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) (C : FinConfig (unfoldPES N m₀)) :
    Reachable N m₀ (cutMarking C) := by
  suffices h : ∀ n : ℕ, ∀ D : FinConfig (unfoldPES N m₀), D.val.ncard = n →
      Reachable N m₀ (cutMarking D) from h C.val.ncard C rfl
  intro n
  induction n with
  | zero =>
    intro D hcard
    have hempty : D.val = ∅ := (Set.ncard_eq_zero D.property.2).mp hcard
    have hDeq : D = ⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩ :=
      Subtype.ext hempty
    rw [hDeq, cutMarking_empty hsafe]
    exact Reachable.refl m₀
  | succ k ih =>
    intro D hcard
    have hne : D.val.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, heD, hmax⟩ := finConfig_exists_max D hne
    let D₀ : FinConfig (unfoldPES N m₀) :=
      ⟨D.val \ {e},
        ⟨fun x hx y hyx =>
          ⟨D.property.1.1 x hx.1 y hyx, fun heq => hx.2 (hmax x hx.1 (heq ▸ hyx))⟩,
         fun x hx y hy => D.property.1.2 x hx.1 y hy.1⟩,
        D.property.2.subset Set.sdiff_subset⟩
    have hD₀_card : D₀.val.ncard = k := by
      have h := Set.ncard_sdiff_singleton_of_mem heD
      change (D.val \ {e}).ncard = k
      omega
    have hstep : ConfigStep (unfoldPES N m₀) D₀ D e := by
      refine ⟨fun h => h.2 rfl, ?_⟩
      ext x
      simp only [D₀, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hx; by_cases hxe : x = e <;> simp [hx, hxe]
      · rintro (rfl | ⟨hx, _⟩) <;> assumption
    obtain ⟨hen, hcut⟩ := unfold_soundness_step hsafe hstep
    rw [hcut]
    exact Reachable.step (rawEventTrans e.val) (ih D₀ hD₀_card) hen

/-- Unconditional marking completeness: for every 1-safe finite-place Petri net `(N, m₀)`, every
marking reachable from `m₀` is realized as `cutMarking C` for some finite configuration `C` of
`unfoldPES N m₀`. -/
theorem unfold_completeness_reachable {P T : Type u} [Finite P] {N : PetriNet P T} {m₀ : Marking P}
    (hsafe : IsOneSafe N m₀) {m : Marking P} (hr : Reachable N m₀ m) :
    ∃ C : FinConfig (unfoldPES N m₀), cutMarking C = m := by
  induction hr with
  | refl =>
    exact ⟨⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.finite_empty⟩, cutMarking_empty hsafe⟩
  | @step m₂ t hr₂ hen ih =>
    obtain ⟨C, hCm⟩ := ih
    by_cases hex : ∃ p : P, N.pre t p = 1
    · rcases hex with ⟨p₀, hp₀⟩
      have hnonempty : ∀ p : {p : P // N.pre t p = 1},
          (cutConds C ∩ {c | rawCondPlace c.val = p.val}).Nonempty := fun p => by
        have hpos : 0 < (cutConds C ∩ {c | rawCondPlace c.val = p.val}).ncard := by
          have := hen p.val
          rw [← hCm] at this
          dsimp only [cutMarking] at this
          have := p.property
          omega
        exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      let preCond : {p : P // N.pre t p = 1} → ValidCond N m₀ :=
        fun p => Classical.choose (hnonempty p)
      have hpre_mem : ∀ p, preCond p ∈ cutConds C := fun p =>
        (Classical.choose_spec (hnonempty p)).1
      have hpre_place : ∀ p, rawCondPlace (preCond p).val = p.val := fun p =>
        (Classical.choose_spec (hnonempty p)).2
      let eRaw : RawEvent N := .mk t (fun p => (preCond p).val)
      have heValid : IsValidEvent N m₀ eRaw :=
        IsValidEvent.mk t (fun p => (preCond p).val)
          (fun p => (preCond p).property)
          hpre_place
          (fun p₁ p₂ hne => cutConds_pairwise_rawCo (hpre_mem p₁) (hpre_mem p₂)
            (fun heq => hne (Subtype.ext
              ((hpre_place p₁).symm.trans ((congrArg (fun c => rawCondPlace c.val) heq).trans
                (hpre_place p₂))))))
      let e : ValidEvent N m₀ := ⟨eRaw, heValid⟩
      have he_not_mem : e ∉ C.val := fun heC =>
        (hpre_mem ⟨p₀, hp₀⟩).2 ⟨e, heC, ⟨⟨p₀, hp₀⟩, rfl⟩⟩
      have hpred_in : ∀ d : ValidEvent N m₀, (unfoldPES N m₀).le d e → d ≠ e → d ∈ C.val := by
        intro d hde hne
        have hraw : rawEventLe d.val e.val := (unfold_le_iff d e).mp hde
        rcases Relation.ReflTransGen.cases_tail hraw with heq | ⟨y, hdy, hs⟩
        · exact absurd (Subtype.ext heq.symm) hne
        · rcases hs with ⟨q, p, hp⟩
          dsimp only at hp
          have hc_cut : preCond p ∈ cutConds C := hpre_mem p
          rcases hc_cut.1 with ⟨_, hci, _⟩ | ⟨y', hy'C, _, hy'p, _⟩
          · rw [hp] at hci; cases hci
          · rw [hp] at hy'p
            have hy_eq : y = y'.val := (RawCond.post.inj hy'p).1
            rw [hy_eq] at hdy
            exact C.property.1.1 y' hy'C d ((unfold_le_iff d y').mpr hdy)
      have hnc : ∀ c ∈ C.val, ¬ (unfoldPES N m₀).conflict c e := by
        intro c hcC hconf
        rcases (unfold_conflict_iff c e).mp hconf with ⟨d₁, d₂, h1c, h2e, hne, b, hb1, hb2⟩
        have hd₁v : IsValidEvent N m₀ d₁ := isValidEvent_of_le h1c c.property
        have hd₂v : IsValidEvent N m₀ d₂ := isValidEvent_of_le h2e e.property
        have hd₁C : ⟨d₁, hd₁v⟩ ∈ C.val :=
          C.property.1.1 c hcC ⟨d₁, hd₁v⟩ ((unfold_le_iff ⟨d₁, hd₁v⟩ c).mpr h1c)
        by_cases h2eq : (⟨d₂, hd₂v⟩ : ValidEvent N m₀) = e
        · have heq2 : d₂ = eRaw := congrArg Subtype.val h2eq
          rw [heq2] at hb2
          rcases hb2 with ⟨p, hp⟩
          dsimp only at hp
          exact (hpre_mem p).2 ⟨⟨d₁, hd₁v⟩, hd₁C, by rw [hp]; exact hb1⟩
        · have hd₂C : ⟨d₂, hd₂v⟩ ∈ C.val :=
            hpred_in ⟨d₂, hd₂v⟩ ((unfold_le_iff ⟨d₂, hd₂v⟩ e).mpr h2e) h2eq
          exact C.property.1.2 ⟨d₁, hd₁v⟩ hd₁C ⟨d₂, hd₂v⟩ hd₂C
            ((unfold_conflict_iff ⟨d₁, hd₁v⟩ ⟨d₂, hd₂v⟩).mpr
              ⟨d₁, d₂, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hne, b, hb1, hb2⟩)
      obtain ⟨C', hstep⟩ := (configStep_iff_enabled (unfoldPES N m₀) C e).mpr
        ⟨he_not_mem, hpred_in, hnc⟩
      obtain ⟨_, hcut⟩ := unfold_soundness_step hsafe hstep
      exact ⟨C', hcut.trans (by rw [hCm]; rfl)⟩
    · have hpre0 : ∀ p : P, N.pre t p = 0 := fun p => by
        have hle := (hsafe.1 t p).1
        have hne : N.pre t p ≠ 1 := fun h1 => hex ⟨p, h1⟩
        omega
      have hen_next : N.Enabled (fire N m₂ t) t := fun p => by rw [hpre0 p]; exact Nat.zero_le _
      have hr_double : Reachable N m₀ (fire N (fire N m₂ t) t) :=
        Reachable.step t (Reachable.step t hr₂ hen) hen_next
      have hpost0 : ∀ p : P, N.post t p = 0 := fun p => by
        have hbd := hsafe.2 (fire N (fire N m₂ t) t) hr_double p
        simp only [fire, hpre0 p, Nat.sub_zero] at hbd
        omega
      have hfire_eq : fire N m₂ t = m₂ := funext fun p => by
        simp only [fire, hpre0 p, hpost0 p, Nat.sub_zero, Nat.add_zero]
      exact ⟨C, hCm.trans hfire_eq.symm⟩

/-!
## Layer 3: Concrete Instantiations and End-to-End `E3 → E2 → E6` Chain
-/

/-- Two-token initial marking `e₀ + e₂` on `Fin 5` for `fivePhaseNet`. -/
def fivePhaseTwoTokenInit : Marking (Fin 5) :=
  fun p => if p = 0 ∨ p = 2 then 1 else 0

private def fivePhaseCycleMarking (k : Fin 5) : Marking (Fin 5) :=
  fun p => if p = -k ∨ p = -k + 2 then 1 else 0

private lemma fivePhaseCycleMarking_zero :
    fivePhaseCycleMarking 0 = fivePhaseTwoTokenInit := by
  funext p; fin_cases p <;> decide

private lemma fivePhaseCycleMarking_closed (k t : Fin 5)
    (hen : fivePhaseNet.Enabled (fivePhaseCycleMarking k) t) :
    t = -k ∧ fire fivePhaseNet (fivePhaseCycleMarking k) t = fivePhaseCycleMarking (k + 1) := by
  have ht_eq : t = -k := by
    have h0 := hen t
    have h2 := hen (t + 2)
    clear hen
    revert k t h0 h2
    decide
  refine ⟨ht_eq, funext fun p => ?_⟩
  subst ht_eq
  clear hen
  revert k p
  decide

private lemma fivePhaseCycleMarking_reachable_le_one (m : Marking (Fin 5))
    (hr : Reachable fivePhaseNet fivePhaseTwoTokenInit m) :
    ∃ k : Fin 5, m = fivePhaseCycleMarking k := by
  induction hr with
  | refl => exact ⟨0, fivePhaseCycleMarking_zero.symm⟩
  | step t _ hen ih =>
    rcases ih with ⟨k, rfl⟩
    exact ⟨k + 1, (fivePhaseCycleMarking_closed k t hen).2⟩

/-- `fivePhaseNet` from `fivePhaseTwoTokenInit` is 1-safe. -/
theorem fivePhaseNet_twoToken_oneSafe : IsOneSafe fivePhaseNet fivePhaseTwoTokenInit := by
  refine ⟨fun t p => by revert t p; decide, fun m hr p => ?_⟩
  rcases fivePhaseCycleMarking_reachable_le_one m hr with ⟨k, rfl⟩
  clear hr
  revert k p
  decide

/-- `fivePhaseNet` from `fivePhaseTwoTokenInit` is L4 live. -/
theorem fivePhaseNet_twoToken_live : Live fivePhaseNet fivePhaseTwoTokenInit := by
  rw [fivePhaseNet_live_iff]
  refine ⟨0, fun p => ?_⟩
  revert p; decide

private lemma fivePhaseNet_pre_eq_one_iff (t p : Fin 5) :
    fivePhaseNet.pre t p = 1 ↔ p = t ∨ p = t + 2 := by
  revert t p; decide

private lemma fivePhaseNet_post_eq_one_iff (t p : Fin 5) :
    fivePhaseNet.post t p = 1 ↔ p = t + 1 ∨ p = t + 4 := by
  revert t p; decide

private lemma fivePhase_rawCo_same_post {e : RawEvent fivePhaseNet}
    (he : IsValidEvent fivePhaseNet fivePhaseTwoTokenInit e)
    {p₁ p₂ : Fin 5} (hne : p₁ ≠ p₂) :
    rawCo (RawCond.post e p₁) (RawCond.post e p₂) := by
  have hnot_le : ∀ {a b : Fin 5}, a ≠ b →
      ¬ rawCondLe (RawCond.post e a) (RawCond.post e b) := by
    intro a b hab hle
    rcases hle with heq | ⟨_, _, hb, e', he'le, hae'⟩
    · exact hab (RawCond.post.inj heq).2
    · have he2 := (RawCond.post.inj hb).1
      rw [← he2] at he'le
      have hst : rawEventStep e e' := ⟨a, hae'⟩
      exact rawEventStep_acyclic e (Relation.TransGen.head' hst he'le)
  refine ⟨hnot_le hne, hnot_le hne.symm, ?_⟩
  rintro ⟨_, _, _, _, h1, h2, hconf⟩
  cases h1; cases h2
  exact rawEvent_no_self_conflict e he hconf

private def fivePhaseChainEvent :
    (n : ℕ) → {e : ValidEvent fivePhaseNet fivePhaseTwoTokenInit //
      rawEventTrans e.val = -(Fin.ofNat 5 n)}
  | 0 =>
    let preMap : {p : Fin 5 // fivePhaseNet.pre 0 p = 1} → RawCond fivePhaseNet :=
      fun p => .init p.val
    have hv : IsValidEvent fivePhaseNet fivePhaseTwoTokenInit (.mk 0 preMap) :=
      IsValidEvent.mk 0 preMap
        (fun p => IsValidCond.init p.val (by
          have hp := (fivePhaseNet_pre_eq_one_iff 0 p.val).mp p.property
          rcases hp with h | h <;> simp [fivePhaseTwoTokenInit, h]))
        (fun _ => rfl)
        (fun p₁ p₂ hne => by
          refine ⟨?_, ?_, ?_⟩
          · rintro (heq | ⟨_, _, hpost, _⟩)
            · exact hne (Subtype.ext (RawCond.init.inj heq))
            · cases hpost
          · rintro (heq | ⟨_, _, hpost, _⟩)
            · exact hne (Subtype.ext (RawCond.init.inj heq.symm))
            · cases hpost
          · rintro ⟨_, _, _, _, h1, _, _⟩
            cases h1)
    ⟨⟨.mk 0 preMap, hv⟩, rfl⟩
  | k + 1 =>
    let prev := fivePhaseChainEvent k
    let t : Fin 5 := -(Fin.ofNat 5 (k + 1))
    let preMap : {p : Fin 5 // fivePhaseNet.pre t p = 1} → RawCond fivePhaseNet :=
      fun p => .post prev.val.val p.val
    have hpost_ok : ∀ p : {p : Fin 5 // fivePhaseNet.pre t p = 1},
        fivePhaseNet.post (rawEventTrans prev.val.val) p.val = 1 := fun p => by
      rw [prev.property, fivePhaseNet_post_eq_one_iff]
      have hp := (fivePhaseNet_pre_eq_one_iff t p.val).mp p.property
      have ht : t = -(Fin.ofNat 5 k) + 4 := by
        have hsucc : Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 := by
          apply Fin.ext
          change (k + 1) % 5 = (k % 5 + 1) % 5
          omega
        change -(Fin.ofNat 5 (k + 1)) = -(Fin.ofNat 5 k) + 4
        rw [hsucc]
        generalize Fin.ofNat 5 k = a
        revert a
        decide
      have hp' : p.val = -(Fin.ofNat 5 k) + 4 ∨ p.val = -(Fin.ofNat 5 k) + 4 + 2 := by
        simpa only [ht] using hp
      have haux : ∀ (a b : Fin 5), (b = a + 4 ∨ b = a + 4 + 2) → (b = a + 1 ∨ b = a + 4) := by
        decide
      exact haux (-(Fin.ofNat 5 k)) p.val hp'
    have hv : IsValidEvent fivePhaseNet fivePhaseTwoTokenInit (.mk t preMap) :=
      IsValidEvent.mk t preMap
        (fun p => IsValidCond.post prev.val.val p.val prev.val.property (hpost_ok p))
        (fun _ => rfl)
        (fun p₁ p₂ hne =>
          fivePhase_rawCo_same_post prev.val.property (fun h => hne (Subtype.ext h)))
    ⟨⟨.mk t preMap, hv⟩, rfl⟩

/-- **Flagship `E3 → E2 → E6` Theorem**: `fivePhaseNet` started at `fivePhaseTwoTokenInit`
(`e₀ + e₂`) is both 1-safe and L4 live, admits an explicit infinite cyclic causal chain in
`unfoldPES` realizing the 5-step cyclic transition sequence `0, 4, 3, 2, 1, 0, ...`, and lifts
that chain exactly via `principalCause` and `winskelUnitIso.hom` into a strictly ascending
infinite chain of complete primes in `PrimeAlgDomCat` via `configFunctor`. -/
theorem fivePhaseNet_twoToken_oneSafe_and_live :
    IsOneSafe fivePhaseNet fivePhaseTwoTokenInit ∧
    Live fivePhaseNet fivePhaseTwoTokenInit ∧
    (∃ chain : ℕ → ValidEvent fivePhaseNet fivePhaseTwoTokenInit,
      (∀ n, rawEventTrans (chain n).val = -(Fin.ofNat 5 n)) ∧
      (∀ n, (unfoldPES fivePhaseNet fivePhaseTwoTokenInit).le (chain n) (chain (n + 1)) ∧
            chain n ≠ chain (n + 1)) ∧
      let X : PESCat.{0} :=
        ⟨ValidEvent fivePhaseNet fivePhaseTwoTokenInit,
          unfoldPES fivePhaseNet fivePhaseTwoTokenInit⟩
      let D : PrimeAlgDomCat.{0} := configFunctor.obj X
      ∃ domChain : ℕ → D.Carrier,
        (∀ n, D.dom.IsCompletePrime (domChain n)) ∧
        (∀ n, domChain n < domChain (n + 1)) ∧
        (∀ n, (domChain n).val = principalCause X.es (chain n)) ∧
        (∀ n, ∃ hp : D.dom.IsCompletePrime (domChain n),
          (winskelUnitIso.hom.app X).toFun (chain n) = some ⟨domChain n, hp⟩)) := by
  refine ⟨fivePhaseNet_twoToken_oneSafe, fivePhaseNet_twoToken_live, ?_⟩
  let es := unfoldPES fivePhaseNet fivePhaseTwoTokenInit
  let X : PESCat.{0} := ⟨ValidEvent fivePhaseNet fivePhaseTwoTokenInit, es⟩
  let chain : ℕ → ValidEvent fivePhaseNet fivePhaseTwoTokenInit :=
    fun n => (fivePhaseChainEvent n).val
  have hstep : ∀ n, rawEventStep (chain n).val (chain (n + 1)).val := by
    intro n
    let t : Fin 5 := -(Fin.ofNat 5 (n + 1))
    have hp : fivePhaseNet.pre t t = 1 := (fivePhaseNet_pre_eq_one_iff t t).mpr (Or.inl rfl)
    exact ⟨t, show RawCond.post _ t ∈ Set.range _ from ⟨⟨t, hp⟩, rfl⟩⟩
  have hchain_step : ∀ n, es.le (chain n) (chain (n + 1)) ∧ chain n ≠ chain (n + 1) := by
    intro n
    refine ⟨(unfold_le_iff _ _).mpr (Relation.ReflTransGen.single (hstep n)), fun heq => ?_⟩
    exact rawEventStep_acyclic _ (Relation.TransGen.single (congrArg Subtype.val heq ▸ hstep n))
  refine ⟨chain, fun n => (fivePhaseChainEvent n).property, hchain_step, ?_⟩
  dsimp only
  let domChain : ℕ → Config es := fun n =>
    ⟨principalCause es (chain n), principalCause_isConfig es (chain n)⟩
  have hprime : ∀ n, (configDomain es).IsCompletePrime (domChain n) :=
    fun n => (configDomain_isCompletePrime_iff es (domChain n)).mpr ⟨chain n, rfl⟩
  refine ⟨domChain, hprime, ?_, fun _ => rfl, fun n => ⟨hprime n, rfl⟩⟩
  intro n
  have hle : domChain n ≤ domChain (n + 1) :=
    fun d hd => es.le_trans d (chain n) (chain (n + 1)) hd (hchain_step n).1
  refine lt_of_le_of_ne hle fun heq => ?_
  have hback : es.le (chain (n + 1)) (chain n) := by
    have hmem : chain (n + 1) ∈ (domChain (n + 1)).val := es.le_refl (chain (n + 1))
    rw [← heq] at hmem
    exact hmem
  exact (hchain_step n).2 (es.le_antisymm (chain n) (chain (n + 1)) (hchain_step n).1 hback)

/-- Concurrent diamond Petri net on `Fin 4` places and `Fin 2` independent transitions. -/
def concurrentDiamondNet : PetriNet (Fin 4) (Fin 2) where
  pre t p := if (t = 0 ∧ p = 0) ∨ (t = 1 ∧ p = 1) then 1 else 0
  post t p := if (t = 0 ∧ p = 2) ∨ (t = 1 ∧ p = 3) then 1 else 0

/-- Initial marking `{0, 1}` for `concurrentDiamondNet`. -/
def concurrentDiamondInit : Marking (Fin 4) :=
  fun p => if p = 0 ∨ p = 1 then 1 else 0

/-- `concurrentDiamondNet` is 1-safe and exhibits genuine `Concurrent` events in `unfoldPES`. -/
theorem concurrentDiamondNet_unfold_concurrent :
    IsOneSafe concurrentDiamondNet concurrentDiamondInit ∧
    ∃ e₀ e₁ : ValidEvent concurrentDiamondNet concurrentDiamondInit,
      rawEventTrans e₀.val = 0 ∧ rawEventTrans e₁.val = 1 ∧
      Concurrent (unfoldPES concurrentDiamondNet concurrentDiamondInit) e₀ e₁ := by
  have hsafe : IsOneSafe concurrentDiamondNet concurrentDiamondInit := by
    refine ⟨fun t p => by revert t p; decide, ?_⟩
    have hinv : ∀ m, Reachable concurrentDiamondNet concurrentDiamondInit m →
        m 0 + m 2 = 1 ∧ m 1 + m 3 = 1 := by
      intro m hr
      induction hr with
      | refl => simp [concurrentDiamondInit]
      | step t _ hen ih =>
        have h0 := hen 0; have h1 := hen 1
        fin_cases t <;> simp [fire, concurrentDiamondNet] at h0 h1 ⊢ <;> omega
    intro m hr p
    have ⟨h02, h13⟩ := hinv m hr
    fin_cases p
    · change m 0 ≤ 1; omega
    · change m 1 ≤ 1; omega
    · change m 2 ≤ 1; omega
    · change m 3 ≤ 1; omega
  let e₀Raw : RawEvent concurrentDiamondNet := .mk 0 (fun _ => .init 0)
  let e₁Raw : RawEvent concurrentDiamondNet := .mk 1 (fun _ => .init 1)
  have hpre0 : ∀ q : Fin 4, concurrentDiamondNet.pre 0 q = 1 → q = 0 := by decide
  have hpre1 : ∀ q : Fin 4, concurrentDiamondNet.pre 1 q = 1 → q = 1 := by decide
  have he₀v : IsValidEvent concurrentDiamondNet concurrentDiamondInit e₀Raw :=
    IsValidEvent.mk 0 (fun _ => .init 0)
      (fun _ => IsValidCond.init 0 (by simp [concurrentDiamondInit]))
      (fun p => (hpre0 p.val p.property).symm)
      (fun p₁ p₂ hne => absurd (Subtype.ext ((hpre0 p₁.val p₁.property).trans
        (hpre0 p₂.val p₂.property).symm)) hne)
  have he₁v : IsValidEvent concurrentDiamondNet concurrentDiamondInit e₁Raw :=
    IsValidEvent.mk 1 (fun _ => .init 1)
      (fun _ => IsValidCond.init 1 (by simp [concurrentDiamondInit]))
      (fun p => (hpre1 p.val p.property).symm)
      (fun p₁ p₂ hne => absurd (Subtype.ext ((hpre1 p₁.val p₁.property).trans
        (hpre1 p₂.val p₂.property).symm)) hne)
  let e₀ : ValidEvent concurrentDiamondNet concurrentDiamondInit := ⟨e₀Raw, he₀v⟩
  let e₁ : ValidEvent concurrentDiamondNet concurrentDiamondInit := ⟨e₁Raw, he₁v⟩
  have hno_step_init : ∀ {t : Fin 2} {p : Fin 4} {d : RawEvent concurrentDiamondNet},
      ¬ rawEventStep d (.mk t (fun _ => .init p)) := by
    intro _ _ _ ⟨_, _, h⟩; cases h
  have hno_le : ∀ {x y : ValidEvent concurrentDiamondNet concurrentDiamondInit},
      x ≠ y → (∀ d, ¬ rawEventStep d y.val) →
      ¬ (unfoldPES concurrentDiamondNet concurrentDiamondInit).le x y := by
    intro x y hne hns hle
    rcases Relation.ReflTransGen.cases_tail ((unfold_le_iff x y).mp hle) with heq | ⟨d, _, hs⟩
    · exact hne (Subtype.ext heq.symm)
    · exact hns d hs
  have hne01 : e₀ ≠ e₁ := fun h => by
    have htr : rawEventTrans e₀.val = rawEventTrans e₁.val :=
      congrArg (fun e : ValidEvent _ _ => rawEventTrans e.val) h
    change (0 : Fin 2) = 1 at htr
    cases htr
  refine ⟨hsafe, e₀, e₁, rfl, rfl,
    hno_le hne01 (fun _ => hno_step_init),
    hno_le hne01.symm (fun _ => hno_step_init), ?_⟩
  intro hconf
  rcases (unfold_conflict_iff e₀ e₁).mp hconf with ⟨d₁, d₂, h1, h2, _, _, hc1, hc2⟩
  have hd1 : d₁ = e₀Raw := by
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨_, _, hs⟩
    · rfl
    · exact absurd hs hno_step_init
  have hd2 : d₂ = e₁Raw := by
    rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨_, _, hs⟩
    · rfl
    · exact absurd hs hno_step_init
  subst hd1; subst hd2
  rcases hc1 with ⟨_, h1c⟩
  rcases hc2 with ⟨_, h2c⟩
  rw [← h1c] at h2c
  cases h2c

/-- Choice conflict Petri net on `Fin 3` places and `Fin 2` competing transitions. -/
def choiceConflictNet : PetriNet (Fin 3) (Fin 2) where
  pre _ p := if p = 0 then 1 else 0
  post t p := if (t = 0 ∧ p = 1) ∨ (t = 1 ∧ p = 2) then 1 else 0

/-- Initial marking `{0}` for `choiceConflictNet`. -/
def choiceConflictInit : Marking (Fin 3) :=
  fun p => if p = 0 then 1 else 0

/-- `choiceConflictNet` is 1-safe and exhibits genuine `conflict` in `unfoldPES`. -/
theorem choiceConflictNet_unfold_conflict :
    IsOneSafe choiceConflictNet choiceConflictInit ∧
    ∃ e₀ e₁ : ValidEvent choiceConflictNet choiceConflictInit,
      rawEventTrans e₀.val = 0 ∧ rawEventTrans e₁.val = 1 ∧
      (unfoldPES choiceConflictNet choiceConflictInit).conflict e₀ e₁ := by
  have hsafe : IsOneSafe choiceConflictNet choiceConflictInit := by
    refine ⟨fun t p => by revert t p; decide, ?_⟩
    have hinv : ∀ m, Reachable choiceConflictNet choiceConflictInit m →
        m 0 + m 1 + m 2 = 1 := by
      intro m hr
      induction hr with
      | refl => simp [choiceConflictInit]
      | step t _ hen ih =>
        have h0 := hen 0
        fin_cases t <;> simp [fire, choiceConflictNet] at h0 ⊢ <;> omega
    intro m hr p
    have hsum := hinv m hr
    fin_cases p
    · change m 0 ≤ 1; omega
    · change m 1 ≤ 1; omega
    · change m 2 ≤ 1; omega
  let e₀Raw : RawEvent choiceConflictNet := .mk 0 (fun _ => .init 0)
  let e₁Raw : RawEvent choiceConflictNet := .mk 1 (fun _ => .init 0)
  have hpre : ∀ (t : Fin 2) (q : Fin 3), choiceConflictNet.pre t q = 1 → q = 0 := by decide
  have hmk : ∀ t : Fin 2,
      IsValidEvent choiceConflictNet choiceConflictInit (.mk t (fun _ => .init 0)) := fun t =>
    IsValidEvent.mk t (fun _ => .init 0)
      (fun _ => IsValidCond.init 0 (by simp [choiceConflictInit]))
      (fun p => (hpre t p.val p.property).symm)
      (fun p₁ p₂ hne => absurd (Subtype.ext ((hpre t p₁.val p₁.property).trans
        (hpre t p₂.val p₂.property).symm)) hne)
  let e₀ : ValidEvent choiceConflictNet choiceConflictInit := ⟨e₀Raw, hmk 0⟩
  let e₁ : ValidEvent choiceConflictNet choiceConflictInit := ⟨e₁Raw, hmk 1⟩
  have hne : e₀Raw ≠ e₁Raw := fun h => by
    have htr : (0 : Fin 2) = 1 := congrArg rawEventTrans h
    cases htr
  have hp0 : ∀ t : Fin 2, choiceConflictNet.pre t 0 = 1 := fun t => by simp [choiceConflictNet]
  refine ⟨hsafe, e₀, e₁, rfl, rfl, (unfold_conflict_iff e₀ e₁).mpr ?_⟩
  exact ⟨e₀Raw, e₁Raw, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hne, .init 0,
    ⟨⟨0, hp0 0⟩, rfl⟩, ⟨⟨0, hp0 1⟩, rfl⟩⟩

end Extensions

end Indra
