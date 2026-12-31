/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Mirror.ZFCMinusModel
public import Indra.Mirror.RiegerBernays
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Full Boffa Anti-Foundation Model (`BAFA`) and Four-Universe Separation Tetrad

This module constructs a model `(ZFSet.{u}, boffaMem.{u})` of Aczel's `ZFC⁻ = ZFC \ {Foundation}`
satisfying Boffa's full superuniversality anti-foundation axiom (`BAFA`) over `Type u`-small
extensional graphs via a transfinite back-and-forth construction of a bijection
`boffaEquiv : ZFSet.{u} ≃ ZFSet.{u}` with **zero large-cardinal assumptions**.

It also extends the `v0.1.0` three-universe separation triad to a **four-universe separation
tetrad** over the frozen `Indra.Mirror.ZFCMinusModel` interface:

1. `(ZFSet.{u}, (· ∈ ·))`: `ZFC⁻ + Foundation + ¬AFA + ¬BAFA + ¬HasPureTwoCycle`, zero Quine atoms.
2. `(Hyperset.{u} PEmpty, Hyperset.Mem)`: `ZFC⁻ + ¬Foundation + AFA + ¬BAFA + ¬HasPureTwoCycle`,
   unique Quine atom.
3. `(ZFSet.{u}, Mirror.rbMem)`: `ZFC⁻ + ¬Foundation + ¬AFA + ¬BAFA + ¬HasPureTwoCycle`,
   proper class of Quine atoms.
4. `(ZFSet.{u}, boffaMem)`: `ZFC⁻ + ¬Foundation + ¬AFA + BAFA + HasPureTwoCycle`,
   proper class of Quine atoms.
-/

@[expose] public section

namespace Indra

universe u

namespace Extensions

/-! ### §1. BAFA Predicates and General Consequences -/

/-- A directed graph `(V, R)` is extensional if distinct vertices have distinct out-neighborhoods
(using the child-directed convention where `R v w` means "`w` is a member of `v`"). -/
def IsExtensionalGraph {V : Type u} (R : V → V → Prop) : Prop :=
  ∀ v₁ v₂ : V, (∀ w, R v₁ w ↔ R v₂ w) → v₁ = v₂

/-- A subset `T ⊆ V` is a closed (downward-closed / transitive) subgraph of `(V, R)`. -/
def IsClosedSubgraph {V : Type u} (R : V → V → Prop) (T : Set V) : Prop :=
  ∀ v ∈ T, ∀ w, R v w → w ∈ T

/-- Boffa's Anti-Foundation Axiom (`BAFA`, superuniversality formulation): every injective
decoration of a closed subgraph `T` of a `Type u`-small extensional graph `(V, R)` extends to an
injective decoration of the entire graph `(V, R)`. -/
def SatisfiesBAFA {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∀ (V : Type u) (R : V → V → Prop),
    IsExtensionalGraph R →
    ∀ (T : Set V), IsClosedSubgraph R T →
    ∀ (h : T → U), Function.Injective h →
      (∀ t : T, ∀ z : U, E z (h t) ↔ ∃ (w : V) (hw : w ∈ T), R t.val w ∧ z = h ⟨w, hw⟩) →
    ∃ d : V → U,
      Function.Injective d ∧
      (∀ t : T, d t.val = h t) ∧
      (∀ v : V, ∀ z : U, E z (d v) ↔ ∃ w : V, R v w ∧ z = d w)

/-- Existence of a pure 2-cycle `a ≠ b` with `a = {b}` and `b = {a}` relative to `E`. -/
def HasPureTwoCycle {U : Type (u + 1)} (E : U → U → Prop) : Prop :=
  ∃ a b : U, a ≠ b ∧ (∀ z, E z a ↔ z = b) ∧ (∀ z, E z b ↔ z = a)

/-- Any structure satisfying `BAFA` contains a pure 2-cycle. -/
theorem hasPureTwoCycle_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : HasPureTwoCycle E := by
  let R : ULift.{u} Bool → ULift.{u} Bool → Prop := fun x y => x.down ≠ y.down
  have hext : IsExtensionalGraph R := by
    intro ⟨a⟩ ⟨b⟩ h
    by_contra hne
    have h1 : a ≠ b := fun hab => hne (congrArg ULift.up hab)
    have : R ⟨a⟩ ⟨a⟩ ↔ R ⟨b⟩ ⟨a⟩ := h ⟨a⟩
    cases a <;> cases b <;> simp [R] at this h1
  rcases hbafa (ULift.{u} Bool) R hext ∅ (fun _ h => h.elim)
      (fun t => t.property.elim) (fun t => t.property.elim)
      (fun t => t.property.elim) with ⟨d, hdinj, _, hdec⟩
  refine ⟨d ⟨false⟩, d ⟨true⟩, fun heq => ?_, fun z => ?_, fun z => ?_⟩
  · have := hdinj heq
    cases this
  · rw [hdec ⟨false⟩ z]
    constructor
    · rintro ⟨⟨w⟩, hw, rfl⟩
      cases w
      · exact absurd rfl hw
      · rfl
    · rintro rfl
      exact ⟨⟨true⟩, by decide, rfl⟩
  · rw [hdec ⟨true⟩ z]
    constructor
    · rintro ⟨⟨w⟩, hw, rfl⟩
      cases w
      · rfl
      · exact absurd rfl hw
    · rintro rfl
      exact ⟨⟨false⟩, by decide, rfl⟩

/-- Any structure satisfying `BAFA` refutes the Axiom of Foundation. -/
theorem not_foundation_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : ¬ Mirror.SatisfiesFoundation E := by
  intro hfound
  let R : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop := fun x y =>
    match x.down, y.down with
    | 0, 1 => True
    | 1, 0 => True
    | 2, 0 => True
    | 2, 1 => True
    | _, _ => False
  have hext : IsExtensionalGraph R := by
    intro ⟨a⟩ ⟨b⟩ h
    have h0 := h ⟨0⟩
    have h1 := h ⟨1⟩
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => simp [R] at h0
    | ⟨0, _⟩, ⟨2, _⟩ => simp [R] at h0
    | ⟨1, _⟩, ⟨0, _⟩ => simp [R] at h0
    | ⟨1, _⟩, ⟨2, _⟩ => simp [R] at h1
    | ⟨2, _⟩, ⟨0, _⟩ => simp [R] at h0
    | ⟨2, _⟩, ⟨1, _⟩ => simp [R] at h1
  rcases hbafa (ULift.{u} (Fin 3)) R hext ∅ (fun _ h => h.elim)
      (fun t => t.property.elim) (fun t => t.property.elim)
      (fun t => t.property.elim) with ⟨d, _, _, hdec⟩
  have h02 : E (d ⟨0⟩) (d ⟨2⟩) := (hdec ⟨2⟩ (d ⟨0⟩)).mpr ⟨⟨0⟩, trivial, rfl⟩
  have h12 : E (d ⟨1⟩) (d ⟨2⟩) := (hdec ⟨2⟩ (d ⟨1⟩)).mpr ⟨⟨1⟩, trivial, rfl⟩
  have h10 : E (d ⟨1⟩) (d ⟨0⟩) := (hdec ⟨0⟩ (d ⟨1⟩)).mpr ⟨⟨1⟩, trivial, rfl⟩
  have h01 : E (d ⟨0⟩) (d ⟨1⟩) := (hdec ⟨1⟩ (d ⟨0⟩)).mpr ⟨⟨0⟩, trivial, rfl⟩
  rcases hfound (d ⟨2⟩) ⟨d ⟨0⟩, h02⟩ with ⟨y, hy2, hmin⟩
  rcases (hdec ⟨2⟩ y).mp hy2 with ⟨⟨w⟩, hw, rfl⟩
  match w with
  | ⟨0, _⟩ => exact hmin (d ⟨1⟩) h10 h12
  | ⟨1, _⟩ => exact hmin (d ⟨0⟩) h01 h02
  | ⟨2, _⟩ => exact False.elim hw

/-- Any structure satisfying `BAFA` refutes Aczel's Anti-Foundation Axiom (`AFA`). -/
theorem not_afa_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hbafa : SatisfiesBAFA E) : ¬ Mirror.SatisfiesAFA E := by
  let R₁ : PUnit.{u + 1} → PUnit.{u + 1} → Prop := fun _ _ => True
  have hext₁ : IsExtensionalGraph R₁ := fun ⟨⟩ ⟨⟩ _ => rfl
  rcases hbafa PUnit.{u + 1} R₁ hext₁ ∅ (fun _ h => h.elim)
      (fun t => t.property.elim) (fun t => t.property.elim)
      (fun t => t.property.elim) with ⟨d₁, _, _, hdec₁⟩
  let q₁ : U := d₁ PUnit.unit
  have hq₁ : Mirror.IsQuineAtom E q₁ := fun z => by
    rw [hdec₁ PUnit.unit z]
    exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨PUnit.unit, trivial, hz⟩⟩
  let R₂ : ULift.{u} Bool → ULift.{u} Bool → Prop := fun x y => x = y
  have hext₂ : IsExtensionalGraph R₂ := fun a b h => (h b).mpr rfl
  let T₂ : Set (ULift.{u} Bool) := {⟨false⟩}
  have hcl₂ : IsClosedSubgraph R₂ T₂ := by
    rintro v hv w rfl
    exact hv
  let h₂ : T₂ → U := fun _ => q₁
  have h₂_inj : Function.Injective h₂ := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ _
    exact Subtype.ext (ha.trans hb.symm)
  have h₂_dec : ∀ t : T₂, ∀ z : U,
      E z (h₂ t) ↔ ∃ (w : ULift.{u} Bool) (hw : w ∈ T₂), R₂ t.val w ∧ z = h₂ ⟨w, hw⟩ := by
    intro t z
    change E z q₁ ↔ _
    rw [hq₁ z]
    exact ⟨fun hz => ⟨t.val, t.property, rfl, hz⟩, fun ⟨_, _, _, hz⟩ => hz⟩
  rcases hbafa (ULift.{u} Bool) R₂ hext₂ T₂ hcl₂ h₂ h₂_inj h₂_dec with
    ⟨d₂, hd₂_inj, hd₂_ext, hd₂_dec⟩
  let q₂ : U := d₂ ⟨true⟩
  have hq₂ : Mirror.IsQuineAtom E q₂ := fun z => by
    rw [hd₂_dec ⟨true⟩ z]
    exact ⟨fun ⟨w, hw, hz⟩ => hz.trans (congrArg d₂ hw.symm),
      fun hz => ⟨⟨true⟩, rfl, hz⟩⟩
  have hq₁_eq : d₂ ⟨false⟩ = q₁ := hd₂_ext ⟨⟨false⟩, rfl⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    have := hd₂_inj (hq₁_eq.trans heq)
    cases this
  exact Mirror.not_satisfiesAFA_of_two_quineAtoms hq₁ hq₂ hne

/-- Any `BAFA` structure with `Type u`-small member collections admits a proper class of Quine
atoms. -/
theorem properClass_quineAtoms_of_bafa {U : Type (u + 1)} {E : U → U → Prop}
    (hsmall : ∀ u : U, Small.{u} {x : U // E x u})
    (hbafa : SatisfiesBAFA E) : Mirror.HasProperClassOfQuineAtoms E := by
  intro u
  let Q : Type (u + 1) := {x : U // E x u ∧ Mirror.IsQuineAtom E x}
  have : Small.{u} {x : U // E x u} := hsmall u
  have : Small.{u} Q :=
    small_of_injective (f := fun q : Q => (⟨q.val, q.property.1⟩ : {x : U // E x u}))
      (fun _ _ h => Subtype.ext (congrArg (fun x : {x : U // E x u} => x.val) h))
  let eQ := equivShrink.{u} Q
  let V : Type u := Option (Shrink.{u} Q)
  let R : V → V → Prop := fun v w => v = w
  have hext : IsExtensionalGraph R := fun v₁ v₂ h => (h v₂).mpr rfl
  let T : Set V := Set.range some
  have hcl : IsClosedSubgraph R T := by
    rintro v hv w rfl
    exact hv
  let h : T → U := fun t => (eQ.symm (Classical.choose t.property)).val
  have hh_spec : ∀ s : Shrink.{u} Q, ∀ hs : some s ∈ T, h ⟨some s, hs⟩ = (eQ.symm s).val := by
    intro s hs
    have hc := Option.some_injective _ (Classical.choose_spec hs)
    simp only [h, hc]
  have hh_inj : Function.Injective h := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    rcases hv₁ with ⟨s₁, rfl⟩
    rcases hv₂ with ⟨s₂, rfl⟩
    rw [hh_spec s₁ ⟨s₁, rfl⟩, hh_spec s₂ ⟨s₂, rfl⟩] at heq
    have hs : s₁ = s₂ := eQ.symm.injective (Subtype.ext heq)
    subst hs
    rfl
  have hh_dec : ∀ t : T, ∀ z : U,
      E z (h t) ↔ ∃ (w : V) (hw : w ∈ T), R t.val w ∧ z = h ⟨w, hw⟩ := by
    rintro ⟨v, hv⟩ z
    rcases hv with ⟨s, rfl⟩
    rw [hh_spec s ⟨s, rfl⟩, (eQ.symm s).property.2 z]
    constructor
    · intro hz
      exact ⟨some s, ⟨s, rfl⟩, rfl, hz.trans (hh_spec s ⟨s, rfl⟩).symm⟩
    · rintro ⟨w, _, rfl, hz⟩
      exact hz.trans (hh_spec s ⟨s, rfl⟩)
  rcases hbafa V R hext T hcl h hh_inj hh_dec with ⟨d, hdinj, hdext, hdec⟩
  have hq : Mirror.IsQuineAtom E (d none) := fun z => by
    rw [hdec none z]
    exact ⟨fun ⟨w, hw, hz⟩ => hz.trans (congrArg d hw.symm),
      fun hz => ⟨none, rfl, hz⟩⟩
  refine ⟨d none, hq, ?_⟩
  intro hmem
  let s : Shrink.{u} Q := eQ ⟨d none, hmem, hq⟩
  have hds : d (some s) = d none := by
    rw [hdext ⟨some s, ⟨s, rfl⟩⟩, hh_spec s ⟨s, rfl⟩]
    simp [s]
  have := hdinj hds
  cases this

/-! ### §2. General Permutation-Model `ZFC⁻` Theorem -/

/-- The natural-number embedding in the permutation model `(ZFSet.{u}, fun x y => x ∈ e y)`. -/
private noncomputable def natE (e : ZFSet.{u} ≃ ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => e.symm ∅
  | n + 1 => e.symm (insert (natE e n) (e (natE e n)))

/-- For **any** bijection `e : ZFSet.{u} ≃ ZFSet.{u}` (with no rank-fixity or involution
assumption), `(ZFSet.{u}, fun x y => x ∈ e y)` satisfies all nine axioms of Aczel's `ZFC⁻`. -/
theorem permModel_zfcMinus (e : ZFSet.{u} ≃ ZFSet.{u}) :
    Mirror.ZFCMinusModel ZFSet.{u} (fun x y => x ∈ e y) :=
  Mirror.ZFCMinusModel.mkOfZF
    (fun _ _ h => e.injective (ZFSet.ext h))
    ⟨e.symm ∅, fun z => by
      rw [e.apply_symm_apply]
      exact ZFSet.notMem_empty z⟩
    (fun a b => ⟨e.symm {a, b}, fun z => by
      rw [e.apply_symm_apply, ZFSet.mem_pair]⟩)
    (fun x => ⟨e.symm (ZFSet.sUnion (ZFSet.range fun y : e x => e y.val)), fun z => by
      rw [e.apply_symm_apply, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨w, hw, hzw⟩
        rcases ZFSet.mem_range.mp hw with ⟨⟨y, hy⟩, rfl⟩
        exact ⟨y, hy, hzw⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨e y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, hzy⟩⟩)
    (fun x P => ⟨e.symm ((e x).sep P), fun z => by
      rw [e.apply_symm_apply, ZFSet.mem_sep]⟩)
    (fun x => ⟨e.symm (ZFSet.range fun w : (e x).powerset => e.symm w.val), fun y => by
      rw [e.apply_symm_apply, ZFSet.mem_range]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩ z hz
        rw [e.apply_symm_apply] at hz
        exact ZFSet.mem_powerset.mp hw hz
      · intro hsub
        refine ⟨⟨e y, ZFSet.mem_powerset.mpr fun z hz => hsub z hz⟩, e.symm_apply_apply y⟩⟩)
    (fun x f => ⟨e.symm (ZFSet.range fun w : e x => f w.val), fun z => by
      rw [e.apply_symm_apply, ZFSet.mem_range]
      exact ⟨fun ⟨⟨w, hw⟩, h⟩ => ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩⟩⟩)
    ⟨e.symm (ZFSet.range fun n : ULift.{u} ℕ => natE e n.down),
      ⟨natE e 0,
        fun z => by
          change z ∉ e (e.symm ∅)
          rw [e.apply_symm_apply]
          exact ZFSet.notMem_empty z,
        by
          rw [e.apply_symm_apply, ZFSet.mem_range]
          exact ⟨⟨0⟩, rfl⟩⟩,
      fun x hx => by
        rw [e.apply_symm_apply, ZFSet.mem_range] at hx
        rcases hx with ⟨⟨n⟩, rfl⟩
        refine ⟨natE e (n + 1), fun z => ?_, ?_⟩
        · change z ∈ e (e.symm (insert (natE e n) (e (natE e n)))) ↔ z ∈ e (natE e n) ∨ z = natE e n
          rw [e.apply_symm_apply, ZFSet.mem_insert_iff, or_comm]
        · rw [e.apply_symm_apply, ZFSet.mem_range]
          exact ⟨⟨n + 1⟩, rfl⟩⟩

/-! ### §3. Set-Backed Partial Bijections (`PartialBij`) -/

/-- A partial bijection between two `ZFSet.{u}` sets (domain and range). -/
structure PartialBij where
  /-- Domain of the partial bijection. -/
  dom : ZFSet.{u}
  /-- Range of the partial bijection. -/
  ran : ZFSet.{u}
  /-- Underlying equivalence between the domain and range subtypes. -/
  toEquiv : ↥dom ≃ ↥ran

namespace PartialBij

/-- Extension order on partial bijections. -/
instance : LE PartialBij.{u} where
  le p q :=
    ∃ h : p.dom ⊆ q.dom, ∀ x : ↥p.dom, (q.toEquiv ⟨x.val, h x.property⟩).val = (p.toEquiv x).val

lemma dom_sub {p q : PartialBij.{u}} (h : p ≤ q) : p.dom ⊆ q.dom := h.1

lemma map_eq {p q : PartialBij.{u}} (h : p ≤ q) (x : ↥p.dom) :
    (q.toEquiv ⟨x.val, h.1 x.property⟩).val = (p.toEquiv x).val := h.2 x

lemma ran_sub {p q : PartialBij.{u}} (h : p ≤ q) : p.ran ⊆ q.ran := by
  intro y hy
  have hx := h.2 (p.toEquiv.symm ⟨y, hy⟩)
  rw [Equiv.apply_symm_apply] at hx
  dsimp only at hx
  rw [← hx]
  exact (q.toEquiv _).property

lemma symm_eq {p q : PartialBij.{u}} (h : p ≤ q) (y : ↥p.ran) :
    (q.toEquiv.symm ⟨y.val, ran_sub h y.property⟩).val = (p.toEquiv.symm y).val := by
  have heq : (q.toEquiv ⟨(p.toEquiv.symm y).val, h.1 (p.toEquiv.symm y).property⟩) =
      ⟨y.val, ran_sub h y.property⟩ := by
    apply Subtype.ext
    rw [h.2 (p.toEquiv.symm y), Equiv.apply_symm_apply]
  have := congrArg (fun z => (q.toEquiv.symm z).val) heq
  simpa using this.symm

lemma ext_of_le {p q : PartialBij.{u}} (h₁ : p ≤ q) (h₂ : q ≤ p) : p = q := by
  have hdom : p.dom = q.dom := ZFSet.ext fun z => ⟨fun hz => h₁.1 hz, fun hz => h₂.1 hz⟩
  have hran : p.ran = q.ran :=
    ZFSet.ext fun z => ⟨fun hz => ran_sub h₁ hz, fun hz => ran_sub h₂ hz⟩
  cases p with | mk pd pr pe =>
  cases q with | mk qd qr qe =>
  dsimp at hdom hran
  subst hdom
  subst hran
  congr 1
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact (h₁.2 x).symm

instance : PartialOrder PartialBij.{u} where
  le_refl p := ⟨fun _ hx => hx, fun _ => rfl⟩
  le_trans p q r hpq hqr := ⟨fun _ hx => hqr.1 (hpq.1 hx), fun x =>
    (hqr.2 ⟨x.val, hpq.1 x.property⟩).trans (hpq.2 x)⟩
  le_antisymm _ _ := ext_of_le

/-- Strict upper bound on the ranks of all elements in `p.dom ∪ p.ran`. -/
noncomputable def supRank (p : PartialBij.{u}) : Ordinal.{u} :=
  (p.dom ∪ p.ran).rank

lemma rank_lt_supRank_of_mem_dom {p : PartialBij.{u}} {x : ZFSet.{u}} (hx : x ∈ p.dom) :
    x.rank < p.supRank :=
  ZFSet.rank_lt_of_mem (ZFSet.mem_union.mpr (Or.inl hx))

lemma rank_lt_supRank_of_mem_ran {p : PartialBij.{u}} {y : ZFSet.{u}} (hy : y ∈ p.ran) :
    y.rank < p.supRank :=
  ZFSet.rank_lt_of_mem (ZFSet.mem_union.mpr (Or.inr hy))

/-- A canonical fresh set strictly above the rank of every element in `p.dom ∪ p.ran`. -/
noncomputable def freshSet (p : PartialBij.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann (p.supRank + 1)

lemma rank_freshSet (p : PartialBij.{u}) : (p.freshSet).rank = p.supRank + 1 :=
  ZFSet.rank_vonNeumann _

lemma notMem_dom_of_supRank_le {p : PartialBij.{u}} {x : ZFSet.{u}} (h : p.supRank ≤ x.rank) :
    x ∉ p.dom :=
  fun hx => not_lt_of_ge h (rank_lt_supRank_of_mem_dom hx)

lemma notMem_ran_of_supRank_le {p : PartialBij.{u}} {y : ZFSet.{u}} (h : p.supRank ≤ y.rank) :
    y ∉ p.ran :=
  fun hy => not_lt_of_ge h (rank_lt_supRank_of_mem_ran hy)

lemma freshSet_notMem_dom (p : PartialBij.{u}) : p.freshSet ∉ p.dom :=
  notMem_dom_of_supRank_le (by rw [rank_freshSet]; exact le_self_add)

lemma freshSet_notMem_ran (p : PartialBij.{u}) : p.freshSet ∉ p.ran :=
  notMem_ran_of_supRank_le (by rw [rank_freshSet]; exact le_self_add)

/-- The empty partial bijection. -/
noncomputable def empty : PartialBij.{u} where
  dom := ∅
  ran := ∅
  toEquiv :=
    haveI : IsEmpty ↥(∅ : ZFSet.{u}) := ⟨fun x => ZFSet.notMem_empty x.val x.property⟩
    Equiv.equivOfIsEmpty ↥(∅ : ZFSet.{u}) ↥(∅ : ZFSet.{u})

lemma empty_le (p : PartialBij.{u}) : empty.{u} ≤ p :=
  ⟨fun x hx => (ZFSet.notMem_empty x hx).elim,
   fun ⟨x, hx⟩ => (ZFSet.notMem_empty x hx).elim⟩

open Classical in
/-- Extend a partial bijection `p` by a single fresh pair `(x, y)`. -/
noncomputable def extendOne (p : PartialBij.{u}) (x y : ZFSet.{u})
    (hx : x ∉ p.dom) (hy : y ∉ p.ran) : PartialBij.{u} where
  dom := insert x p.dom
  ran := insert y p.ran
  toEquiv :=
    { toFun := fun a =>
        if h : a.val ∈ p.dom then
          ⟨(p.toEquiv ⟨a.val, h⟩).val,
            ZFSet.mem_insert_iff.mpr (Or.inr (p.toEquiv ⟨a.val, h⟩).property)⟩
        else
          ⟨y, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
      invFun := fun b =>
        if h : b.val ∈ p.ran then
          ⟨(p.toEquiv.symm ⟨b.val, h⟩).val,
            ZFSet.mem_insert_iff.mpr (Or.inr (p.toEquiv.symm ⟨b.val, h⟩).property)⟩
        else
          ⟨x, ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        by_cases h : a ∈ p.dom
        · simp [h, (p.toEquiv ⟨a, h⟩).property]
        · have hax : a = x := (ZFSet.mem_insert_iff.mp ha).resolve_right h
          subst hax
          simp [hx, hy]
      right_inv := fun ⟨b, hb⟩ => by
        apply Subtype.ext
        by_cases h : b ∈ p.ran
        · simp [h, (p.toEquiv.symm ⟨b, h⟩).property]
        · have hby : b = y := (ZFSet.mem_insert_iff.mp hb).resolve_right h
          subst hby
          simp [hx, hy] }

lemma le_extendOne (p : PartialBij.{u}) (x y : ZFSet.{u}) (hx : x ∉ p.dom) (hy : y ∉ p.ran) :
    p ≤ p.extendOne x y hx hy := by
  classical
  refine ⟨fun _ ha => ZFSet.mem_insert_iff.mpr (Or.inr ha), fun a => ?_⟩
  change (if h : a.val ∈ p.dom then
      (⟨(p.toEquiv ⟨a.val, h⟩).val, _⟩ : ↥(insert y p.ran))
    else ⟨y, _⟩).val = (p.toEquiv a).val
  split_ifs with h
  · rfl
  · exact absurd a.property h

lemma mem_dom_extendOne_self (p : PartialBij.{u}) (x y : ZFSet.{u})
    (hx : x ∉ p.dom) (hy : y ∉ p.ran) : x ∈ (p.extendOne x y hx hy).dom :=
  ZFSet.mem_insert_iff.mpr (Or.inl rfl)

lemma mem_ran_extendOne_self (p : PartialBij.{u}) (x y : ZFSet.{u})
    (hx : x ∉ p.dom) (hy : y ∉ p.ran) : y ∈ (p.extendOne x y hx hy).ran :=
  ZFSet.mem_insert_iff.mpr (Or.inl rfl)

lemma extendOne_apply_self (p : PartialBij.{u}) (x y : ZFSet.{u})
    (hx : x ∉ p.dom) (hy : y ∉ p.ran) :
    ((p.extendOne x y hx hy).toEquiv ⟨x, mem_dom_extendOne_self p x y hx hy⟩).val = y := by
  classical
  change (if h : x ∈ p.dom then
      (⟨(p.toEquiv ⟨x, h⟩).val, _⟩ : ↥(insert y p.ran))
    else ⟨y, _⟩).val = y
  rw [dite_eq_right hx]

/-- Pairwise forward and backward compatibility of a family of partial bijections. -/
def PairwiseCompat {ι : Type*} (f : ι → PartialBij.{u}) : Prop :=
  (∀ i j x (hi : x ∈ (f i).dom) (hj : x ∈ (f j).dom),
    ((f i).toEquiv ⟨x, hi⟩).val = ((f j).toEquiv ⟨x, hj⟩).val) ∧
  (∀ i j y (hi : y ∈ (f i).ran) (hj : y ∈ (f j).ran),
    ((f i).toEquiv.symm ⟨y, hi⟩).val = ((f j).toEquiv.symm ⟨y, hj⟩).val)

lemma pairwiseCompat_of_comparable {ι : Type*} {f : ι → PartialBij.{u}}
    (hcomp : ∀ i j, f i ≤ f j ∨ f j ≤ f i) : PairwiseCompat f := by
  refine ⟨fun i j x hi hj => ?_, fun i j y hi hj => ?_⟩
  · rcases hcomp i j with h | h
    · exact (map_eq h ⟨x, hi⟩).symm
    · exact map_eq h ⟨x, hj⟩
  · rcases hcomp i j with h | h
    · exact (symm_eq h ⟨y, hi⟩).symm
    · exact symm_eq h ⟨y, hj⟩

lemma pairwiseCompat_option_of_chain {ι : Type*} {p₀ : PartialBij.{u}} {f : ι → PartialBij.{u}}
    (h₀ : ∀ i, p₀ ≤ f i) (hcomp : ∀ i j, f i ≤ f j ∨ f j ≤ f i) :
    PairwiseCompat (Option.elim' p₀ f) := by
  apply pairwiseCompat_of_comparable
  intro a b
  cases a with
  | none => cases b with
    | none => exact Or.inl le_rfl
    | some j => exact Or.inl (h₀ j)
  | some i => cases b with
    | none => exact Or.inr (h₀ i)
    | some j => exact hcomp i j

/-- Helper constructing the union of a `PairwiseCompat` family of partial bijections. -/
noncomputable def compatUnionAux {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) : PartialBij.{u} := by
  let e := equivShrink.{u} ι
  let dom := ZFSet.sUnion (ZFSet.range fun s : Shrink.{u} ι => (f (e.symm s)).dom)
  let ran := ZFSet.sUnion (ZFSet.range fun s : Shrink.{u} ι => (f (e.symm s)).ran)
  have hdom : ∀ x, x ∈ dom ↔ ∃ i, x ∈ (f i).dom := fun x => by
    simp only [dom, ZFSet.mem_sUnion, ZFSet.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hx⟩; exact ⟨e.symm s, hx⟩
    · rintro ⟨i, hx⟩; exact ⟨(f i).dom, ⟨e i, by simp⟩, hx⟩
  have hran : ∀ y, y ∈ ran ↔ ∃ i, y ∈ (f i).ran := fun y => by
    simp only [ran, ZFSet.mem_sUnion, ZFSet.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hy⟩; exact ⟨e.symm s, hy⟩
    · rintro ⟨i, hy⟩; exact ⟨(f i).ran, ⟨e i, by simp⟩, hy⟩
  refine
    { dom := dom
      ran := ran
      toEquiv :=
        { toFun := fun x =>
            let i := Classical.choose ((hdom x.val).mp x.property)
            let hi := Classical.choose_spec ((hdom x.val).mp x.property)
            ⟨((f i).toEquiv ⟨x.val, hi⟩).val,
              (hran _).mpr ⟨i, ((f i).toEquiv ⟨x.val, hi⟩).property⟩⟩
          invFun := fun y =>
            let i := Classical.choose ((hran y.val).mp y.property)
            let hi := Classical.choose_spec ((hran y.val).mp y.property)
            ⟨((f i).toEquiv.symm ⟨y.val, hi⟩).val,
              (hdom _).mpr ⟨i, ((f i).toEquiv.symm ⟨y.val, hi⟩).property⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            dsimp only
            let i := Classical.choose ((hdom x).mp hx)
            let hi : x ∈ (f i).dom := Classical.choose_spec ((hdom x).mp hx)
            let y := ((f i).toEquiv ⟨x, hi⟩).val
            have hyi : y ∈ (f i).ran := ((f i).toEquiv ⟨x, hi⟩).property
            let j := Classical.choose ((hran y).mp ((hran y).mpr ⟨i, hyi⟩))
            let hj : y ∈ (f j).ran := Classical.choose_spec ((hran y).mp ((hran y).mpr ⟨i, hyi⟩))
            change ((f j).toEquiv.symm ⟨y, hj⟩).val = x
            rw [hc.2 j i y hj hyi]
            simp [y]
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            dsimp only
            let i := Classical.choose ((hran y).mp hy)
            let hi : y ∈ (f i).ran := Classical.choose_spec ((hran y).mp hy)
            let x := ((f i).toEquiv.symm ⟨y, hi⟩).val
            have hxi : x ∈ (f i).dom := ((f i).toEquiv.symm ⟨y, hi⟩).property
            let j := Classical.choose ((hdom x).mp ((hdom x).mpr ⟨i, hxi⟩))
            let hj : x ∈ (f j).dom := Classical.choose_spec ((hdom x).mp ((hdom x).mpr ⟨i, hxi⟩))
            change ((f j).toEquiv ⟨x, hj⟩).val = y
            rw [hc.1 j i x hj hxi]
            simp [x] } }

/-- Compatibility-guarded `Small.{u}` union of a family of partial bijections.
Returns `empty` if the family is not `PairwiseCompat`. -/
noncomputable def compatUnion {ι : Type*} [Small.{u} ι] (f : ι → PartialBij.{u}) :
    PartialBij.{u} :=
  @dite _ (PairwiseCompat f) (Classical.propDecidable _)
    (fun hc => compatUnionAux hc) (fun _ => empty.{u})

private lemma compatUnion_eq {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) : compatUnion f = compatUnionAux hc := by
  unfold compatUnion
  simp [hc]

lemma mem_dom_compatUnion_iff {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) (x : ZFSet.{u}) :
    x ∈ (compatUnion f).dom ↔ ∃ i, x ∈ (f i).dom := by
  rw [compatUnion_eq hc]
  simp only [compatUnionAux, ZFSet.mem_sUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, hx⟩; exact ⟨(equivShrink.{u} ι).symm s, hx⟩
  · rintro ⟨i, hx⟩; exact ⟨(f i).dom, ⟨equivShrink.{u} ι i, by simp⟩, hx⟩

lemma mem_ran_compatUnion_iff {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) (y : ZFSet.{u}) :
    y ∈ (compatUnion f).ran ↔ ∃ i, y ∈ (f i).ran := by
  rw [compatUnion_eq hc]
  simp only [compatUnionAux, ZFSet.mem_sUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, hy⟩; exact ⟨(equivShrink.{u} ι).symm s, hy⟩
  · rintro ⟨i, hy⟩; exact ⟨(f i).ran, ⟨equivShrink.{u} ι i, by simp⟩, hy⟩

private lemma le_compatUnionAux {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) (i : ι) : f i ≤ compatUnionAux hc := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [← compatUnion_eq hc]
    exact (mem_dom_compatUnion_iff hc x).mpr ⟨i, hx⟩
  · dsimp only [compatUnionAux, Equiv.coe_fn_mk]
    exact hc.1 _ i x.val _ x.property

lemma le_compatUnion {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat f) (i : ι) : f i ≤ compatUnion f := by
  rw [compatUnion_eq hc]
  exact le_compatUnionAux hc i

lemma compatUnion_le {ι : Type*} [Small.{u} ι] {f : ι → PartialBij.{u}} {q : PartialBij.{u}}
    (hc : PairwiseCompat f) (hq : ∀ i, f i ≤ q) : compatUnion f ≤ q := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rcases (mem_dom_compatUnion_iff hc x).mp hx with ⟨i, hi⟩
    exact (hq i).1 hi
  · rcases (mem_dom_compatUnion_iff hc x.val).mp x.property with ⟨i, hi⟩
    have h1 := map_eq (le_compatUnion hc i) ⟨x.val, hi⟩
    have h2 := map_eq (hq i) ⟨x.val, hi⟩
    exact h2.trans h1.symm

/-- `Option` preserves `Small.{u}`. -/
theorem small_option_of_small {ι : Type*} [Small.{u} ι] : Small.{u} (Option ι) :=
  ⟨⟨Option (Shrink.{u} ι), ⟨Equiv.optionCongr (equivShrink.{u} ι)⟩⟩⟩

/-- Compatibility-guarded `Small.{u}` union over `Option ι`, preserving `p₀` when `ι` is empty. -/
noncomputable def compatUnionWithBase {ι : Type*} [Small.{u} ι]
    (p₀ : PartialBij.{u}) (f : ι → PartialBij.{u}) : PartialBij.{u} :=
  @compatUnion (Option ι) small_option_of_small (Option.elim' p₀ f)

lemma base_le_compatUnionWithBase {ι : Type*} [Small.{u} ι]
    {p₀ : PartialBij.{u}} {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat (Option.elim' p₀ f)) :
    p₀ ≤ compatUnionWithBase p₀ f :=
  @le_compatUnion (Option ι) small_option_of_small (Option.elim' p₀ f) hc none

lemma le_compatUnionWithBase {ι : Type*} [Small.{u} ι]
    {p₀ : PartialBij.{u}} {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat (Option.elim' p₀ f)) (i : ι) :
    f i ≤ compatUnionWithBase p₀ f :=
  @le_compatUnion (Option ι) small_option_of_small (Option.elim' p₀ f) hc (some i)

lemma compatUnionWithBase_le {ι : Type*} [Small.{u} ι]
    {p₀ q : PartialBij.{u}} {f : ι → PartialBij.{u}}
    (hc : PairwiseCompat (Option.elim' p₀ f))
    (hp₀ : p₀ ≤ q) (hf : ∀ i, f i ≤ q) :
    compatUnionWithBase p₀ f ≤ q :=
  @compatUnion_le (Option ι) small_option_of_small (Option.elim' p₀ f) q hc
    (fun o => by cases o with | none => exact hp₀ | some i => exact hf i)

lemma compatUnionWithBase_mono_chain {ι : Type*} [Small.{u} ι]
    {p₀ : PartialBij.{u}} {f : ι → PartialBij.{u}}
    (h₀ : ∀ i, p₀ ≤ f i) (hcomp : ∀ i j, f i ≤ f j ∨ f j ≤ f i) :
    p₀ ≤ compatUnionWithBase p₀ f ∧ ∀ i, f i ≤ compatUnionWithBase p₀ f := by
  have hc := pairwiseCompat_option_of_chain h₀ hcomp
  exact ⟨base_le_compatUnionWithBase hc, le_compatUnionWithBase hc⟩

/-! ### §4. Generic Well-Ordered Monotone Sweep (`sweepChain`) -/

/-- Well-ordered recursive sweep applying `step` at each index `i : ι` on top of the union of
`p₀` and all strictly earlier stages. -/
noncomputable def sweepFn {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) : ι → PartialBij.{u} :=
  WellFounded.fix (IsWellOrder.wf (r := r)) fun i rec =>
    step (compatUnionWithBase p₀ fun j : {j : ι // r j i} => rec j.val j.property) i

/-- The prefix union immediately before index `i` in `sweepFn`. -/
noncomputable def sweepPrev {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) (i : ι) :
    PartialBij.{u} :=
  compatUnionWithBase p₀ fun j : {j : ι // r j i} => sweepFn r p₀ step j.val

lemma sweepFn_eq {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) (i : ι) :
    sweepFn r p₀ step i = step (sweepPrev r p₀ step i) i := by
  rw [sweepFn, WellFounded.fix_eq]
  rfl

lemma sweepFn_props {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) (i : ι) :
    p₀ ≤ sweepFn r p₀ step i ∧ ∀ j, r j i → sweepFn r p₀ step j ≤ sweepFn r p₀ step i := by
  refine (IsWellOrder.wf (r := r)).induction
    (C := fun i => p₀ ≤ sweepFn r p₀ step i ∧
      ∀ j, r j i → sweepFn r p₀ step j ≤ sweepFn r p₀ step i) i fun i ih => ?_
  have hcomp : ∀ a b : {j : ι // r j i},
      sweepFn r p₀ step a.val ≤ sweepFn r p₀ step b.val ∨
      sweepFn r p₀ step b.val ≤ sweepFn r p₀ step a.val := by
    intro a b
    rcases trichotomous_of r a.val b.val with hab | hab | hba
    · exact Or.inl ((ih b.val b.property).2 a.val hab)
    · exact Or.inl (by simp [hab])
    · exact Or.inr ((ih a.val a.property).2 b.val hba)
  have hc := pairwiseCompat_option_of_chain
    (fun j : {j : ι // r j i} => (ih j.val j.property).1) hcomp
  rw [sweepFn_eq]
  refine ⟨(base_le_compatUnionWithBase hc).trans (hstep _ i), fun j hji => ?_⟩
  exact (le_compatUnionWithBase hc ⟨j, hji⟩).trans (hstep _ i)

lemma sweepFn_compat {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) :
    PairwiseCompat (Option.elim' p₀ (sweepFn r p₀ step)) := by
  apply pairwiseCompat_option_of_chain
  · intro i; exact (sweepFn_props r p₀ step hstep i).1
  · intro i j
    rcases trichotomous_of r i j with hij | hij | hji
    · exact Or.inl ((sweepFn_props r p₀ step hstep j).2 i hij)
    · exact Or.inl (by simp [hij])
    · exact Or.inr ((sweepFn_props r p₀ step hstep i).2 j hji)

lemma sweepPrev_compat {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) (i : ι) :
    PairwiseCompat (Option.elim' p₀ fun j : {j : ι // r j i} => sweepFn r p₀ step j.val) := by
  apply pairwiseCompat_option_of_chain
  · intro j; exact (sweepFn_props r p₀ step hstep j.val).1
  · intro a b
    rcases trichotomous_of r a.val b.val with hab | hab | hba
    · exact Or.inl ((sweepFn_props r p₀ step hstep b.val).2 a.val hab)
    · exact Or.inl (by simp [hab])
    · exact Or.inr ((sweepFn_props r p₀ step hstep a.val).2 b.val hba)

/-- The completed union of a well-ordered monotone sweep. -/
noncomputable def sweepChain {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u}) : PartialBij.{u} :=
  compatUnionWithBase p₀ (sweepFn r p₀ step)

lemma base_le_sweepChain {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) :
    p₀ ≤ sweepChain r p₀ step :=
  base_le_compatUnionWithBase (sweepFn_compat r p₀ step hstep)

lemma sweepFn_le_sweepChain {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) (i : ι) :
    sweepFn r p₀ step i ≤ sweepChain r p₀ step :=
  le_compatUnionWithBase (sweepFn_compat r p₀ step hstep) i

lemma base_le_sweepPrev {ι : Type*} [Small.{u} ι] (r : ι → ι → Prop) [IsWellOrder ι r]
    (p₀ : PartialBij.{u}) (step : PartialBij.{u} → ι → PartialBij.{u})
    (hstep : ∀ p i, p ≤ step p i) (i : ι) :
    p₀ ≤ sweepPrev r p₀ step i :=
  base_le_compatUnionWithBase (sweepPrev_compat r p₀ step hstep i)

end PartialBij

/-! ### §5. `ZFSet` Encoding of Boffa Problems and Single-Problem Extension -/

/-- Internal raw `ZFSet`-encoded Boffa extension problem `(X, E_set, T_set, h_set)`. -/
abbrev RawProblem := ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}

/-- Decoded child-directed edge relation from `(X, E_set)`. -/
def decR (X E_set : ZFSet.{u}) (v w : ↥X) : Prop :=
  ZFSet.pair v.val w.val ∈ E_set

/-- Decoded subgraph `T ⊆ X` from `(X, T_set)`. -/
def decT (X T_set : ZFSet.{u}) : Set ↥X :=
  {v : ↥X | v.val ∈ T_set}

/-- Validity predicate stating that `q = (X, E_set, T_set, h_set)` encodes a `p`-compatible
Boffa extension problem. -/
def IsValidProblem (p : PartialBij.{u}) (q : RawProblem.{u}) : Prop :=
  let (X, E_set, T_set, h_set) := q
  T_set ⊆ X ∧
  IsExtensionalGraph (decR X E_set) ∧
  IsClosedSubgraph (decR X E_set) (decT X T_set) ∧
  ∃ h : decT X T_set → ↥p.dom,
    Function.Injective h ∧
    (∀ z, z ∈ h_set ↔ ∃ t : decT X T_set, z = ZFSet.pair t.val.val (h t).val) ∧
    (∀ t : decT X T_set,
      (p.toEquiv (h t)).val =
        ZFSet.range fun w : {w : decT X T_set // decR X E_set t.val w.val} => (h w.val).val)

/-- Monotonicity of `IsValidProblem` along extensions of the partial bijection. -/
private lemma IsValidProblem.mono {p₁ p₂ : PartialBij.{u}} {q : RawProblem.{u}}
    (hle : p₁ ≤ p₂) (hv : IsValidProblem p₁ q) : IsValidProblem p₂ q := by
  rcases q with ⟨X, E_set, T_set, h_set⟩
  rcases hv with ⟨hsub, hext, hcl, h, hhinj, hhset, hhdec⟩
  let h' : decT X T_set → ↥p₂.dom := fun t => ⟨(h t).val, hle.1 (h t).property⟩
  refine ⟨hsub, hext, hcl, h', ?_, ?_, ?_⟩
  · intro t₁ t₂ heq
    exact hhinj (Subtype.ext (congrArg (fun x : ↥p₂.dom => x.val) heq))
  · intro z
    exact hhset z
  · intro t
    rw [PartialBij.map_eq hle (h t), hhdec t]

/-- Well-founded part of `(V, R)` relative to base subgraph `T`. -/
inductive IsWFNode {V : Type*} (R : V → V → Prop) (T : Set V) : V → Prop
  | of_mem_T {v : V} : v ∈ T → IsWFNode R T v
  | of_children {v : V} : (∀ w, R v w → IsWFNode R T w) → IsWFNode R T v

lemma isWFNode_child {V : Type*} {R : V → V → Prop} {T : Set V}
    (hcl : IsClosedSubgraph R T) {v w : V} (hv : IsWFNode R T v) (hr : R v w) :
    IsWFNode R T w := by
  cases hv with
  | of_mem_T hvT => exact IsWFNode.of_mem_T (hcl v hvT w hr)
  | of_children hch => exact hch w hr

private lemma exists_ill_child {V : Type*} {R : V → V → Prop} {T : Set V}
    {v : V} (hnot : ¬ IsWFNode R T v) : ∃ w, R v w ∧ ¬ IsWFNode R T w := by
  by_contra hall
  push Not at hall
  exact hnot (IsWFNode.of_children hall)

/-- Strict predecessor relation on `X_wf` restricted to non-`T` parents. -/
def relXwf {V : Type*} (R : V → V → Prop) (T : Set V)
    (w v : {v : V // IsWFNode R T v}) : Prop :=
  v.val ∉ T ∧ R v.val w.val

lemma wf_relXwf {V : Type*} {R : V → V → Prop} {T : Set V} :
    WellFounded (relXwf R T) := by
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  induction hv with
  | @of_mem_T v hvT =>
    exact Acc.intro (⟨v, IsWFNode.of_mem_T hvT⟩ : {v : V // IsWFNode R T v})
      fun _ hw => absurd hvT hw.1
  | @of_children v hch ih =>
    exact Acc.intro (⟨v, IsWFNode.of_children hch⟩ : {v : V // IsWFNode R T v})
      fun ⟨w, _⟩ hw => ih w hw.2

/-- Non-empty-guarded Step A worker over `W := {v : ↥X // IsWFNode R T v ∧ v ∉ T}`. -/
noncomputable def stepAFn {X E_set T_set : ZFSet.{u}}
    (hcl : IsClosedSubgraph (decR X E_set) (decT X T_set))
    (p : PartialBij.{u}) (h : decT X T_set → ↥p.dom)
    (prec : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} →
      {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} → Prop)
    (hwf : WellFounded prec)
    (hprec : ∀ v w, decR X E_set v.val w.val → prec w v) :
    {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} →
      PartialBij.{u} × ZFSet.{u} := by
  classical
  exact WellFounded.fix hwf fun v rec =>
    let pPrev := PartialBij.compatUnionWithBase p
      fun w : {w // prec w v} => (rec w.val w.property).1
    let childVal : ∀ w : ↥X, decR X E_set v.val w → ZFSet.{u} := fun w hr =>
      if hwT : w ∈ decT X T_set then (h ⟨w, hwT⟩).val
      else (rec ⟨w, isWFNode_child hcl v.property.1 hr, hwT⟩
        (hprec v ⟨w, isWFNode_child hcl v.property.1 hr, hwT⟩ hr)).2
    let S_v := ZFSet.range fun w : {w : ↥X // decR X E_set v.val w} => childVal w.val w.property
    if hran : S_v ∈ pPrev.ran then
      (pPrev, (pPrev.toEquiv.symm ⟨S_v, hran⟩).val)
    else
      let u := pPrev.freshSet
      (pPrev.extendOne u S_v pPrev.freshSet_notMem_dom hran, u)

open Classical in
/-- Extend `pA` by a disjoint family of pairs `(dIll i, SIll i)`; returns `pA` unchanged if the
disjointness/injectivity guard fails. -/
noncomputable def extendFamily (pA : PartialBij.{u}) {ι : Type*} [Small.{u} ι]
    (dIll SIll : ι → ZFSet.{u}) : PartialBij.{u} :=
  if hB :
      (∀ x ∈ ZFSet.range dIll, x ∉ pA.dom) ∧
      (∀ y ∈ ZFSet.range SIll, y ∉ pA.ran) ∧
      Function.Injective dIll ∧
      Function.Injective SIll then
    { dom := pA.dom ∪ ZFSet.range dIll
      ran := pA.ran ∪ ZFSet.range SIll
      toEquiv :=
        { toFun := fun a =>
            if ha : a.val ∈ pA.dom then
              ⟨(pA.toEquiv ⟨a.val, ha⟩).val,
                ZFSet.mem_union.mpr (Or.inl (pA.toEquiv ⟨a.val, ha⟩).property)⟩
            else
              let v := Classical.choose
                (ZFSet.mem_range.mp ((ZFSet.mem_union.mp a.property).resolve_left ha))
              ⟨SIll v, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨v, rfl⟩))⟩
          invFun := fun b =>
            if hb : b.val ∈ pA.ran then
              ⟨(pA.toEquiv.symm ⟨b.val, hb⟩).val,
                ZFSet.mem_union.mpr (Or.inl (pA.toEquiv.symm ⟨b.val, hb⟩).property)⟩
            else
              let v := Classical.choose
                (ZFSet.mem_range.mp ((ZFSet.mem_union.mp b.property).resolve_left hb))
              ⟨dIll v, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨v, rfl⟩))⟩
          left_inv := fun ⟨a, ha⟩ => by
            apply Subtype.ext
            by_cases hpa : a ∈ pA.dom
            · simp [hpa, (pA.toEquiv ⟨a, hpa⟩).property]
            · have hmem : a ∈ ZFSet.range dIll := (ZFSet.mem_union.mp ha).resolve_left hpa
              let v := Classical.choose (ZFSet.mem_range.mp hmem)
              have hv_eq : dIll v = a := Classical.choose_spec (ZFSet.mem_range.mp hmem)
              have hS_not : SIll v ∉ pA.ran := hB.2.1 (SIll v) (ZFSet.mem_range.mpr ⟨v, rfl⟩)
              dsimp only
              rw [dite_eq_right hpa, dite_eq_right hS_not]
              have hv'_eq : Classical.choose (ZFSet.mem_range.mp
                  (ZFSet.mem_range.mpr ⟨v, rfl⟩)) = v :=
                hB.2.2.2 (Classical.choose_spec (ZFSet.mem_range.mp
                  (ZFSet.mem_range.mpr ⟨v, rfl⟩)))
              change dIll (Classical.choose _) = a
              rw [hv'_eq, hv_eq]
          right_inv := fun ⟨b, hb⟩ => by
            apply Subtype.ext
            by_cases hpb : b ∈ pA.ran
            · simp [hpb, (pA.toEquiv.symm ⟨b, hpb⟩).property]
            · have hmem : b ∈ ZFSet.range SIll := (ZFSet.mem_union.mp hb).resolve_left hpb
              let v := Classical.choose (ZFSet.mem_range.mp hmem)
              have hv_eq : SIll v = b := Classical.choose_spec (ZFSet.mem_range.mp hmem)
              have hd_not : dIll v ∉ pA.dom := hB.1 (dIll v) (ZFSet.mem_range.mpr ⟨v, rfl⟩)
              dsimp only
              rw [dite_eq_right hpb, dite_eq_right hd_not]
              have hv'_eq : Classical.choose (ZFSet.mem_range.mp
                  (ZFSet.mem_range.mpr ⟨v, rfl⟩)) = v :=
                hB.2.2.1 (Classical.choose_spec (ZFSet.mem_range.mp
                  (ZFSet.mem_range.mpr ⟨v, rfl⟩)))
              change SIll (Classical.choose _) = b
              rw [hv'_eq, hv_eq] } }
  else pA

private lemma le_extendFamily (pA : PartialBij.{u}) {ι : Type*} [Small.{u} ι]
    (dIll SIll : ι → ZFSet.{u}) :
    pA ≤ extendFamily pA dIll SIll := by
  classical
  unfold extendFamily
  split_ifs with hB
  · refine ⟨fun _ ha => ZFSet.mem_union.mpr (Or.inl ha), fun a => ?_⟩
    simp [a.property]
  · exact le_rfl

private lemma extendFamily_apply_old (pA : PartialBij.{u}) {ι : Type*} [Small.{u} ι]
    {dIll SIll : ι → ZFSet.{u}}
    (_hB : (∀ x ∈ ZFSet.range dIll, x ∉ pA.dom) ∧
          (∀ y ∈ ZFSet.range SIll, y ∉ pA.ran) ∧
          Function.Injective dIll ∧ Function.Injective SIll)
    {x : ZFSet.{u}} (hx : x ∈ pA.dom) :
    ∃ hd : x ∈ (extendFamily pA dIll SIll).dom,
      ((extendFamily pA dIll SIll).toEquiv ⟨x, hd⟩).val = (pA.toEquiv ⟨x, hx⟩).val := by
  have hle : pA ≤ extendFamily pA dIll SIll := le_extendFamily pA dIll SIll
  exact ⟨hle.1 hx, PartialBij.map_eq hle ⟨x, hx⟩⟩

private lemma extendFamily_apply_new (pA : PartialBij.{u}) {ι : Type*} [Small.{u} ι]
    {dIll SIll : ι → ZFSet.{u}}
    (hB : (∀ x ∈ ZFSet.range dIll, x ∉ pA.dom) ∧
          (∀ y ∈ ZFSet.range SIll, y ∉ pA.ran) ∧
          Function.Injective dIll ∧ Function.Injective SIll)
    (i : ι) :
    ∃ hd : dIll i ∈ (extendFamily pA dIll SIll).dom,
      ((extendFamily pA dIll SIll).toEquiv ⟨dIll i, hd⟩).val = SIll i := by
  classical
  unfold extendFamily
  rw [dite_eq_left hB]
  have hnot : dIll i ∉ pA.dom := hB.1 (dIll i) (ZFSet.mem_range.mpr ⟨i, rfl⟩)
  refine ⟨ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨i, rfl⟩)), ?_⟩
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_right hnot]
  have hch : Classical.choose (ZFSet.mem_range.mp
      (ZFSet.mem_range.mpr ⟨i, rfl⟩ : dIll i ∈ ZFSet.range dIll)) = i :=
    hB.2.2.1 (Classical.choose_spec (ZFSet.mem_range.mp
      (ZFSet.mem_range.mpr ⟨i, rfl⟩ : dIll i ∈ ZFSet.range dIll)))
  change SIll (Classical.choose _) = SIll i
  rw [hch]

/-- Extend a partial bijection `p` to solve a single valid Boffa problem `q`.
Returns `p` unchanged if `¬ IsValidProblem p q`. -/
noncomputable def extendBoffa (p : PartialBij.{u}) (q : RawProblem.{u}) :
    PartialBij.{u} := by
  classical
  by_cases hv : IsValidProblem p q
  · rcases q with ⟨X, E_set, T_set, h_set⟩
    let R := decR X E_set
    let T := decT X T_set
    have hcl : IsClosedSubgraph R T := hv.2.2.1
    let h : T → ↥p.dom := Classical.choose hv.2.2.2
    let Xwf := {v : ↥X // IsWFNode R T v}
    let W := {v : ↥X // IsWFNode R T v ∧ v ∉ T}
    have : WellFounded (relXwf R T) := wf_relXwf
    let wfRank : Xwf → Ordinal.{u + 1} := WellFounded.rank (relXwf R T)
    let key : W → Ordinal.{u + 1} × W := fun v => (wfRank ⟨v.val, v.property.1⟩, v)
    let lexR : (Ordinal.{u + 1} × W) → (Ordinal.{u + 1} × W) → Prop :=
      Prod.Lex (· < ·) WellOrderingRel
    let prec : W → W → Prop := fun a b => lexR (key a) (key b)
    have hlex_wf : WellFounded lexR :=
      WellFounded.prod_lex Ordinal.lt_wf (IsWellOrder.wf (r := WellOrderingRel))
    have hprec_wf : WellFounded prec := InvImage.wf key hlex_wf
    have hprec : ∀ v w : W, R v.val w.val → prec w v := fun v w hr =>
      Prod.Lex.left w v (WellFounded.rank_lt_of_rel (r := relXwf R T)
        (a := ⟨w.val, w.property.1⟩) (b := ⟨v.val, v.property.1⟩) ⟨v.property.2, hr⟩)
    let fA := stepAFn hcl p h prec hprec_wf hprec
    let pA := PartialBij.compatUnionWithBase p fun v : W => (fA v).1
    let dA : Xwf → ZFSet.{u} := fun v =>
      if hvT : v.val ∈ T then (h ⟨v.val, hvT⟩).val else (fA ⟨v.val, v.property, hvT⟩).2
    let Xill := {v : ↥X // ¬ IsWFNode R T v}
    have : Small.{u} Xill :=
      small_of_injective (f := fun v : Xill => v.val) (fun _ _ heq => Subtype.ext heq)
    let lam : Ordinal.{u} := pA.supRank + 2
    let ordIdx : Xill → Ordinal.{u} := fun v =>
      Ordinal.typein WellOrderingRel (equivShrink.{u} Xill v)
    let dIll : Xill → ZFSet.{u} := fun v => ZFSet.vonNeumann (lam + ordIdx v)
    let d : ↥X → ZFSet.{u} := fun v =>
      if hwfv : IsWFNode R T v then dA ⟨v, hwfv⟩ else dIll ⟨v, hwfv⟩
    let SIll : Xill → ZFSet.{u} := fun v =>
      ZFSet.range fun w : {w : ↥X // R v.val w} => d w.val
    exact extendFamily pA dIll SIll
  · exact p

open Classical in
private lemma stepAFn_props {X E_set T_set : ZFSet.{u}}
    (hcl : IsClosedSubgraph (decR X E_set) (decT X T_set))
    (p : PartialBij.{u}) (h : decT X T_set → ↥p.dom)
    (prec : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} →
      {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set} → Prop)
    (hwf : WellFounded prec)
    (htri : ∀ a b, prec a b ∨ a = b ∨ prec b a)
    (hprec : ∀ v w, decR X E_set v.val w.val → prec w v)
    (v : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v ∧ v ∉ decT X T_set}) :
    let fA := stepAFn hcl p h prec hwf hprec
    let dA : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v} → ZFSet.{u} := fun u =>
      if huT : u.val ∈ decT X T_set then (h ⟨u.val, huT⟩).val else (fA ⟨u.val, u.property, huT⟩).2
    p ≤ (fA v).1 ∧
    (∀ w, prec w v → (fA w).1 ≤ (fA v).1) ∧
    ∃ hd : (fA v).2 ∈ (fA v).1.dom,
      ((fA v).1.toEquiv ⟨(fA v).2, hd⟩).val =
        ZFSet.range fun w : {w : ↥X // decR X E_set v.val w} =>
          dA ⟨w.val, isWFNode_child hcl v.property.1 w.property⟩ := by
  classical
  refine hwf.induction
    (C := fun v =>
      let fA := stepAFn hcl p h prec hwf hprec
      let dA : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v} → ZFSet.{u} := fun u =>
        if huT : u.val ∈ decT X T_set then (h ⟨u.val, huT⟩).val else (fA ⟨u.val, u.property, huT⟩).2
      p ≤ (fA v).1 ∧
      (∀ w, prec w v → (fA w).1 ≤ (fA v).1) ∧
      ∃ hd : (fA v).2 ∈ (fA v).1.dom,
        ((fA v).1.toEquiv ⟨(fA v).2, hd⟩).val =
          ZFSet.range fun w : {w : ↥X // decR X E_set v.val w} =>
            dA ⟨w.val, isWFNode_child hcl v.property.1 w.property⟩) v fun v ih => ?_
  let fA := stepAFn hcl p h prec hwf hprec
  have hcomp : ∀ a b : {w // prec w v},
      (fA a.val).1 ≤ (fA b.val).1 ∨ (fA b.val).1 ≤ (fA a.val).1 := by
    intro a b
    rcases htri a.val b.val with hab | hab | hba
    · exact Or.inl ((ih b.val b.property).2.1 a.val hab)
    · exact Or.inl (by simp [hab])
    · exact Or.inr ((ih a.val a.property).2.1 b.val hba)
  have hc := PartialBij.pairwiseCompat_option_of_chain
    (fun w : {w // prec w v} => (ih w.val w.property).1) hcomp
  let pPrev := PartialBij.compatUnionWithBase p fun w : {w // prec w v} => (fA w.val).1
  let dA : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v} → ZFSet.{u} := fun u =>
    if huT : u.val ∈ decT X T_set then (h ⟨u.val, huT⟩).val else (fA ⟨u.val, u.property, huT⟩).2
  let S_v := ZFSet.range fun w : {w : ↥X // decR X E_set v.val w} =>
    dA ⟨w.val, isWFNode_child hcl v.property.1 w.property⟩
  have hfA_eq : fA v = if hran : S_v ∈ pPrev.ran then
      (pPrev, (pPrev.toEquiv.symm ⟨S_v, hran⟩).val)
    else
      (pPrev.extendOne pPrev.freshSet S_v pPrev.freshSet_notMem_dom hran, pPrev.freshSet) := by
    conv_lhs => dsimp only [fA]; rw [stepAFn, WellFounded.fix_eq]
    rfl
  change p ≤ (fA v).1 ∧
    (∀ w, prec w v → (fA w).1 ≤ (fA v).1) ∧
    ∃ hd : (fA v).2 ∈ (fA v).1.dom, ((fA v).1.toEquiv ⟨(fA v).2, hd⟩).val = S_v
  rw [hfA_eq]
  by_cases hran : S_v ∈ pPrev.ran
  · rw [dite_eq_left hran]
    refine ⟨PartialBij.base_le_compatUnionWithBase hc,
      fun w hw => PartialBij.le_compatUnionWithBase hc ⟨w, hw⟩,
      (pPrev.toEquiv.symm ⟨S_v, hran⟩).property, ?_⟩
    simp
  · rw [dite_eq_right hran]
    refine ⟨(PartialBij.base_le_compatUnionWithBase hc).trans
        (PartialBij.le_extendOne _ _ _ pPrev.freshSet_notMem_dom hran),
      fun w hw => (PartialBij.le_compatUnionWithBase hc ⟨w, hw⟩).trans
        (PartialBij.le_extendOne _ _ _ pPrev.freshSet_notMem_dom hran),
      PartialBij.mem_dom_extendOne_self _ _ _ pPrev.freshSet_notMem_dom hran,
      PartialBij.extendOne_apply_self _ _ _ pPrev.freshSet_notMem_dom hran⟩

private lemma extendBoffa_le (p : PartialBij.{u}) (q : RawProblem.{u}) :
    p ≤ extendBoffa p q := by
  classical
  by_cases hv : IsValidProblem p q
  · rcases q with ⟨X, E_set, T_set, h_set⟩
    let R := decR X E_set
    let T := decT X T_set
    have hcl : IsClosedSubgraph R T := hv.2.2.1
    let h : T → ↥p.dom := Classical.choose hv.2.2.2
    let Xwf := {v : ↥X // IsWFNode R T v}
    let W := {v : ↥X // IsWFNode R T v ∧ v ∉ T}
    have : WellFounded (relXwf R T) := wf_relXwf
    let wfRank : Xwf → Ordinal.{u + 1} := WellFounded.rank (relXwf R T)
    let key : W → Ordinal.{u + 1} × W := fun v => (wfRank ⟨v.val, v.property.1⟩, v)
    let lexR : (Ordinal.{u + 1} × W) → (Ordinal.{u + 1} × W) → Prop :=
      Prod.Lex (· < ·) WellOrderingRel
    let prec : W → W → Prop := fun a b => lexR (key a) (key b)
    have hlex_wf : WellFounded lexR :=
      WellFounded.prod_lex Ordinal.lt_wf (IsWellOrder.wf (r := WellOrderingRel))
    have hprec_wf : WellFounded prec := InvImage.wf key hlex_wf
    have htri : ∀ a b : W, prec a b ∨ a = b ∨ prec b a := by
      intro a b
      rcases lt_trichotomy
          (wfRank ⟨a.val, a.property.1⟩) (wfRank ⟨b.val, b.property.1⟩) with hlt | heq | hgt
      · exact Or.inl (Prod.Lex.left a b hlt)
      · rcases trichotomous_of WellOrderingRel a b with hab | hab | hba
        · exact Or.inl (by dsimp [prec, lexR, key]; rw [heq]; exact Prod.Lex.right _ hab)
        · exact Or.inr (Or.inl hab)
        · exact Or.inr (Or.inr (by dsimp [prec, lexR, key]; rw [heq]; exact Prod.Lex.right _ hba))
      · exact Or.inr (Or.inr (Prod.Lex.left b a hgt))
    have hprec : ∀ v w : W, R v.val w.val → prec w v := fun v w hr =>
      Prod.Lex.left w v (WellFounded.rank_lt_of_rel (r := relXwf R T)
        (a := ⟨w.val, w.property.1⟩) (b := ⟨v.val, v.property.1⟩) ⟨v.property.2, hr⟩)
    let fA := stepAFn hcl p h prec hprec_wf hprec
    have hstepA : ∀ v : W, p ≤ (fA v).1 ∧ ∀ w, prec w v → (fA w).1 ≤ (fA v).1 := fun v => by
      have hp := stepAFn_props hcl p h prec hprec_wf htri hprec v
      exact ⟨hp.1, hp.2.1⟩
    have hcA := PartialBij.pairwiseCompat_option_of_chain
      (fun v : W => (hstepA v).1)
      (fun a b => by
        rcases htri a b with hab | hab | hba
        · exact Or.inl ((hstepA b).2 a hab)
        · exact Or.inl (by simp [hab])
        · exact Or.inr ((hstepA a).2 b hba))
    let pA := PartialBij.compatUnionWithBase p fun v : W => (fA v).1
    have hp_le_pA : p ≤ pA := PartialBij.base_le_compatUnionWithBase hcA
    change p ≤ extendBoffa p (X, E_set, T_set, h_set)
    unfold extendBoffa
    rw [dite_eq_left hv]
    exact hp_le_pA.trans (le_extendFamily pA _ _)
  · unfold extendBoffa
    rw [dite_eq_right hv]

/-- Helper proving injectivity of a Step A decoration `dA` on `X_wf` by well-founded induction on
`max (wfRank v₁) (wfRank v₂)`. -/
private lemma stepA_inj_aux {X E_set T_set : ZFSet.{u}} {pA : PartialBij.{u}}
    (hext : IsExtensionalGraph (decR X E_set))
    (hcl : IsClosedSubgraph (decR X E_set) (decT X T_set))
    {dA : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v} → ZFSet.{u}}
    (hT_inj : ∀ v₁ v₂ : {v : ↥X // IsWFNode (decR X E_set) (decT X T_set) v},
      v₁.val ∈ decT X T_set → v₂.val ∈ decT X T_set → dA v₁ = dA v₂ → v₁ = v₂)
    (hdA_mem : ∀ v, dA v ∈ pA.dom)
    (hdA_dec : ∀ v,
      (pA.toEquiv ⟨dA v, hdA_mem v⟩).val =
        ZFSet.range fun w : {w : ↥X // decR X E_set v.val w} =>
          dA ⟨w.val, isWFNode_child hcl v.property w.property⟩) :
    Function.Injective dA := by
  let R := decR X E_set
  let T := decT X T_set
  let Xwf := {v : ↥X // IsWFNode R T v}
  have : WellFounded (relXwf R T) := wf_relXwf
  let wfRank : Xwf → Ordinal.{u + 1} := WellFounded.rank (relXwf R T)
  have hwfRank_zero : ∀ u : Xwf, u.val ∈ T → wfRank u = 0 := fun u huT => by
    apply le_antisymm _ zero_le
    change WellFounded.rank (relXwf R T) u ≤ 0
    rw [WellFounded.rank_eq]
    exact Ordinal.iSup_le fun ⟨_, hw⟩ => absurd huT hw.1
  have hkey : ∀ α : Ordinal.{u + 1}, ∀ v₁ v₂ : Xwf,
      max (wfRank v₁) (wfRank v₂) = α → dA v₁ = dA v₂ → v₁ = v₂ := by
    intro α
    refine Ordinal.lt_wf.induction
      (motive := fun α => ∀ v₁ v₂ : Xwf,
        max (wfRank v₁) (wfRank v₂) = α → dA v₁ = dA v₂ → v₁ = v₂)
      α fun α ih v₁ v₂ hmax heq => ?_
    by_cases hT : v₁.val ∈ T ∧ v₂.val ∈ T
    · exact hT_inj v₁ v₂ hT.1 hT.2 heq
    · have hS_eq :
          ZFSet.range (fun w : {w : ↥X // R v₁.val w} =>
            dA ⟨w.val, isWFNode_child hcl v₁.property w.property⟩) =
          ZFSet.range (fun w : {w : ↥X // R v₂.val w} =>
            dA ⟨w.val, isWFNode_child hcl v₂.property w.property⟩) := by
        rw [← hdA_dec v₁, ← hdA_dec v₂]
        exact congrArg (fun x : ↥pA.dom => (pA.toEquiv x).val) (Subtype.ext heq)
      have hdir : ∀ (a b : Xwf), ¬ (a.val ∈ T ∧ b.val ∈ T) → max (wfRank a) (wfRank b) = α →
          (ZFSet.range (fun w : {w : ↥X // R a.val w} =>
              dA ⟨w.val, isWFNode_child hcl a.property w.property⟩) =
           ZFSet.range (fun w : {w : ↥X // R b.val w} =>
              dA ⟨w.val, isWFNode_child hcl b.property w.property⟩)) →
          ∀ w : ↥X, R a.val w → R b.val w := by
        intro a b hnab hm hSr w hw
        have hmem : dA ⟨w, isWFNode_child hcl a.property hw⟩ ∈
            ZFSet.range (fun u : {u : ↥X // R b.val u} =>
              dA ⟨u.val, isWFNode_child hcl b.property u.property⟩) := by
          rw [← hSr]
          exact ZFSet.mem_range.mpr ⟨⟨w, hw⟩, rfl⟩
        rcases ZFSet.mem_range.mp hmem with ⟨⟨w', hw'⟩, hdw⟩
        let wa : Xwf := ⟨w, isWFNode_child hcl a.property hw⟩
        let wb : Xwf := ⟨w', isWFNode_child hcl b.property hw'⟩
        have hrank_a : wfRank wa < α := by
          by_cases haT : a.val ∈ T
          · have hbT : b.val ∉ T := fun hbT => hnab ⟨haT, hbT⟩
            have hwb_lt : wfRank wb < wfRank b :=
              WellFounded.rank_lt_of_rel (r := relXwf R T) (a := wb) (b := b) ⟨hbT, hw'⟩
            rw [hwfRank_zero wa (hcl a.val haT w hw), ← hm]
            exact lt_of_le_of_lt zero_le (lt_of_lt_of_le hwb_lt (le_max_right _ _))
          · exact lt_of_lt_of_le
              (WellFounded.rank_lt_of_rel (r := relXwf R T) (a := wa) (b := a) ⟨haT, hw⟩)
              (by rw [← hm]; exact le_max_left _ _)
        have hrank_b : wfRank wb < α := by
          by_cases hbT : b.val ∈ T
          · have haT : a.val ∉ T := fun haT => hnab ⟨haT, hbT⟩
            have hwa_lt : wfRank wa < wfRank a :=
              WellFounded.rank_lt_of_rel (r := relXwf R T) (a := wa) (b := a) ⟨haT, hw⟩
            rw [hwfRank_zero wb (hcl b.val hbT w' hw'), ← hm]
            exact lt_of_le_of_lt zero_le (lt_of_lt_of_le hwa_lt (le_max_left _ _))
          · exact lt_of_lt_of_le
              (WellFounded.rank_lt_of_rel (r := relXwf R T) (a := wb) (b := b) ⟨hbT, hw'⟩)
              (by rw [← hm]; exact le_max_right _ _)
        have hweq := ih (max (wfRank wa) (wfRank wb)) (max_lt hrank_a hrank_b) wa wb rfl hdw.symm
        have hww' : w = w' := congrArg (fun x : Xwf => x.val) hweq
        exact hww' ▸ hw'
      exact Subtype.ext (hext v₁.val v₂.val fun w =>
        ⟨hdir v₁ v₂ hT hmax hS_eq w,
         hdir v₂ v₁ (fun ⟨h2, h1⟩ => hT ⟨h1, h2⟩) (by rw [max_comm]; exact hmax) hS_eq.symm w⟩)
  exact fun v₁ v₂ heq => hkey (max (wfRank v₁) (wfRank v₂)) v₁ v₂ rfl heq

/-- Full specification of `extendBoffa`: when `q = (X, E_set, T_set, h_set)` is a valid
`p`-compatible problem witnessed by `h`, `extendBoffa p q` extends `p` and contains an injective
decoration `d : ↥X → ZFSet.{u}` extending `h` with exact `(extendBoffa p q)`-decoration. -/
private theorem extendBoffa_spec {p : PartialBij.{u}} {X E_set T_set h_set : ZFSet.{u}}
    (hsub : T_set ⊆ X)
    (hext : IsExtensionalGraph (decR X E_set))
    (hcl : IsClosedSubgraph (decR X E_set) (decT X T_set))
    (h : decT X T_set → ↥p.dom)
    (hhinj : Function.Injective h)
    (hhset : ∀ z, z ∈ h_set ↔ ∃ t : decT X T_set, z = ZFSet.pair t.val.val (h t).val)
    (hhdec : ∀ t : decT X T_set,
      (p.toEquiv (h t)).val =
        ZFSet.range fun w : {w : decT X T_set // decR X E_set t.val w.val} => (h w.val).val) :
    ∃ d : ↥X → ZFSet.{u},
      Function.Injective d ∧
      (∀ t : decT X T_set, d t.val = (h t).val) ∧
      (∀ v : ↥X, ∃ hd : d v ∈ (extendBoffa p (X, E_set, T_set, h_set)).dom,
        ((extendBoffa p (X, E_set, T_set, h_set)).toEquiv ⟨d v, hd⟩).val =
          ZFSet.range fun w : {w : ↥X // decR X E_set v w} => d w.val) := by
  classical
  have hv : IsValidProblem p (X, E_set, T_set, h_set) :=
    ⟨hsub, hext, hcl, h, hhinj, hhset, hhdec⟩
  let h' : decT X T_set → ↥p.dom := Classical.choose hv.2.2.2
  have hh'_spec := Classical.choose_spec hv.2.2.2
  have hh_eq : h' = h := by
    funext t
    have hmem : ZFSet.pair t.val.val (h' t).val ∈ h_set := (hh'_spec.2.1 _).mpr ⟨t, rfl⟩
    rcases (hhset _).mp hmem with ⟨t', ht'⟩
    rcases ZFSet.pair_inj.mp ht' with ⟨h1, h2⟩
    have htt : t = t' := Subtype.ext (Subtype.ext h1)
    subst htt
    exact Subtype.ext h2
  let R := decR X E_set
  let T := decT X T_set
  let Xwf := {v : ↥X // IsWFNode R T v}
  let W := {v : ↥X // IsWFNode R T v ∧ v ∉ T}
  have : WellFounded (relXwf R T) := wf_relXwf
  let wfRank : Xwf → Ordinal.{u + 1} := WellFounded.rank (relXwf R T)
  let key : W → Ordinal.{u + 1} × W := fun v => (wfRank ⟨v.val, v.property.1⟩, v)
  let lexR : (Ordinal.{u + 1} × W) → (Ordinal.{u + 1} × W) → Prop :=
    Prod.Lex (· < ·) WellOrderingRel
  let prec : W → W → Prop := fun a b => lexR (key a) (key b)
  have hlex_wf : WellFounded lexR :=
    WellFounded.prod_lex Ordinal.lt_wf (IsWellOrder.wf (r := WellOrderingRel))
  have hprec_wf : WellFounded prec := InvImage.wf key hlex_wf
  have htri : ∀ a b : W, prec a b ∨ a = b ∨ prec b a := by
    intro a b
    rcases lt_trichotomy
        (wfRank ⟨a.val, a.property.1⟩) (wfRank ⟨b.val, b.property.1⟩) with hlt | heq | hgt
    · exact Or.inl (Prod.Lex.left a b hlt)
    · rcases trichotomous_of WellOrderingRel a b with hab | hab | hba
      · exact Or.inl (by dsimp [prec, lexR, key]; rw [heq]; exact Prod.Lex.right _ hab)
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inr (by dsimp [prec, lexR, key]; rw [heq]; exact Prod.Lex.right _ hba))
    · exact Or.inr (Or.inr (Prod.Lex.left b a hgt))
  have hprec : ∀ v w : W, R v.val w.val → prec w v := fun v w hr =>
    Prod.Lex.left w v (WellFounded.rank_lt_of_rel (r := relXwf R T)
      (a := ⟨w.val, w.property.1⟩) (b := ⟨v.val, v.property.1⟩) ⟨v.property.2, hr⟩)
  let fA := stepAFn hv.2.2.1 p h' prec hprec_wf hprec
  have hprops : ∀ v : W,
      p ≤ (fA v).1 ∧ (∀ w, prec w v → (fA w).1 ≤ (fA v).1) ∧
      ∃ hd : (fA v).2 ∈ (fA v).1.dom,
        ((fA v).1.toEquiv ⟨(fA v).2, hd⟩).val =
          ZFSet.range fun w : {w : ↥X // R v.val w} =>
            if hwT : w.val ∈ T then (h' ⟨w.val, hwT⟩).val
            else (fA ⟨w.val, isWFNode_child hv.2.2.1 v.property.1 w.property, hwT⟩).2 :=
    fun v => stepAFn_props hv.2.2.1 p h' prec hprec_wf htri hprec v
  have hcA := PartialBij.pairwiseCompat_option_of_chain
    (fun v : W => (hprops v).1)
    (fun a b => by
      rcases htri a b with hab | hab | hba
      · exact Or.inl ((hprops b).2.1 a hab)
      · exact Or.inl (by simp [hab])
      · exact Or.inr ((hprops a).2.1 b hba))
  let pA := PartialBij.compatUnionWithBase p fun v : W => (fA v).1
  have hp_le_pA : p ≤ pA := PartialBij.base_le_compatUnionWithBase hcA
  let dA : Xwf → ZFSet.{u} := fun v =>
    if hvT : v.val ∈ T then (h' ⟨v.val, hvT⟩).val else (fA ⟨v.val, v.property, hvT⟩).2
  have hdA_mem : ∀ v : Xwf, dA v ∈ pA.dom := by
    intro v
    by_cases hvT : v.val ∈ T
    · simp only [dA, dite_eq_left hvT]
      exact hp_le_pA.1 (h' ⟨v.val, hvT⟩).property
    · simp only [dA, dite_eq_right hvT]
      exact (PartialBij.le_compatUnionWithBase hcA ⟨v.val, v.property, hvT⟩).1
        (hprops ⟨v.val, v.property, hvT⟩).2.2.choose
  have hdA_dec : ∀ v : Xwf,
      (pA.toEquiv ⟨dA v, hdA_mem v⟩).val =
        ZFSet.range fun w : {w : ↥X // R v.val w} =>
          dA ⟨w.val, isWFNode_child hv.2.2.1 v.property w.property⟩ := by
    intro v
    by_cases hvT : v.val ∈ T
    · have hle_eq : (pA.toEquiv ⟨dA v, hdA_mem v⟩).val = (p.toEquiv (h' ⟨v.val, hvT⟩)).val := by
        have := PartialBij.map_eq hp_le_pA (h' ⟨v.val, hvT⟩)
        simpa [dA, hvT] using this
      rw [hle_eq, hh'_spec.2.2 ⟨v.val, hvT⟩]
      ext z
      simp only [ZFSet.mem_range]
      constructor
      · rintro ⟨⟨⟨w, hwT⟩, hr⟩, rfl⟩
        exact ⟨⟨w, hr⟩, by dsimp only [dA]; rw [dite_eq_left hwT]⟩
      · rintro ⟨⟨w, hr⟩, rfl⟩
        have hwT : w ∈ T := hv.2.2.1 v.val hvT w hr
        exact ⟨⟨⟨w, hwT⟩, hr⟩, by dsimp only [dA]; rw [dite_eq_left hwT]⟩
    · let wv : W := ⟨v.val, v.property, hvT⟩
      have hhd := (hprops wv).2.2.choose
      have hheq := (hprops wv).2.2.choose_spec
      have hle_eq :
          (pA.toEquiv ⟨dA v, hdA_mem v⟩).val = ((fA wv).1.toEquiv ⟨(fA wv).2, hhd⟩).val := by
        have := PartialBij.map_eq (PartialBij.le_compatUnionWithBase hcA wv) ⟨(fA wv).2, hhd⟩
        simpa [dA, hvT, wv] using this
      rw [hle_eq, hheq]
  have hdA_inj : Function.Injective dA :=
    stepA_inj_aux hext hv.2.2.1 (fun v₁ v₂ h1 h2 heq => by
      change v₁.val ∈ T at h1
      change v₂.val ∈ T at h2
      simp only [dA, dite_eq_left h1, dite_eq_left h2] at heq
      exact Subtype.ext (congrArg (fun x : ↥T => x.val) (hh'_spec.1 (Subtype.ext heq))))
      hdA_mem hdA_dec
  let Xill := {v : ↥X // ¬ IsWFNode R T v}
  have : Small.{u} Xill :=
    small_of_injective (f := fun v : Xill => v.val) (fun _ _ heq => Subtype.ext heq)
  let lam : Ordinal.{u} := pA.supRank + 2
  let ordIdx : Xill → Ordinal.{u} := fun v =>
    Ordinal.typein WellOrderingRel (equivShrink.{u} Xill v)
  let dIll : Xill → ZFSet.{u} := fun v => ZFSet.vonNeumann (lam + ordIdx v)
  have hdIll_inj : Function.Injective dIll := fun _ _ heq =>
    (equivShrink.{u} Xill).injective
      (Ordinal.typein_injective WellOrderingRel (add_left_cancel (ZFSet.vonNeumann_injective heq)))
  have hdIll_notMem_dom : ∀ x ∈ ZFSet.range dIll, x ∉ pA.dom := by
    rintro x hx; rcases ZFSet.mem_range.mp hx with ⟨v, rfl⟩
    exact PartialBij.notMem_dom_of_supRank_le
      (by rw [ZFSet.rank_vonNeumann]; exact le_trans le_self_add le_self_add)
  let d : ↥X → ZFSet.{u} := fun v =>
    if hwfv : IsWFNode R T v then dA ⟨v, hwfv⟩ else dIll ⟨v, hwfv⟩
  have hd_inj : Function.Injective d := fun v₁ v₂ heq => by
    by_cases h1 : IsWFNode R T v₁ <;> by_cases h2 : IsWFNode R T v₂ <;>
      simp only [d, h1, h2, ↓reduceDIte] at heq
    · exact congrArg Subtype.val (hdA_inj heq)
    · exact absurd (heq ▸ hdA_mem ⟨v₁, h1⟩)
        (hdIll_notMem_dom _ (ZFSet.mem_range.mpr ⟨⟨v₂, h2⟩, rfl⟩))
    · exact absurd (heq.symm ▸ hdA_mem ⟨v₂, h2⟩)
        (hdIll_notMem_dom _ (ZFSet.mem_range.mpr ⟨⟨v₁, h1⟩, rfl⟩))
    · exact congrArg Subtype.val (hdIll_inj heq)
  let SIll : Xill → ZFSet.{u} := fun v =>
    ZFSet.range fun w : {w : ↥X // R v.val w} => d w.val
  have hSIll_notMem_ran : ∀ y ∈ ZFSet.range SIll, y ∉ pA.ran := by
    rintro y hy; rcases ZFSet.mem_range.mp hy with ⟨v, rfl⟩
    rcases exists_ill_child v.property with ⟨w, hwR, hwn⟩
    have hlt := ZFSet.rank_lt_of_mem (ZFSet.mem_range.mpr ⟨⟨w, hwR⟩, by simp [d, hwn]⟩ :
      dIll ⟨w, hwn⟩ ∈ SIll v)
    rw [ZFSet.rank_vonNeumann] at hlt
    exact PartialBij.notMem_ran_of_supRank_le
      (le_of_lt (lt_of_le_of_lt (le_trans le_self_add le_self_add) hlt))
  have hSIll_inj : Function.Injective SIll := fun v₁ v₂ heq => Subtype.ext (hext _ _ fun w =>
    ⟨fun hw => by
        have hmem : d w ∈ SIll v₂ := heq ▸ ZFSet.mem_range.mpr ⟨⟨w, hw⟩, rfl⟩
        rcases ZFSet.mem_range.mp hmem with ⟨⟨w', hw'⟩, hdw⟩
        exact (hd_inj hdw.symm) ▸ hw',
     fun hw => by
        have hmem : d w ∈ SIll v₁ := heq.symm ▸ ZFSet.mem_range.mpr ⟨⟨w, hw⟩, rfl⟩
        rcases ZFSet.mem_range.mp hmem with ⟨⟨w', hw'⟩, hdw⟩
        exact (hd_inj hdw.symm) ▸ hw'⟩)
  have hB : (∀ x ∈ ZFSet.range dIll, x ∉ pA.dom) ∧ (∀ y ∈ ZFSet.range SIll, y ∉ pA.ran) ∧
      Function.Injective dIll ∧ Function.Injective SIll :=
    ⟨hdIll_notMem_dom, hSIll_notMem_ran, hdIll_inj, hSIll_inj⟩
  refine ⟨d, hd_inj, fun t => by
    dsimp only [d]; rw [dite_eq_left (IsWFNode.of_mem_T t.property)]; simp [dA, hh_eq], fun v => ?_⟩
  rw [show extendBoffa p (X, E_set, T_set, h_set) = extendFamily pA dIll SIll from by
    unfold extendBoffa; rw [dite_eq_left hv]]
  by_cases hwfv : IsWFNode R T v
  · have hmemA : d v ∈ pA.dom := by simpa [d, hwfv] using hdA_mem ⟨v, hwfv⟩
    rcases extendFamily_apply_old pA hB hmemA with ⟨hdm, hdeq⟩
    refine ⟨hdm, ?_⟩
    rw [hdeq, show (pA.toEquiv ⟨d v, hmemA⟩).val =
        (pA.toEquiv ⟨dA ⟨v, hwfv⟩, hdA_mem ⟨v, hwfv⟩⟩).val from by
      congr 1; exact Subtype.ext (by simp [d, hwfv]), hdA_dec ⟨v, hwfv⟩]
    ext z; simp only [ZFSet.mem_range]
    exact ⟨fun ⟨⟨w, hw⟩, h⟩ => ⟨⟨w, hw⟩, by
        dsimp only [d]; rw [dite_eq_left (isWFNode_child hv.2.2.1 hwfv hw)]; exact h⟩,
      fun ⟨⟨w, hw⟩, h⟩ => ⟨⟨w, hw⟩, by
        dsimp only [d] at h; rw [dite_eq_left (isWFNode_child hv.2.2.1 hwfv hw)] at h; exact h⟩⟩
  · let vi : Xill := ⟨v, hwfv⟩
    have hdv : d v = dIll vi := by simp [d, hwfv, vi]
    rcases extendFamily_apply_new pA hB vi with ⟨hdm, hdeq⟩
    exact ⟨hdv ▸ hdm, by rw [show (⟨d v, hdv ▸ hdm⟩ : ↥(extendFamily pA dIll SIll).dom) =
      ⟨dIll vi, hdm⟩ from Subtype.ext hdv, hdeq]⟩

/-! ### §6. Transfinite Sweep (`boffaStage`), `boffaEquiv`, and `boffaMem` -/

noncomputable def forthStep (p : PartialBij.{u}) (x : ZFSet.{u}) : PartialBij.{u} := by
  classical
  exact if hx : x ∈ p.dom then p
    else p.extendOne x p.freshSet hx p.freshSet_notMem_ran

private lemma le_forthStep (p : PartialBij.{u}) (x : ZFSet.{u}) : p ≤ forthStep p x := by
  classical
  unfold forthStep
  split_ifs with hx
  · exact le_rfl
  · exact PartialBij.le_extendOne _ _ _ _ _

private lemma mem_dom_forthStep (p : PartialBij.{u}) (x : ZFSet.{u}) :
    x ∈ (forthStep p x).dom := by
  classical
  unfold forthStep
  split_ifs with hx
  · exact hx
  · exact PartialBij.mem_dom_extendOne_self _ _ _ _ _

noncomputable def backStep (p : PartialBij.{u}) (y : ZFSet.{u}) : PartialBij.{u} := by
  classical
  exact if hy : y ∈ p.ran then p
    else p.extendOne p.freshSet y p.freshSet_notMem_dom hy

private lemma le_backStep (p : PartialBij.{u}) (y : ZFSet.{u}) : p ≤ backStep p y := by
  classical
  unfold backStep
  split_ifs with hy
  · exact le_rfl
  · exact PartialBij.le_extendOne _ _ _ _ _

private lemma mem_ran_backStep (p : PartialBij.{u}) (y : ZFSet.{u}) :
    y ∈ (backStep p y).ran := by
  classical
  unfold backStep
  split_ifs with hy
  · exact hy
  · exact PartialBij.mem_ran_extendOne_self _ _ _ _ _

/-- Problem tuple type restricted to `V_α = ZFSet.vonNeumann α`. -/
abbrev StageProb (α : Ordinal.{u}) : Type (u + 1) :=
  ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α) × ↥(ZFSet.vonNeumann α)

noncomputable def stageProbToRaw {α : Ordinal.{u}} (q : StageProb α) : RawProblem.{u} :=
  (q.1.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val)

noncomputable def stageStep1 (α : Ordinal.{u}) (p₀ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : StageProb α → StageProb α → Prop)
    p₀ (fun p q => extendBoffa p (stageProbToRaw q))

noncomputable def stageStep2 (α : Ordinal.{u}) (p₁ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop)
    p₁ (fun p x => forthStep p x.val)

noncomputable def stageStep3 (α : Ordinal.{u}) (p₂ : PartialBij.{u}) : PartialBij.{u} :=
  PartialBij.sweepChain (WellOrderingRel : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop)
    p₂ (fun p y => backStep p y.val)

/-- The transfinite stage partial bijection at ordinal `α : Ordinal.{u}`. -/
noncomputable def boffaStage : Ordinal.{u} → PartialBij.{u} :=
  WellFounded.fix Ordinal.lt_wf fun α rec =>
    let pPrev := PartialBij.compatUnion fun β : Set.Iio α => rec β.val β.property
    stageStep3 α (stageStep2 α (stageStep1 α pPrev))

private lemma boffaStage_eq (α : Ordinal.{u}) :
    boffaStage α =
      stageStep3 α (stageStep2 α (stageStep1 α
        (PartialBij.compatUnion fun β : Set.Iio α => boffaStage β.val))) := by
  rw [boffaStage, WellFounded.fix_eq]

private lemma stage_le_all (α : Ordinal.{u}) (p₀ : PartialBij.{u}) :
    p₀ ≤ stageStep1 α p₀ ∧
    stageStep1 α p₀ ≤ stageStep2 α (stageStep1 α p₀) ∧
    stageStep2 α (stageStep1 α p₀) ≤ stageStep3 α (stageStep2 α (stageStep1 α p₀)) :=
  ⟨PartialBij.base_le_sweepChain _ _ _ (fun _ _ => extendBoffa_le _ _),
   PartialBij.base_le_sweepChain _ _ _ (fun _ _ => le_forthStep _ _),
   PartialBij.base_le_sweepChain _ _ _ (fun _ _ => le_backStep _ _)⟩

/-- `boffaStage` is monotone across all ordinals `α : Ordinal.{u}`. -/
private lemma boffaStage_mono : Monotone (boffaStage.{u}) := by
  have hind : ∀ γ : Ordinal.{u}, ∀ δ < γ, boffaStage δ ≤ boffaStage γ := by
    intro γ
    refine Ordinal.lt_wf.induction
      (motive := fun γ => ∀ δ < γ, boffaStage δ ≤ boffaStage γ) γ fun γ ih δ hδ => ?_
    have hc : PartialBij.PairwiseCompat fun ξ : Set.Iio γ => boffaStage ξ.val := by
      apply PartialBij.pairwiseCompat_of_comparable
      intro a b
      rcases lt_trichotomy a.val b.val with hab | hab | hba
      · exact Or.inl (ih b.val b.property a.val hab)
      · exact Or.inl (by simp [hab])
      · exact Or.inr (ih a.val a.property b.val hba)
    rw [boffaStage_eq γ]
    have hst := stage_le_all γ (PartialBij.compatUnion fun ξ : Set.Iio γ => boffaStage ξ.val)
    exact (PartialBij.le_compatUnion hc ⟨δ, hδ⟩).trans (hst.1.trans (hst.2.1.trans hst.2.2))
  intro β α hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hind α β hlt

private lemma boffaStage_compat (α β : Ordinal.{u}) :
    boffaStage α ≤ boffaStage β ∨ boffaStage β ≤ boffaStage α := by
  rcases le_total α β with h | h
  · exact Or.inl (boffaStage_mono h)
  · exact Or.inr (boffaStage_mono h)

private lemma mem_dom_boffaStage_of_mem_vonNeumann {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ ZFSet.vonNeumann α) : x ∈ (boffaStage α).dom := by
  rw [boffaStage_eq]
  let p₀ := PartialBij.compatUnion fun β : Set.Iio α => boffaStage β.val
  let p₁ := stageStep1 α p₀
  let r : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop := WellOrderingRel
  have hmem : x ∈ (PartialBij.sweepFn r p₁ (fun p z => forthStep p z.val) ⟨x, hx⟩).dom := by
    rw [PartialBij.sweepFn_eq]
    exact mem_dom_forthStep _ x
  have hle1 : PartialBij.sweepFn r p₁ (fun p z => forthStep p z.val) ⟨x, hx⟩ ≤ stageStep2 α p₁ :=
    PartialBij.sweepFn_le_sweepChain r p₁ _ (fun _ _ => le_forthStep _ _) ⟨x, hx⟩
  have hle2 : stageStep2 α p₁ ≤ stageStep3 α (stageStep2 α p₁) :=
    (stage_le_all α p₀).2.2
  exact hle2.1 (hle1.1 hmem)

private lemma mem_ran_boffaStage_of_mem_vonNeumann {y : ZFSet.{u}} {α : Ordinal.{u}}
    (hy : y ∈ ZFSet.vonNeumann α) : y ∈ (boffaStage α).ran := by
  rw [boffaStage_eq]
  let p₀ := PartialBij.compatUnion fun β : Set.Iio α => boffaStage β.val
  let p₂ := stageStep2 α (stageStep1 α p₀)
  let r : ↥(ZFSet.vonNeumann α) → ↥(ZFSet.vonNeumann α) → Prop := WellOrderingRel
  have hmem : y ∈ (PartialBij.sweepFn r p₂ (fun p z => backStep p z.val) ⟨y, hy⟩).ran := by
    rw [PartialBij.sweepFn_eq]
    exact mem_ran_backStep _ y
  have hle : PartialBij.sweepFn r p₂ (fun p z => backStep p z.val) ⟨y, hy⟩ ≤ stageStep3 α p₂ :=
    PartialBij.sweepFn_le_sweepChain r p₂ _ (fun _ _ => le_backStep _ _) ⟨y, hy⟩
  exact PartialBij.ran_sub hle hmem

lemma mem_dom_boffaStage_succ (x : ZFSet.{u}) :
    x ∈ (boffaStage (x.rank + 1)).dom :=
  mem_dom_boffaStage_of_mem_vonNeumann (ZFSet.mem_vonNeumann.mpr (Order.lt_succ x.rank))

lemma mem_ran_boffaStage_succ (y : ZFSet.{u}) :
    y ∈ (boffaStage (y.rank + 1)).ran :=
  mem_ran_boffaStage_of_mem_vonNeumann (ZFSet.mem_vonNeumann.mpr (Order.lt_succ y.rank))

/-- The global Boffa bijection `boffaEquiv : ZFSet.{u} ≃ ZFSet.{u}` assembled from the
transfinite chain `boffaStage`. -/
noncomputable def boffaEquiv : ZFSet.{u} ≃ ZFSet.{u} where
  toFun x := ((boffaStage (x.rank + 1)).toEquiv ⟨x, mem_dom_boffaStage_succ x⟩).val
  invFun y := ((boffaStage (y.rank + 1)).toEquiv.symm ⟨y, mem_ran_boffaStage_succ y⟩).val
  left_inv x := by
    let y := ((boffaStage (x.rank + 1)).toEquiv ⟨x, mem_dom_boffaStage_succ x⟩).val
    let α := max (x.rank + 1) (y.rank + 1)
    have h1 : boffaStage (x.rank + 1) ≤ boffaStage α := boffaStage_mono (le_max_left _ _)
    have h2 : boffaStage (y.rank + 1) ≤ boffaStage α := boffaStage_mono (le_max_right _ _)
    have hy1 : y ∈ (boffaStage (x.rank + 1)).ran :=
      ((boffaStage (x.rank + 1)).toEquiv ⟨x, mem_dom_boffaStage_succ x⟩).property
    have h_eq1 := PartialBij.symm_eq h1 ⟨y, hy1⟩
    have h_eq2 := PartialBij.symm_eq h2 ⟨y, mem_ran_boffaStage_succ y⟩
    have h_symm_eq : (boffaStage α).toEquiv.symm ⟨y, PartialBij.ran_sub h1 hy1⟩ =
        (boffaStage α).toEquiv.symm ⟨y, PartialBij.ran_sub h2 (mem_ran_boffaStage_succ y)⟩ := rfl
    calc
      ((boffaStage (y.rank + 1)).toEquiv.symm ⟨y, mem_ran_boffaStage_succ y⟩).val
          = ((boffaStage α).toEquiv.symm
              ⟨y, PartialBij.ran_sub h2 (mem_ran_boffaStage_succ y)⟩).val := h_eq2.symm
      _ = ((boffaStage α).toEquiv.symm ⟨y, PartialBij.ran_sub h1 hy1⟩).val := by rw [h_symm_eq]
      _ = ((boffaStage (x.rank + 1)).toEquiv.symm ⟨y, hy1⟩).val := h_eq1
      _ = x := by simp [y]
  right_inv y := by
    let x := ((boffaStage (y.rank + 1)).toEquiv.symm ⟨y, mem_ran_boffaStage_succ y⟩).val
    let α := max (x.rank + 1) (y.rank + 1)
    have h1 : boffaStage (x.rank + 1) ≤ boffaStage α := boffaStage_mono (le_max_left _ _)
    have h2 : boffaStage (y.rank + 1) ≤ boffaStage α := boffaStage_mono (le_max_right _ _)
    have hx2 : x ∈ (boffaStage (y.rank + 1)).dom :=
      ((boffaStage (y.rank + 1)).toEquiv.symm ⟨y, mem_ran_boffaStage_succ y⟩).property
    have h_eq1 := PartialBij.map_eq h1 ⟨x, mem_dom_boffaStage_succ x⟩
    have h_eq2 := PartialBij.map_eq h2 ⟨x, hx2⟩
    have h_map_eq : (boffaStage α).toEquiv ⟨x, h1.1 (mem_dom_boffaStage_succ x)⟩ =
        (boffaStage α).toEquiv ⟨x, h2.1 hx2⟩ := rfl
    calc
      ((boffaStage (x.rank + 1)).toEquiv ⟨x, mem_dom_boffaStage_succ x⟩).val
          = ((boffaStage α).toEquiv ⟨x, h1.1 (mem_dom_boffaStage_succ x)⟩).val := h_eq1.symm
      _ = ((boffaStage α).toEquiv ⟨x, h2.1 hx2⟩).val := by rw [h_map_eq]
      _ = ((boffaStage (y.rank + 1)).toEquiv ⟨x, hx2⟩).val := h_eq2
      _ = y := by simp [x]

private lemma boffaEquiv_apply (x : ZFSet.{u}) :
    boffaEquiv x = ((boffaStage (x.rank + 1)).toEquiv ⟨x, mem_dom_boffaStage_succ x⟩).val := rfl

private lemma boffaEquiv_eq_of_mem_dom {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ (boffaStage α).dom) :
    boffaEquiv x = ((boffaStage α).toEquiv ⟨x, hx⟩).val := by
  rw [boffaEquiv_apply]
  rcases boffaStage_compat (x.rank + 1) α with h | h
  · exact (PartialBij.map_eq h ⟨x, mem_dom_boffaStage_succ x⟩).symm
  · exact PartialBij.map_eq h ⟨x, hx⟩

/-- The membership relation of the full Boffa anti-foundation model `(ZFSet.{u}, boffaMem.{u})`. -/
def boffaMem (x y : ZFSet.{u}) : Prop := x ∈ boffaEquiv y

/-- `(ZFSet.{u}, boffaMem.{u})` satisfies all nine axioms of Aczel's `ZFC⁻`. -/
theorem boffa_zfcMinus : Mirror.ZFCMinusModel ZFSet.{u} (boffaMem.{u}) :=
  permModel_zfcMinus boffaEquiv

/-- `(ZFSet.{u}, boffaMem.{u})` satisfies Boffa's full superuniversality anti-foundation axiom
(`BAFA`). -/
theorem boffa_satisfiesBAFA : SatisfiesBAFA (boffaMem.{u}) := by
  intro V R hext T hcl h hhinj hhdec
  let emb : V → ZFSet.{u} := fun v =>
    ZFSet.vonNeumann (Ordinal.typein WellOrderingRel (equivShrink.{u} V v))
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ heq
    have := Ordinal.typein_injective WellOrderingRel (ZFSet.vonNeumann_injective heq)
    exact (equivShrink.{u} V).injective this
  let X : ZFSet.{u} := ZFSet.range emb
  let E_set : ZFSet.{u} := ZFSet.range fun p : {p : V × V // R p.1 p.2} =>
    ZFSet.pair (emb p.val.1) (emb p.val.2)
  let T_set : ZFSet.{u} := ZFSet.range fun t : T => emb t.val
  let h_set : ZFSet.{u} := ZFSet.range fun t : T => ZFSet.pair (emb t.val) (h t)
  -- Choose a stage ordinal strictly above X, E_set, T_set, h_set, and all (h t).rank + 1.
  let hRankSet : ZFSet.{u} := ZFSet.range fun t : T => h t
  let α : Ordinal.{u} :=
    max (max X.rank E_set.rank) (max T_set.rank (max h_set.rank hRankSet.rank)) + 1 + 1
  have hlt_α : ∀ (m : Ordinal.{u}),
      m ≤ max (max X.rank E_set.rank) (max T_set.rank (max h_set.rank hRankSet.rank)) →
      m < α := fun m hm =>
    lt_of_le_of_lt hm (lt_of_lt_of_le (Order.lt_succ _) (Order.le_succ _))
  have hX_mem : X ∈ ZFSet.vonNeumann α :=
    ZFSet.mem_vonNeumann.mpr (hlt_α _ (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hE_mem : E_set ∈ ZFSet.vonNeumann α :=
    ZFSet.mem_vonNeumann.mpr (hlt_α _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hT_mem : T_set ∈ ZFSet.vonNeumann α :=
    ZFSet.mem_vonNeumann.mpr (hlt_α _ (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hh_mem : h_set ∈ ZFSet.vonNeumann α :=
    ZFSet.mem_vonNeumann.mpr (hlt_α _
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hht_lt : ∀ t : T, (h t).rank + 1 < α := fun t => by
    have hr : (h t).rank < hRankSet.rank :=
      ZFSet.rank_lt_of_mem (ZFSet.mem_range.mpr ⟨t, rfl⟩)
    exact hlt_α _ (le_trans (Order.succ_le_of_lt hr)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  let pPrev := PartialBij.compatUnion fun β : Set.Iio α => boffaStage β.val
  have hcPrev : PartialBij.PairwiseCompat fun β : Set.Iio α => boffaStage β.val :=
    PartialBij.pairwiseCompat_of_comparable fun a b => boffaStage_compat a.val b.val
  have hht_dom : ∀ t : T, h t ∈ pPrev.dom := fun t =>
    (PartialBij.mem_dom_compatUnion_iff hcPrev (h t)).mpr
      ⟨⟨(h t).rank + 1, hht_lt t⟩, mem_dom_boffaStage_succ (h t)⟩
  -- Equivalence between `V` and `↥X`, and `T` and `decT X T_set`.
  have hR_iff : ∀ v w : V,
      decR X E_set ⟨emb v, ZFSet.mem_range.mpr ⟨v, rfl⟩⟩
        ⟨emb w, ZFSet.mem_range.mpr ⟨w, rfl⟩⟩ ↔ R v w := by
    intro v w
    simp only [decR, E_set, ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨v', w'⟩, hr⟩, heq⟩
      rcases ZFSet.pair_inj.mp heq with ⟨h1, h2⟩
      rw [← hemb_inj h1, ← hemb_inj h2]
      exact hr
    · intro hr
      exact ⟨⟨⟨v, w⟩, hr⟩, rfl⟩
  have hT_iff : ∀ v : V,
      (⟨emb v, ZFSet.mem_range.mpr ⟨v, rfl⟩⟩ : ↥X) ∈ decT X T_set ↔ v ∈ T := by
    intro v
    simp only [decT, T_set, ZFSet.mem_range]
    constructor
    · rintro ⟨⟨t, ht⟩, heq⟩
      rwa [← hemb_inj heq]
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hsub_TX : T_set ⊆ X := by
    intro z hz
    rcases ZFSet.mem_range.mp hz with ⟨⟨t, _⟩, rfl⟩
    exact ZFSet.mem_range.mpr ⟨t, rfl⟩
  have hext_X : IsExtensionalGraph (decR X E_set) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hiff
    rcases ZFSet.mem_range.mp ha with ⟨va, rfl⟩
    rcases ZFSet.mem_range.mp hb with ⟨vb, rfl⟩
    apply Subtype.ext
    refine congrArg emb (hext va vb fun w => ?_)
    have := hiff ⟨emb w, ZFSet.mem_range.mpr ⟨w, rfl⟩⟩
    rwa [hR_iff, hR_iff] at this
  have hcl_X : IsClosedSubgraph (decR X E_set) (decT X T_set) := by
    rintro ⟨a, ha⟩ haT ⟨b, hb⟩ hr
    rcases ZFSet.mem_range.mp ha with ⟨va, rfl⟩
    rcases ZFSet.mem_range.mp hb with ⟨vb, rfl⟩
    rw [hT_iff] at haT ⊢
    rw [hR_iff] at hr
    exact hcl va haT vb hr
  let hX : decT X T_set → ↥pPrev.dom := fun t =>
    let v := Classical.choose (ZFSet.mem_range.mp t.val.property)
    have hv_eq : emb v = t.val.val := Classical.choose_spec (ZFSet.mem_range.mp t.val.property)
    have hvT : v ∈ T := (hT_iff v).mp (by
      change emb v ∈ T_set
      rw [hv_eq]
      exact t.property)
    ⟨h ⟨v, hvT⟩, hht_dom ⟨v, hvT⟩⟩
  have hhX_val : ∀ (t : T), ∀ htX : (⟨emb t.val, ZFSet.mem_range.mpr ⟨t.val, rfl⟩⟩ : ↥X) ∈
      decT X T_set, (hX ⟨⟨emb t.val, ZFSet.mem_range.mpr ⟨t.val, rfl⟩⟩, htX⟩).val = h t := by
    intro t htX
    dsimp only [hX]
    have hch : Classical.choose (ZFSet.mem_range.mp
        (ZFSet.mem_range.mpr ⟨t.val, rfl⟩ : emb t.val ∈ X)) = t.val :=
      hemb_inj (Classical.choose_spec (ZFSet.mem_range.mp
        (ZFSet.mem_range.mpr ⟨t.val, rfl⟩ : emb t.val ∈ X)))
    congr 1
    exact Subtype.ext hch
  have hhX_inj : Function.Injective hX := by
    rintro ⟨⟨a, ha⟩, haT⟩ ⟨⟨b, hb⟩, hbT⟩ heq
    rcases ZFSet.mem_range.mp ha with ⟨va, rfl⟩
    rcases ZFSet.mem_range.mp hb with ⟨vb, rfl⟩
    have h1 := hhX_val ⟨va, (hT_iff va).mp haT⟩ haT
    have h2 := hhX_val ⟨vb, (hT_iff vb).mp hbT⟩ hbT
    have hh_eq : h ⟨va, (hT_iff va).mp haT⟩ = h ⟨vb, (hT_iff vb).mp hbT⟩ := by
      rw [← h1, ← h2]
      exact congrArg Subtype.val heq
    have := hhinj hh_eq
    have hvab : va = vb := congrArg Subtype.val this
    subst hvab
    rfl
  have hhX_set : ∀ z, z ∈ h_set ↔ ∃ t : decT X T_set, z = ZFSet.pair t.val.val (hX t).val := by
    intro z
    simp only [h_set, ZFSet.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      have htX : (⟨emb t.val, ZFSet.mem_range.mpr ⟨t.val, rfl⟩⟩ : ↥X) ∈ decT X T_set :=
        (hT_iff t.val).mpr t.property
      exact ⟨⟨⟨emb t.val, ZFSet.mem_range.mpr ⟨t.val, rfl⟩⟩, htX⟩,
        by rw [hhX_val t htX]⟩
    · rintro ⟨⟨⟨a, ha⟩, haT⟩, rfl⟩
      rcases ZFSet.mem_range.mp ha with ⟨va, rfl⟩
      refine ⟨⟨va, (hT_iff va).mp haT⟩, ?_⟩
      rw [hhX_val ⟨va, (hT_iff va).mp haT⟩ haT]
  have hhX_dec : ∀ t : decT X T_set,
      (pPrev.toEquiv (hX t)).val =
        ZFSet.range fun w : {w : decT X T_set // decR X E_set t.val w.val} => (hX w.val).val := by
    rintro ⟨⟨a, ha⟩, haT⟩
    rcases ZFSet.mem_range.mp ha with ⟨va, rfl⟩
    let tv : T := ⟨va, (hT_iff va).mp haT⟩
    have hval := hhX_val tv haT
    have hle_t : boffaStage ((h tv).rank + 1) ≤ pPrev :=
      PartialBij.le_compatUnion hcPrev ⟨(h tv).rank + 1, hht_lt tv⟩
    have hmap : (pPrev.toEquiv (hX ⟨⟨emb va, ha⟩, haT⟩)).val = boffaEquiv (h tv) := by
      have hm := PartialBij.map_eq hle_t ⟨h tv, mem_dom_boffaStage_succ (h tv)⟩
      have hsub_eq : hX ⟨⟨emb va, ha⟩, haT⟩ = ⟨h tv, hle_t.1 (mem_dom_boffaStage_succ (h tv))⟩ :=
        Subtype.ext hval
      rw [hsub_eq, hm, ← boffaEquiv_apply]
    rw [hmap]
    ext z
    rw [show (z ∈ boffaEquiv (h tv)) = boffaMem z (h tv) from rfl, hhdec tv z, ZFSet.mem_range]
    constructor
    · rintro ⟨w, hwT, hr, rfl⟩
      have hwX : (⟨emb w, ZFSet.mem_range.mpr ⟨w, rfl⟩⟩ : ↥X) ∈ decT X T_set :=
        (hT_iff w).mpr hwT
      refine ⟨⟨⟨⟨emb w, ZFSet.mem_range.mpr ⟨w, rfl⟩⟩, hwX⟩, (hR_iff va w).mpr hr⟩, ?_⟩
      exact hhX_val ⟨w, hwT⟩ hwX
    · rintro ⟨⟨⟨⟨b, hb⟩, hbT⟩, hr⟩, rfl⟩
      rcases ZFSet.mem_range.mp hb with ⟨vb, rfl⟩
      have hvbT : vb ∈ T := (hT_iff vb).mp hbT
      refine ⟨vb, hvbT, (hR_iff va vb).mp hr, ?_⟩
      exact hhX_val ⟨vb, hvbT⟩ hbT
  -- Run stage `α`'s `extendBoffa` sweep at `q := (X, E_set, T_set, h_set)`.
  let q : StageProb α := ⟨⟨X, hX_mem⟩, ⟨E_set, hE_mem⟩, ⟨T_set, hT_mem⟩, ⟨h_set, hh_mem⟩⟩
  let rQ : StageProb α → StageProb α → Prop := WellOrderingRel
  let pQ := PartialBij.sweepPrev rQ pPrev (fun p q' => extendBoffa p (stageProbToRaw q')) q
  have hpPrev_le_pQ : pPrev ≤ pQ :=
    PartialBij.base_le_sweepPrev rQ pPrev _ (fun _ _ => extendBoffa_le _ _) q
  let hXQ : decT X T_set → ↥pQ.dom := fun t => ⟨(hX t).val, hpPrev_le_pQ.1 (hX t).property⟩
  have hhXQ_inj : Function.Injective hXQ :=
    fun _ _ heq => hhX_inj (Subtype.ext (congrArg (fun x : ↥pQ.dom => x.val) heq))
  have hhXQ_set : ∀ z, z ∈ h_set ↔ ∃ t : decT X T_set, z = ZFSet.pair t.val.val (hXQ t).val :=
    hhX_set
  have hhXQ_dec : ∀ t : decT X T_set,
      (pQ.toEquiv (hXQ t)).val =
        ZFSet.range fun w : {w : decT X T_set // decR X E_set t.val w.val} => (hXQ w.val).val :=
    fun t => by rw [PartialBij.map_eq hpPrev_le_pQ (hX t), hhX_dec t]
  rcases extendBoffa_spec hsub_TX hext_X hcl_X hXQ hhXQ_inj hhXQ_set hhXQ_dec with
    ⟨dX, hdX_inj, hdX_ext, hdX_dec⟩
  have hle_stage : extendBoffa pQ (X, E_set, T_set, h_set) ≤ boffaStage α := by
    rw [boffaStage_eq α]
    have h1 : extendBoffa pQ (X, E_set, T_set, h_set) =
        PartialBij.sweepFn rQ pPrev (fun p q' => extendBoffa p (stageProbToRaw q')) q := by
      rw [PartialBij.sweepFn_eq]; rfl
    have h2 := PartialBij.sweepFn_le_sweepChain rQ pPrev
      (fun p q' => extendBoffa p (stageProbToRaw q')) (fun _ _ => extendBoffa_le _ _) q
    have hst := stage_le_all α pPrev
    exact h1.le.trans (h2.trans (hst.2.1.trans hst.2.2))
  refine ⟨fun v => dX ⟨emb v, ZFSet.mem_range.mpr ⟨v, rfl⟩⟩,
    fun _ _ heq => hemb_inj (congrArg Subtype.val (hdX_inj heq)),
    fun t => (hdX_ext ⟨⟨emb t.val, ZFSet.mem_range.mpr ⟨t.val, rfl⟩⟩,
      (hT_iff t.val).mpr t.property⟩).trans (hhX_val t ((hT_iff t.val).mpr t.property)),
    fun v z => ?_⟩
  rcases hdX_dec ⟨emb v, ZFSet.mem_range.mpr ⟨v, rfl⟩⟩ with ⟨hdm, hdeq⟩
  have hmem_α : dX ⟨emb v, ZFSet.mem_range.mpr ⟨v, rfl⟩⟩ ∈ (boffaStage α).dom := hle_stage.1 hdm
  change z ∈ boffaEquiv _ ↔ _
  rw [boffaEquiv_eq_of_mem_dom hmem_α, PartialBij.map_eq hle_stage ⟨_, hdm⟩, hdeq, ZFSet.mem_range]
  exact ⟨fun ⟨⟨⟨b, hb⟩, hr⟩, h⟩ => by
      rcases ZFSet.mem_range.mp hb with ⟨vb, rfl⟩; exact ⟨vb, (hR_iff v vb).mp hr, h.symm⟩,
    fun ⟨vb, hr, h⟩ => ⟨⟨⟨emb vb, ZFSet.mem_range.mpr ⟨vb, rfl⟩⟩, (hR_iff v vb).mpr hr⟩, h.symm⟩⟩

/-! ### §7. Direct Consequences for `boffaMem` and Separation of `M1` Models -/

/-- `(ZFSet.{u}, boffaMem.{u})` refutes Foundation. -/
theorem boffa_not_foundation : ¬ Mirror.SatisfiesFoundation (boffaMem.{u}) :=
  not_foundation_of_bafa boffa_satisfiesBAFA

/-- `(ZFSet.{u}, boffaMem.{u})` refutes AFA. -/
theorem boffa_not_afa : ¬ Mirror.SatisfiesAFA (boffaMem.{u}) :=
  not_afa_of_bafa boffa_satisfiesBAFA

/-- `(ZFSet.{u}, boffaMem.{u})` contains a pure 2-cycle. -/
theorem boffa_hasPureTwoCycle : HasPureTwoCycle (boffaMem.{u}) :=
  hasPureTwoCycle_of_bafa boffa_satisfiesBAFA

/-- `(ZFSet.{u}, boffaMem.{u})` has a proper class of Quine atoms. -/
theorem boffa_properClass_quineAtoms : Mirror.HasProperClassOfQuineAtoms (boffaMem.{u}) :=
  properClass_quineAtoms_of_bafa
    (fun u => show Small.{u} {x : ZFSet.{u} // x ∈ boffaEquiv u} from inferInstance)
    boffa_satisfiesBAFA

/-- `(ZFSet.{u}, (· ∈ ·))` contains no pure 2-cycle. -/
theorem zfSet_no_pureTwoCycle : ¬ HasPureTwoCycle (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := by
  rintro ⟨a, b, _, ha, hb⟩
  exact ZFSet.mem_asymm ((ha b).mpr rfl) ((hb a).mpr rfl)

/-- `(ZFSet.{u}, (· ∈ ·))` refutes `BAFA`. -/
theorem zfSet_not_bafa : ¬ SatisfiesBAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) :=
  fun hbafa => zfSet_no_pureTwoCycle (hasPureTwoCycle_of_bafa hbafa)

/-- `(ZFSet.{u}, (· ∈ ·))` refutes `AFA`. -/
theorem zfSet_not_afa : ¬ Mirror.SatisfiesAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := by
  intro hafa
  rcases hafa PUnit.{u + 1} (fun _ _ => True) with ⟨d, hd, _⟩
  exact Mirror.zfSet_no_quineAtom ⟨d PUnit.unit, fun z => by
    rw [hd PUnit.unit z]
    exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨PUnit.unit, trivial, hz⟩⟩⟩

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` contains no pure 2-cycle. -/
theorem hyperset_no_pureTwoCycle :
    ¬ HasPureTwoCycle (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := by
  rintro ⟨a, b, hne, ha, hb⟩
  rcases Mirror.hyperset_afa (ULift.{u} Bool) (fun x y => x.down ≠ y.down) with ⟨d, _, huniq⟩
  let q : Hyperset.{u} PEmpty.{u + 1} := Hyperset.quineAtom
  have hd₁ : (fun x : ULift.{u} Bool => if x.down then b else a) = d :=
    huniq _ fun ⟨x⟩ z => by
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, ha z]
        exact ⟨fun hz => ⟨⟨true⟩, by decide, hz⟩, fun ⟨⟨y⟩, hy, hz⟩ => by
          cases y
          · exact absurd rfl hy
          · exact hz⟩
      · simp only [↓reduceIte, hb z]
        exact ⟨fun hz => ⟨⟨false⟩, by decide, hz⟩, fun ⟨⟨y⟩, hy, hz⟩ => by
          cases y
          · exact hz
          · exact absurd rfl hy⟩
  have hd₂ : (fun _ : ULift.{u} Bool => q) = d :=
    huniq _ fun ⟨x⟩ z => by
      rw [Hyperset.mem_quineAtom_iff z]
      cases x
      · exact ⟨fun hz => ⟨⟨true⟩, by decide, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
      · exact ⟨fun hz => ⟨⟨false⟩, by decide, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
  have h1 : a = q := congrFun (hd₁.trans hd₂.symm) ⟨false⟩
  have h2 : b = q := congrFun (hd₁.trans hd₂.symm) ⟨true⟩
  exact hne (h1.trans h2.symm)

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` refutes `BAFA`. -/
theorem hyperset_not_bafa :
    ¬ SatisfiesBAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) :=
  fun hbafa => hyperset_no_pureTwoCycle (hasPureTwoCycle_of_bafa hbafa)

/-- No Rieger–Bernays target set `Mirror.S α` equals any singleton `{b}`. -/
theorem S_ne_any_singleton (α : Ordinal.{u}) (b : ZFSet.{u}) : Mirror.S α ≠ {b} := by
  intro h
  have h0_lt : (0 : Ordinal.{u}) < Ordinal.omega0 + 1 + α :=
    lt_of_le_of_lt zero_le (by
      rw [← Mirror.rank_S α]
      exact Mirror.rank_S_gt_omega α)
  have h1_lt : (1 : Ordinal.{u}) < Ordinal.omega0 + 1 + α :=
    lt_trans (by simp : (1 : Ordinal.{u}) < Ordinal.omega0) (by
      rw [← Mirror.rank_S α]
      exact Mirror.rank_S_gt_omega α)
  have hv0 : ZFSet.vonNeumann 0 ∈ ({b} : ZFSet.{u}) :=
    h ▸ ZFSet.vonNeumann_mem_of_lt h0_lt
  have hv1 : ZFSet.vonNeumann 1 ∈ ({b} : ZFSet.{u}) :=
    h ▸ ZFSet.vonNeumann_mem_of_lt h1_lt
  have heq : ZFSet.vonNeumann (0 : Ordinal.{u}) = ZFSet.vonNeumann 1 :=
    (ZFSet.mem_singleton.mp hv0).trans (ZFSet.mem_singleton.mp hv1).symm
  exact zero_ne_one (ZFSet.vonNeumann_injective heq)

/-- The Rieger–Bernays model `(ZFSet.{u}, Mirror.rbMem)` contains no pure 2-cycle. -/
theorem rbMem_no_pureTwoCycle : ¬ HasPureTwoCycle (Mirror.rbMem.{u}) := by
  rintro ⟨a, b, hne, ha, hb⟩
  have hpa : Mirror.pi a = {b} := ZFSet.ext fun z => (ha z).trans ZFSet.mem_singleton.symm
  have hpb : Mirror.pi b = {a} := ZFSet.ext fun z => (hb z).trans ZFSet.mem_singleton.symm
  by_cases ha1 : ∃ α : Ordinal.{u}, a = Mirror.S α
  · rcases ha1 with ⟨α, rfl⟩
    rw [Mirror.pi_S] at hpa
    exact hne (ZFSet.singleton_injective hpa)
  · by_cases ha2 : ∃ α : Ordinal.{u}, a = {Mirror.S α}
    · rcases ha2 with ⟨α, rfl⟩
      rw [Mirror.pi_singleton_S] at hpa
      exact S_ne_any_singleton α b hpa
    · rw [Mirror.pi_of_not ha1 ha2] at hpa
      by_cases hb1 : ∃ β : Ordinal.{u}, b = Mirror.S β
      · rcases hb1 with ⟨β, rfl⟩
        rw [Mirror.pi_S] at hpb
        exact ha1 ⟨β, (ZFSet.singleton_injective hpb).symm⟩
      · by_cases hb2 : ∃ β : Ordinal.{u}, b = {Mirror.S β}
        · rcases hb2 with ⟨β, rfl⟩
          rw [Mirror.pi_singleton_S] at hpb
          exact S_ne_any_singleton β a hpb
        · rw [Mirror.pi_of_not hb1 hb2] at hpb
          have hba : b ∈ a := hpa ▸ ZFSet.mem_singleton.mpr rfl
          have hab : a ∈ b := hpb ▸ ZFSet.mem_singleton.mpr rfl
          exact ZFSet.mem_asymm hba hab

/-- The Rieger–Bernays model `(ZFSet.{u}, Mirror.rbMem)` refutes `BAFA`. -/
theorem rbMem_not_bafa : ¬ SatisfiesBAFA (Mirror.rbMem.{u}) :=
  fun hbafa => rbMem_no_pureTwoCycle (hasPureTwoCycle_of_bafa hbafa)

/-! ### §8. Master Four-Universe Separation Tetrad -/

/-- **Four-Universe Separation Tetrad**: over the frozen `Indra.Mirror.ZFCMinusModel` interface,
1. `(ZFSet.{u}, (· ∈ ·))`: `ZFC⁻ + Foundation + ¬AFA + ¬BAFA + ¬HasPureTwoCycle`,
   zero Quine atoms;
2. `(Hyperset.{u} PEmpty, Hyperset.Mem)`: `ZFC⁻ + ¬Foundation + AFA + ¬BAFA + ¬HasPureTwoCycle`,
   unique Quine atom;
3. `(ZFSet.{u}, Mirror.rbMem)`: `ZFC⁻ + ¬Foundation + ¬AFA + ¬BAFA + ¬HasPureTwoCycle`,
   proper class of Quine atoms;
4. `(ZFSet.{u}, boffaMem)`: `ZFC⁻ + ¬Foundation + ¬AFA + BAFA + HasPureTwoCycle`,
   proper class of Quine atoms. -/
theorem foundation_afa_rb_bafa_tetrad :
    (Mirror.ZFCMinusModel ZFSet.{u} (· ∈ ·) ∧
      Mirror.SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ Mirror.SatisfiesAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ SatisfiesBAFA (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ HasPureTwoCycle (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ ∃ q : ZFSet.{u}, Mirror.IsQuineAtom (· ∈ ·) q) ∧
    (Mirror.ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem ∧
      ¬ Mirror.SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      Mirror.SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ SatisfiesBAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ HasPureTwoCycle (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ∃! q : Hyperset.{u} PEmpty.{u + 1}, Mirror.IsQuineAtom Hyperset.Mem q) ∧
    (Mirror.ZFCMinusModel ZFSet.{u} (Mirror.rbMem.{u}) ∧
      ¬ Mirror.SatisfiesFoundation (Mirror.rbMem.{u}) ∧
      ¬ Mirror.SatisfiesAFA (Mirror.rbMem.{u}) ∧
      ¬ SatisfiesBAFA (Mirror.rbMem.{u}) ∧
      ¬ HasPureTwoCycle (Mirror.rbMem.{u}) ∧
      Mirror.HasProperClassOfQuineAtoms (Mirror.rbMem.{u})) ∧
    (Mirror.ZFCMinusModel ZFSet.{u} (boffaMem.{u}) ∧
      ¬ Mirror.SatisfiesFoundation (boffaMem.{u}) ∧
      ¬ Mirror.SatisfiesAFA (boffaMem.{u}) ∧
      SatisfiesBAFA (boffaMem.{u}) ∧
      HasPureTwoCycle (boffaMem.{u}) ∧
      Mirror.HasProperClassOfQuineAtoms (boffaMem.{u})) :=
  ⟨⟨Mirror.zfSet_zfcMinus, Mirror.zfSet_foundation, zfSet_not_afa, zfSet_not_bafa,
      zfSet_no_pureTwoCycle, Mirror.zfSet_no_quineAtom⟩,
   ⟨Mirror.hyperset_zfcMinus, Mirror.hyperset_not_foundation, Mirror.hyperset_afa,
      hyperset_not_bafa, hyperset_no_pureTwoCycle, Mirror.hyperset_unique_quineAtom⟩,
   ⟨Mirror.rbMem_zfcMinus, Mirror.rbMem_not_foundation, Mirror.rbMem_not_afa,
      rbMem_not_bafa, rbMem_no_pureTwoCycle, Mirror.rbMem_properClass_quineAtoms⟩,
   ⟨boffa_zfcMinus, boffa_not_foundation, boffa_not_afa,
      boffa_satisfiesBAFA, boffa_hasPureTwoCycle, boffa_properClass_quineAtoms⟩⟩

end Extensions

end Indra
