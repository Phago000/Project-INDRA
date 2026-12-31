/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Bisim
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Well-Founded Part and Mathlib `ZFSet` Embedding

This module embeds Mathlib's well-founded set universe `ZFSet.{u}` into the hyperset universe
`Hyperset.{u} A` via a constructive structural recursion on `PSet.{u}` (`psetToGraph`, `zfToHyp`),
constructs the inverse map `hypToZF` from `WFPart.{u} A` via `Acc.rec` and `ZFSet.range` using
`small_mem`, and establishes the membership-preserving equivalences:

- `pureWFPartEquivZFSet : PureWFPart.{u} A ≃ ZFSet.{u}`
- `wfPartPEmptyEquivZFSet : WFPart.{u} PEmpty ≃ ZFSet.{u}`

It also proves the descending-chain characterization `isWF_iff_no_descending_chain`.
-/

@[expose] public section

namespace Indra.Hyperset

universe u

variable {A : Type u}

/-- The well-founded part of the hyperset universe (well-founded sets with urelements in `A`). -/
def WFPart (A : Type u) : Type (u + 1) :=
  {x : Hyperset.{u} A // IsWF x}

/-- The pure well-founded part of the hyperset universe (no reachable urelements). -/
def PureWFPart (A : Type u) : Type (u + 1) :=
  {x : Hyperset.{u} A // IsWF x ∧ IsPure x}

/-- The type of members of any hyperset is `u`-small (witnessed by outgoing `MemStep` edges). -/
theorem small_mem (x : Hyperset.{u} A) : Small.{u} {y : Hyperset.{u} A // Mem y x} :=
  Quotient.inductionOn x fun g => by
    let f : {w : g.Node // g.MemStep g.root w} → {y : Hyperset.{u} A // Mem y (mk g)} :=
      fun w => ⟨mk (g.shift w.val), mem_mk_iff.mpr ⟨w.val, w.property, rfl⟩⟩
    refine small_of_surjective (f := f) ?_
    rintro ⟨y, hy⟩
    rcases mem_mk_iff.mp hy with ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- Vertex type of the pure marked graph associated to a pre-set. -/
def PSetNode : PSet.{u} → Type u
  | ⟨α, f⟩ => Option (Σ i : α, PSetNode (f i))

/-- Root vertex of the pure marked graph associated to a pre-set. -/
def psetRoot : (p : PSet.{u}) → PSetNode p
  | ⟨_, _⟩ => none

/-- Directed edge relation of the pure marked graph associated to a pre-set. -/
def psetEdge : (p : PSet.{u}) → PSetNode p → PSetNode p → Prop
  | ⟨_, f⟩, none, some ⟨i, w⟩ => w = psetRoot (f i)
  | ⟨_, f⟩, some ⟨i, w₁⟩, some ⟨j, w₂⟩ => ∃ h : j = i, psetEdge (f i) w₁ (h ▸ w₂)
  | _, _, _ => False

/-- Convert a pre-set into a pure marked graph by structural recursion on `PSet`. -/
def psetToGraph (p : PSet.{u}) : MarkedGraph.{u} A where
  Node := PSetNode p
  edge := psetEdge p
  label := fun _ => none
  root := psetRoot p

private theorem psetToGraph_shift_bisim {α : Type u} (f : α → PSet.{u}) (i : α)
    (w : PSetNode (f i)) :
    MarkedGraph.Bisim
      ((psetToGraph (A := A) ⟨α, f⟩).shift (some ⟨i, w⟩))
      ((psetToGraph (A := A) (f i)).shift w) := by
  refine ⟨fun u v => u = some ⟨i, v⟩, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro _ _ _; rfl
  · rintro _ v u' rfl ⟨_, he⟩
    cases u' with
    | none => exact he.elim
    | some p =>
      rcases p with ⟨j, w₂⟩
      rcases he with ⟨rfl, he'⟩
      exact ⟨w₂, ⟨rfl, he'⟩, rfl⟩
  · rintro _ v w₂ rfl ⟨_, he⟩
    exact ⟨some ⟨i, w₂⟩, ⟨rfl, rfl, he⟩, rfl⟩

/-- Embed a pre-set into the hyperset universe. -/
def psetToHyp (p : PSet.{u}) : Hyperset.{u} A :=
  mk (psetToGraph p)

theorem isSet_psetToHyp (p : PSet.{u}) : IsSet (psetToHyp (A := A) p) := by
  cases p; rfl

theorem mem_psetToHyp_iff {z : Hyperset.{u} A} {α : Type u} {f : α → PSet.{u}} :
    Mem z (psetToHyp (A := A) ⟨α, f⟩) ↔ ∃ i : α, z = psetToHyp (f i) := by
  rw [psetToHyp, mem_mk_iff]
  constructor
  · rintro ⟨v, ⟨_, he⟩, rfl⟩
    cases v with
    | none => exact he.elim
    | some p =>
      rcases p with ⟨i, w⟩
      change w = psetRoot (f i) at he
      subst he
      exact ⟨i, Quotient.sound (psetToGraph_shift_bisim f i _)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨some ⟨i, psetRoot (f i)⟩, ⟨rfl, rfl⟩, ?_⟩
    exact (Quotient.sound (psetToGraph_shift_bisim f i _)).symm

theorem psetToHyp_congr : ∀ {p q : PSet.{u}}, PSet.Equiv p q →
    psetToHyp (A := A) p = psetToHyp (A := A) q
  | ⟨α, f⟩, ⟨β, g⟩, ⟨hfg, hgf⟩ => by
    refine ext_set (isSet_psetToHyp _) (isSet_psetToHyp _) fun z => ?_
    simp only [mem_psetToHyp_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases hfg i with ⟨j, hij⟩
      exact ⟨j, psetToHyp_congr hij⟩
    · rintro ⟨j, rfl⟩
      rcases hgf j with ⟨i, hij⟩
      exact ⟨i, (psetToHyp_congr hij).symm⟩

private theorem psetToHyp_eq_imp_equiv : ∀ {p q : PSet.{u}},
    psetToHyp (A := A) p = psetToHyp (A := A) q → PSet.Equiv p q
  | ⟨α, f⟩, ⟨β, g⟩, h => by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hm : Mem (psetToHyp (A := A) (f i)) (psetToHyp (A := A) ⟨β, g⟩) := by
        rw [← h]; exact mem_psetToHyp_iff.mpr ⟨i, rfl⟩
      rcases mem_psetToHyp_iff.mp hm with ⟨j, hj⟩
      exact ⟨j, psetToHyp_eq_imp_equiv hj⟩
    · have hm : Mem (psetToHyp (A := A) (g j)) (psetToHyp (A := A) ⟨α, f⟩) := by
        rw [h]; exact mem_psetToHyp_iff.mpr ⟨j, rfl⟩
      rcases mem_psetToHyp_iff.mp hm with ⟨i, hi⟩
      exact ⟨i, psetToHyp_eq_imp_equiv hi.symm⟩

/-- Embed Mathlib's well-founded `ZFSet` universe into `Hyperset`. -/
def zfToHyp (s : ZFSet.{u}) : Hyperset.{u} A :=
  Quotient.lift (psetToHyp (A := A)) (fun _ _ h => psetToHyp_congr h) s

theorem isSet_zfToHyp (s : ZFSet.{u}) : IsSet (zfToHyp (A := A) s) :=
  Quotient.inductionOn s fun p => isSet_psetToHyp p

theorem zfToHyp_injective : Function.Injective (zfToHyp (A := A)) := by
  intro s t h
  refine Quotient.inductionOn₂ s t (fun p q h => ?_) h
  exact Quotient.sound (psetToHyp_eq_imp_equiv h)

theorem mem_zfToHyp_elim {z : Hyperset.{u} A} {t : ZFSet.{u}}
    (h : Mem z (zfToHyp (A := A) t)) : ∃ s, s ∈ t ∧ z = zfToHyp s := by
  refine Quotient.inductionOn t (fun p h => ?_) h
  rcases p with ⟨α, f⟩
  rcases mem_psetToHyp_iff.mp h with ⟨i, rfl⟩
  exact ⟨ZFSet.mk (f i), PSet.func_mem ⟨α, f⟩ i, rfl⟩

theorem mem_zfToHyp_iff (s t : ZFSet.{u}) :
    Mem (zfToHyp (A := A) s) (zfToHyp (A := A) t) ↔ s ∈ t := by
  refine Quotient.inductionOn₂ s t fun p q => ?_
  rcases q with ⟨α, f⟩
  change Mem (psetToHyp p) (psetToHyp ⟨α, f⟩) ↔ ∃ i, PSet.Equiv p (f i)
  rw [mem_psetToHyp_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, psetToHyp_eq_imp_equiv hi⟩,
         fun ⟨i, hi⟩ => ⟨i, psetToHyp_congr hi⟩⟩

theorem isWF_zfToHyp (s : ZFSet.{u}) : IsWF (zfToHyp (A := A) s) := by
  induction s using ZFSet.inductionOn with
  | h s ih =>
    refine Acc.intro _ fun z hz => ?_
    rcases mem_zfToHyp_elim hz with ⟨t, ht, rfl⟩
    exact ih t ht

theorem isPure_zfToHyp (s : ZFSet.{u}) : IsPure (zfToHyp (A := A) s) := by
  induction s using ZFSet.inductionOn with
  | h s ih =>
    refine isPure_iff.mpr ⟨isSet_zfToHyp s, fun z hz => ?_⟩
    rcases mem_zfToHyp_elim hz with ⟨t, ht, rfl⟩
    exact ih t ht

/-- Convert a well-founded hyperset into a `ZFSet` by accessibility recursion on `IsWF`. -/
noncomputable def hypToZF (x : Hyperset.{u} A) (hx : IsWF x) : ZFSet.{u} :=
  Acc.rec
    (motive := fun _ _ => ZFSet.{u})
    (fun y _ ih =>
      haveI : Small.{u} {z : Hyperset.{u} A // Mem z y} := small_mem y
      ZFSet.range fun z : {z : Hyperset.{u} A // Mem z y} => ih z.val z.property)
    hx

theorem mem_hypToZF_iff (x : Hyperset.{u} A) (hx : IsWF x) (s : ZFSet.{u}) :
    s ∈ hypToZF x hx ↔ ∃ (y : Hyperset.{u} A) (hy : Mem y x), hypToZF y (hx.inv hy) = s := by
  cases hx with
  | intro _ h =>
    have : Small.{u} {y : Hyperset.{u} A // Mem y x} := small_mem x
    change s ∈ ZFSet.range
      (fun y : {y : Hyperset.{u} A // Mem y x} => hypToZF y.val (h y.val y.property)) ↔ _
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨⟨y, hy⟩, hs⟩ => ⟨y, hy, hs⟩, fun ⟨y, hy, hs⟩ => ⟨⟨y, hy⟩, hs⟩⟩

theorem hypToZF_zfToHyp (s : ZFSet.{u}) :
    hypToZF (zfToHyp (A := A) s) (isWF_zfToHyp s) = s := by
  induction s using ZFSet.inductionOn with
  | h s ih =>
    ext t
    rw [mem_hypToZF_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_zfToHyp_elim hy with ⟨r, hr, rfl⟩
      rwa [ih r hr]
    · intro ht
      exact ⟨zfToHyp t, (mem_zfToHyp_iff t s).mpr ht, ih t ht⟩

theorem zfToHyp_hypToZF (x : Hyperset.{u} A) (hx : IsWF x) (hp : IsPure x) :
    zfToHyp (hypToZF x hx) = x := by
  refine Acc.rec (motive := fun x hx => IsPure x → zfToHyp (hypToZF x hx) = x) ?_ hx hp
  intro x hacc ih hp
  refine ext_set (isSet_zfToHyp _) (isPure_isSet hp) fun z => ?_
  constructor
  · intro hz
    rcases mem_zfToHyp_elim hz with ⟨t, ht, rfl⟩
    rcases (mem_hypToZF_iff x (Acc.intro x hacc) t).mp ht with ⟨y, hy, rfl⟩
    rwa [ih y hy (isPure_of_mem hp hy)]
  · intro hz
    have hmem : hypToZF z (hacc z hz) ∈ hypToZF x (Acc.intro x hacc) :=
      (mem_hypToZF_iff x (Acc.intro x hacc) _).mpr ⟨z, hz, rfl⟩
    rw [← ih z hz (isPure_of_mem hp hz)]
    exact (mem_zfToHyp_iff _ _).mpr hmem

/-- Membership-preserving equivalence between pure well-founded hypersets and Mathlib's `ZFSet`. -/
noncomputable def pureWFPartEquivZFSet : PureWFPart.{u} A ≃ ZFSet.{u} where
  toFun x := hypToZF x.val x.property.left
  invFun s := ⟨zfToHyp s, isWF_zfToHyp s, isPure_zfToHyp s⟩
  left_inv x := Subtype.ext (zfToHyp_hypToZF x.val x.property.left x.property.right)
  right_inv s := hypToZF_zfToHyp s

theorem pureWFPartEquivZFSet_mem_iff (x y : PureWFPart.{u} A) :
    Mem x.val y.val ↔ pureWFPartEquivZFSet x ∈ pureWFPartEquivZFSet y := by
  change Mem x.val y.val ↔ hypToZF x.val x.property.left ∈ hypToZF y.val y.property.left
  rw [mem_hypToZF_iff]
  constructor
  · intro h; exact ⟨x.val, h, rfl⟩
  · rintro ⟨z, hz, heq⟩
    have hzx : z = x.val := by
      have h1 := zfToHyp_hypToZF z (y.property.left.inv hz) (isPure_of_mem y.property.right hz)
      have h2 := zfToHyp_hypToZF x.val x.property.left x.property.right
      rw [heq] at h1
      exact h1.symm.trans h2
    rwa [← hzx]

/-- Membership-preserving equivalence between well-founded hypersets with no urelements (`PEmpty`)
and Mathlib's `ZFSet`. -/
noncomputable def wfPartPEmptyEquivZFSet : WFPart.{u} PEmpty ≃ ZFSet.{u} where
  toFun x := hypToZF x.val x.property
  invFun s := ⟨zfToHyp s, isWF_zfToHyp s⟩
  left_inv x := Subtype.ext (zfToHyp_hypToZF x.val x.property (isPure_pempty_univ x.val))
  right_inv s := hypToZF_zfToHyp s

theorem wfPartPEmptyEquivZFSet_mem_iff (x y : WFPart.{u} PEmpty) :
    Mem x.val y.val ↔ wfPartPEmptyEquivZFSet x ∈ wfPartPEmptyEquivZFSet y :=
  pureWFPartEquivZFSet_mem_iff
    ⟨x.val, x.property, isPure_pempty_univ x.val⟩ ⟨y.val, y.property, isPure_pempty_univ y.val⟩

/-- A hyperset is well-founded if and only if it initiates no infinite descending `Mem`-chain. -/
theorem isWF_iff_no_descending_chain (x : Hyperset.{u} A) :
    IsWF x ↔ ¬ ∃ f : ℕ → Hyperset.{u} A, f 0 = x ∧ ∀ n, Mem (f (n + 1)) (f n) := by
  constructor
  · intro hx ⟨f, hf0, hstep⟩
    have aux : ∀ y, IsWF y → ∀ n, f n = y → False := by
      intro y hy
      induction hy with
      | intro y _ ih =>
        intro n hfn
        have hmem : Mem (f (n + 1)) y := hfn ▸ hstep n
        exact ih (f (n + 1)) hmem (n + 1) rfl
    exact aux x hx 0 hf0
  · intro hno
    exact Classical.byContradiction fun hnot => by
      have hstep : ∀ y : Hyperset.{u} A, ¬ IsWF y → ∃ z, Mem z y ∧ ¬ IsWF z := fun y hy =>
        Classical.byContradiction fun hall =>
          hy (Acc.intro y fun z hz =>
            Classical.byContradiction fun hnz => hall ⟨z, hz, hnz⟩)
      let f : ℕ → {y : Hyperset.{u} A // ¬ IsWF y} :=
        Nat.rec ⟨x, hnot⟩ fun _ cur =>
          ⟨Classical.choose (hstep cur.val cur.property),
           (Classical.choose_spec (hstep cur.val cur.property)).right⟩
      exact hno ⟨fun n => (f n).val, rfl, fun n =>
        (Classical.choose_spec (hstep (f n).val (f n).property)).left⟩

end Indra.Hyperset
