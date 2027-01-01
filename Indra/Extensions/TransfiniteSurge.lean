/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions.FiveElementDamping
public import Indra.Hyperset.ZFAU
public import Indra.Hyperset.WFEmbed
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Member Cardinality, Transfinite Beth Spirals, and Diagonal Rule Escalation

This module formalizes four layers over `Hyperset.{u} A` and `Indra.Extensions.FiveElementDamping`:

1. **Layer 1 (Member cardinality and Cantor jump)**: defines `memberCard` via `Small.{u}` and
   `Shrink.{u}` inside `Cardinal.{u}`, proving monotonicity (`memberCard_le_of_mem_imp`), the
   powerset Cantor jump (`two_pow_memberCard_le_powerset`, `memberCard_lt_powerset`), and the
   corresponding non-surjectivity obstruction (`memberCard_not_surj_of_lt`).
2. **Layer 2 (Two-atom transfinite Beth mutual-inclusion spiral)**: constructs `transfiniteSpiral`
   by transfinite recursion on `Ordinal.{u}`, establishing mutual membership, non-well-foundedness,
   atom separation, power-tower growth `tetration2` at finite stages, preservation of
   `Dynamics.HImageFinite` at every finite `n : ℕ`, escape from `Dynamics.HImageFinite` at
   `Ordinal.omega0`, domination of `Cardinal.beth α` at `Ordinal.omega0 + α`, strict domination over
   cardinal addition and multiplication at and above `Ordinal.omega0`, and unboundedness below any
   ceiling hyperset.
3. **Layer 3 (Multi-agent transfinite network)**: constructs `multiAgentTransfiniteNet` over any
   index type `I : Type u` coupled to a macro node, proving pairwise mutual membership, atom
   isolation, pairwise distinctness, and `Cardinal.beth` growth on both agents and macro.
4. **Layer 4 (Diagonal rule-rewrite escalation and dual-mode switch)**: constructs
   `diagonalRuleStep` and `diagonalRuleIter` over arbitrary `Type u`-small operator families,
   proving strict cardinality escalation over every operator in the family, and packages the
   dual-mode comparison `damping_vs_transfiniteSurge_switch` against `T_bal` from
   `Indra.Extensions.FiveElementDamping`.
-/

@[expose] public section

namespace Indra

namespace Extensions

open Hyperset

universe u v

/-!
## Layer 1: Member Cardinality and Cantor Jump on `Hyperset.{u} A`
-/

/-- The subtype of members of any hyperset is `u`-small. -/
theorem small_members {A : Type u} (x : Hyperset.{u} A) :
    Small.{u} {y : Hyperset.{u} A // Mem y x} :=
  small_mem x

/-- Cardinality of the member collection of a hyperset, staying inside `Cardinal.{u}`. -/
noncomputable def memberCard {A : Type u} (x : Hyperset.{u} A) : Cardinal.{u} :=
  Cardinal.mk (@Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x))

/-- Equivalence between the member subtype and its `u`-small `Shrink` copy. -/
noncomputable def memberEquiv {A : Type u} (x : Hyperset.{u} A) :
    {y : Hyperset.{u} A // Mem y x} ≃
      @Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x) :=
  @equivShrink {y : Hyperset.{u} A // Mem y x} (small_members x)

private theorem cardinal_mk_le_memberCard {A α : Type u} {x : Hyperset.{u} A}
    (f : α → Hyperset.{u} A) (hinj : Function.Injective f) (hmem : ∀ i, Mem (f i) x) :
    Cardinal.mk α ≤ memberCard x := by
  let g : α → @Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x) :=
    fun i => memberEquiv x ⟨f i, hmem i⟩
  have hginj : Function.Injective g := fun i j h => by
    have hsub : (⟨f i, hmem i⟩ : {y // Mem y x}) = ⟨f j, hmem j⟩ :=
      (memberEquiv x).injective h
    exact hinj (congrArg Subtype.val hsub)
  exact Cardinal.mk_le_of_injective hginj

/-- Member cardinality is monotone under member inclusion. -/
theorem memberCard_le_of_mem_imp {A : Type u} {x y : Hyperset.{u} A}
    (h : ∀ z, Mem z x → Mem z y) : memberCard x ≤ memberCard y := by
  let f : @Shrink.{u} {z : Hyperset.{u} A // Mem z x} (small_members x) →
      @Shrink.{u} {z : Hyperset.{u} A // Mem z y} (small_members y) :=
    fun p =>
      let z := (memberEquiv x).symm p
      memberEquiv y ⟨z.val, h z.val z.property⟩
  have hfinj : Function.Injective f := fun p q hpq => by
    have hsub := (memberEquiv y).injective hpq
    have hval : ((memberEquiv x).symm p).val = ((memberEquiv x).symm q).val :=
      congrArg (Subtype.val : {z : Hyperset.{u} A // Mem z y} → Hyperset.{u} A) hsub
    exact (memberEquiv x).symm.injective (Subtype.ext hval)
  exact Cardinal.mk_le_of_injective hfinj

/-- The power set hyperset has at least `2 ^ memberCard x` members. -/
theorem two_pow_memberCard_le_powerset {A : Type u} (x : Hyperset.{u} A) :
    2 ^ memberCard x ≤ memberCard (powerset x) := by
  let S := @Shrink.{u} {y : Hyperset.{u} A // Mem y x} (small_members x)
  let toHyp : Set S → Hyperset.{u} A := fun s =>
    sep x (fun y => ∃ hy : Mem y x, memberEquiv x ⟨y, hy⟩ ∈ s)
  have hmem : ∀ s : Set S, Mem (toHyp s) (powerset x) := fun s =>
    (mem_powerset_iff _ _).mpr ⟨isSet_sep _ _, fun z hz => ((mem_sep_iff _ _ _).mp hz).1⟩
  have hinj : Function.Injective toHyp := fun s₁ s₂ heq => by
    ext p
    let z := (memberEquiv x).symm p
    have hz : Mem z.val (toHyp s₁) ↔ Mem z.val (toHyp s₂) := by rw [heq]
    simp only [toHyp, mem_sep_iff, z.property, true_and] at hz
    have h1 : (⟨z.val, z.property⟩ : {y // Mem y x}) = (memberEquiv x).symm p := rfl
    simpa [h1] using hz
  have hle : Cardinal.mk (Set S) ≤ memberCard (powerset x) :=
    cardinal_mk_le_memberCard toHyp hinj hmem
  rw [show (2 : Cardinal.{u}) ^ memberCard x = Cardinal.mk (Set S) from
    (Cardinal.mk_set (α := S)).symm]
  exact hle

/-- Strict Cantor jump on hyperset power sets: `memberCard x < memberCard (powerset x)`. -/
theorem memberCard_lt_powerset {A : Type u} (x : Hyperset.{u} A) :
    memberCard x < memberCard (powerset x) :=
  lt_of_lt_of_le (Cardinal.cantor (memberCard x)) (two_pow_memberCard_le_powerset x)

/-- Strictly smaller member cardinality precludes any surjection between member collections. -/
theorem memberCard_not_surj_of_lt {A : Type u} {x y : Hyperset.{u} A}
    (h : memberCard x < memberCard y) :
    ¬ ∃ f : {z : Hyperset.{u} A // Mem z x} → {z : Hyperset.{u} A // Mem z y},
      Function.Surjective f := by
  rintro ⟨f, hsurj⟩
  let g : @Shrink.{u} {z : Hyperset.{u} A // Mem z x} (small_members x) →
      @Shrink.{u} {z : Hyperset.{u} A // Mem z y} (small_members y) :=
    fun p => memberEquiv y (f ((memberEquiv x).symm p))
  have hgsurj : Function.Surjective g := by
    intro q
    obtain ⟨w, hw⟩ := hsurj ((memberEquiv y).symm q)
    refine ⟨memberEquiv x w, ?_⟩
    simp [g, hw]
  exact not_le_of_gt h (Cardinal.mk_le_of_surjective hgsurj)

/-!
## Layer 2: Two-Atom Transfinite Beth Mutual-Inclusion Spiral
-/

/-- Two-element index type in `Type u` for coupled two-node flat systems. -/
inductive TwoIdx : Type u
  | a
  | m

/-- Flat system specifying two mutually-containing sets anchored by `uA, uM` with parameter
families `pA, pM`. -/
def twoAtomSys {A : Type u} (uA uM : A) {PA PM : Type u}
    (pA : PA → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    FlatSystem.{u} A TwoIdx.{u} where
  edge i j := i ≠ j
  Param
    | .a => PUnit.{u + 1} ⊕ PA
    | .m => PUnit.{u + 1} ⊕ PM
  param
    | .a => Sum.elim (fun _ => atom uA) pA
    | .m => Sum.elim (fun _ => atom uM) pM

/-- Chosen solution pair of `twoAtomSys`. -/
noncomputable def twoAtomSol {A : Type u} (uA uM : A) {PA PM : Type u}
    (pA : PA → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let sol := Classical.choose (solution_exists (twoAtomSys uA uM pA pM))
  (sol .a, sol .m)

private theorem twoAtomSol_spec {A : Type u} (uA uM : A) {PA PM : Type u}
    (pA : PA → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    let res := twoAtomSol uA uM pA pM
    IsSet res.1 ∧ IsSet res.2 ∧
    (∀ z, Mem z res.1 ↔ z = res.2 ∨ z = atom uA ∨ ∃ p, z = pA p) ∧
    (∀ z, Mem z res.2 ↔ z = res.1 ∨ z = atom uM ∨ ∃ p, z = pM p) := by
  dsimp only [twoAtomSol]
  have hspec := Classical.choose_spec (solution_exists (twoAtomSys uA uM pA pM))
  have ha := hspec .a
  have hm := hspec .m
  refine ⟨ha.1, hm.1, ?_, ?_⟩
  · intro z
    rw [ha.2 z]
    constructor
    · rintro (⟨j, hne, rfl⟩ | ⟨p, rfl⟩)
      · cases j with
        | a => exact absurd rfl hne
        | m => exact Or.inl rfl
      · cases p with
        | inl _ => exact Or.inr (Or.inl rfl)
        | inr p => exact Or.inr (Or.inr ⟨p, rfl⟩)
    · rintro (rfl | rfl | ⟨p, rfl⟩)
      · exact Or.inl ⟨.m, by simp [twoAtomSys], rfl⟩
      · exact Or.inr ⟨.inl PUnit.unit, rfl⟩
      · exact Or.inr ⟨.inr p, rfl⟩
  · intro z
    rw [hm.2 z]
    constructor
    · rintro (⟨j, hne, rfl⟩ | ⟨p, rfl⟩)
      · cases j with
        | a => exact Or.inl rfl
        | m => exact absurd rfl hne
      · cases p with
        | inl _ => exact Or.inr (Or.inl rfl)
        | inr p => exact Or.inr (Or.inr ⟨p, rfl⟩)
    · rintro (rfl | rfl | ⟨p, rfl⟩)
      · exact Or.inl ⟨.a, by simp [twoAtomSys], rfl⟩
      · exact Or.inr ⟨.inl PUnit.unit, rfl⟩
      · exact Or.inr ⟨.inr p, rfl⟩

/-- `Type u`-small index type enumerating the members of `powerset x`. -/
noncomputable abbrev PowIdx {A : Type u} (x : Hyperset.{u} A) : Type u :=
  @Shrink.{u} {s : Hyperset.{u} A // Mem s (powerset x)} (small_members (powerset x))

/-- Member of `powerset x` indexed by `p : PowIdx x`. -/
noncomputable def powEl {A : Type u} (x : Hyperset.{u} A) (p : PowIdx x) :
    Hyperset.{u} A :=
  ((@equivShrink _ (small_members (powerset x))).symm p).val

private theorem exists_powEl_iff {A : Type u} (x z : Hyperset.{u} A) :
    (∃ p : PowIdx x, z = powEl x p) ↔ Mem z (powerset x) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ((@equivShrink _ (small_members (powerset x))).symm p).property
  · intro hz
    refine ⟨@equivShrink _ (small_members (powerset x)) ⟨z, hz⟩, ?_⟩
    simp [powEl]

private theorem twoAtomSol_pow_card {A : Type u} (uA uM : A) (x y : Hyperset.{u} A) :
    2 ^ memberCard x ≤ memberCard (twoAtomSol uA uM (powEl x) (powEl y)).1 ∧
    2 ^ memberCard y ≤ memberCard (twoAtomSol uA uM (powEl x) (powEl y)).2 := by
  have hspec := twoAtomSol_spec uA uM (powEl x) (powEl y)
  constructor
  · refine le_trans (two_pow_memberCard_le_powerset x) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hspec.2.2.1 z).mpr (Or.inr (Or.inr ((exists_powEl_iff x z).mpr hz)))
  · refine le_trans (two_pow_memberCard_le_powerset y) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hspec.2.2.2 z).mpr (Or.inr (Or.inr ((exists_powEl_iff y z).mpr hz)))

private theorem isSet_of_mem_powerset {A : Type u} {s x : Hyperset.{u} A}
    (hs : Mem s (powerset x)) : IsSet s :=
  ((mem_powerset_iff s x).mp hs).1

/-- Limit-stage parameter family for `transfiniteSpiral` indexed via `l.ToType`. -/
noncomputable def spiralLimitParam {A : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, Hyperset.{u} A × Hyperset.{u} A) (side : Bool) :
    l.ToType ⊕ (Σ i : l.ToType, PowIdx (if side then (f i.toOrd.val i.toOrd.property).2
      else (f i.toOrd.val i.toOrd.property).1)) → Hyperset.{u} A
  | .inl i =>
      if side then (f i.toOrd.val i.toOrd.property).2 else (f i.toOrd.val i.toOrd.property).1
  | .inr ⟨i, p⟩ =>
      powEl (if side then (f i.toOrd.val i.toOrd.property).2
        else (f i.toOrd.val i.toOrd.property).1) p

/-- Two-atom transfinite Beth mutual-inclusion spiral indexed by `Ordinal.{u}`. -/
noncomputable def transfiniteSpiral {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Hyperset.{u} A × Hyperset.{u} A :=
  Ordinal.limitRecOn α
    (motive := fun _ => Hyperset.{u} A × Hyperset.{u} A)
    (twoAtomSol uA uM (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim)
    (fun _ prev => twoAtomSol uA uM (powEl prev.1) (powEl prev.2))
    (fun _ _ f => twoAtomSol uA uM (spiralLimitParam f false) (spiralLimitParam f true))

private theorem spiral_zero_spec {A : Type u} (uA uM : A) :
    let res := transfiniteSpiral uA uM 0
    IsSet res.1 ∧ IsSet res.2 ∧
    (∀ z, Mem z res.1 ↔ z = res.2 ∨ z = atom uA) ∧
    (∀ z, Mem z res.2 ↔ z = res.1 ∨ z = atom uM) := by
  have heq : transfiniteSpiral uA uM 0 =
      twoAtomSol uA uM (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim := by
    unfold transfiniteSpiral
    exact Ordinal.limitRecOn_zero _ _ _
  dsimp only
  rw [heq]
  have hs := twoAtomSol_spec uA uM (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro z; simpa using hs.2.2.1 z
  · intro z; simpa using hs.2.2.2 z

private theorem spiral_succ_spec {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    let prev := transfiniteSpiral uA uM α
    let res := transfiniteSpiral uA uM (α + 1)
    IsSet res.1 ∧ IsSet res.2 ∧
    (∀ z, Mem z res.1 ↔ z = res.2 ∨ z = atom uA ∨ Mem z (powerset prev.1)) ∧
    (∀ z, Mem z res.2 ↔ z = res.1 ∨ z = atom uM ∨ Mem z (powerset prev.2)) := by
  have heq : transfiniteSpiral uA uM (α + 1) =
      twoAtomSol uA uM (powEl (transfiniteSpiral uA uM α).1)
        (powEl (transfiniteSpiral uA uM α).2) := by
    unfold transfiniteSpiral
    exact Ordinal.limitRecOn_add_one α _ _ _
  dsimp only
  rw [heq]
  have hs := twoAtomSol_spec uA uM (powEl (transfiniteSpiral uA uM α).1)
    (powEl (transfiniteSpiral uA uM α).2)
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro z; rw [hs.2.2.1 z, exists_powEl_iff]
  · intro z; rw [hs.2.2.2 z, exists_powEl_iff]

private theorem toOrd_mk_eq {l : Ordinal.{u}} (β : Ordinal.{u}) (hβ : β < l) :
    (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd = ⟨β, hβ⟩ := by
  rw [Ordinal.ToType.toOrd]
  exact Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩

private theorem spiral_limit_spec {A : Type u} (uA uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) :
    let res := transfiniteSpiral uA uM l
    IsSet res.1 ∧ IsSet res.2 ∧
    (∀ z, Mem z res.1 ↔ z = res.2 ∨ z = atom uA ∨
      (∃ β < l, z = (transfiniteSpiral uA uM β).1) ∨
      (∃ β < l, Mem z (powerset (transfiniteSpiral uA uM β).1))) ∧
    (∀ z, Mem z res.2 ↔ z = res.1 ∨ z = atom uM ∨
      (∃ β < l, z = (transfiniteSpiral uA uM β).2) ∨
      (∃ β < l, Mem z (powerset (transfiniteSpiral uA uM β).2))) := by
  let f : ∀ β < l, Hyperset.{u} A × Hyperset.{u} A := fun β _ => transfiniteSpiral uA uM β
  have heq : transfiniteSpiral uA uM l =
      twoAtomSol uA uM (spiralLimitParam f false) (spiralLimitParam f true) := by
    unfold transfiniteSpiral
    exact Ordinal.limitRecOn_limit l _ _ _ hlim
  dsimp only
  rw [heq]
  have hs := twoAtomSol_spec uA uM (spiralLimitParam f false) (spiralLimitParam f true)
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro z
    rw [hs.2.2.1 z]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨p, rfl⟩
      cases p with
      | inl i => exact Or.inl ⟨i.toOrd.val, i.toOrd.property, rfl⟩
      | inr ip =>
        exact Or.inr ⟨ip.1.toOrd.val, ip.1.toOrd.property, (exists_powEl_iff _ _).mp ⟨ip.2, rfl⟩⟩
    · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, hz⟩)
      · exact ⟨.inl (Ordinal.ToType.mk ⟨β, hβ⟩), by simp [spiralLimitParam, f]⟩
      · have hmem : Mem z (powerset (f (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.val
            (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.property).1) := by
          simpa [f, toOrd_mk_eq] using hz
        obtain ⟨p, hp⟩ := (exists_powEl_iff _ z).mpr hmem
        exact ⟨.inr ⟨Ordinal.ToType.mk ⟨β, hβ⟩, p⟩, by simpa [spiralLimitParam] using hp⟩
  · intro z
    rw [hs.2.2.2 z]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨p, rfl⟩
      cases p with
      | inl i => exact Or.inl ⟨i.toOrd.val, i.toOrd.property, rfl⟩
      | inr ip =>
        exact Or.inr ⟨ip.1.toOrd.val, ip.1.toOrd.property, (exists_powEl_iff _ _).mp ⟨ip.2, rfl⟩⟩
    · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, hz⟩)
      · exact ⟨.inl (Ordinal.ToType.mk ⟨β, hβ⟩), by simp [spiralLimitParam, f]⟩
      · have hmem : Mem z (powerset (f (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.val
            (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.property).2) := by
          simpa [f, toOrd_mk_eq] using hz
        obtain ⟨p, hp⟩ := (exists_powEl_iff _ z).mpr hmem
        exact ⟨.inr ⟨Ordinal.ToType.mk ⟨β, hβ⟩, p⟩, by simpa [spiralLimitParam] using hp⟩

/-- Both components of `transfiniteSpiral` are sets at every ordinal stage. -/
theorem transfiniteSpiral_isSet {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    IsSet (transfiniteSpiral uA uM α).1 ∧ IsSet (transfiniteSpiral uA uM α).2 := by
  induction α using Ordinal.limitRecOn with
  | zero => exact ⟨(spiral_zero_spec uA uM).1, (spiral_zero_spec uA uM).2.1⟩
  | add_one β _ => exact ⟨(spiral_succ_spec uA uM β).1, (spiral_succ_spec uA uM β).2.1⟩
  | limit l hlim _ => exact ⟨(spiral_limit_spec uA uM hlim).1, (spiral_limit_spec uA uM hlim).2.1⟩

/-- Both components of `transfiniteSpiral` are mutually members of each other at every stage. -/
theorem transfiniteSpiral_mutual_mem {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Mem (transfiniteSpiral uA uM α).2 (transfiniteSpiral uA uM α).1 ∧
    Mem (transfiniteSpiral uA uM α).1 (transfiniteSpiral uA uM α).2 := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hs := spiral_zero_spec uA uM
    exact ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl)⟩
  | add_one β _ =>
    have hs := spiral_succ_spec uA uM β
    exact ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl)⟩
  | limit l hlim _ =>
    have hs := spiral_limit_spec uA uM hlim
    exact ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl)⟩

/-- Neither component of `transfiniteSpiral` is well-founded at any ordinal stage. -/
theorem transfiniteSpiral_not_wf {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    ¬ IsWF (transfiniteSpiral uA uM α).1 ∧ ¬ IsWF (transfiniteSpiral uA uM α).2 := by
  have ⟨h21, h12⟩ := transfiniteSpiral_mutual_mem uA uM α
  let f : ℕ → Hyperset.{u} A := fun n =>
    if n % 2 = 0 then (transfiniteSpiral uA uM α).1 else (transfiniteSpiral uA uM α).2
  have hstep : ∀ n, Mem (f (n + 1)) (f n) := fun n => by
    dsimp only [f]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, h21]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, h12]
  constructor
  · intro hwf
    exact (isWF_iff_no_descending_chain _).mp hwf ⟨f, rfl, hstep⟩
  · intro hwf
    exact (isWF_iff_no_descending_chain _).mp hwf ⟨fun n => f (n + 1), rfl, fun n => hstep (n + 1)⟩

/-- Distinct anchor atoms `uA ≠ uM` stay strictly separated across the two components at every
ordinal stage. -/
theorem transfiniteSpiral_atom_separation {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    (α : Ordinal.{u}) :
    Mem (atom uA) (transfiniteSpiral uA uM α).1 ∧
    ¬ Mem (atom uA) (transfiniteSpiral uA uM α).2 ∧
    Mem (atom uM) (transfiniteSpiral uA uM α).2 ∧
    ¬ Mem (atom uM) (transfiniteSpiral uA uM α).1 := by
  have ⟨hs1, hs2⟩ := transfiniteSpiral_isSet uA uM α
  have hneA : atom uA ≠ atom uM := fun h => hne (atom_injective h)
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hs := spiral_zero_spec uA uM
    refine ⟨(hs.2.2.1 _).mpr (Or.inr rfl), ?_, (hs.2.2.2 _).mpr (Or.inr rfl), ?_⟩
    · intro h
      rcases (hs.2.2.2 _).mp h with h1 | h2
      · exact atom_ne_of_isSet hs1 uA h1
      · exact hneA h2
    · intro h
      rcases (hs.2.2.1 _).mp h with h1 | h2
      · exact atom_ne_of_isSet hs2 uM h1
      · exact hneA.symm h2
  | add_one β _ =>
    have hs := spiral_succ_spec uA uM β
    refine ⟨(hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), ?_,
      (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    · intro h
      rcases (hs.2.2.2 _).mp h with h1 | h2 | h3
      · exact atom_ne_of_isSet hs1 uA h1
      · exact hneA h2
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h3) uA rfl
    · intro h
      rcases (hs.2.2.1 _).mp h with h1 | h2 | h3
      · exact atom_ne_of_isSet hs2 uM h1
      · exact hneA.symm h2
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h3) uM rfl
  | limit l hlim _ =>
    have hs := spiral_limit_spec uA uM hlim
    refine ⟨(hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), ?_,
      (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    · intro h
      rcases (hs.2.2.2 _).mp h with h1 | h2 | ⟨β, _, h3⟩ | ⟨β, _, h4⟩
      · exact atom_ne_of_isSet hs1 uA h1
      · exact hneA h2
      · exact atom_ne_of_isSet (transfiniteSpiral_isSet uA uM β).2 uA h3
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h4) uA rfl
    · intro h
      rcases (hs.2.2.1 _).mp h with h1 | h2 | ⟨β, _, h3⟩ | ⟨β, _, h4⟩
      · exact atom_ne_of_isSet hs2 uM h1
      · exact hneA.symm h2
      · exact atom_ne_of_isSet (transfiniteSpiral_isSet uA uM β).1 uM h3
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h4) uM rfl

/-- Each successor step achieves at least a `2 ^ ·` Cantor jump on both components. -/
theorem transfiniteSpiral_succ_cantor_jump {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    2 ^ memberCard (transfiniteSpiral uA uM α).1 ≤
      memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧
    2 ^ memberCard (transfiniteSpiral uA uM α).2 ≤
      memberCard (transfiniteSpiral uA uM (α + 1)).2 := by
  have hs := spiral_succ_spec uA uM α
  constructor
  · refine le_trans (two_pow_memberCard_le_powerset _) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hs.2.2.1 z).mpr (Or.inr (Or.inr hz))
  · refine le_trans (two_pow_memberCard_le_powerset _) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hs.2.2.2 z).mpr (Or.inr (Or.inr hz))

private theorem spiral_limit_absorbs_both {A : Type u} (uA uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) {β : Ordinal.{u}} (hβ : β < l) :
    Mem (transfiniteSpiral uA uM β).1 (transfiniteSpiral uA uM l).1 ∧
    2 ^ memberCard (transfiniteSpiral uA uM β).1 ≤
      memberCard (transfiniteSpiral uA uM l).1 ∧
    Mem (transfiniteSpiral uA uM β).2 (transfiniteSpiral uA uM l).2 ∧
    2 ^ memberCard (transfiniteSpiral uA uM β).2 ≤
      memberCard (transfiniteSpiral uA uM l).2 := by
  have hs := spiral_limit_spec uA uM hlim
  refine ⟨(hs.2.2.1 _).mpr (Or.inr (Or.inr (Or.inl ⟨β, hβ, rfl⟩))), ?_,
    (hs.2.2.2 _).mpr (Or.inr (Or.inr (Or.inl ⟨β, hβ, rfl⟩))), ?_⟩
  · refine le_trans (two_pow_memberCard_le_powerset _) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hs.2.2.1 z).mpr (Or.inr (Or.inr (Or.inr ⟨β, hβ, hz⟩)))
  · refine le_trans (two_pow_memberCard_le_powerset _) (memberCard_le_of_mem_imp fun z hz => ?_)
    exact (hs.2.2.2 z).mpr (Or.inr (Or.inr (Or.inr ⟨β, hβ, hz⟩)))

/-- Limit stages absorb every earlier stage as a member and dominate its power-set cardinality. -/
theorem transfiniteSpiral_limit_absorbs {A : Type u} (uA uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) {β : Ordinal.{u}} (hβ : β < l) :
    Mem (transfiniteSpiral uA uM β).1 (transfiniteSpiral uA uM l).1 ∧
    2 ^ memberCard (transfiniteSpiral uA uM β).1 ≤
      memberCard (transfiniteSpiral uA uM l).1 :=
  let ⟨h1, h2, _, _⟩ := spiral_limit_absorbs_both uA uM hlim hβ
  ⟨h1, h2⟩

/-- Member cardinalities of both components are strictly monotone along `Ordinal.{u}`. -/
theorem transfiniteSpiral_strictMono_card {A : Type u} (uA uM : A) {β α : Ordinal.{u}}
    (h : β < α) :
    memberCard (transfiniteSpiral uA uM β).1 < memberCard (transfiniteSpiral uA uM α).1 ∧
    memberCard (transfiniteSpiral uA uM β).2 < memberCard (transfiniteSpiral uA uM α).2 := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (not_lt_of_ge zero_le h).elim
  | add_one γ ih =>
    have hle : β ≤ γ := Order.le_of_lt_succ h
    have ⟨hj1, hj2⟩ := transfiniteSpiral_succ_cantor_jump uA uM γ
    have hs1 : memberCard (transfiniteSpiral uA uM γ).1 <
        memberCard (transfiniteSpiral uA uM (γ + 1)).1 :=
      lt_of_lt_of_le (Cardinal.cantor _) hj1
    have hs2 : memberCard (transfiniteSpiral uA uM γ).2 <
        memberCard (transfiniteSpiral uA uM (γ + 1)).2 :=
      lt_of_lt_of_le (Cardinal.cantor _) hj2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨hs1, hs2⟩
    · have ⟨ih1, ih2⟩ := ih hlt
      exact ⟨lt_trans ih1 hs1, lt_trans ih2 hs2⟩
  | limit l hlim _ =>
    have ⟨_, h1, _, h2⟩ := spiral_limit_absorbs_both uA uM hlim h
    exact ⟨lt_of_lt_of_le (Cardinal.cantor _) h1, lt_of_lt_of_le (Cardinal.cantor _) h2⟩

/-- All stages of `transfiniteSpiral` are distinct, and cross-components are separated when
`uA ≠ uM`. -/
theorem transfiniteSpiral_all_distinct {A : Type u} {uA uM : A} (hne : uA ≠ uM)
    {β α : Ordinal.{u}} (h : β < α) :
    (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).1 ∧
    (transfiniteSpiral uA uM β).2 ≠ (transfiniteSpiral uA uM α).2 ∧
    (transfiniteSpiral uA uM β).1 ≠ (transfiniteSpiral uA uM α).2 := by
  have ⟨hc1, hc2⟩ := transfiniteSpiral_strictMono_card uA uM h
  refine ⟨fun heq => ne_of_lt hc1 (congrArg memberCard heq),
    fun heq => ne_of_lt hc2 (congrArg memberCard heq), ?_⟩
  intro heq
  have hmem := (transfiniteSpiral_atom_separation hne β).1
  rw [heq] at hmem
  exact (transfiniteSpiral_atom_separation hne α).2.1 hmem

/-- Base-`2` tetration tower: `tetration2 0 = 2`, `tetration2 (n + 1) = 2 ^ tetration2 n`. -/
def tetration2 : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ tetration2 n

private theorem two_le_spiral_zero_card {A : Type u} (uA uM : A) :
    (2 : Cardinal.{u}) ≤ memberCard (transfiniteSpiral uA uM 0).1 ∧
    (2 : Cardinal.{u}) ≤ memberCard (transfiniteSpiral uA uM 0).2 := by
  have hs := spiral_zero_spec uA uM
  have hpair : ∀ (x y : Hyperset.{u} A) (a : A), IsSet y → Mem (atom a) x → Mem y x →
      (2 : Cardinal.{u}) ≤ memberCard x := fun x y a hy ha hyx => by
    let f : ULift.{u} Bool → Hyperset.{u} A := fun b => if b.down then atom a else y
    have hfinj : Function.Injective f := by
      rintro ⟨b₁⟩ ⟨b₂⟩ h
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd h.symm (atom_ne_of_isSet hy a)
      · exact absurd h (atom_ne_of_isSet hy a)
      · rfl
    have hfmem : ∀ b, Mem (f b) x := by
      rintro ⟨b⟩
      cases b
      · exact hyx
      · exact ha
    have hle := cardinal_mk_le_memberCard f hfinj hfmem
    simpa [Cardinal.mk_uLift, Cardinal.mk_bool] using hle
  exact ⟨hpair _ _ uA hs.2.1 ((hs.2.2.1 _).mpr (Or.inr rfl)) ((hs.2.2.1 _).mpr (Or.inl rfl)),
    hpair _ _ uM hs.1 ((hs.2.2.2 _).mpr (Or.inr rfl)) ((hs.2.2.2 _).mpr (Or.inl rfl))⟩

/-- Finite stages grow at least as fast as `tetration2 n` (`2 ↑↑ (n + 1)` in Knuth up-arrow
notation). -/
theorem transfiniteSpiral_finite_tetration {A : Type u} (uA uM : A) (n : ℕ) :
    (tetration2 n : Cardinal.{u}) ≤ memberCard (transfiniteSpiral uA uM n).1 := by
  induction n with
  | zero => exact (two_le_spiral_zero_card uA uM).1
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : Ordinal.{u}) = (k : Ordinal.{u}) + 1 := Nat.cast_succ k
    rw [hcast]
    have hj := (transfiniteSpiral_succ_cantor_jump uA uM (k : Ordinal.{u})).1
    have hpow : (tetration2 (k + 1) : Cardinal.{u}) = (2 : Cardinal.{u}) ^
        (tetration2 k : Cardinal.{u}) := by
      rw [tetration2, Nat.cast_pow, Nat.cast_ofNat]
      exact (Cardinal.power_natCast (2 : Cardinal.{u}) (tetration2 k)).symm
    rw [hpow]
    exact le_trans (Cardinal.power_le_power_left (by norm_num) ih) hj

private theorem spiral_omega_infinite_both {A : Type u} (uA uM : A) :
    Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM Ordinal.omega0).1 ∧
    Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM Ordinal.omega0).2 := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
  have hle : ∀ (side : Bool),
      (∀ n : ℕ, Mem (if side then (transfiniteSpiral uA uM n).2
        else (transfiniteSpiral uA uM n).1)
        (if side then (transfiniteSpiral uA uM Ordinal.omega0).2
        else (transfiniteSpiral uA uM Ordinal.omega0).1)) →
      Cardinal.aleph0 ≤ memberCard (if side then (transfiniteSpiral uA uM Ordinal.omega0).2
        else (transfiniteSpiral uA uM Ordinal.omega0).1) := by
    intro side hmem
    let f : ULift.{u} ℕ → Hyperset.{u} A := fun n =>
      if side then (transfiniteSpiral uA uM n.down).2
      else (transfiniteSpiral uA uM n.down).1
    have hinj : Function.Injective f := by
      rintro ⟨m⟩ ⟨n⟩ heq
      apply congrArg ULift.up
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hord : (m : Ordinal.{u}) < (n : Ordinal.{u}) := Nat.cast_lt.mpr hlt
        have hc := transfiniteSpiral_strictMono_card uA uM hord
        cases side
        · exact ne_of_lt hc.1 (congrArg memberCard heq)
        · exact ne_of_lt hc.2 (congrArg memberCard heq)
      · have hord : (n : Ordinal.{u}) < (m : Ordinal.{u}) := Nat.cast_lt.mpr hgt
        have hc := transfiniteSpiral_strictMono_card uA uM hord
        cases side
        · exact ne_of_lt hc.1 (congrArg memberCard heq.symm)
        · exact ne_of_lt hc.2 (congrArg memberCard heq.symm)
    have hcard := cardinal_mk_le_memberCard f hinj (fun n => hmem n.down)
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat] using hcard
  constructor
  · exact hle false (fun n =>
      (spiral_limit_absorbs_both uA uM hlim (Ordinal.natCast_lt_omega0 n)).1)
  · exact hle true (fun n =>
      (spiral_limit_absorbs_both uA uM hlim (Ordinal.natCast_lt_omega0 n)).2.2.1)

/-- At stage `Ordinal.omega0`, member cardinality reaches at least `Cardinal.aleph0`. -/
theorem transfiniteSpiral_omega_infinite {A : Type u} (uA uM : A) :
    Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM Ordinal.omega0).1 :=
  (spiral_omega_infinite_both uA uM).1

/-- Both components dominate `Cardinal.beth α` at stage `Ordinal.omega0 + α`. -/
theorem transfiniteSpiral_beth_dominates {A : Type u} (uA uM : A) (α : Ordinal.{u}) :
    Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).1 ∧
    Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).2 := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    simpa [Cardinal.beth_zero] using spiral_omega_infinite_both uA uM
  | add_one β ih =>
    have hadd : Ordinal.omega0 + (β + 1) = (Ordinal.omega0 + β) + 1 := (add_assoc _ _ _).symm
    rw [Cardinal.beth_add_one, hadd]
    have ⟨hj1, hj2⟩ := transfiniteSpiral_succ_cantor_jump uA uM (Ordinal.omega0 + β)
    exact ⟨le_trans (Cardinal.power_le_power_left (by norm_num) ih.1) hj1,
      le_trans (Cardinal.power_le_power_left (by norm_num) ih.2) hj2⟩
  | limit l hlim ih =>
    have : Nonempty (Set.Iio l) := (Order.IsSuccLimit.nonempty_Iio hlim).to_subtype
    rw [Cardinal.beth_limit hlim]
    constructor
    · refine ciSup_le fun a => ?_
      have hlt : Ordinal.omega0 + a.val < Ordinal.omega0 + l :=
        add_lt_add_right a.property Ordinal.omega0
      exact le_trans (ih a.val a.property).1
        (le_of_lt (transfiniteSpiral_strictMono_card uA uM hlt).1)
    · refine ciSup_le fun a => ?_
      have hlt : Ordinal.omega0 + a.val < Ordinal.omega0 + l :=
        add_lt_add_right a.property Ordinal.omega0
      exact le_trans (ih a.val a.property).2
        (le_of_lt (transfiniteSpiral_strictMono_card uA uM hlt).2)

/-- At and above `Ordinal.omega0`, each successor step strictly beats both cardinal addition and
cardinal multiplication by any `κ ≤ memberCard (A α)`. -/
theorem transfiniteSpiral_beats_hilbert_duplication {A : Type u} (uA uM : A)
    {α : Ordinal.{u}} (hω : Ordinal.omega0 ≤ α) {κ : Cardinal.{u}}
    (hκ : κ ≤ memberCard (transfiniteSpiral uA uM α).1) :
    memberCard (transfiniteSpiral uA uM α).1 + κ <
      memberCard (transfiniteSpiral uA uM (α + 1)).1 ∧
    memberCard (transfiniteSpiral uA uM α).1 * κ <
      memberCard (transfiniteSpiral uA uM (α + 1)).1 := by
  have hinf : Cardinal.aleph0 ≤ memberCard (transfiniteSpiral uA uM α).1 := by
    rcases eq_or_lt_of_le hω with rfl | hlt
    · exact transfiniteSpiral_omega_infinite uA uM
    · exact le_trans (transfiniteSpiral_omega_infinite uA uM)
        (le_of_lt (transfiniteSpiral_strictMono_card uA uM hlt).1)
  have hadd : memberCard (transfiniteSpiral uA uM α).1 + κ ≤
      memberCard (transfiniteSpiral uA uM α).1 := by
    calc memberCard (transfiniteSpiral uA uM α).1 + κ
        ≤ memberCard (transfiniteSpiral uA uM α).1 + memberCard (transfiniteSpiral uA uM α).1 :=
          add_le_add_right hκ _
      _ = memberCard (transfiniteSpiral uA uM α).1 := Cardinal.add_eq_self hinf
  have hmul : memberCard (transfiniteSpiral uA uM α).1 * κ ≤
      memberCard (transfiniteSpiral uA uM α).1 := by
    calc memberCard (transfiniteSpiral uA uM α).1 * κ
        ≤ memberCard (transfiniteSpiral uA uM α).1 * memberCard (transfiniteSpiral uA uM α).1 :=
          mul_le_mul' le_rfl hκ
      _ = memberCard (transfiniteSpiral uA uM α).1 := Cardinal.mul_eq_self hinf
  have hlt : memberCard (transfiniteSpiral uA uM α).1 <
      memberCard (transfiniteSpiral uA uM (α + 1)).1 :=
    lt_of_lt_of_le (Cardinal.cantor _) (transfiniteSpiral_succ_cantor_jump uA uM α).1
  exact ⟨lt_of_le_of_lt hadd hlt, lt_of_le_of_lt hmul hlt⟩

private theorem card_le_beth (α : Ordinal.{u}) : α.card ≤ Cardinal.beth α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    have hcard : (β + 1).card = β.card + 1 := by simp [Ordinal.card_add]
    rw [hcard, Cardinal.beth_add_one]
    by_cases hfin : β.card < Cardinal.aleph0
    · have hinf : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ Cardinal.beth β :=
        le_trans (Cardinal.aleph0_le_beth β) (le_of_lt (Cardinal.cantor _))
      exact le_of_lt (lt_of_lt_of_le (Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0) hinf)
    · push Not at hfin
      rw [Cardinal.add_eq_left hfin (le_trans Cardinal.one_le_aleph0 hfin)]
      exact le_trans ih (le_of_lt (Cardinal.cantor _))
  | limit l hlim ih =>
    have hmem : ∀ a < l, Cardinal.beth a ≤ Cardinal.beth l := fun a ha => by
      rw [Cardinal.beth_limit hlim]
      have : Small.{u} (Set.range fun b : Set.Iio l => Cardinal.beth b.val) :=
        @small_range _ _ _ (Ordinal.small_Iio l)
      exact le_ciSup (f := fun b : Set.Iio l => Cardinal.beth b.val)
        Cardinal.bddAbove_of_small ⟨a, ha⟩
    by_contra hlt
    push Not at hlt
    have hord_lt : (Cardinal.beth l).ord < l := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt hlt (by simpa [Cardinal.card_ord] using Ordinal.card_le_card hge)
    have hstep_lt : (Cardinal.beth l).ord + 1 < l := hlim.add_one_lt hord_lt
    have h1 : Cardinal.beth l ≤ Cardinal.beth (Cardinal.beth l).ord := by
      simpa [Cardinal.card_ord] using ih _ hord_lt
    have h2 : Cardinal.beth l < Cardinal.beth ((Cardinal.beth l).ord + 1) := by
      rw [Cardinal.beth_add_one]
      exact lt_of_le_of_lt h1 (Cardinal.cantor _)
    exact not_lt_of_ge (hmem _ hstep_lt) h2

/-- No ceiling hyperset `U` can bound the member cardinality of `transfiniteSpiral`. -/
theorem transfiniteSpiral_no_ceiling {A : Type u} (uA uM : A) (U : Hyperset.{u} A) :
    ∃ α : Ordinal.{u}, memberCard U < memberCard (transfiniteSpiral uA uM α).1 ∧
      ¬ ∃ f : {z : Hyperset.{u} A // Mem z U} →
        {z : Hyperset.{u} A // Mem z (transfiniteSpiral uA uM α).1},
        Function.Surjective f := by
  let α : Ordinal.{u} := Ordinal.omega0 + (memberCard U).ord + 1
  have hle : memberCard U ≤
      memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + (memberCard U).ord)).1 :=
    le_trans (by simpa [Cardinal.card_ord] using card_le_beth (memberCard U).ord)
      (transfiniteSpiral_beth_dominates uA uM (memberCard U).ord).1
  have hlt : memberCard U < memberCard (transfiniteSpiral uA uM α).1 :=
    lt_of_le_of_lt hle (lt_of_lt_of_le (Cardinal.cantor _)
      (transfiniteSpiral_succ_cantor_jump uA uM _).1)
  exact ⟨α, hlt, memberCard_not_surj_of_lt hlt⟩

private theorem hImageFinite_pair_aux {A : Type u} {x y : Hyperset.{u} A}
    (hxfin : Dynamics.ImageFinite x) (hyfin : Dynamics.ImageFinite y)
    (hx : ∀ z, Mem z x → z = y ∨ Dynamics.HImageFinite z)
    (hy : ∀ z, Mem z y → z = x ∨ Dynamics.HImageFinite z) :
    Dynamics.HImageFinite x ∧ Dynamics.HImageFinite y := by
  have hstep : ∀ w, Relation.ReflTransGen (flip Mem) x w →
      w = x ∨ w = y ∨ ∃ z, (Mem z x ∨ Mem z y) ∧ Dynamics.HImageFinite z ∧
        Relation.ReflTransGen (flip Mem) z w := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | rfl | ⟨z, hz, hzh, hzw⟩
      · rcases hx c hbc with rfl | hch
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨c, Or.inl hbc, hch, Relation.ReflTransGen.refl⟩)
      · rcases hy c hbc with rfl | hch
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨c, Or.inr hbc, hch, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (Or.inr ⟨z, hz, hzh, Relation.ReflTransGen.tail hzw hbc⟩)
  have hfx : Dynamics.HImageFinite x := fun w hw => by
    rcases hstep w hw with rfl | rfl | ⟨z, _, hzh, hzw⟩
    · exact hxfin
    · exact hyfin
    · exact hzh w hzw
  have hfy : Dynamics.HImageFinite y := fun w hw => by
    cases hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact hyfin
    | head hbc hcw =>
      rcases hy _ hbc with rfl | hch
      · exact hfx w hcw
      · exact hch w hcw
  exact ⟨hfx, hfy⟩

private theorem imageFinite_powerset_of_imageFinite {A : Type u} {x : Hyperset.{u} A}
    (hx : Dynamics.ImageFinite x) : Dynamics.ImageFinite (powerset x) := by
  classical
  let fin : Finset (Hyperset.{u} A) := hx.toFinset
  let f : Finset (Hyperset.{u} A) → Hyperset.{u} A :=
    fun t => sep x (fun z => z ∈ t)
  have hsub : {y : Hyperset.{u} A | Mem y (powerset x)} ⊆ f '' (fin.powerset : Set _) := by
    intro y hy
    obtain ⟨hySet, hySub⟩ := (mem_powerset_iff y x).mp hy
    let t : Finset (Hyperset.{u} A) := fin.filter (fun z => Mem z y)
    refine ⟨t, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
    refine ext_set (isSet_sep _ _) hySet fun z => ?_
    rw [mem_sep_iff]
    constructor
    · rintro ⟨_, hzt⟩
      exact (Finset.mem_filter.mp hzt).2
    · intro hzy
      refine ⟨hySub z hzy, Finset.mem_filter.mpr ⟨?_, hzy⟩⟩
      exact hx.mem_toFinset.mpr (hySub z hzy)
  exact (fin.powerset.finite_toSet.image f).subset hsub

private theorem hImageFinite_of_mem_powerset {A : Type u} {x s : Hyperset.{u} A}
    (hx : Dynamics.HImageFinite x) (hs : Mem s (powerset x)) : Dynamics.HImageFinite s := by
  obtain ⟨_, hsub⟩ := (mem_powerset_iff s x).mp hs
  intro w hw
  cases hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact (hx x Relation.ReflTransGen.refl).subset fun z hz => hsub z hz
  | head hstep hrest =>
    exact hx w (Relation.ReflTransGen.head (hsub _ hstep) hrest)

/-- Every finite stage of `transfiniteSpiral` is hereditarily image-finite. -/
theorem transfiniteSpiral_finite_hImageFinite {A : Type u} (uA uM : A) (n : ℕ) :
    Dynamics.HImageFinite (transfiniteSpiral uA uM n).1 ∧
    Dynamics.HImageFinite (transfiniteSpiral uA uM n).2 := by
  induction n with
  | zero =>
    have hs := spiral_zero_spec uA uM
    refine hImageFinite_pair_aux ?_ ?_ ?_ ?_
    · exact (({(transfiniteSpiral uA uM 0).2, atom uA} : Set _).toFinite).subset
        fun z hz => by simpa [Set.mem_insert_iff] using (hs.2.2.1 z).mp hz
    · exact (({(transfiniteSpiral uA uM 0).1, atom uM} : Set _).toFinite).subset
        fun z hz => by simpa [Set.mem_insert_iff] using (hs.2.2.2 z).mp hz
    · intro z hz
      rcases (hs.2.2.1 z).mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Dynamics.hImageFinite_atom uA)
    · intro z hz
      rcases (hs.2.2.2 z).mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Dynamics.hImageFinite_atom uM)
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : Ordinal.{u}) = (k : Ordinal.{u}) + 1 := Nat.cast_succ k
    rw [hcast]
    have hs := spiral_succ_spec uA uM (k : Ordinal.{u})
    have hpf1 := imageFinite_powerset_of_imageFinite (ih.1 _ Relation.ReflTransGen.refl)
    have hpf2 := imageFinite_powerset_of_imageFinite (ih.2 _ Relation.ReflTransGen.refl)
    refine hImageFinite_pair_aux ?_ ?_ ?_ ?_
    · have hbase : ({(transfiniteSpiral uA uM ((k : Ordinal.{u}) + 1)).2, atom uA} ∪
          {z | Mem z (powerset (transfiniteSpiral uA uM k).1)}).Finite :=
        (Set.toFinite _).union hpf1
      exact hbase.subset fun z hz => by
        rcases (hs.2.2.1 z).mp hz with rfl | rfl | hmem
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hmem
    · have hbase : ({(transfiniteSpiral uA uM ((k : Ordinal.{u}) + 1)).1, atom uM} ∪
          {z | Mem z (powerset (transfiniteSpiral uA uM k).2)}).Finite :=
        (Set.toFinite _).union hpf2
      exact hbase.subset fun z hz => by
        rcases (hs.2.2.2 z).mp hz with rfl | rfl | hmem
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hmem
    · intro z hz
      rcases (hs.2.2.1 z).mp hz with rfl | rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Dynamics.hImageFinite_atom uA)
      · exact Or.inr (hImageFinite_of_mem_powerset ih.1 hmem)
    · intro z hz
      rcases (hs.2.2.2 z).mp hz with rfl | rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Dynamics.hImageFinite_atom uM)
      · exact Or.inr (hImageFinite_of_mem_powerset ih.2 hmem)

/-- At stage `Ordinal.omega0`, `transfiniteSpiral` escapes `Dynamics.HImageFinite`. -/
theorem transfiniteSpiral_escapes_hImageFinite {A : Type u} (uA uM : A) :
    ¬ Dynamics.HImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1 := by
  intro hh
  have hfin : Dynamics.ImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1 :=
    hh _ Relation.ReflTransGen.refl
  have hlt : memberCard (transfiniteSpiral uA uM Ordinal.omega0).1 < Cardinal.aleph0 := by
    have : Finite {z : Hyperset.{u} A // Mem z (transfiniteSpiral uA uM Ordinal.omega0).1} :=
      hfin.to_subtype
    have : Finite (@Shrink.{u} {z : Hyperset.{u} A //
        Mem z (transfiniteSpiral uA uM Ordinal.omega0).1} (small_members _)) :=
      Finite.of_equiv _ (memberEquiv _)
    exact Cardinal.mk_lt_aleph0 _
  exact not_le_of_gt hlt (transfiniteSpiral_omega_infinite uA uM)

/-!
## Layer 3: Multi-Agent Transfinite Network
-/

/-- Flat system for `I` agents and one macro node with pairwise mutual membership. -/
def multiAgentSys {A I : Type u} (anchor : I → A) (uM : A)
    (PA : I → Type u) (PM : Type u)
    (pA : ∀ i, PA i → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    FlatSystem.{u} A (Option I) where
  edge x y := x ≠ y
  Param
    | none => PUnit.{u + 1} ⊕ PM
    | some i => PUnit.{u + 1} ⊕ PA i
  param
    | none => Sum.elim (fun _ => atom uM) pM
    | some i => Sum.elim (fun _ => atom (anchor i)) (pA i)

/-- Chosen solution of `multiAgentSys`. -/
noncomputable def multiAgentSol {A I : Type u} (anchor : I → A) (uM : A)
    {PA : I → Type u} {PM : Type u}
    (pA : ∀ i, PA i → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    (I → Hyperset.{u} A) × Hyperset.{u} A :=
  let sol := Classical.choose (solution_exists (multiAgentSys anchor uM PA PM pA pM))
  (fun i => sol (some i), sol none)

private theorem multiAgentSol_spec {A I : Type u} (anchor : I → A) (uM : A)
    {PA : I → Type u} {PM : Type u}
    (pA : ∀ i, PA i → Hyperset.{u} A) (pM : PM → Hyperset.{u} A) :
    let res := multiAgentSol anchor uM pA pM
    (∀ i, IsSet (res.1 i)) ∧ IsSet res.2 ∧
    (∀ i z, Mem z (res.1 i) ↔
      z = res.2 ∨ (∃ j, j ≠ i ∧ z = res.1 j) ∨ z = atom (anchor i) ∨ ∃ p, z = pA i p) ∧
    (∀ z, Mem z res.2 ↔ (∃ j, z = res.1 j) ∨ z = atom uM ∨ ∃ p, z = pM p) := by
  dsimp only [multiAgentSol]
  have hspec := Classical.choose_spec (solution_exists (multiAgentSys anchor uM PA PM pA pM))
  refine ⟨fun i => (hspec (some i)).1, (hspec none).1, ?_, ?_⟩
  · intro i z
    rw [(hspec (some i)).2 z]
    constructor
    · rintro (⟨x, hne, rfl⟩ | ⟨p, rfl⟩)
      · cases x with
        | none => exact Or.inl rfl
        | some j => exact Or.inr (Or.inl ⟨j, fun h => hne (congrArg some h.symm), rfl⟩)
      · cases p with
        | inl _ => exact Or.inr (Or.inr (Or.inl rfl))
        | inr p => exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
    · rintro (rfl | ⟨j, hji, rfl⟩ | rfl | ⟨p, rfl⟩)
      · exact Or.inl ⟨none, by simp [multiAgentSys], rfl⟩
      · exact Or.inl ⟨some j, fun h => hji (Option.some.inj h).symm, rfl⟩
      · exact Or.inr ⟨.inl PUnit.unit, rfl⟩
      · exact Or.inr ⟨.inr p, rfl⟩
  · intro z
    rw [(hspec none).2 z]
    constructor
    · rintro (⟨x, hne, rfl⟩ | ⟨p, rfl⟩)
      · cases x with
        | none => exact absurd rfl hne
        | some j => exact Or.inl ⟨j, rfl⟩
      · cases p with
        | inl _ => exact Or.inr (Or.inl rfl)
        | inr p => exact Or.inr (Or.inr ⟨p, rfl⟩)
    · rintro (⟨j, rfl⟩ | rfl | ⟨p, rfl⟩)
      · exact Or.inl ⟨some j, by simp [multiAgentSys], rfl⟩
      · exact Or.inr ⟨.inl PUnit.unit, rfl⟩
      · exact Or.inr ⟨.inr p, rfl⟩

/-- Limit-stage agent parameter family for `multiAgentTransfiniteNet`. -/
noncomputable def maLimitAgentParam {A I : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, (I → Hyperset.{u} A) × Hyperset.{u} A) (i : I) :
    l.ToType ⊕ (Σ k : l.ToType, PowIdx ((f k.toOrd.val k.toOrd.property).1 i)) → Hyperset.{u} A
  | .inl k => (f k.toOrd.val k.toOrd.property).1 i
  | .inr ⟨k, p⟩ => powEl ((f k.toOrd.val k.toOrd.property).1 i) p

/-- Limit-stage macro parameter family for `multiAgentTransfiniteNet`. -/
noncomputable def maLimitMacroParam {A I : Type u} {l : Ordinal.{u}}
    (f : ∀ β < l, (I → Hyperset.{u} A) × Hyperset.{u} A) :
    l.ToType ⊕ (Σ k : l.ToType, PowIdx (f k.toOrd.val k.toOrd.property).2) → Hyperset.{u} A
  | .inl k => (f k.toOrd.val k.toOrd.property).2
  | .inr ⟨k, p⟩ => powEl (f k.toOrd.val k.toOrd.property).2 p

/-- Multi-agent transfinite Beth network indexed by `Ordinal.{u}` with agents `I : Type u` and
one macro node. -/
noncomputable def multiAgentTransfiniteNet {A I : Type u} (anchor : I → A) (uM : A)
    (α : Ordinal.{u}) : (I → Hyperset.{u} A) × Hyperset.{u} A :=
  Ordinal.limitRecOn α
    (motive := fun _ => (I → Hyperset.{u} A) × Hyperset.{u} A)
    (multiAgentSol anchor uM (fun _ => (PEmpty.elim : PEmpty.{u + 1} → _))
      (PEmpty.elim : PEmpty.{u + 1} → _))
    (fun _ prev => multiAgentSol anchor uM (fun i => powEl (prev.1 i)) (powEl prev.2))
    (fun _ _ f => multiAgentSol anchor uM (maLimitAgentParam f) (maLimitMacroParam f))

private theorem ma_zero_spec {A I : Type u} (anchor : I → A) (uM : A) :
    let res := multiAgentTransfiniteNet anchor uM 0
    (∀ i, IsSet (res.1 i)) ∧ IsSet res.2 ∧
    (∀ i z, Mem z (res.1 i) ↔
      z = res.2 ∨ (∃ j, j ≠ i ∧ z = res.1 j) ∨ z = atom (anchor i)) ∧
    (∀ z, Mem z res.2 ↔ (∃ j, z = res.1 j) ∨ z = atom uM) := by
  have heq : multiAgentTransfiniteNet anchor uM 0 =
      multiAgentSol anchor uM (fun _ => (PEmpty.elim : PEmpty.{u + 1} → _))
        (PEmpty.elim : PEmpty.{u + 1} → _) := by
    unfold multiAgentTransfiniteNet
    exact Ordinal.limitRecOn_zero _ _ _
  dsimp only
  rw [heq]
  have hs := multiAgentSol_spec anchor uM (fun _ => (PEmpty.elim : PEmpty.{u + 1} → _))
    (PEmpty.elim : PEmpty.{u + 1} → _)
  exact ⟨hs.1, hs.2.1, fun i z => by simpa using hs.2.2.1 i z, fun z => by simpa using hs.2.2.2 z⟩

private theorem ma_succ_spec {A I : Type u} (anchor : I → A) (uM : A) (α : Ordinal.{u}) :
    let prev := multiAgentTransfiniteNet anchor uM α
    let res := multiAgentTransfiniteNet anchor uM (α + 1)
    (∀ i, IsSet (res.1 i)) ∧ IsSet res.2 ∧
    (∀ i z, Mem z (res.1 i) ↔
      z = res.2 ∨ (∃ j, j ≠ i ∧ z = res.1 j) ∨ z = atom (anchor i) ∨
      Mem z (powerset (prev.1 i))) ∧
    (∀ z, Mem z res.2 ↔ (∃ j, z = res.1 j) ∨ z = atom uM ∨ Mem z (powerset prev.2)) := by
  have heq : multiAgentTransfiniteNet anchor uM (α + 1) =
      multiAgentSol anchor uM
        (fun i => powEl ((multiAgentTransfiniteNet anchor uM α).1 i))
        (powEl (multiAgentTransfiniteNet anchor uM α).2) := by
    unfold multiAgentTransfiniteNet
    exact Ordinal.limitRecOn_add_one α _ _ _
  dsimp only
  rw [heq]
  have hs := multiAgentSol_spec anchor uM
    (fun i => powEl ((multiAgentTransfiniteNet anchor uM α).1 i))
    (powEl (multiAgentTransfiniteNet anchor uM α).2)
  exact ⟨hs.1, hs.2.1,
    fun i z => by rw [hs.2.2.1 i z, exists_powEl_iff],
    fun z => by rw [hs.2.2.2 z, exists_powEl_iff]⟩

private theorem ma_limit_spec {A I : Type u} (anchor : I → A) (uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) :
    let res := multiAgentTransfiniteNet anchor uM l
    (∀ i, IsSet (res.1 i)) ∧ IsSet res.2 ∧
    (∀ i z, Mem z (res.1 i) ↔
      z = res.2 ∨ (∃ j, j ≠ i ∧ z = res.1 j) ∨ z = atom (anchor i) ∨
      (∃ β < l, z = (multiAgentTransfiniteNet anchor uM β).1 i) ∨
      (∃ β < l, Mem z (powerset ((multiAgentTransfiniteNet anchor uM β).1 i)))) ∧
    (∀ z, Mem z res.2 ↔
      (∃ j, z = res.1 j) ∨ z = atom uM ∨
      (∃ β < l, z = (multiAgentTransfiniteNet anchor uM β).2) ∨
      (∃ β < l, Mem z (powerset (multiAgentTransfiniteNet anchor uM β).2))) := by
  let f : ∀ β < l, (I → Hyperset.{u} A) × Hyperset.{u} A :=
    fun β _ => multiAgentTransfiniteNet anchor uM β
  have heq : multiAgentTransfiniteNet anchor uM l =
      multiAgentSol anchor uM (maLimitAgentParam f) (maLimitMacroParam f) := by
    unfold multiAgentTransfiniteNet
    exact Ordinal.limitRecOn_limit l _ _ _ hlim
  dsimp only
  rw [heq]
  have hs := multiAgentSol_spec anchor uM (maLimitAgentParam f) (maLimitMacroParam f)
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro i z
    rw [hs.2.2.1 i z]
    refine or_congr_right (or_congr_right (or_congr_right ?_))
    constructor
    · rintro ⟨p, rfl⟩
      cases p with
      | inl k => exact Or.inl ⟨k.toOrd.val, k.toOrd.property, rfl⟩
      | inr kp =>
        exact Or.inr ⟨kp.1.toOrd.val, kp.1.toOrd.property, (exists_powEl_iff _ _).mp ⟨kp.2, rfl⟩⟩
    · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, hz⟩)
      · exact ⟨.inl (Ordinal.ToType.mk ⟨β, hβ⟩), by simp [maLimitAgentParam, f]⟩
      · have hmem : Mem z (powerset ((f (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.val
            (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.property).1 i)) := by
          simpa [f, toOrd_mk_eq] using hz
        obtain ⟨p, hp⟩ := (exists_powEl_iff _ z).mpr hmem
        exact ⟨.inr ⟨Ordinal.ToType.mk ⟨β, hβ⟩, p⟩, by simpa [maLimitAgentParam] using hp⟩
  · intro z
    rw [hs.2.2.2 z]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨p, rfl⟩
      cases p with
      | inl k => exact Or.inl ⟨k.toOrd.val, k.toOrd.property, rfl⟩
      | inr kp =>
        exact Or.inr ⟨kp.1.toOrd.val, kp.1.toOrd.property, (exists_powEl_iff _ _).mp ⟨kp.2, rfl⟩⟩
    · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, hz⟩)
      · exact ⟨.inl (Ordinal.ToType.mk ⟨β, hβ⟩), by simp [maLimitMacroParam, f]⟩
      · have hmem : Mem z (powerset (f (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.val
            (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.property).2) := by
          simpa [f, toOrd_mk_eq] using hz
        obtain ⟨p, hp⟩ := (exists_powEl_iff _ z).mpr hmem
        exact ⟨.inr ⟨Ordinal.ToType.mk ⟨β, hβ⟩, p⟩, by simpa [maLimitMacroParam] using hp⟩

private theorem ma_isSet {A I : Type u} (anchor : I → A) (uM : A) (α : Ordinal.{u}) :
    (∀ i, IsSet ((multiAgentTransfiniteNet anchor uM α).1 i)) ∧
    IsSet (multiAgentTransfiniteNet anchor uM α).2 := by
  induction α using Ordinal.limitRecOn with
  | zero => exact ⟨(ma_zero_spec anchor uM).1, (ma_zero_spec anchor uM).2.1⟩
  | add_one β _ => exact ⟨(ma_succ_spec anchor uM β).1, (ma_succ_spec anchor uM β).2.1⟩
  | limit l hlim _ => exact ⟨(ma_limit_spec anchor uM hlim).1, (ma_limit_spec anchor uM hlim).2.1⟩

/-- Pairwise mutual membership among all agents and the macro node at every ordinal stage. -/
theorem multiAgent_mutual_mem {A I : Type u} (anchor : I → A) (uM : A) :
    (∀ α i, Mem (multiAgentTransfiniteNet anchor uM α).2
        ((multiAgentTransfiniteNet anchor uM α).1 i) ∧
      Mem ((multiAgentTransfiniteNet anchor uM α).1 i)
        (multiAgentTransfiniteNet anchor uM α).2) ∧
    (∀ α i j, i ≠ j → Mem ((multiAgentTransfiniteNet anchor uM α).1 j)
      ((multiAgentTransfiniteNet anchor uM α).1 i)) := by
  refine ⟨fun α i => ?_, fun α i j hne => ?_⟩
  · induction α using Ordinal.limitRecOn with
    | zero =>
      have hs := ma_zero_spec anchor uM
      exact ⟨(hs.2.2.1 i _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl ⟨i, rfl⟩)⟩
    | add_one β _ =>
      have hs := ma_succ_spec anchor uM β
      exact ⟨(hs.2.2.1 i _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl ⟨i, rfl⟩)⟩
    | limit l hlim _ =>
      have hs := ma_limit_spec anchor uM hlim
      exact ⟨(hs.2.2.1 i _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl ⟨i, rfl⟩)⟩
  · induction α using Ordinal.limitRecOn with
    | zero => exact ((ma_zero_spec anchor uM).2.2.1 i _).mpr (Or.inr (Or.inl ⟨j, hne.symm, rfl⟩))
    | add_one β _ =>
      exact ((ma_succ_spec anchor uM β).2.2.1 i _).mpr (Or.inr (Or.inl ⟨j, hne.symm, rfl⟩))
    | limit l hlim _ =>
      exact ((ma_limit_spec anchor uM hlim).2.2.1 i _).mpr (Or.inr (Or.inl ⟨j, hne.symm, rfl⟩))

/-- Every agent's anchor atom is strictly isolated to that agent across all ordinal stages. -/
theorem multiAgent_atom_isolation {A I : Type u} {anchor : I → A} {uM : A}
    (hinj : Function.Injective anchor) (hM : ∀ i, anchor i ≠ uM) :
    (∀ α i j, Mem (atom (anchor i)) ((multiAgentTransfiniteNet anchor uM α).1 j) ↔ i = j) ∧
    (∀ α i, ¬ Mem (atom (anchor i)) (multiAgentTransfiniteNet anchor uM α).2) ∧
    (∀ α i, ¬ Mem (atom uM) ((multiAgentTransfiniteNet anchor uM α).1 i)) := by
  refine ⟨fun α i j => ?_, fun α i => ?_, fun α i => ?_⟩
  · induction α using Ordinal.limitRecOn with
    | zero =>
      have hs := ma_zero_spec anchor uM
      refine ⟨fun h => ?_, fun heq => heq ▸ (hs.2.2.1 i _).mpr (Or.inr (Or.inr rfl))⟩
      rcases (hs.2.2.1 j _).mp h with h1 | ⟨k, _, h2⟩ | h3
      · exact (atom_ne_of_isSet hs.2.1 _ h1).elim
      · exact (atom_ne_of_isSet (hs.1 k) _ h2).elim
      · exact hinj (atom_injective h3)
    | add_one β _ =>
      have hs := ma_succ_spec anchor uM β
      refine ⟨fun h => ?_, fun heq => heq ▸ (hs.2.2.1 i _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      rcases (hs.2.2.1 j _).mp h with h1 | ⟨k, _, h2⟩ | h3 | h4
      · exact (atom_ne_of_isSet hs.2.1 _ h1).elim
      · exact (atom_ne_of_isSet (hs.1 k) _ h2).elim
      · exact hinj (atom_injective h3)
      · exact (atom_ne_of_isSet (isSet_of_mem_powerset h4) _ rfl).elim
    | limit l hlim _ =>
      have hs := ma_limit_spec anchor uM hlim
      refine ⟨fun h => ?_, fun heq => heq ▸ (hs.2.2.1 i _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      rcases (hs.2.2.1 j _).mp h with h1 | ⟨k, _, h2⟩ | h3 | ⟨β, _, h4⟩ | ⟨β, _, h5⟩
      · exact (atom_ne_of_isSet hs.2.1 _ h1).elim
      · exact (atom_ne_of_isSet (hs.1 k) _ h2).elim
      · exact hinj (atom_injective h3)
      · exact (atom_ne_of_isSet ((ma_isSet anchor uM β).1 j) _ h4).elim
      · exact (atom_ne_of_isSet (isSet_of_mem_powerset h5) _ rfl).elim
  · induction α using Ordinal.limitRecOn with
    | zero =>
      have hs := ma_zero_spec anchor uM
      intro h
      rcases (hs.2.2.2 _).mp h with ⟨k, h1⟩ | h2
      · exact atom_ne_of_isSet (hs.1 k) _ h1
      · exact hM i (atom_injective h2)
    | add_one β _ =>
      have hs := ma_succ_spec anchor uM β
      intro h
      rcases (hs.2.2.2 _).mp h with ⟨k, h1⟩ | h2 | h3
      · exact atom_ne_of_isSet (hs.1 k) _ h1
      · exact hM i (atom_injective h2)
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h3) _ rfl
    | limit l hlim _ =>
      have hs := ma_limit_spec anchor uM hlim
      intro h
      rcases (hs.2.2.2 _).mp h with ⟨k, h1⟩ | h2 | ⟨β, _, h3⟩ | ⟨β, _, h4⟩
      · exact atom_ne_of_isSet (hs.1 k) _ h1
      · exact hM i (atom_injective h2)
      · exact atom_ne_of_isSet (ma_isSet anchor uM β).2 _ h3
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h4) _ rfl
  · induction α using Ordinal.limitRecOn with
    | zero =>
      have hs := ma_zero_spec anchor uM
      intro h
      rcases (hs.2.2.1 i _).mp h with h1 | ⟨k, _, h2⟩ | h3
      · exact atom_ne_of_isSet hs.2.1 _ h1
      · exact atom_ne_of_isSet (hs.1 k) _ h2
      · exact hM i (atom_injective h3).symm
    | add_one β _ =>
      have hs := ma_succ_spec anchor uM β
      intro h
      rcases (hs.2.2.1 i _).mp h with h1 | ⟨k, _, h2⟩ | h3 | h4
      · exact atom_ne_of_isSet hs.2.1 _ h1
      · exact atom_ne_of_isSet (hs.1 k) _ h2
      · exact hM i (atom_injective h3).symm
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h4) _ rfl
    | limit l hlim _ =>
      have hs := ma_limit_spec anchor uM hlim
      intro h
      rcases (hs.2.2.1 i _).mp h with h1 | ⟨k, _, h2⟩ | h3 | ⟨β, _, h4⟩ | ⟨β, _, h5⟩
      · exact atom_ne_of_isSet hs.2.1 _ h1
      · exact atom_ne_of_isSet (hs.1 k) _ h2
      · exact hM i (atom_injective h3).symm
      · exact atom_ne_of_isSet ((ma_isSet anchor uM β).1 i) _ h4
      · exact atom_ne_of_isSet (isSet_of_mem_powerset h5) _ rfl

/-- All agents and the macro node are pairwise distinct at every ordinal stage. -/
theorem multiAgent_pairwise_distinct {A I : Type u} {anchor : I → A} {uM : A}
    (hinj : Function.Injective anchor) (hM : ∀ i, anchor i ≠ uM) :
    (∀ α i j, i ≠ j → (multiAgentTransfiniteNet anchor uM α).1 i ≠
      (multiAgentTransfiniteNet anchor uM α).1 j) ∧
    (∀ α i, (multiAgentTransfiniteNet anchor uM α).1 i ≠
      (multiAgentTransfiniteNet anchor uM α).2) := by
  have hiso := multiAgent_atom_isolation hinj hM
  refine ⟨fun α i j hne heq => ?_, fun α i heq => ?_⟩
  · have hmem := (hiso.1 α i i).mpr rfl
    rw [heq] at hmem
    exact hne ((hiso.1 α i j).mp hmem)
  · have hmem := (hiso.1 α i i).mpr rfl
    rw [heq] at hmem
    exact hiso.2.1 α i hmem

private theorem ma_succ_jump {A I : Type u} (anchor : I → A) (uM : A) (α : Ordinal.{u}) :
    (∀ i, 2 ^ memberCard ((multiAgentTransfiniteNet anchor uM α).1 i) ≤
      memberCard ((multiAgentTransfiniteNet anchor uM (α + 1)).1 i)) ∧
    2 ^ memberCard (multiAgentTransfiniteNet anchor uM α).2 ≤
      memberCard (multiAgentTransfiniteNet anchor uM (α + 1)).2 := by
  have hs := ma_succ_spec anchor uM α
  refine ⟨fun i => le_trans (two_pow_memberCard_le_powerset _)
    (memberCard_le_of_mem_imp fun z hz => (hs.2.2.1 i z).mpr (Or.inr (Or.inr (Or.inr hz)))),
    le_trans (two_pow_memberCard_le_powerset _)
      (memberCard_le_of_mem_imp fun z hz => (hs.2.2.2 z).mpr (Or.inr (Or.inr hz)))⟩

private theorem ma_limit_jump {A I : Type u} (anchor : I → A) (uM : A) {l : Ordinal.{u}}
    (hlim : Order.IsSuccLimit l) {β : Ordinal.{u}} (hβ : β < l) :
    (∀ i, 2 ^ memberCard ((multiAgentTransfiniteNet anchor uM β).1 i) ≤
      memberCard ((multiAgentTransfiniteNet anchor uM l).1 i)) ∧
    2 ^ memberCard (multiAgentTransfiniteNet anchor uM β).2 ≤
      memberCard (multiAgentTransfiniteNet anchor uM l).2 := by
  have hs := ma_limit_spec anchor uM hlim
  refine ⟨fun i => le_trans (two_pow_memberCard_le_powerset _)
    (memberCard_le_of_mem_imp fun z hz =>
      (hs.2.2.1 i z).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨β, hβ, hz⟩))))),
    le_trans (two_pow_memberCard_le_powerset _)
      (memberCard_le_of_mem_imp fun z hz =>
        (hs.2.2.2 z).mpr (Or.inr (Or.inr (Or.inr ⟨β, hβ, hz⟩))))⟩

private theorem ma_strictMono {A I : Type u} (anchor : I → A) (uM : A) {β α : Ordinal.{u}}
    (h : β < α) :
    (∀ i, memberCard ((multiAgentTransfiniteNet anchor uM β).1 i) <
      memberCard ((multiAgentTransfiniteNet anchor uM α).1 i)) ∧
    memberCard (multiAgentTransfiniteNet anchor uM β).2 <
      memberCard (multiAgentTransfiniteNet anchor uM α).2 := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (not_lt_of_ge zero_le h).elim
  | add_one γ ih =>
    have hj := ma_succ_jump anchor uM γ
    rcases eq_or_lt_of_le (Order.le_of_lt_succ h) with rfl | hlt
    · exact ⟨fun i => lt_of_lt_of_le (Cardinal.cantor _) (hj.1 i),
        lt_of_lt_of_le (Cardinal.cantor _) hj.2⟩
    · have hi := ih hlt
      exact ⟨fun i => lt_trans (hi.1 i) (lt_of_lt_of_le (Cardinal.cantor _) (hj.1 i)),
        lt_trans hi.2 (lt_of_lt_of_le (Cardinal.cantor _) hj.2)⟩
  | limit l hlim _ =>
    have hj := ma_limit_jump anchor uM hlim h
    exact ⟨fun i => lt_of_lt_of_le (Cardinal.cantor _) (hj.1 i),
      lt_of_lt_of_le (Cardinal.cantor _) hj.2⟩

private theorem ma_omega_aleph0 {A I : Type u} (anchor : I → A) (uM : A) :
    (∀ i, Cardinal.aleph0 ≤
      memberCard ((multiAgentTransfiniteNet anchor uM Ordinal.omega0).1 i)) ∧
    Cardinal.aleph0 ≤ memberCard (multiAgentTransfiniteNet anchor uM Ordinal.omega0).2 := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
  have hs := ma_limit_spec anchor uM hlim
  constructor
  · intro i
    let f : ULift.{u} ℕ → Hyperset.{u} A :=
      fun n => (multiAgentTransfiniteNet anchor uM n.down).1 i
    have hinj : Function.Injective f := by
      rintro ⟨m⟩ ⟨n⟩ heq
      apply congrArg ULift.up
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt ((ma_strictMono anchor uM (Nat.cast_lt.mpr hlt)).1 i)
          (congrArg memberCard heq)
      · exact ne_of_lt ((ma_strictMono anchor uM (Nat.cast_lt.mpr hgt)).1 i)
          (congrArg memberCard heq.symm)
    have hmem : ∀ n, Mem (f n) ((multiAgentTransfiniteNet anchor uM Ordinal.omega0).1 i) :=
      fun n => (hs.2.2.1 i _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨n.down, Ordinal.natCast_lt_omega0 n.down, rfl⟩))))
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat] using cardinal_mk_le_memberCard f hinj hmem
  · let f : ULift.{u} ℕ → Hyperset.{u} A :=
      fun n => (multiAgentTransfiniteNet anchor uM n.down).2
    have hinj : Function.Injective f := by
      rintro ⟨m⟩ ⟨n⟩ heq
      apply congrArg ULift.up
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (ma_strictMono anchor uM (Nat.cast_lt.mpr hlt)).2
          (congrArg memberCard heq)
      · exact ne_of_lt (ma_strictMono anchor uM (Nat.cast_lt.mpr hgt)).2
          (congrArg memberCard heq.symm)
    have hmem : ∀ n, Mem (f n) (multiAgentTransfiniteNet anchor uM Ordinal.omega0).2 :=
      fun n => (hs.2.2.2 _).mpr (Or.inr (Or.inr (Or.inl
        ⟨n.down, Ordinal.natCast_lt_omega0 n.down, rfl⟩)))
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat] using cardinal_mk_le_memberCard f hinj hmem

/-- Every agent and the macro node dominate `Cardinal.beth α` at stage `Ordinal.omega0 + α`
(valid for every `I : Type u`, including `IsEmpty I`). -/
theorem multiAgent_beth_surge {A I : Type u} (anchor : I → A) (uM : A) (α : Ordinal.{u}) :
    (∀ i, Cardinal.beth α ≤
      memberCard ((multiAgentTransfiniteNet anchor uM (Ordinal.omega0 + α)).1 i)) ∧
    Cardinal.beth α ≤ memberCard (multiAgentTransfiniteNet anchor uM (Ordinal.omega0 + α)).2 := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa [Cardinal.beth_zero] using ma_omega_aleph0 anchor uM
  | add_one β ih =>
    have hadd : Ordinal.omega0 + (β + 1) = (Ordinal.omega0 + β) + 1 := (add_assoc _ _ _).symm
    rw [Cardinal.beth_add_one, hadd]
    have hj := ma_succ_jump anchor uM (Ordinal.omega0 + β)
    exact ⟨fun i => le_trans (Cardinal.power_le_power_left (by norm_num) (ih.1 i)) (hj.1 i),
      le_trans (Cardinal.power_le_power_left (by norm_num) ih.2) hj.2⟩
  | limit l hlim ih =>
    have : Nonempty (Set.Iio l) := (Order.IsSuccLimit.nonempty_Iio hlim).to_subtype
    rw [Cardinal.beth_limit hlim]
    refine ⟨fun i => ciSup_le fun a => ?_, ciSup_le fun a => ?_⟩
    · have hlt : Ordinal.omega0 + a.val < Ordinal.omega0 + l :=
        add_lt_add_right a.property Ordinal.omega0
      exact le_trans ((ih a.val a.property).1 i) (le_of_lt ((ma_strictMono anchor uM hlt).1 i))
    · have hlt : Ordinal.omega0 + a.val < Ordinal.omega0 + l :=
        add_lt_add_right a.property Ordinal.omega0
      exact le_trans (ih a.val a.property).2 (le_of_lt (ma_strictMono anchor uM hlt).2)

/-!
## Layer 4: Diagonal Rule-Rewrite Escalation and Dual-Mode Switch
-/

/-- Flat system forming the union of all members of `x` and all `R j x`. -/
noncomputable def familyUnionSys {A J : Type u}
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    FlatSystem.{u} A PUnit.{u + 1} where
  edge _ _ := False
  Param _ := @Shrink.{u} {z : Hyperset.{u} A // Mem z x} (small_members x) ⊕
    (Σ j : J, @Shrink.{u} {z : Hyperset.{u} A // Mem z (R j x)} (small_members (R j x)))
  param _ := Sum.elim (fun p => ((memberEquiv x).symm p).val)
    (fun jp => ((memberEquiv (R jp.1 x)).symm jp.2).val)

/-- Small union of all members of `x` and all members of `R j x` across `j : J`. -/
noncomputable def familyUnion {A J : Type u}
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) : Hyperset.{u} A :=
  Classical.choose (solution_exists (familyUnionSys R x)) PUnit.unit

private theorem mem_familyUnion_iff {A J : Type u}
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x z : Hyperset.{u} A) :
    Mem z (familyUnion R x) ↔ Mem z x ∨ ∃ j : J, Mem z (R j x) := by
  dsimp only [familyUnion]
  have hspec := (Classical.choose_spec (solution_exists (familyUnionSys R x)) PUnit.unit).2 z
  rw [hspec]
  constructor
  · rintro (⟨_, hf, _⟩ | ⟨p, rfl⟩)
    · exact hf.elim
    · cases p with
      | inl p => exact Or.inl ((memberEquiv x).symm p).property
      | inr jp => exact Or.inr ⟨jp.1, ((memberEquiv (R jp.1 x)).symm jp.2).property⟩
  · rintro (hz | ⟨j, hjz⟩)
    · exact Or.inr ⟨.inl (memberEquiv x ⟨z, hz⟩), by simp [familyUnionSys]⟩
    · exact Or.inr ⟨.inr ⟨j, memberEquiv (R j x) ⟨z, hjz⟩⟩, by simp [familyUnionSys]⟩

/-- Diagonal step diagonalizing over a `Type u`-small operator family `R` applied to `x`. -/
noncomputable def diagonalRuleStep {A J : Type u} (uA uM : A)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    Hyperset.{u} A × Hyperset.{u} A :=
  let U := familyUnion R x
  twoAtomSol uA uM (powEl U) (powEl U)

/-- Both components of `diagonalRuleStep` are mutually members and isolate `uA ≠ uM`. -/
theorem diagonalRuleStep_mutual_mem {A J : Type u} {uA uM : A} (hne : uA ≠ uM)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    Mem (diagonalRuleStep uA uM R x).2 (diagonalRuleStep uA uM R x).1 ∧
    Mem (diagonalRuleStep uA uM R x).1 (diagonalRuleStep uA uM R x).2 ∧
    Mem (atom uA) (diagonalRuleStep uA uM R x).1 ∧
    ¬ Mem (atom uA) (diagonalRuleStep uA uM R x).2 ∧
    Mem (atom uM) (diagonalRuleStep uA uM R x).2 ∧
    ¬ Mem (atom uM) (diagonalRuleStep uA uM R x).1 := by
  have hs := twoAtomSol_spec uA uM (powEl (familyUnion R x)) (powEl (familyUnion R x))
  have hneA : atom uA ≠ atom uM := fun h => hne (atom_injective h)
  dsimp only [diagonalRuleStep]
  refine ⟨(hs.2.2.1 _).mpr (Or.inl rfl), (hs.2.2.2 _).mpr (Or.inl rfl),
    (hs.2.2.1 _).mpr (Or.inr (Or.inl rfl)), ?_,
    (hs.2.2.2 _).mpr (Or.inr (Or.inl rfl)), ?_⟩
  · intro h
    rcases (hs.2.2.2 _).mp h with h1 | h2 | ⟨p, hp⟩
    · exact atom_ne_of_isSet hs.1 uA h1
    · exact hneA h2
    · exact atom_ne_of_isSet (isSet_of_mem_powerset ((exists_powEl_iff _ _).mp ⟨p, hp⟩)) uA rfl
  · intro h
    rcases (hs.2.2.1 _).mp h with h1 | h2 | ⟨p, hp⟩
    · exact atom_ne_of_isSet hs.2.1 uM h1
    · exact hneA.symm h2
    · exact atom_ne_of_isSet (isSet_of_mem_powerset ((exists_powEl_iff _ _).mp ⟨p, hp⟩)) uM rfl

/-- The diagonal step strictly dominates `x` and every `R j x` in member cardinality. -/
theorem diagonalRuleStep_dominates_family {A J : Type u} (uA uM : A)
    (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A) :
    memberCard x < memberCard (diagonalRuleStep uA uM R x).1 ∧
    ∀ j : J, memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 ∧
      (diagonalRuleStep uA uM R x).1 ≠ R j x := by
  have hj := (twoAtomSol_pow_card uA uM (familyUnion R x) (familyUnion R x)).1
  have hU : memberCard (familyUnion R x) < memberCard (diagonalRuleStep uA uM R x).1 :=
    lt_of_lt_of_le (Cardinal.cantor _) hj
  refine ⟨lt_of_le_of_lt (memberCard_le_of_mem_imp fun z hz =>
      (mem_familyUnion_iff R x z).mpr (Or.inl hz)) hU, fun j => ?_⟩
  have hlt : memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 :=
    lt_of_le_of_lt (memberCard_le_of_mem_imp fun z hz =>
      (mem_familyUnion_iff R x z).mpr (Or.inr ⟨j, hz⟩)) hU
  exact ⟨hlt, fun heq => ne_of_lt hlt (congrArg memberCard heq.symm)⟩

/-- Iterated diagonal escalation over a growing sequence of `Type u`-small operator families. -/
noncomputable def diagonalRuleIter {A : Type u} (uA uM : A) {J : ℕ → Type u}
    (R : ∀ n, J n → Hyperset.{u} A → Hyperset.{u} A) (x₀ : Hyperset.{u} A) :
    ℕ → Hyperset.{u} A
  | 0 => x₀
  | n + 1 =>
      (diagonalRuleStep uA uM
        (fun p : Σ k : Fin (n + 1), Σ _ : Fin (n + 1), J k.val =>
          fun _ => R p.1.val p.2.2 (diagonalRuleIter uA uM R x₀ p.2.1.val))
        (diagonalRuleIter uA uM R x₀ n)).1
termination_by n => n
decreasing_by
  · exact p.2.1.isLt
  · exact Nat.lt_succ_self n

/-- Member cardinality strictly escalates at every step and dominates every operator in stages
`≤ n` applied to every earlier iterate `≤ n`. -/
theorem ruleSpace_strict_escalation {A : Type u} (uA uM : A) {J : ℕ → Type u}
    (R : ∀ n, J n → Hyperset.{u} A → Hyperset.{u} A) (x₀ : Hyperset.{u} A) :
    StrictMono (fun n => memberCard (diagonalRuleIter uA uM R x₀ n)) ∧
    ∀ n : ℕ, ∀ k ≤ n, ∀ m ≤ n, ∀ j : J k,
      memberCard (R k j (diagonalRuleIter uA uM R x₀ m)) <
        memberCard (diagonalRuleIter uA uM R x₀ (n + 1)) := by
  have hstep : ∀ n : ℕ,
      memberCard (diagonalRuleIter uA uM R x₀ n) <
        memberCard (diagonalRuleIter uA uM R x₀ (n + 1)) ∧
      ∀ k ≤ n, ∀ m ≤ n, ∀ j : J k,
        memberCard (R k j (diagonalRuleIter uA uM R x₀ m)) <
          memberCard (diagonalRuleIter uA uM R x₀ (n + 1)) := by
    intro n
    rw [diagonalRuleIter]
    have hd := diagonalRuleStep_dominates_family uA uM
      (fun p : Σ k : Fin (n + 1), Σ _ : Fin (n + 1), J k.val =>
        fun _ => R p.1.val p.2.2 (diagonalRuleIter uA uM R x₀ p.2.1.val))
      (diagonalRuleIter uA uM R x₀ n)
    refine ⟨hd.1, fun k hk m hm j => ?_⟩
    exact (hd.2 ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨m, Nat.lt_succ_of_le hm⟩, j⟩).1
  exact ⟨strictMono_nat_of_lt_succ (fun n => (hstep n).1), fun n => (hstep n).2⟩

/-- Operating mode of the unified damping/surge dynamical engine. -/
inductive SurgeMode : Type
  | damped
  | surge
  deriving DecidableEq

/-- Unified state space carrying the operating mode, the five-phase real state
(`FiveElementDamping`), the transfinite hyperset stage ordinal, and an auxiliary environment. -/
structure DualModeState (E : Type v) where
  /-- Active dynamical regime (`damped` vs. `surge`). -/
  mode : SurgeMode
  /-- Five-phase real state vector governed by `T_bal` in `damped` mode. -/
  phase : Fin 5 → ℝ
  /-- Ordinal stage along `transfiniteSpiral` advanced in `surge` mode. -/
  stage : Ordinal.{u}
  /-- Preserved auxiliary environment. -/
  env : E

/-- Mode-switching operator toggling between `damped` and `surge` while preserving `phase`,
`stage`, and `env`. -/
def toggleMode {E : Type v} (s : DualModeState.{u, v} E) : DualModeState.{u, v} E :=
  { s with mode := match s.mode with | .damped => .surge | .surge => .damped }

/-- Unified mode-indexed step operator: in `damped` mode applies `T_bal` to `phase` (holding
`stage` fixed); in `surge` mode advances `stage` by `+ 1` along `transfiniteSpiral` (holding
`phase` fixed). -/
noncomputable def dualModeStep {E : Type v} (s : DualModeState.{u, v} E) :
    DualModeState.{u, v} E :=
  match s.mode with
  | .damped => { s with phase := T_bal s.phase }
  | .surge => { s with stage := s.stage + 1 }

/-- Observable hyperset at the state's current transfinite spiral stage. -/
noncomputable def dualModeHyperset {A : Type u} {E : Type v} (uA uM : A)
    (s : DualModeState.{u, v} E) : Hyperset.{u} A :=
  (transfiniteSpiral uA uM s.stage).1

private lemma dualModeStep_damped_iter {E : Type v} (s : DualModeState.{u, v} E)
    (hm : s.mode = .damped) (n : ℕ) :
    dualModeStep^[n] s = { s with phase := T_bal^[n] s.phase } := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    dsimp only [dualModeStep]
    rw [hm]

private lemma dualModeStep_surge_iter {E : Type v} (s : DualModeState.{u, v} E)
    (hm : s.mode = .surge) (n : ℕ) :
    dualModeStep^[n] s = { s with stage := s.stage + (n : Ordinal.{u}) } := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [dualModeStep]
    rw [hm, Nat.cast_succ, add_assoc]

/-- Master dual-mode switch theorem over `DualModeState`, `toggleMode`, `dualModeStep`, and
`dualModeHyperset`:
1. `toggleMode` is an involutive mode switch preserving `phase`, `stage`, and `env`.
2. In `damped` mode, `dualModeStep` freezes `stage`, contracts `phase` exponentially at rate
   `(99/100)^n` toward `eqState`, and admits a fixed point `sStar` at `phase = eqState` (zero-phase-
   gap `PutGetLens` fixed point).
3. Switching `sStar` via `toggleMode` enters `surge` mode, where `dualModeStep` has no fixed point,
   jumps `memberCard (dualModeHyperset uA uM _)` by `2 ^ κ` at every step, preserves `HImageFinite`
   at finite stages while breaking it at `Ordinal.omega0`, climbs `Cardinal.beth α` at
   `Ordinal.omega0 + α`, pierces every fixed hyperset ceiling `U`, and diagonally breaks any
   `Type u`-small operator family `R`.
4. Switching any `surge` state back via `toggleMode` re-engages `damped` mode, immediately freezing
   `stage` and restoring `(99/100)^n` exponential contraction to `eqState`. -/
theorem damping_vs_transfiniteSurge_switch {A : Type u} (uA uM : A) {E : Type v} (e : E) :
    (∀ s : DualModeState.{u, v} E,
      toggleMode (toggleMode s) = s ∧ (toggleMode s).mode ≠ s.mode) ∧
    ((∀ s : DualModeState.{u, v} E, s.mode = .damped → ∀ n : ℕ,
        (dualModeStep^[n] s).mode = .damped ∧
        (dualModeStep^[n] s).stage = s.stage ∧
        lyapEnergy eqState (dualModeStep^[n] s).phase ≤
          (99 / 100) ^ n * lyapEnergy eqState s.phase) ∧
      (∃ sStar : DualModeState.{u, v} E,
        sStar.mode = .damped ∧ sStar.phase = eqState ∧ dualModeStep sStar = sStar ∧
        (let L : Dynamics.PutGetLens (DualModeState.{u, v} E) (Fin 5 → ℝ) :=
          ⟨⟨DualModeState.phase, fun s a => { s with phase := a }⟩, fun _ _ => rfl⟩
         sStar = L.put sStar (T_bal (L.get sStar))) ∧
        (toggleMode sStar).mode = .surge ∧
        (∀ n : ℕ, 2 ^ memberCard (dualModeHyperset uA uM (dualModeStep^[n] (toggleMode sStar))) ≤
          memberCard (dualModeHyperset uA uM (dualModeStep^[n + 1] (toggleMode sStar)))))) ∧
    ((∀ s : DualModeState.{u, v} E, s.mode = .surge → dualModeStep s ≠ s) ∧
      (∀ s : DualModeState.{u, v} E, s.mode = .surge → ∀ n : ℕ,
        (dualModeStep^[n] (toggleMode s)).mode = .damped ∧
        (dualModeStep^[n] (toggleMode s)).stage = s.stage ∧
        lyapEnergy eqState (dualModeStep^[n] (toggleMode s)).phase ≤
          (99 / 100) ^ n * lyapEnergy eqState s.phase) ∧
      (∀ n : ℕ, Dynamics.HImageFinite (transfiniteSpiral uA uM n).1 ∧
        Dynamics.HImageFinite (transfiniteSpiral uA uM n).2) ∧
      ¬ Dynamics.HImageFinite (transfiniteSpiral uA uM Ordinal.omega0).1 ∧
      (∀ α : Ordinal.{u},
        Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).1 ∧
        Cardinal.beth α ≤ memberCard (transfiniteSpiral uA uM (Ordinal.omega0 + α)).2) ∧
      (∀ U : Hyperset.{u} A, ∃ α : Ordinal.{u},
        memberCard U < memberCard (transfiniteSpiral uA uM α).1 ∧
        ¬ ∃ f : {z : Hyperset.{u} A // Mem z U} →
          {z : Hyperset.{u} A // Mem z (transfiniteSpiral uA uM α).1},
          Function.Surjective f) ∧
      (∀ {J : Type u} (R : J → Hyperset.{u} A → Hyperset.{u} A) (x : Hyperset.{u} A),
        memberCard x < memberCard (diagonalRuleStep uA uM R x).1 ∧
        ∀ j : J, memberCard (R j x) < memberCard (diagonalRuleStep uA uM R x).1 ∧
          (diagonalRuleStep uA uM R x).1 ≠ R j x)) := by
  have hfix : T_bal eqState = eqState := (fiveStep_balanced_unique_fix eqState).mpr rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_,
    transfiniteSpiral_finite_hImageFinite uA uM,
    transfiniteSpiral_escapes_hImageFinite uA uM,
    transfiniteSpiral_beth_dominates uA uM,
    transfiniteSpiral_no_ceiling uA uM,
    fun R x => diagonalRuleStep_dominates_family uA uM R x⟩
  · intro s
    cases hm : s.mode with
    | damped =>
      refine ⟨?_, by simp [toggleMode, hm]⟩
      cases s; simp only [toggleMode] at hm ⊢; subst hm; rfl
    | surge =>
      refine ⟨?_, by simp [toggleMode, hm]⟩
      cases s; simp only [toggleMode] at hm ⊢; subst hm; rfl
  · intro s hm n
    rw [dualModeStep_damped_iter s hm n]
    exact ⟨hm, rfl, (fiveStep_global_exponential_convergence s.phase).1 n⟩
  · let sStar : DualModeState.{u, v} E := ⟨.damped, eqState, 0, e⟩
    refine ⟨sStar, rfl, rfl, ?_, ?_, rfl, ?_⟩
    · change DualModeState.mk .damped (T_bal eqState) 0 e = sStar
      rw [hfix]
    · change sStar = DualModeState.mk .damped (T_bal eqState) 0 e
      rw [hfix]
    · intro n
      have hs : (toggleMode sStar).mode = .surge := rfl
      rw [dualModeStep_surge_iter (toggleMode sStar) hs n,
        dualModeStep_surge_iter (toggleMode sStar) hs (n + 1)]
      dsimp only [dualModeHyperset, toggleMode, sStar]
      rw [zero_add, zero_add, Nat.cast_succ]
      exact (transfiniteSpiral_succ_cantor_jump uA uM (n : Ordinal.{u})).1
  · intro s hm heq
    have hst : (dualModeStep s).stage = s.stage := congrArg DualModeState.stage heq
    dsimp only [dualModeStep] at hst
    rw [hm] at hst
    exact ne_of_gt (Order.lt_succ s.stage) hst
  · intro s hm n
    have htd : (toggleMode s).mode = .damped := by simp [toggleMode, hm]
    rw [dualModeStep_damped_iter (toggleMode s) htd n]
    exact ⟨htd, rfl, (fiveStep_global_exponential_convergence s.phase).1 n⟩

end Extensions

end Indra
