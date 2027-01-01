/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions.PrimeEventNet
public import Indra.Dynamics.LawvereRosen
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Categorical Lawvere Obstructions and Winskel (1986) Equivalence

This module develops two categorical layers over `Indra.Dynamics.LawvereRosen` and
`Indra.Extensions.PrimeEventNet`:

1. **Cartesian-Closed Lawvere Fixed-Point Theorem & Categorical Lenses**:
   - `WeaklyPointSurjective`, `ccc_lawvere_fixed_point`, `ccc_lawvere_exponential`,
     `ccc_lawvere_obstruction`, `ccc_lawvere_exponential_obstruction`, and
     `ccc_lawvere_recovers_type`.
   - `CatPutGetLens` and `cat_lens_zero_phase_gap_impossible`.
2. **Winskel (1986) Full Category-Level Equivalence**:
   - Categories `PESCat.{u}` (prime event structures with Winskel partial morphisms `PESHom`) and
     `PrimeAlgDomCat.{u}` (coherent finitary prime algebraic domains with compatible-sup-preserving,
     binary-compatible-inf-preserving, prime-step-subsingleton morphisms `PrimeAlgDomHom`).
   - Functors `configFunctor` and `domainToESFunctor`, natural isomorphisms `winskelUnitIso` and
     `winskelCounitIso`, full equivalence `winskelEquivalence`, derived adjunction
     `winskelAdjunction`, and the concrete partial morphism witness `spiralTrackProjection`.
-/

@[expose] public section

namespace Indra

namespace Extensions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.CartesianClosed

/-! ## 1. Categorical Lawvere Fixed-Point Theorem and Lenses -/

section CategoricalLawvere

universe u₁ v₁ u

/-- A morphism `f : A ⊗ A ⟶ B` in a cartesian monoidal category is weakly point-surjective
(with parameter on the right factor, matching `MonoidalClosed.uncurry`) if every `h : A ⟶ B` is
realized as `lift (𝟙 A) (toUnit A ≫ a) ≫ f` for some global point `a : 𝟙_ C ⟶ A`. -/
def WeaklyPointSurjective {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (f : A ⊗ A ⟶ B) : Prop :=
  ∀ h : A ⟶ B, ∃ a : 𝟙_ C ⟶ A, lift (𝟙 A) (toUnit A ≫ a) ≫ f = h

/-- **Lawvere's fixed-point theorem in any cartesian monoidal category**:
if `f : A ⊗ A ⟶ B` is weakly point-surjective, every endomorphism `g : B ⟶ B` has a global
fixed point `b : 𝟙_ C ⟶ B`. -/
theorem ccc_lawvere_fixed_point {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (f : A ⊗ A ⟶ B) (hf : WeaklyPointSurjective f) (g : B ⟶ B) :
    ∃ b : 𝟙_ C ⟶ B, b ≫ g = b := by
  let diag : A ⟶ A ⊗ A := lift (𝟙 A) (𝟙 A)
  obtain ⟨a, ha⟩ := hf (diag ≫ f ≫ g)
  refine ⟨a ≫ diag ≫ f, ?_⟩
  have hunit : a ≫ toUnit A = 𝟙 (𝟙_ C) :=
    toUnit_unique (a ≫ toUnit A) (𝟙 (𝟙_ C))
  calc
    (a ≫ diag ≫ f) ≫ g
        = a ≫ diag ≫ f ≫ g := by simp only [Category.assoc]
    _ = a ≫ lift (𝟙 A) (toUnit A ≫ a) ≫ f := by rw [← ha]
    _ = (a ≫ lift (𝟙 A) (toUnit A ≫ a)) ≫ f := by simp only [Category.assoc]
    _ = lift (a ≫ 𝟙 A) (a ≫ toUnit A ≫ a) ≫ f := by rw [comp_lift]
    _ = lift a a ≫ f := by
          rw [Category.comp_id, ← Category.assoc, hunit, Category.id_comp]
    _ = lift (a ≫ 𝟙 A) (a ≫ 𝟙 A) ≫ f := by rw [Category.comp_id]
    _ = (a ≫ diag) ≫ f := by rw [comp_lift]
    _ = a ≫ diag ≫ f := by simp only [Category.assoc]

/-- **Exponential form of Lawvere's fixed-point theorem** under `[MonoidalClosed C]`:
any point-surjective morphism `f : A ⟶ (A ⟹ B)` uncurries to a weakly point-surjective
morphism `A ⊗ A ⟶ B`, and hence forces every `g : B ⟶ B` to have a global fixed point. -/
theorem ccc_lawvere_exponential {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    {A B : C} (f : A ⟶ (A ⟹ B))
    (hf : ∀ k : 𝟙_ C ⟶ (A ⟹ B), ∃ a : 𝟙_ C ⟶ A, a ≫ f = k) :
    WeaklyPointSurjective (MonoidalClosed.uncurry f) ∧
    ∀ g : B ⟶ B, ∃ b : 𝟙_ C ⟶ B, b ≫ g = b := by
  have hwps : WeaklyPointSurjective (MonoidalClosed.uncurry f) := by
    intro h
    obtain ⟨a, ha⟩ := hf (MonoidalClosed.curry ((ρ_ A).hom ≫ h))
    refine ⟨a, ?_⟩
    have hlift : lift (𝟙 A) (toUnit A ≫ a) = (ρ_ A).inv ≫ (A ◁ a) := by
      apply hom_ext
      · simp only [lift_fst, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc]
    calc
      lift (𝟙 A) (toUnit A ≫ a) ≫ MonoidalClosed.uncurry f
          = (ρ_ A).inv ≫ (A ◁ a) ≫ MonoidalClosed.uncurry f := by
              rw [hlift, Category.assoc]
      _ = (ρ_ A).inv ≫ MonoidalClosed.uncurry (a ≫ f) := by
              rw [MonoidalClosed.uncurry_natural_left]
      _ = (ρ_ A).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ A).hom ≫ h)) := by
              rw [ha]
      _ = (ρ_ A).inv ≫ (ρ_ A).hom ≫ h := by rw [MonoidalClosed.uncurry_curry]
      _ = h := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact ⟨hwps, fun g => ccc_lawvere_fixed_point (MonoidalClosed.uncurry f) hwps g⟩

/-- **Categorical Lawvere obstruction**: if `δ : B ⟶ B` has no global fixed
point, no weakly point-surjective morphism `A ⊗ A ⟶ B` exists. -/
theorem ccc_lawvere_obstruction {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    {A B : C} (δ : B ⟶ B) (hno : ∀ b : 𝟙_ C ⟶ B, b ≫ δ ≠ b) :
    ¬ ∃ f : A ⊗ A ⟶ B, WeaklyPointSurjective f := by
  rintro ⟨f, hf⟩
  obtain ⟨b, hb⟩ := ccc_lawvere_fixed_point f hf δ
  exact hno b hb

/-- **Exponential Lawvere obstruction** under `[MonoidalClosed C]`: if `δ : B ⟶ B` has no
global fixed point, no point-surjective morphism `A ⟶ (A ⟹ B)` exists. -/
theorem ccc_lawvere_exponential_obstruction {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    {A B : C} (δ : B ⟶ B) (hno : ∀ b : 𝟙_ C ⟶ B, b ≫ δ ≠ b) :
    ¬ ∃ f : A ⟶ (A ⟹ B), ∀ k : 𝟙_ C ⟶ (A ⟹ B), ∃ a : 𝟙_ C ⟶ A, a ≫ f = k := by
  rintro ⟨f, hf⟩
  obtain ⟨b, hb⟩ := (ccc_lawvere_exponential f hf).2 δ
  exact hno b hb

/-- Instantiating `ccc_lawvere_fixed_point` in `Type u` recovers `Dynamics.lawvere_fixed_point`
from any surjective map `f : α → α → β`. -/
theorem ccc_lawvere_recovers_type {α β : Type u} (f : α → α → β)
    (hsurj : Function.Surjective f) :
    WeaklyPointSurjective (C := Type u) (A := α) (B := β)
      (TypeCat.ofHom fun p : α × α => f p.2 p.1) ∧
    ∀ g : β → β, ∃ b : β, g b = b := by
  let fMor : (α : Type u) ⊗ α ⟶ β := TypeCat.ofHom fun p : α × α => f p.2 p.1
  have hwps : WeaklyPointSurjective fMor := by
    intro h
    obtain ⟨a, ha⟩ := hsurj (fun x => h x)
    refine ⟨TypeCat.ofHom fun _ => a, ?_⟩
    ext x
    exact congrFun ha x
  refine ⟨hwps, fun g => ?_⟩
  obtain ⟨b, hb⟩ := ccc_lawvere_fixed_point fMor hwps (TypeCat.ofHom g)
  refine ⟨b PUnit.unit, ?_⟩
  exact congrArg (fun k => k PUnit.unit) hb

/-- A categorical PutGet lens in a cartesian monoidal category. -/
structure CatPutGetLens {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
    (M A : C) where
  /-- Observation morphism extracting the view `A` from the state `M`. -/
  get : M ⟶ A
  /-- Update morphism combining the current state `M` with a new view `A`. -/
  put : M ⊗ A ⟶ M
  /-- PutGet law: observing immediately after updating returns the supplied view. -/
  put_get : put ≫ get = snd M A

/-- **Zero-phase-gap impossibility for categorical PutGet lenses**: if `act : A ⟶ A`
has no global fixed point, then no global state `m : 𝟙_ C ⟶ M` is invariant under observing,
applying `act`, and putting back. -/
theorem cat_lens_zero_phase_gap_impossible {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] {M A : C} (L : CatPutGetLens M A)
    (act : A ⟶ A) (hno : ∀ a : 𝟙_ C ⟶ A, a ≫ act ≠ a) :
    ¬ ∃ m : 𝟙_ C ⟶ M, m = lift m (m ≫ L.get ≫ act) ≫ L.put := by
  rintro ⟨m, hm⟩
  have hfix : (m ≫ L.get) ≫ act = m ≫ L.get := by
    calc
      (m ≫ L.get) ≫ act
          = m ≫ L.get ≫ act := by simp only [Category.assoc]
      _ = lift m (m ≫ L.get ≫ act) ≫ snd M A := by rw [lift_snd]
      _ = lift m (m ≫ L.get ≫ act) ≫ (L.put ≫ L.get) := by rw [L.put_get]
      _ = (lift m (m ≫ L.get ≫ act) ≫ L.put) ≫ L.get := by simp only [Category.assoc]
      _ = m ≫ L.get := by rw [← hm]
  exact hno (m ≫ L.get) hfix

end CategoricalLawvere

/-! ## 2. Winskel (1986) Full Category Equivalence -/

section WinskelCategory

universe u

/-- Objects of the category of Winskel prime event structures. -/
structure PESCat : Type (u + 1) where
  /-- Underlying event type. -/
  Event : Type u
  /-- Prime event structure data on `Event`. -/
  es : PrimeEventStructure Event

/-- Objects of the category of coherent finitary prime algebraic domains. -/
structure PrimeAlgDomCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Partial order structure on `Carrier`. -/
  instOrder : PartialOrder Carrier
  /-- Prime algebraic domain data on `Carrier`. -/
  dom : @PrimeAlgebraicDomain Carrier instOrder

instance instPartialOrderPrimeAlgDomCat (X : PrimeAlgDomCat.{u}) : PartialOrder X.Carrier :=
  X.instOrder

/-- The strict predecessor supremum of an element `p` in a prime algebraic domain: the supremum
of all complete primes strictly below `p`. -/
def primePred {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) (p : D) : D :=
  dom.sup {q : D | dom.IsCompletePrime q ∧ q < p}
    (fun _ h₁ _ h₂ => ⟨p, le_of_lt h₁.2, le_of_lt h₂.2⟩)

theorem primePred_le {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D) (p : D) :
    primePred dom p ≤ p :=
  (dom.sup_le_iff _ _ p).mpr fun _ hq => le_of_lt hq.2

theorem primePred_configDomain_val {E : Type u} (ES : PrimeEventStructure E) (e : E) :
    (primePred (configDomain ES) ⟨principalCause ES e, principalCause_isConfig ES e⟩).val =
      {d : E | ES.le d e ∧ d ≠ e} := by
  let P : Config ES := ⟨principalCause ES e, principalCause_isConfig ES e⟩
  apply Set.Subset.antisymm
  · rintro d ⟨Q, ⟨hQprime, hQlt⟩, hdQ⟩
    rcases (configDomain_isCompletePrime_iff ES Q).mp hQprime with ⟨q, hQeq⟩
    have hqe : ES.le q e := hQlt.le (by rw [hQeq]; exact ES.le_refl q)
    have hdq : ES.le d q := by
      have : d ∈ principalCause ES q := by rwa [← hQeq]
      exact this
    have hde : ES.le d e := ES.le_trans d q e hdq hqe
    refine ⟨hde, ?_⟩
    rintro rfl
    apply hQlt.ne
    apply Subtype.ext
    apply Set.Subset.antisymm hQlt.le
    intro x hxe
    rw [hQeq]
    exact ES.le_trans x d q hxe hdq
  · rintro d ⟨hde, hne⟩
    let Q : Config ES := ⟨principalCause ES d, principalCause_isConfig ES d⟩
    refine ⟨Q, ⟨(configDomain_isCompletePrime_iff ES Q).mpr ⟨d, rfl⟩, ?_⟩, ES.le_refl d⟩
    refine lt_of_le_of_ne (fun x hxd => ES.le_trans x d e hxd hde) ?_
    intro hEQ
    have hed : ES.le e d := by
      have : e ∈ Q.val := by rw [hEQ]; exact ES.le_refl e
      exact this
    exact hne (ES.le_antisymm d e hde hed)

/-- A Winskel (1986) partial morphism between prime event structures: partially defined on events,
preserving causal coverings downward and reflecting conflict and non-injective collisions. -/
@[ext]
structure PESHom (X Y : PESCat.{u}) : Type u where
  /-- Partial map on events. -/
  toFun : X.Event → Option Y.Event
  /-- Every causal predecessor of an image event is itself covered by a causal predecessor. -/
  cause_cover : ∀ e₁ e₂, toFun e₁ = some e₂ → ∀ d₂, Y.es.le d₂ e₂ →
    ∃ d₁, X.es.le d₁ e₁ ∧ toFun d₁ = some d₂
  /-- Conflicts and distinct collisions reflect to conflicts in the source. -/
  conflict_reflect : ∀ e₁ e₁' e₂ e₂', toFun e₁ = some e₂ → toFun e₁' = some e₂' →
    (Y.es.conflict e₂ e₂' ∨ (e₂ = e₂' ∧ e₁ ≠ e₁')) → X.es.conflict e₁ e₁'

/-- Identity and composition give prime event structures the category `PESCat`. -/
instance instCategoryPESCat : Category.{u} PESCat.{u} where
  Hom := PESHom
  id _ :=
    { toFun := some
      cause_cover := fun _ _ h d₂ hd₂ =>
        ⟨d₂, (Option.some.inj h) ▸ hd₂, rfl⟩
      conflict_reflect := fun _ _ _ _ h₁ h₂ hc => by
        cases h₁; cases h₂
        rcases hc with hconf | ⟨heq, hne⟩
        · exact hconf
        · exact absurd heq hne }
  comp f g :=
    { toFun := fun e₁ => (f.toFun e₁).bind g.toFun
      cause_cover := fun e₁ e₃ h d₃ hd₃ => by
        cases hf : f.toFun e₁ with
        | none => simp [hf] at h
        | some e₂ =>
          simp only [hf, Option.bind_some] at h
          rcases g.cause_cover e₂ e₃ h d₃ hd₃ with ⟨d₂, hd₂, hg₂⟩
          rcases f.cause_cover e₁ e₂ hf d₂ hd₂ with ⟨d₁, hd₁, hf₁⟩
          exact ⟨d₁, hd₁, by simp [hf₁, hg₂]⟩
      conflict_reflect := fun e₁ e₁' e₃ e₃' h₁ h₁' hc => by
        cases hf₁ : f.toFun e₁ with
        | none => simp [hf₁] at h₁
        | some e₂ =>
          cases hf₁' : f.toFun e₁' with
          | none => simp [hf₁'] at h₁'
          | some e₂' =>
            simp only [hf₁, Option.bind_some] at h₁
            simp only [hf₁', Option.bind_some] at h₁'
            rcases hc with hconf | ⟨heq, hne⟩
            · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁'
                (Or.inl (g.conflict_reflect e₂ e₂' e₃ e₃' h₁ h₁' (Or.inl hconf)))
            · by_cases he₂ : e₂ = e₂'
              · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁' (Or.inr ⟨he₂, hne⟩)
              · exact f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁'
                  (Or.inl (g.conflict_reflect e₂ e₂' e₃ e₃' h₁ h₁' (Or.inr ⟨heq, he₂⟩))) }
  id_comp _ := by apply PESHom.ext; funext e; rfl
  comp_id f := by
    apply PESHom.ext; funext e
    change (f.toFun e).bind some = f.toFun e
    cases f.toFun e <;> rfl
  assoc f g h := by
    apply PESHom.ext; funext e
    change ((f.toFun e).bind g.toFun).bind h.toFun =
      (f.toFun e).bind (fun x => (g.toFun x).bind h.toFun)
    cases f.toFun e <;> rfl

/-- A morphism of coherent finitary prime algebraic domains: preserves all compatible suprema,
preserves binary compatible infima (stability), and sends each complete prime step to at most
one new complete prime. -/
@[ext]
structure PrimeAlgDomHom (X Y : PrimeAlgDomCat.{u}) : Type u where
  /-- Underlying map on domain carriers. -/
  toFun : X.Carrier → Y.Carrier
  /-- Preservation of pairwise-compatible suprema. -/
  map_sup : ∀ (S : Set X.Carrier) (hS : PairwiseCompat S),
    ∃ hIm : PairwiseCompat (toFun '' S),
      toFun (X.dom.sup S hS) = Y.dom.sup (toFun '' S) hIm
  /-- Stability (binary compatible-infimum preservation) phrased via lower bounds. -/
  map_compat_inf : ∀ x y : X.Carrier, Compat x y →
    ∀ z : Y.Carrier, z ≤ toFun x → z ≤ toFun y →
      ∃ w : X.Carrier, w ≤ x ∧ w ≤ y ∧ z ≤ toFun w
  /-- Each complete prime step introduces at most one new complete prime in the codomain. -/
  prime_step_subsingleton : ∀ p : X.Carrier, X.dom.IsCompletePrime p →
    {r : Y.Carrier | Y.dom.IsCompletePrime r ∧ r ≤ toFun p ∧
      ¬ r ≤ toFun (primePred X.dom p)}.Subsingleton

theorem PrimeAlgDomHom.mono {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    {x y : X.Carrier} (hxy : x ≤ y) : f.toFun x ≤ f.toFun y := by
  have hS : PairwiseCompat ({x, y} : Set X.Carrier) := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · exact ⟨x, le_rfl, le_rfl⟩
    · exact ⟨y, hxy, le_rfl⟩
    · exact ⟨y, le_rfl, hxy⟩
    · exact ⟨y, le_rfl, le_rfl⟩
  have hsup : X.dom.sup {x, y} hS = y := by
    refine le_antisymm ?_ (X.dom.le_sup hS (by simp))
    refine (X.dom.sup_le_iff _ _ y).mpr ?_
    rintro a (rfl | rfl)
    · exact hxy
    · exact le_rfl
  obtain ⟨hIm, heq⟩ := f.map_sup {x, y} hS
  rw [← hsup, heq]
  exact Y.dom.le_sup hIm ⟨x, by simp, rfl⟩

theorem prime_le_map_sup_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (S : Set X.Carrier) (hS : PairwiseCompat S) {r : Y.Carrier} (hr : Y.dom.IsCompletePrime r) :
    r ≤ f.toFun (X.dom.sup S hS) ↔ ∃ s ∈ S, r ≤ f.toFun s := by
  obtain ⟨hIm, heq⟩ := f.map_sup S hS
  constructor
  · intro hle
    rw [heq] at hle
    rcases hr (f.toFun '' S) hIm hle with ⟨_, ⟨s, hs, rfl⟩, hrs⟩
    exact ⟨s, hs, hrs⟩
  · rintro ⟨s, hs, hrs⟩
    exact le_trans hrs (f.mono (X.dom.le_sup hS hs))

theorem prime_le_map_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (x : X.Carrier) {r : Y.Carrier} (hr : Y.dom.IsCompletePrime r) :
    r ≤ f.toFun x ↔ ∃ p : X.Carrier, X.dom.IsCompletePrime p ∧ p ≤ x ∧ r ≤ f.toFun p := by
  let P : Set X.Carrier := {p | IsCompletePrimeWith X.dom.sup p ∧ p ≤ x}
  have hP : PairwiseCompat P := fun _ hp _ hq => ⟨x, hp.2, hq.2⟩
  conv_lhs => rw [X.dom.prime_algebraic x]
  rw [prime_le_map_sup_iff f P hP hr]
  constructor
  · rintro ⟨p, ⟨hp, hpx⟩, hrp⟩
    exact ⟨p, hp, hpx, hrp⟩
  · rintro ⟨p, hp, hpx, hrp⟩
    exact ⟨p, ⟨hp, hpx⟩, hrp⟩

theorem dom_le_of_primes {D : Type u} [PartialOrder D] (dom : PrimeAlgebraicDomain D)
    {x y : D} (h : ∀ p, dom.IsCompletePrime p → p ≤ x → p ≤ y) : x ≤ y := by
  rw [dom.prime_algebraic x]
  exact (dom.sup_le_iff _ _ y).mpr fun p hp => h p hp.1 hp.2

theorem prime_step_comp_subsingleton {X Y Z : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) (g : PrimeAlgDomHom Y Z)
    (p : X.Carrier) (hp : X.dom.IsCompletePrime p) :
    {r : Z.Carrier | Z.dom.IsCompletePrime r ∧ r ≤ g.toFun (f.toFun p) ∧
      ¬ r ≤ g.toFun (f.toFun (primePred X.dom p))}.Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  let A : Set Y.Carrier :=
    {s | Y.dom.IsCompletePrime s ∧ s ≤ f.toFun p ∧ ¬ s ≤ f.toFun (primePred X.dom p)}
  have hA : A.Subsingleton := f.prime_step_subsingleton p hp
  by_cases hne : A.Nonempty
  · rcases hne with ⟨s₀, hs₀⟩
    have hlift : ∀ r : Z.Carrier,
        Z.dom.IsCompletePrime r ∧ r ≤ g.toFun (f.toFun p) ∧
          ¬ r ≤ g.toFun (f.toFun (primePred X.dom p)) →
        Z.dom.IsCompletePrime r ∧ r ≤ g.toFun s₀ ∧ ¬ r ≤ g.toFun (primePred Y.dom s₀) := by
      rintro r ⟨hrp, hrle, hrn⟩
      obtain ⟨s, hs, hsp, hrs⟩ := (prime_le_map_iff g (f.toFun p) hrp).mp hrle
      have hs_not : ¬ s ≤ f.toFun (primePred X.dom p) := fun hle =>
        hrn (le_trans hrs (g.mono hle))
      have hs_eq : s = s₀ := hA ⟨hs, hsp, hs_not⟩ hs₀
      subst hs_eq
      refine ⟨hrp, hrs, fun hpred => hrn (le_trans hpred (g.mono ?_))⟩
      refine (Y.dom.sup_le_iff _ _ _).mpr fun t ⟨ht, hts⟩ => ?_
      by_contra hnt
      have ht_eq : t = s := hA ⟨ht, le_trans (le_of_lt hts) hs₀.2.1, hnt⟩ hs₀
      exact hts.ne ht_eq
    exact g.prime_step_subsingleton s₀ hs₀.1 (hlift r₁ hr₁) (hlift r₂ hr₂)
  · exfalso
    have hle : f.toFun p ≤ f.toFun (primePred X.dom p) :=
      dom_le_of_primes Y.dom fun s hs hsp => by
        by_contra hns
        exact hne ⟨s, hs, hsp, hns⟩
    exact hr₁.2.2 (le_trans hr₁.2.1 (g.mono hle))

/-- Identity and composition give coherent finitary prime algebraic domains the category
`PrimeAlgDomCat`. -/
instance instCategoryPrimeAlgDomCat : Category.{u} PrimeAlgDomCat.{u} where
  Hom := PrimeAlgDomHom
  id X :=
    { toFun := id
      map_sup := fun S hS => by
        refine ⟨by simpa only [Set.image_id] using hS, ?_⟩
        refine le_antisymm ?_ ?_
        · exact (X.dom.sup_le_iff _ _ _).mpr fun a ha =>
            X.dom.le_sup (by simpa only [Set.image_id] using hS)
              (by simpa only [Set.image_id] using ha)
        · exact (X.dom.sup_le_iff _ _ _).mpr fun a ha =>
            X.dom.le_sup hS (by simpa only [Set.image_id] using ha)
      map_compat_inf := fun x y _ z hzx hzy => ⟨z, hzx, hzy, le_rfl⟩
      prime_step_subsingleton := fun p _ => by
        intro r₁ hr₁ r₂ hr₂
        have heq₁ : r₁ = p := le_antisymm hr₁.2.1 (by
          by_contra hne
          have hlt : r₁ < p := lt_of_le_of_ne hr₁.2.1 (fun h => hne h.symm.le)
          exact hr₁.2.2 (X.dom.le_sup _ ⟨hr₁.1, hlt⟩))
        have heq₂ : r₂ = p := le_antisymm hr₂.2.1 (by
          by_contra hne
          have hlt : r₂ < p := lt_of_le_of_ne hr₂.2.1 (fun h => hne h.symm.le)
          exact hr₂.2.2 (X.dom.le_sup _ ⟨hr₂.1, hlt⟩))
        exact heq₁.trans heq₂.symm }
  comp {X Y Z} f g :=
    { toFun := g.toFun ∘ f.toFun
      map_sup := fun S hS => by
        obtain ⟨hIm₁, heq₁⟩ := f.map_sup S hS
        obtain ⟨hIm₂, heq₂⟩ := g.map_sup (f.toFun '' S) hIm₁
        have hIm : PairwiseCompat ((g.toFun ∘ f.toFun) '' S) := by
          simpa only [Set.image_comp] using hIm₂
        refine ⟨hIm, ?_⟩
        change g.toFun (f.toFun (X.dom.sup S hS)) = Z.dom.sup ((g.toFun ∘ f.toFun) '' S) hIm
        rw [heq₁, heq₂]
        refine le_antisymm ?_ ?_
        · exact (Z.dom.sup_le_iff _ hIm₂ _).mpr fun a ha =>
            Z.dom.le_sup hIm (by simpa only [Set.image_comp] using ha)
        · exact (Z.dom.sup_le_iff _ hIm _).mpr fun a ha =>
            Z.dom.le_sup hIm₂ (by simpa only [Set.image_comp] using ha)
      map_compat_inf := fun x y hxy z hzx hzy => by
        rcases hxy with ⟨u, hxu, hyu⟩
        have hcomp : Compat (f.toFun x) (f.toFun y) :=
          ⟨f.toFun u, f.mono hxu, f.mono hyu⟩
        obtain ⟨w', hw'x, hw'y, hzw'⟩ := g.map_compat_inf (f.toFun x) (f.toFun y) hcomp z hzx hzy
        obtain ⟨w, hwx, hwy, hw'w⟩ := f.map_compat_inf x y ⟨u, hxu, hyu⟩ w' hw'x hw'y
        exact ⟨w, hwx, hwy, le_trans hzw' (g.mono hw'w)⟩
      prime_step_subsingleton := prime_step_comp_subsingleton f g }
  id_comp _ := by apply PrimeAlgDomHom.ext; funext x; rfl
  comp_id _ := by apply PrimeAlgDomHom.ext; funext x; rfl
  assoc _ _ _ := by apply PrimeAlgDomHom.ext; funext x; rfl

theorem pes_hom_map_isConfig {X Y : PESCat.{u}} (f : PESHom X Y) (C : Config X.es) :
    IsConfig Y.es {e₂ : Y.Event | ∃ e₁ ∈ C.val, f.toFun e₁ = some e₂} := by
  refine ⟨?_, ?_⟩
  · rintro e₂ ⟨e₁, he₁, hf₁⟩ d₂ hd₂
    rcases f.cause_cover e₁ e₂ hf₁ d₂ hd₂ with ⟨d₁, hd₁, hfd₁⟩
    exact ⟨d₁, C.property.1 e₁ he₁ d₁ hd₁, hfd₁⟩
  · rintro e₂ ⟨e₁, he₁, hf₁⟩ e₂' ⟨e₁', he₁', hf₁'⟩ hc
    exact C.property.2 e₁ he₁ e₁' he₁' (f.conflict_reflect e₁ e₁' e₂ e₂' hf₁ hf₁' (Or.inl hc))

def configMap {X Y : PESCat.{u}} (f : PESHom X Y) (C : Config X.es) : Config Y.es :=
  ⟨{e₂ : Y.Event | ∃ e₁ ∈ C.val, f.toFun e₁ = some e₂}, pes_hom_map_isConfig f C⟩

def configFunctorMap {X Y : PESCat.{u}} (f : PESHom X Y) :
    PrimeAlgDomHom ⟨Config X.es, inferInstance, configDomain X.es⟩
      ⟨Config Y.es, inferInstance, configDomain Y.es⟩ where
  toFun := configMap f
  map_sup S hS := by
    have hIm : PairwiseCompat (configMap f '' S) := by
      rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
      rcases hS C₁ hC₁ C₂ hC₂ with ⟨U, h1U, h2U⟩
      exact ⟨configMap f U,
        fun _ ⟨e₁, he₁, hf₁⟩ => ⟨e₁, h1U he₁, hf₁⟩,
        fun _ ⟨e₁, he₁, hf₁⟩ => ⟨e₁, h2U he₁, hf₁⟩⟩
    refine ⟨hIm, Subtype.ext (Set.ext fun e₂ => ?_)⟩
    constructor
    · rintro ⟨e₁, ⟨C, hCS, heC⟩, hf₁⟩
      exact ⟨configMap f C, ⟨C, hCS, rfl⟩, ⟨e₁, heC, hf₁⟩⟩
    · rintro ⟨_, ⟨C, hCS, rfl⟩, ⟨e₁, heC, hf₁⟩⟩
      exact ⟨e₁, ⟨C, hCS, heC⟩, hf₁⟩
  map_compat_inf C₁ C₂ hcomp Z hZ₁ hZ₂ := by
    rcases hcomp with ⟨U, h1U, h2U⟩
    let W : Config X.es := ⟨C₁.val ∩ C₂.val,
      ⟨fun e he d hde => ⟨C₁.property.1 e he.1 d hde, C₂.property.1 e he.2 d hde⟩,
       fun e₁ he₁ e₂ he₂ => C₁.property.2 e₁ he₁.1 e₂ he₂.1⟩⟩
    refine ⟨W, Set.inter_subset_left, Set.inter_subset_right, fun e₂ he₂ => ?_⟩
    rcases hZ₁ he₂ with ⟨e₁, he₁, hf₁⟩
    rcases hZ₂ he₂ with ⟨e₁', he₁', hf₁'⟩
    have heq : e₁ = e₁' := by
      by_contra hne
      exact U.property.2 e₁ (h1U he₁) e₁' (h2U he₁')
        (f.conflict_reflect e₁ e₁' e₂ e₂ hf₁ hf₁' (Or.inr ⟨rfl, hne⟩))
    subst heq
    exact ⟨e₁, ⟨he₁, he₁'⟩, hf₁⟩
  prime_step_subsingleton P hP := by
    rcases (configDomain_isCompletePrime_iff X.es P).mp hP with ⟨e₁, hPeq⟩
    have hPsub : P = ⟨principalCause X.es e₁, principalCause_isConfig X.es e₁⟩ :=
      Subtype.ext hPeq
    have hpred : (primePred (configDomain X.es) P).val = {d : X.Event | X.es.le d e₁ ∧ d ≠ e₁} := by
      rw [hPsub]
      exact primePred_configDomain_val X.es e₁
    intro R₁ hR₁ R₂ hR₂
    have hdet : ∀ R : Config Y.es,
        (configDomain Y.es).IsCompletePrime R ∧ R ≤ configMap f P ∧
          ¬ R ≤ configMap f (primePred (configDomain X.es) P) →
        ∃ e₂ : Y.Event, f.toFun e₁ = some e₂ ∧ R.val = principalCause Y.es e₂ := by
      rintro R ⟨hRp, hRP, hRn⟩
      rcases (configDomain_isCompletePrime_iff Y.es R).mp hRp with ⟨e₂, hReq⟩
      have he₂P : e₂ ∈ (configMap f P).val := hRP (by rw [hReq]; exact Y.es.le_refl e₂)
      rcases he₂P with ⟨d₁, hd₁P, hfd₁⟩
      have hd₁e : X.es.le d₁ e₁ := by rwa [hPeq] at hd₁P
      by_cases hde : d₁ = e₁
      · subst hde; exact ⟨e₂, hfd₁, hReq⟩
      · exfalso; apply hRn
        intro y hy
        rw [hReq] at hy
        rcases f.cause_cover d₁ e₂ hfd₁ y hy with ⟨c₁, hc₁d, hfc₁⟩
        have hc₁e : X.es.le c₁ e₁ := X.es.le_trans c₁ d₁ e₁ hc₁d hd₁e
        have hc₁ne : c₁ ≠ e₁ := by
          rintro rfl
          exact hde (X.es.le_antisymm d₁ c₁ hd₁e hc₁d)
        exact ⟨c₁, by rw [hpred]; exact ⟨hc₁e, hc₁ne⟩, hfc₁⟩
    rcases hdet R₁ hR₁ with ⟨e₂, hf₁, hR₁eq⟩
    rcases hdet R₂ hR₂ with ⟨e₂', hf₂, hR₂eq⟩
    have heq : e₂ = e₂' := Option.some.inj (hf₁.symm.trans hf₂)
    exact Subtype.ext (by rw [hR₁eq, hR₂eq, heq])

/-- The configuration-domain functor `PESCat ⥤ PrimeAlgDomCat`. -/
def configFunctor : PESCat.{u} ⥤ PrimeAlgDomCat.{u} where
  obj X := ⟨Config X.es, inferInstance, configDomain X.es⟩
  map := configFunctorMap
  map_id X := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e
    change (∃ e₁ ∈ C.val, some e₁ = some e) ↔ e ∈ C.val
    simp only [Option.some.injEq, exists_eq_right]
  map_comp f g := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e₃
    change (∃ e₁ ∈ C.val, (f.toFun e₁).bind g.toFun = some e₃) ↔
      ∃ e₂, (∃ e₁ ∈ C.val, f.toFun e₁ = some e₂) ∧ g.toFun e₂ = some e₃
    constructor
    · rintro ⟨e₁, he₁, hfg⟩
      cases hf : f.toFun e₁ with
      | none => simp [hf] at hfg
      | some e₂ =>
        simp only [hf, Option.bind_some] at hfg
        exact ⟨e₂, ⟨e₁, he₁, hf⟩, hfg⟩
    · rintro ⟨e₂, ⟨e₁, he₁, hf⟩, hg⟩
      exact ⟨e₁, he₁, by simp [hf, hg]⟩

def domStepSet {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p}) : Set Y.Carrier :=
  {r : Y.Carrier | Y.dom.IsCompletePrime r ∧ r ≤ f.toFun p.val ∧
    ¬ r ≤ f.toFun (primePred X.dom p.val)}

noncomputable def domToESFun {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p}) :
    Option {r : Y.Carrier // Y.dom.IsCompletePrime r} :=
  open Classical in
  if h : (domStepSet f p).Nonempty then
    some ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else
    none

theorem domToESFun_eq_some_iff {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p})
    (r : {r : Y.Carrier // Y.dom.IsCompletePrime r}) :
    domToESFun f p = some r ↔ r.val ∈ domStepSet f p := by
  classical
  unfold domToESFun
  by_cases h : (domStepSet f p).Nonempty
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro hr
      apply Subtype.ext
      exact f.prime_step_subsingleton p.val p.property (Classical.choose_spec h) hr
  · rw [dite_eq_right h]
    constructor
    · intro hc; cases hc
    · intro hr; exact absurd ⟨r.val, hr⟩ h

private theorem finset_exists_minimal {α : Type u} [PartialOrder α]
    (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m → m ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih ht
      by_cases hle : a ≤ m
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact le_trans hle (hmin x hxt (le_trans hxa hle))
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact absurd hxm hle
        · exact hmin x hxt hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, by simp, fun x hx _ => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      subst hx
      exact le_rfl

theorem exists_minimal_prime_above {X Y : PrimeAlgDomCat.{u}} (f : PrimeAlgDomHom X Y)
    (x : X.Carrier) (r : {r : Y.Carrier // Y.dom.IsCompletePrime r}) (hr : r.val ≤ f.toFun x) :
    ∃ q : {q : X.Carrier // X.dom.IsCompletePrime q}, q.val ≤ x ∧ r.val ∈ domStepSet f q := by
  obtain ⟨p₀, hp₀, hp₀x, hrp₀⟩ := (prime_le_map_iff f x r.property).mp hr
  let S₀ : Set X.Carrier := {q | X.dom.IsCompletePrime q ∧ q ≤ p₀ ∧ r.val ≤ f.toFun q}
  have hS₀fin : S₀.Finite :=
    (X.dom.finitary p₀ hp₀).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have hfs_ne : hS₀fin.toFinset.Nonempty :=
    ⟨p₀, hS₀fin.mem_toFinset.mpr ⟨hp₀, le_rfl, hrp₀⟩⟩
  obtain ⟨q, hq_mem, hq_min⟩ := finset_exists_minimal hS₀fin.toFinset hfs_ne
  obtain ⟨hq_prime, hq_le_p₀, hr_le_fq⟩ := hS₀fin.mem_toFinset.mp hq_mem
  refine ⟨⟨q, hq_prime⟩, le_trans hq_le_p₀ hp₀x, ⟨r.property, hr_le_fq, ?_⟩⟩
  intro hpred
  obtain ⟨hIm, heq⟩ := f.map_sup {t : X.Carrier | X.dom.IsCompletePrime t ∧ t < q}
    (fun _ h₁ _ h₂ => ⟨q, le_of_lt h₁.2, le_of_lt h₂.2⟩)
  change r.val ≤ f.toFun (X.dom.sup {t : X.Carrier | X.dom.IsCompletePrime t ∧ t < q} _) at hpred
  rw [heq] at hpred
  rcases r.property _ hIm hpred with ⟨_, ⟨t, ⟨ht_prime, ht_lt_q⟩, rfl⟩, hr_le_ft⟩
  have ht_mem : t ∈ hS₀fin.toFinset :=
    hS₀fin.mem_toFinset.mpr ⟨ht_prime, le_trans (le_of_lt ht_lt_q) hq_le_p₀, hr_le_ft⟩
  have hqt : q ≤ t := hq_min t ht_mem (le_of_lt ht_lt_q)
  exact ht_lt_q.not_ge hqt

noncomputable def domainToESFunctorMap {X Y : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) :
    PESHom ⟨_, domainToES X.dom⟩ ⟨_, domainToES Y.dom⟩ where
  toFun := domToESFun f
  cause_cover p₁ r₁ h₁ r₂ hr₂ := by
    have hstep := (domToESFun_eq_some_iff f p₁ r₁).mp h₁
    obtain ⟨q, hqp, hqstep⟩ := exists_minimal_prime_above f p₁.val r₂ (le_trans hr₂ hstep.2.1)
    exact ⟨q, hqp, (domToESFun_eq_some_iff f q r₂).mpr hqstep⟩
  conflict_reflect p₁ p₁' r₁ r₁' h₁ h₁' hc := by
    intro hcompat
    have hs₁ := (domToESFun_eq_some_iff f p₁ r₁).mp h₁
    have hs₁' := (domToESFun_eq_some_iff f p₁' r₁').mp h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · rcases hcompat with ⟨u, h1u, h2u⟩
      exact hconf ⟨f.toFun u, le_trans hs₁.2.1 (f.mono h1u), le_trans hs₁'.2.1 (f.mono h2u)⟩
    · subst heq
      obtain ⟨w, hwp₁, hwp₁', hrw⟩ :=
        f.map_compat_inf p₁.val p₁'.val hcompat r₁.val hs₁.2.1 hs₁'.2.1
      obtain ⟨q, hq_prime, hqw, hrq⟩ := (prime_le_map_iff f w r₁.property).mp hrw
      have hqp₁ : q = p₁.val := by
        refine le_antisymm (le_trans hqw hwp₁) ?_
        by_contra hnot
        have hlt : q < p₁.val := lt_of_le_of_ne (le_trans hqw hwp₁) (fun h => hnot h.symm.le)
        exact hs₁.2.2 (le_trans hrq (f.mono (X.dom.le_sup _ ⟨hq_prime, hlt⟩)))
      have hqp₁' : q = p₁'.val := by
        refine le_antisymm (le_trans hqw hwp₁') ?_
        by_contra hnot
        have hlt : q < p₁'.val := lt_of_le_of_ne (le_trans hqw hwp₁') (fun h => hnot h.symm.le)
        exact hs₁'.2.2 (le_trans hrq (f.mono (X.dom.le_sup _ ⟨hq_prime, hlt⟩)))
      exact hne (Subtype.ext (hqp₁.symm.trans hqp₁'))

theorem domToES_map_comp_iff {X Y Z : PrimeAlgDomCat.{u}}
    (f : PrimeAlgDomHom X Y) (g : PrimeAlgDomHom Y Z)
    (p : {p : X.Carrier // X.dom.IsCompletePrime p})
    (r : {r : Z.Carrier // Z.dom.IsCompletePrime r}) :
    domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p = some r ↔
      ((domToESFun f p).bind (domToESFun g)) = some r := by
  rw [domToESFun_eq_some_iff]
  constructor
  · intro hr
    obtain ⟨s, hsp, hrs⟩ := exists_minimal_prime_above g (f.toFun p.val) r hr.2.1
    have hs_not : ¬ s.val ≤ f.toFun (primePred X.dom p.val) := fun hle =>
      hr.2.2 (le_trans hrs.2.1 (g.mono hle))
    have hfs : domToESFun f p = some s :=
      (domToESFun_eq_some_iff f p s).mpr ⟨s.property, hsp, hs_not⟩
    have hgr : domToESFun g s = some r :=
      (domToESFun_eq_some_iff g s r).mpr hrs
    simp only [hfs, Option.bind_some, hgr]
  · intro hbind
    cases hf : domToESFun f p with
    | none => simp [hf] at hbind
    | some s =>
      simp only [hf, Option.bind_some] at hbind
      have hs := (domToESFun_eq_some_iff f p s).mp hf
      have hr := (domToESFun_eq_some_iff g s r).mp hbind
      refine ⟨r.property, le_trans hr.2.1 (g.mono hs.2.1), fun hpred => ?_⟩
      have hcompat : Compat s.val (f.toFun (primePred X.dom p.val)) :=
        ⟨f.toFun p.val, hs.2.1, f.mono (primePred_le X.dom p.val)⟩
      obtain ⟨w, hws, hwpred, hrw⟩ :=
        g.map_compat_inf s.val (f.toFun (primePred X.dom p.val)) hcompat r.val hr.2.1 hpred
      obtain ⟨t, ht_prime, htw, hrt⟩ := (prime_le_map_iff g w r.property).mp hrw
      have hts_ne : t ≠ s.val := by
        rintro rfl
        exact hs.2.2 (le_trans htw hwpred)
      have hts_lt : t < s.val := lt_of_le_of_ne (le_trans htw hws) hts_ne
      exact hr.2.2 (le_trans hrt (g.mono (Y.dom.le_sup _ ⟨ht_prime, hts_lt⟩)))

/-- The complete-prime event-structure functor `PrimeAlgDomCat ⥤ PESCat`. -/
noncomputable def domainToESFunctor : PrimeAlgDomCat.{u} ⥤ PESCat.{u} where
  obj X := ⟨{p : X.Carrier // X.dom.IsCompletePrime p}, domainToES X.dom⟩
  map := domainToESFunctorMap
  map_id X := by
    apply PESHom.ext
    funext p
    have hself : p.val ∈ domStepSet (CategoryStruct.id (obj := PrimeAlgDomCat.{u}) X) p := by
      refine ⟨p.property, le_rfl, fun hpred => ?_⟩
      rw [primePred] at hpred
      rcases p.property _ _ hpred with ⟨q, ⟨_, hqp⟩, hpq⟩
      exact hqp.not_ge hpq
    exact (domToESFun_eq_some_iff
      (CategoryStruct.id (obj := PrimeAlgDomCat.{u}) X) p p).mpr hself
  map_comp f g := by
    apply PESHom.ext
    funext p
    change domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p =
      (domToESFun f p).bind (domToESFun g)
    cases h₁ : domToESFun (CategoryStruct.comp (obj := PrimeAlgDomCat.{u}) f g) p with
    | some r =>
      exact ((domToES_map_comp_iff f g p r).mp h₁).symm
    | none =>
      cases h₂ : (domToESFun f p).bind (domToESFun g) with
      | none => rfl
      | some r =>
        have h1' := (domToES_map_comp_iff f g p r).mpr h₂
        rw [h₁] at h1'
        cases h1'

def pesIsoToHom {X Y : PESCat.{u}} (iso : EventStructureIso X.es Y.es) : PESHom X Y where
  toFun e := some (iso.toEquiv e)
  cause_cover e₁ e₂ h d₂ hd₂ := by
    cases h
    refine ⟨iso.toEquiv.symm d₂, ?_, by simp⟩
    exact (iso.map_le_iff (iso.toEquiv.symm d₂) e₁).mp (by
      rw [Equiv.apply_symm_apply]; exact hd₂)
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    cases h₁; cases h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · exact (iso.map_conflict_iff e₁ e₁').mp hconf
    · exact absurd (iso.toEquiv.injective heq) hne

def pesIsoToInv {X Y : PESCat.{u}} (iso : EventStructureIso X.es Y.es) : PESHom Y X where
  toFun e := some (iso.toEquiv.symm e)
  cause_cover e₁ e₂ h d₂ hd₂ := by
    cases h
    refine ⟨iso.toEquiv d₂, ?_, by simp⟩
    have hle := (iso.map_le_iff d₂ (iso.toEquiv.symm e₁)).mpr hd₂
    rwa [Equiv.apply_symm_apply] at hle
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    cases h₁; cases h₁'
    rcases hc with hconf | ⟨heq, hne⟩
    · have hcf := (iso.map_conflict_iff (iso.toEquiv.symm e₁) (iso.toEquiv.symm e₁')).mpr hconf
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcf
    · exact absurd (iso.toEquiv.symm.injective heq) hne

noncomputable def unitAppIso (X : PESCat.{u}) :
    X ≅ (configFunctor ⋙ domainToESFunctor).obj X where
  hom := pesIsoToHom (Y := (configFunctor ⋙ domainToESFunctor).obj X)
    (winskel_eventStructure_representation X.es)
  inv := pesIsoToInv (Y := (configFunctor ⋙ domainToESFunctor).obj X)
    (winskel_eventStructure_representation X.es)
  hom_inv_id := by
    apply PESHom.ext; funext e
    change some ((winskel_eventStructure_representation X.es).toEquiv.symm
      ((winskel_eventStructure_representation X.es).toEquiv e)) = some e
    exact congrArg some ((winskel_eventStructure_representation X.es).toEquiv.symm_apply_apply e)
  inv_hom_id := by
    apply PESHom.ext; funext p
    change some ((winskel_eventStructure_representation X.es).toEquiv
      ((winskel_eventStructure_representation X.es).toEquiv.symm p)) = some p
    exact congrArg some ((winskel_eventStructure_representation X.es).toEquiv.apply_symm_apply p)

/-- Natural isomorphism `𝟭 PESCat ≅ configFunctor ⋙ domainToESFunctor`. -/
noncomputable def winskelUnitIso :
    𝟭 PESCat.{u} ≅ configFunctor.{u} ⋙ domainToESFunctor.{u} :=
  NatIso.ofComponents unitAppIso fun {X Y} f => by
    apply PESHom.ext
    funext e₁
    let eX := (winskel_eventStructure_representation X.es).toEquiv
    let eY := (winskel_eventStructure_representation Y.es).toEquiv
    have hiff : ∀ e₂ : Y.Event,
        domToESFun (configFunctorMap f) (eX e₁) = some (eY e₂) ↔ f.toFun e₁ = some e₂ := by
      intro e₂
      rw [domToESFun_eq_some_iff]
      have hpred : (primePred (configDomain X.es) (eX e₁).val).val =
          {d : X.Event | X.es.le d e₁ ∧ d ≠ e₁} :=
        primePred_configDomain_val X.es e₁
      constructor
      · rintro ⟨_, hle, hnot⟩
        have hmem : e₂ ∈ (configMap f (eX e₁).val).val :=
          hle (Y.es.le_refl e₂)
        rcases hmem with ⟨d₁, hd₁, hfd₁⟩
        by_cases hde : d₁ = e₁
        · rwa [← hde]
        · exfalso; apply hnot
          intro y hy
          rcases f.cause_cover d₁ e₂ hfd₁ y hy with ⟨c₁, hc₁d, hfc₁⟩
          have hc₁e : X.es.le c₁ e₁ := X.es.le_trans c₁ d₁ e₁ hc₁d hd₁
          have hc₁ne : c₁ ≠ e₁ := by
            rintro rfl
            exact hde (X.es.le_antisymm d₁ c₁ hd₁ hc₁d)
          exact ⟨c₁, by rw [hpred]; exact ⟨hc₁e, hc₁ne⟩, hfc₁⟩
      · intro hf
        refine ⟨(eY e₂).property, ?_, ?_⟩
        · intro y hy
          rcases f.cause_cover e₁ e₂ hf y hy with ⟨d₁, hd₁, hfd₁⟩
          exact ⟨d₁, hd₁, hfd₁⟩
        · intro hsub
          have hmem : e₂ ∈ (configMap f (primePred (configDomain X.es) (eX e₁).val)).val :=
            hsub (Y.es.le_refl e₂)
          rcases hmem with ⟨d₁, hd₁, hfd₁⟩
          rw [hpred] at hd₁
          have hconf := f.conflict_reflect d₁ e₁ e₂ e₂ hfd₁ hf (Or.inr ⟨rfl, hd₁.2⟩)
          exact (principalCause_isConfig X.es e₁).2 d₁ hd₁.1 e₁ (X.es.le_refl e₁) hconf
    change (f.toFun e₁).bind (fun e₂ => some (eY e₂)) = domToESFun (configFunctorMap f) (eX e₁)
    cases hL : (f.toFun e₁).bind (fun e₂ => some (eY e₂)) with
    | some p =>
      cases hf : f.toFun e₁ with
      | none => simp [hf] at hL
      | some e₂ =>
        simp only [hf, Option.bind_some, Option.some.injEq] at hL
        subst hL
        exact ((hiff e₂).mpr hf).symm
    | none =>
      cases hR : domToESFun (configFunctorMap f) (eX e₁) with
      | none => rfl
      | some p =>
        have hp : p = eY (eY.symm p) := (eY.apply_symm_apply p).symm
        rw [hp] at hR
        have hf := (hiff (eY.symm p)).mp hR
        simp [hf] at hL

theorem orderIso_isCompletePrime_iff {X Y : PrimeAlgDomCat.{u}} (o : X.Carrier ≃o Y.Carrier)
    (p : X.Carrier) :
    Y.dom.IsCompletePrime (o p) ↔ X.dom.IsCompletePrime p := by
  have hsup : ∀ (S : Set X.Carrier) (hS : PairwiseCompat S),
      ∃ hIm : PairwiseCompat (o '' S), o (X.dom.sup S hS) = Y.dom.sup (o '' S) hIm := by
    intro S hS
    have hIm : PairwiseCompat (o '' S) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hS a ha b hb with ⟨u, hau, hbu⟩
      exact ⟨o u, o.monotone hau, o.monotone hbu⟩
    refine ⟨hIm, le_antisymm ?_ ?_⟩
    · apply (o.le_symm_apply).mp
      exact (X.dom.sup_le_iff S hS _).mpr fun a ha =>
        (o.le_symm_apply).mpr (Y.dom.le_sup hIm ⟨a, ha, rfl⟩)
    · exact (Y.dom.sup_le_iff _ hIm _).mpr fun _ ⟨a, ha, h⟩ =>
        h ▸ o.monotone (X.dom.le_sup hS ha)
  constructor
  · intro ho S hS hle
    obtain ⟨hIm, heq⟩ := hsup S hS
    have hle' : o p ≤ Y.dom.sup (o '' S) hIm := by rw [← heq]; exact o.monotone hle
    rcases ho (o '' S) hIm hle' with ⟨_, ⟨s, hs, rfl⟩, hps⟩
    exact ⟨s, hs, o.map_rel_iff.mp hps⟩
  · intro hp T hT hle
    have hS : PairwiseCompat (o.symm '' T) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hT a ha b hb with ⟨u, hau, hbu⟩
      exact ⟨o.symm u, o.symm.monotone hau, o.symm.monotone hbu⟩
    obtain ⟨hIm, heq⟩ := hsup (o.symm '' T) hS
    have hTeq : o '' (o.symm '' T) = T := by
      ext t; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
      · intro ht; exact ⟨o.symm t, ⟨t, ht, rfl⟩, o.apply_symm_apply t⟩
    have hle' : p ≤ X.dom.sup (o.symm '' T) hS := by
      apply o.map_rel_iff.mp
      rw [heq]
      refine le_trans hle ((Y.dom.sup_le_iff T hT _).mpr fun t ht => ?_)
      exact Y.dom.le_sup hIm (hTeq.symm ▸ ht)
    rcases hp (o.symm '' T) hS hle' with ⟨_, ⟨t, ht, rfl⟩, hpt⟩
    exact ⟨t, ht, by simpa using o.monotone hpt⟩

def orderIsoToHom {X Y : PrimeAlgDomCat.{u}} (o : X.Carrier ≃o Y.Carrier) :
    PrimeAlgDomHom X Y where
  toFun := o
  map_sup S hS := by
    have hIm : PairwiseCompat (o '' S) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hS a ha b hb with ⟨u, hau, hbu⟩
      exact ⟨o u, o.monotone hau, o.monotone hbu⟩
    refine ⟨hIm, le_antisymm ?_ ?_⟩
    · apply (o.le_symm_apply).mp
      exact (X.dom.sup_le_iff S hS _).mpr fun a ha =>
        (o.le_symm_apply).mpr (Y.dom.le_sup hIm ⟨a, ha, rfl⟩)
    · exact (Y.dom.sup_le_iff _ hIm _).mpr fun _ ⟨a, ha, h⟩ =>
        h ▸ o.monotone (X.dom.le_sup hS ha)
  map_compat_inf _ _ _ z hzx hzy :=
    ⟨o.symm z, o.symm_apply_le.mpr hzx, o.symm_apply_le.mpr hzy, by simp⟩
  prime_step_subsingleton p _ := by
    intro r₁ hr₁ r₂ hr₂
    have heq : ∀ r : Y.Carrier,
        Y.dom.IsCompletePrime r ∧ r ≤ o p ∧ ¬ r ≤ o (primePred X.dom p) → r = o p := by
      rintro r ⟨hrp, hrle, hrn⟩
      refine le_antisymm hrle ?_
      by_contra hnot
      have hlt : o.symm r < p :=
        lt_of_le_of_ne (o.symm_apply_le.mpr hrle) (fun h => hnot (by
          have : r = o p := by rw [← h, o.apply_symm_apply]
          exact this.symm.le))
      have hpr : X.dom.IsCompletePrime (o.symm r) :=
        (orderIso_isCompletePrime_iff o (o.symm r)).mp (by simpa using hrp)
      have hle_pred : o.symm r ≤ primePred X.dom p := by
        unfold primePred
        exact X.dom.le_sup _ ⟨hpr, hlt⟩
      exact hrn (by simpa only [OrderIso.apply_symm_apply] using o.monotone hle_pred)
    exact (heq r₁ hr₁).trans (heq r₂ hr₂).symm

noncomputable def counitAppIso (X : PrimeAlgDomCat.{u}) :
    (domainToESFunctor ⋙ configFunctor).obj X ≅ X where
  hom := orderIsoToHom (X := (domainToESFunctor ⋙ configFunctor).obj X) (Y := X)
    (winskel_domain_representation X.dom)
  inv := orderIsoToHom (X := X) (Y := (domainToESFunctor ⋙ configFunctor).obj X)
    (winskel_domain_representation X.dom).symm
  hom_inv_id := by
    apply PrimeAlgDomHom.ext; funext C
    exact (winskel_domain_representation X.dom).symm_apply_apply C
  inv_hom_id := by
    apply PrimeAlgDomHom.ext; funext x
    exact (winskel_domain_representation X.dom).apply_symm_apply x

/-- Natural isomorphism `domainToESFunctor ⋙ configFunctor ≅ 𝟭 PrimeAlgDomCat`. -/
noncomputable def winskelCounitIso :
    domainToESFunctor.{u} ⋙ configFunctor.{u} ≅ 𝟭 PrimeAlgDomCat.{u} :=
  NatIso.ofComponents counitAppIso fun {X Y} f => by
    apply PrimeAlgDomHom.ext
    funext C
    let oX := winskel_domain_representation X.dom
    let oY := winskel_domain_representation Y.dom
    have hprime_iff : ∀ r : {r : Y.Carrier // Y.dom.IsCompletePrime r},
        r.val ≤ oY (configMap (domainToESFunctorMap f) C) ↔ r.val ≤ f.toFun (oX C) := by
      intro r
      have hcompatC : PairwiseCompat (Subtype.val '' C.val) := by
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
        exact Classical.not_not.mp (C.property.2 p₁ hp₁ p₂ hp₂)
      have hcompatD : PairwiseCompat (Subtype.val '' (configMap (domainToESFunctorMap f) C).val) :=
        by
          rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
          exact Classical.not_not.mp
            ((configMap (domainToESFunctorMap f) C).property.2 q₁ hq₁ q₂ hq₂)
      constructor
      · intro hle
        rcases r.property _ hcompatD hle with ⟨_, ⟨r', ⟨p, hpC, hfp⟩, rfl⟩, hrr'⟩
        have hstep := (domToESFun_eq_some_iff f p r').mp hfp
        exact le_trans hrr' (le_trans hstep.2.1 (f.mono (X.dom.le_sup hcompatC ⟨p, hpC, rfl⟩)))
      · intro hle
        change r.val ≤ f.toFun (X.dom.sup (Subtype.val '' C.val) hcompatC) at hle
        rw [prime_le_map_sup_iff f _ hcompatC r.property] at hle
        rcases hle with ⟨_, ⟨p, hpC, rfl⟩, hrp⟩
        obtain ⟨q, hqp, hqstep⟩ := exists_minimal_prime_above f p.val r hrp
        have hqC : q ∈ C.val := C.property.1 p hpC q hqp
        have hr_in : r ∈ (configMap (domainToESFunctorMap f) C).val :=
          ⟨q, hqC, (domToESFun_eq_some_iff f q r).mpr hqstep⟩
        exact Y.dom.le_sup hcompatD ⟨r, hr_in, rfl⟩
    refine le_antisymm ?_ ?_
    · exact dom_le_of_primes Y.dom fun r hr hle => (hprime_iff ⟨r, hr⟩).mp hle
    · exact dom_le_of_primes Y.dom fun r hr hle => (hprime_iff ⟨r, hr⟩).mpr hle

/-- **Winskel (1986) Full Category Equivalence** between prime event structures with partial
event-structure morphisms (`PESCat`) and coherent finitary prime algebraic domains with
stable, prime-step-subsingleton morphisms (`PrimeAlgDomCat`). -/
noncomputable def winskelEquivalence :
    CategoryTheory.Equivalence PESCat.{u} PrimeAlgDomCat.{u} where
  functor := configFunctor.{u}
  inverse := domainToESFunctor.{u}
  unitIso := winskelUnitIso.{u}
  counitIso := winskelCounitIso.{u}
  functor_unitIso_comp X := by
    apply PrimeAlgDomHom.ext
    funext C
    apply Subtype.ext
    ext e
    constructor
    · rintro ⟨_, ⟨p, ⟨e₁, he₁, hfe₁⟩, rfl⟩, hep⟩
      cases hfe₁
      exact C.property.1 e₁ he₁ e hep
    · intro he
      refine ⟨⟨principalCause X.es e, principalCause_isConfig X.es e⟩, ?_, X.es.le_refl e⟩
      exact ⟨(winskel_eventStructure_representation X.es).toEquiv e, ⟨e, he, rfl⟩, rfl⟩

/-- Adjunction `configFunctor ⊣ domainToESFunctor` derived from `winskelEquivalence`. -/
noncomputable def winskelAdjunction :
    configFunctor.{u} ⊣ domainToESFunctor.{u} :=
  winskelEquivalence.toAdjunction

/-- The linear prime event structure on `ℕ` with the standard order and empty conflict. -/
def linearNatES : PrimeEventStructure ℕ where
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ := Nat.le_antisymm
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm _ _ h := h
  finite_causes n := Set.finite_le_nat n
  conflict_hereditary _ _ _ h _ := h

/-- Concrete partial `PESHom` projecting the `false` track of `spiralEventNet` onto
`linearNatES` while leaving the `true` track undefined. -/
def spiralTrackProjection :
    PESHom ⟨Bool × ℕ, spiralEventNet⟩ ⟨ℕ, linearNatES⟩ where
  toFun
    | (false, n) => some n
    | (true, _) => none
  cause_cover e₁ e₂ h d₂ hd₂ := by
    rcases e₁ with ⟨b, n⟩
    cases b with
    | false =>
      cases h
      exact ⟨(false, d₂), Or.inl ⟨rfl, hd₂⟩, rfl⟩
    | true => cases h
  conflict_reflect e₁ e₁' e₂ e₂' h₁ h₁' hc := by
    rcases e₁ with ⟨b₁, n₁⟩
    rcases e₁' with ⟨b₁', n₁'⟩
    cases b₁ <;> cases b₁'
    · cases h₁; cases h₁'
      rcases hc with hconf | ⟨heq, hne⟩
      · exact hconf
      · exact absurd (congrArg (Prod.mk false) heq) hne
    · cases h₁'
    · cases h₁
    · cases h₁

/-- `spiralTrackProjection` is genuinely partial on `(true, 0)` and defined on `(false, 0)`. -/
theorem spiralTrackProjection_partial :
    spiralTrackProjection.toFun (true, 0) = none ∧
    spiralTrackProjection.toFun (false, 0) = some 0 :=
  ⟨rfl, rfl⟩

/-- `configFunctor.map spiralTrackProjection` maps `balancedConfig n` to the principal causal
cone `{k | k ≤ n}` in `linearNatES`. -/
theorem configFunctor_map_spiralTrackProjection_balanced (n : ℕ) :
    ((configFunctor.map spiralTrackProjection).toFun
      ⟨(balancedConfig n).val, (balancedConfig n).property.1⟩).val =
      principalCause linearNatES n := by
  ext k
  constructor
  · rintro ⟨⟨b, j⟩, hj, hfk⟩
    cases b with
    | false =>
      cases hfk
      exact hj
    | true => cases hfk
  · intro hk
    exact ⟨(false, k), hk, rfl⟩

end WinskelCategory

end Extensions

end Indra
