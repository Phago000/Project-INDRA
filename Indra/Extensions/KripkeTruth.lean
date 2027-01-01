/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Dynamics.LawvereRosen
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Kripke Strong Kleene `K₃` Partial Truth and Transfinite Fixed Points

This module formalizes Kripke's (1975) Strong Kleene `K₃` theory of partial self-referential
truth over an arbitrary code type `Code : Type u` with countable existential quantification:

1. **Layer 1 (Strong Kleene `K₃` algebra)**: defines `Kleene3 := {f, u, t}`, its flat
   information order `infoLe` (`⊥ = .u`), Strong Kleene connectives `kNot`, `kAnd`, `kOr`, and
   `kExists`, proves monotonicity of all four connectives, agreement with classical `Bool`
   operations under `ofBool`, and the fixed-point identity `kNot_u : kNot .u = .u`.
2. **Layer 2 (Self-referential syntax, transfinite iteration, and fixed points)**: defines
   `KFormula Code`, `IsTruthFree`, `CodingModel Code`, `evalK3`, `evalBool`, `evalBoolClassical`,
   the jump operator `kripkeJump`, and transfinite stage iteration `kripkeStageFrom` /
   `kripkeStage`. Proves monotonicity and progressivity from any progressive seed, stabilization
   strictly below `(Order.succ (Cardinal.mk Code)).ord` (without large cardinals), existence of
   the least fixed point `groundedTruth` satisfying the exact T-schema (`groundedTruth_tSchema`),
   universal assignment of `.u` to every Liar code (`liar_undefined_in_every_fixed_point`),
   classical agreement on truth-free sentences (`truthFree_classical_agree`), concrete witnesses
   on `standardModel : CodingModel ℕ` (`truthTeller_three_fixed_points`,
   `kripke_closure_exceeds_omega`), and the separation theorem
   `classical_tarski_lawvere_vs_kripke_k3`.
-/

@[expose] public section

namespace Indra

namespace Extensions

universe u

/-!
## Layer 1: Strong Kleene `K₃` Algebra
-/

/-- The three Strong Kleene truth values: false (`f`), undefined (`u`), and true (`t`). -/
inductive Kleene3 : Type
  | f
  | u
  | t
  deriving DecidableEq, Inhabited

/-- The flat information ordering on `Kleene3`: `u` lies strictly below both `f` and `t`,
which are incomparable. -/
def infoLe : Kleene3 → Kleene3 → Prop
  | .u, _ => True
  | .f, .f => True
  | .t, .t => True
  | _, _ => False

instance : PartialOrder Kleene3 where
  le := infoLe
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [infoLe]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [infoLe]

instance : OrderBot Kleene3 where
  bot := .u
  bot_le x := by cases x <;> trivial

private lemma infoLe_refl (x : Kleene3) : infoLe x x :=
  le_refl x

private lemma infoLe_trans {x y z : Kleene3} (hxy : infoLe x y) (hyz : infoLe y z) :
    infoLe x z := by
  cases x <;> cases y <;> cases z <;> simp_all [infoLe]

private lemma infoLe_u_left (x : Kleene3) : infoLe .u x := by
  cases x <;> trivial

private lemma infoLe_u_right_iff {x : Kleene3} : infoLe x .u ↔ x = .u := by
  cases x <;> simp [infoLe]

private lemma infoLe_t_left_iff {x : Kleene3} : infoLe .t x ↔ x = .t := by
  cases x <;> simp [infoLe]

private lemma infoLe_f_left_iff {x : Kleene3} : infoLe .f x ↔ x = .f := by
  cases x <;> simp [infoLe]

private lemma infoLe_t_right {x : Kleene3} (h : infoLe x .t) : x = .u ∨ x = .t := by
  cases x <;> simp_all [infoLe]

private lemma infoLe_f_right {x : Kleene3} (h : infoLe x .f) : x = .u ∨ x = .f := by
  cases x <;> simp_all [infoLe]

/-- Strong Kleene negation. -/
def kNot : Kleene3 → Kleene3
  | .f => .t
  | .u => .u
  | .t => .f

/-- Strong Kleene conjunction. -/
def kAnd : Kleene3 → Kleene3 → Kleene3
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

/-- Strong Kleene disjunction. -/
def kOr : Kleene3 → Kleene3 → Kleene3
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

/-- Countable Strong Kleene existential quantification over `ℕ`. -/
noncomputable def kExists (f : ℕ → Kleene3) : Kleene3 := by
  classical
  exact if ∃ n, f n = .t then .t else if ∀ n, f n = .f then .f else .u

/-- Embedding of classical Booleans into `Kleene3`. -/
def ofBool : Bool → Kleene3
  | false => .f
  | true => .t

/-- Strong Kleene negation fixes the undefined value `.u`. -/
theorem kNot_u : kNot .u = .u := rfl

/-- Strong Kleene negation is monotone with respect to `infoLe`. -/
theorem kNot_mono {x y : Kleene3} (h : infoLe x y) : infoLe (kNot x) (kNot y) := by
  cases x <;> cases y <;> simp_all [infoLe, kNot]

/-- Strong Kleene conjunction is monotone with respect to `infoLe`. -/
theorem kAnd_mono {x₁ x₂ y₁ y₂ : Kleene3} (h₁ : infoLe x₁ y₁) (h₂ : infoLe x₂ y₂) :
    infoLe (kAnd x₁ x₂) (kAnd y₁ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [infoLe, kAnd]

/-- Strong Kleene disjunction is monotone with respect to `infoLe`. -/
theorem kOr_mono {x₁ x₂ y₁ y₂ : Kleene3} (h₁ : infoLe x₁ y₁) (h₂ : infoLe x₂ y₂) :
    infoLe (kOr x₁ x₂) (kOr y₁ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [infoLe, kOr]

private lemma kExists_eq_t_iff (f : ℕ → Kleene3) : kExists f = .t ↔ ∃ n, f n = .t := by
  classical
  unfold kExists
  split_ifs with ht hf <;> simp_all

private lemma kExists_eq_f_iff (f : ℕ → Kleene3) : kExists f = .f ↔ ∀ n, f n = .f := by
  classical
  unfold kExists
  split_ifs with ht hf
  · obtain ⟨n, hn⟩ := ht
    exact ⟨fun h => (nomatch h), fun h => by have := h n; simp_all⟩
  · exact ⟨fun _ => hf, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => absurd h hf⟩

/-- Countable Strong Kleene existential quantification is monotone with respect to `infoLe`. -/
theorem kExists_mono {f g : ℕ → Kleene3} (h : ∀ n, infoLe (f n) (g n)) :
    infoLe (kExists f) (kExists g) := by
  cases hfx : kExists f
  · have hall : ∀ n, f n = .f := (kExists_eq_f_iff f).mp hfx
    have hgall : ∀ n, g n = .f := fun n => infoLe_f_left_iff.mp (hall n ▸ h n)
    rw [(kExists_eq_f_iff g).mpr hgall]
    trivial
  · exact infoLe_u_left _
  · obtain ⟨n, hn⟩ := (kExists_eq_t_iff f).mp hfx
    have hgn : g n = .t := infoLe_t_left_iff.mp (hn ▸ h n)
    rw [(kExists_eq_t_iff g).mpr ⟨n, hgn⟩]
    trivial

/-- Classical agreement of `kNot` on `ofBool`. -/
theorem kNot_ofBool (b : Bool) : kNot (ofBool b) = ofBool (!b) := by
  cases b <;> rfl

/-- Classical agreement of `kAnd` on `ofBool`. -/
theorem kAnd_ofBool (a b : Bool) : kAnd (ofBool a) (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl

/-- Classical agreement of `kOr` on `ofBool`. -/
theorem kOr_ofBool (a b : Bool) : kOr (ofBool a) (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- Classical agreement of `kExists` on `ofBool`. -/
theorem kExists_ofBool (f : ℕ → Bool) :
    kExists (fun n => ofBool (f n)) =
      ofBool (@decide (∃ n, f n = true) (Classical.propDecidable _)) := by
  classical
  by_cases h : ∃ n, f n = true
  · obtain ⟨n, hn⟩ := h
    have ht : kExists (fun k => ofBool (f k)) = .t :=
      (kExists_eq_t_iff _).mpr ⟨n, by simp [ofBool, hn]⟩
    have hd : @decide (∃ k, f k = true) (Classical.propDecidable _) = true :=
      decide_eq_true ⟨n, hn⟩
    rw [ht, hd]
    rfl
  · have hf : ∀ k, ofBool (f k) = .f := by
      intro k
      have hk : f k = false := by
        cases hfk : f k
        · rfl
        · exact absurd ⟨k, hfk⟩ h
      simp [ofBool, hk]
    have hkf : kExists (fun k => ofBool (f k)) = .f := (kExists_eq_f_iff _).mpr hf
    have hd : @decide (∃ k, f k = true) (Classical.propDecidable _) = false :=
      decide_eq_false h
    rw [hkf, hd]
    rfl

/-!
## Layer 2: Self-Referential Syntax, Transfinite Kripke Iteration, and Fixed Points
-/

/-- Formulas with Boolean connectives, countable existential quantification over `ℕ`,
and a self-referential truth predicate indexed by `Code`. -/
inductive KFormula (Code : Type u) : Type u
  | tt : KFormula Code
  | ff : KFormula Code
  | neg : KFormula Code → KFormula Code
  | and : KFormula Code → KFormula Code → KFormula Code
  | or : KFormula Code → KFormula Code → KFormula Code
  | existsNat : (ℕ → KFormula Code) → KFormula Code
  | truth : Code → KFormula Code

/-- Predicate characterizing formulas containing no occurrence of `KFormula.truth`. -/
def IsTruthFree {Code : Type u} : KFormula Code → Prop
  | .tt => True
  | .ff => True
  | .neg φ => IsTruthFree φ
  | .and φ ψ => IsTruthFree φ ∧ IsTruthFree ψ
  | .or φ ψ => IsTruthFree φ ∧ IsTruthFree ψ
  | .existsNat f => ∀ n, IsTruthFree (f n)
  | .truth _ => False

/-- A coding model assigns a formula in `KFormula Code` to each code in `Code`. -/
structure CodingModel (Code : Type u) : Type u where
  /-- Decoding map from codes to formulas. -/
  decode : Code → KFormula Code

/-- Strong Kleene `K₃` evaluation of a formula under a partial truth valuation `v`. -/
noncomputable def evalK3 {Code : Type u} (v : Code → Kleene3) : KFormula Code → Kleene3
  | .tt => .t
  | .ff => .f
  | .neg φ => kNot (evalK3 v φ)
  | .and φ ψ => kAnd (evalK3 v φ) (evalK3 v ψ)
  | .or φ ψ => kOr (evalK3 v φ) (evalK3 v ψ)
  | .existsNat f => kExists (fun n => evalK3 v (f n))
  | .truth c => v c

/-- `evalK3` is monotone in the truth valuation with respect to pointwise `infoLe`. -/
theorem evalK3_mono {Code : Type u} {v₁ v₂ : Code → Kleene3}
    (h : ∀ c, infoLe (v₁ c) (v₂ c)) (φ : KFormula Code) :
    infoLe (evalK3 v₁ φ) (evalK3 v₂ φ) := by
  induction φ with
  | tt => exact infoLe_refl .t
  | ff => exact infoLe_refl .f
  | neg φ ih => exact kNot_mono ih
  | and φ ψ ih₁ ih₂ => exact kAnd_mono ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact kOr_mono ih₁ ih₂
  | existsNat f ih => exact kExists_mono ih
  | truth c => exact h c

/-- Classical two-valued evaluation of a formula under a total Boolean valuation `v`. -/
noncomputable def evalBool {Code : Type u} (v : Code → Bool) : KFormula Code → Bool
  | .tt => true
  | .ff => false
  | .neg φ => !(evalBool v φ)
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ
  | .existsNat f => @decide (∃ n, evalBool v (f n) = true) (Classical.propDecidable _)
  | .truth c => v c

/-- Classical evaluation of a formula with the default all-`false` truth interpretation. -/
noncomputable def evalBoolClassical {Code : Type u} (φ : KFormula Code) : Bool :=
  evalBool (fun _ => false) φ

/-- Kripke's monotone jump operator updating the truth value of each code by evaluating its
decoded formula. -/
noncomputable def kripkeJump {Code : Type u} (M : CodingModel Code)
    (v : Code → Kleene3) : Code → Kleene3 :=
  fun c => evalK3 v (M.decode c)

/-- The Kripke jump operator is monotone with respect to pointwise `infoLe`. -/
theorem kripkeJump_mono {Code : Type u} (M : CodingModel Code)
    {v₁ v₂ : Code → Kleene3} (h : ∀ c, infoLe (v₁ c) (v₂ c)) :
    ∀ c, infoLe (kripkeJump M v₁ c) (kripkeJump M v₂ c) :=
  fun c => evalK3_mono h (M.decode c)

/-- Pointwise limit valuation used at limit stages of transfinite Kripke iteration. -/
noncomputable def limitVal {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3) (c : Code) : Kleene3 := by
  classical
  exact if ∃ β h, f β h c = .t then .t else if ∃ β h, f β h c = .f then .f else .u

private lemma limitVal_eq_t_iff {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3) (c : Code) :
    limitVal f c = .t ↔ ∃ β h, f β h c = .t := by
  classical
  unfold limitVal
  split_ifs with ht hf <;> simp_all

private lemma limitVal_eq_f_iff {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3) (c : Code) :
    limitVal f c = .f ↔ (¬ ∃ β h, f β h c = .t) ∧ (∃ β h, f β h c = .f) := by
  classical
  unfold limitVal
  split_ifs with ht hf
  · exact ⟨fun h => (nomatch h), fun h => absurd ht h.1⟩
  · exact ⟨fun _ => ⟨ht, hf⟩, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => absurd h.2 hf⟩

private lemma infoLe_limitVal_of_chain {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3)
    (hchain : ∀ β₁ h₁ β₂ h₂, β₁ ≤ β₂ → ∀ c, infoLe (f β₁ h₁ c) (f β₂ h₂ c))
    {β : Ordinal.{u}} (hβ : β < lam) (c : Code) :
    infoLe (f β hβ c) (limitVal f c) := by
  cases hval : f β hβ c
  · have hno_t : ¬ ∃ γ hγ, f γ hγ c = .t := by
      rintro ⟨γ, hγ, hgt⟩
      rcases le_total β γ with hle | hle
      · have hc := hchain β hβ γ hγ hle c
        simp [hval, hgt, infoLe] at hc
      · have hc := hchain γ hγ β hβ hle c
        simp [hval, hgt, infoLe] at hc
    have hlim : limitVal f c = .f := (limitVal_eq_f_iff f c).mpr ⟨hno_t, ⟨β, hβ, hval⟩⟩
    rw [hlim]
    exact infoLe_refl .f
  · exact infoLe_u_left _
  · have hlim : limitVal f c = .t := (limitVal_eq_t_iff f c).mpr ⟨β, hβ, hval⟩
    rw [hlim]
    exact infoLe_refl .t

private lemma limitVal_le_of_forall_le {Code : Type u} {lam : Ordinal.{u}}
    (f : ∀ β < lam, Code → Kleene3) (v : Code → Kleene3)
    (hle : ∀ β hβ c, infoLe (f β hβ c) (v c)) (c : Code) :
    infoLe (limitVal f c) (v c) := by
  cases hlim : limitVal f c
  · obtain ⟨_, β, hβ, hf⟩ := (limitVal_eq_f_iff f c).mp hlim
    exact hf ▸ hle β hβ c
  · exact infoLe_u_left _
  · obtain ⟨β, hβ, ht⟩ := (limitVal_eq_t_iff f c).mp hlim
    exact ht ▸ hle β hβ c

/-- Transfinite Kripke iteration starting from an arbitrary initial valuation `v₀`. -/
noncomputable def kripkeStageFrom {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (α : Ordinal.{u}) : Code → Kleene3 :=
  Ordinal.limitRecOn α v₀
    (fun _ v => kripkeJump M v)
    (fun _ _ f => limitVal f)

/-- Standard transfinite Kripke iteration starting from the everywhere-undefined valuation. -/
noncomputable abbrev kripkeStage {Code : Type u} (M : CodingModel Code) :
    Ordinal.{u} → (Code → Kleene3) :=
  kripkeStageFrom M (fun _ => .u)

private lemma kripkeStageFrom_zero {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) : kripkeStageFrom M v₀ 0 = v₀ := by
  simp [kripkeStageFrom]

private lemma kripkeStageFrom_add_one {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (α : Ordinal.{u}) :
    kripkeStageFrom M v₀ (α + 1) = kripkeJump M (kripkeStageFrom M v₀ α) := by
  simp [kripkeStageFrom, Ordinal.limitRecOn_add_one]

private lemma kripkeStageFrom_limit {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam) :
    kripkeStageFrom M v₀ lam = limitVal (lam := lam) (fun β _ => kripkeStageFrom M v₀ β) := by
  unfold kripkeStageFrom
  exact Ordinal.limitRecOn_limit lam _ _ _ hlim

private lemma limit_stage_prog {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam)
    (hmono : ∀ β < lam, ∀ c, infoLe (kripkeStageFrom M v₀ β c) (kripkeStageFrom M v₀ lam c))
    (hprog : ∀ β < lam, ∀ c,
      infoLe (kripkeStageFrom M v₀ β c) (kripkeJump M (kripkeStageFrom M v₀ β) c))
    (c : Code) :
    infoLe (kripkeStageFrom M v₀ lam c) (kripkeJump M (kripkeStageFrom M v₀ lam) c) := by
  have heq : kripkeStageFrom M v₀ lam c =
      limitVal (lam := lam) (fun β _ => kripkeStageFrom M v₀ β) c := by
    rw [kripkeStageFrom_limit M v₀ hlim]
  cases hval : kripkeStageFrom M v₀ lam c
  · obtain ⟨_, β, hβ, hf⟩ := (limitVal_eq_f_iff _ c).mp (heq.symm.trans hval)
    have h1 : infoLe .f (kripkeJump M (kripkeStageFrom M v₀ β) c) := hf ▸ hprog β hβ c
    exact infoLe_trans h1 (kripkeJump_mono M (hmono β hβ) c)
  · exact infoLe_u_left _
  · obtain ⟨β, hβ, ht⟩ := (limitVal_eq_t_iff _ c).mp (heq.symm.trans hval)
    have h1 : infoLe .t (kripkeJump M (kripkeStageFrom M v₀ β) c) := ht ▸ hprog β hβ c
    exact infoLe_trans h1 (kripkeJump_mono M (hmono β hβ) c)

/-- Starting from any progressive seed `v₀`, transfinite Kripke iteration is simultaneously
monotone along all ordinals and progressive at every stage. -/
theorem kripkeStageFrom_mono_and_progressive {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (hprog : ∀ c, infoLe (v₀ c) (kripkeJump M v₀ c))
    (α : Ordinal.{u}) :
    (∀ β ≤ α, ∀ c, infoLe (kripkeStageFrom M v₀ β c) (kripkeStageFrom M v₀ α c)) ∧
    (∀ c, infoLe (kripkeStageFrom M v₀ α c) (kripkeJump M (kripkeStageFrom M v₀ α) c)) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · refine ⟨fun β hβ c => ?_, ?_⟩
    · have h0 : β = 0 := le_antisymm hβ zero_le
      subst h0
      exact infoLe_refl _
    · simpa [kripkeStageFrom_zero] using hprog
  · intro β ih
    refine ⟨fun γ hγ c => ?_, ?_⟩
    · rcases lt_or_eq_of_le hγ with hlt | heq
      · rw [kripkeStageFrom_add_one]
        have hle : γ ≤ β := Order.lt_succ_iff.mp hlt
        exact infoLe_trans (ih.1 γ hle c) (ih.2 c)
      · subst heq
        exact infoLe_refl _
    · intro c
      rw [kripkeStageFrom_add_one]
      exact kripkeJump_mono M ih.2 c
  · intro lam hlim ih
    have hchain : ∀ β₁ (_ : β₁ < lam) β₂ (_ : β₂ < lam), β₁ ≤ β₂ → ∀ c,
        infoLe (kripkeStageFrom M v₀ β₁ c) (kripkeStageFrom M v₀ β₂ c) :=
      fun β₁ _ β₂ h₂ hle c => (ih β₂ h₂).1 β₁ hle c
    have hmono : ∀ β ≤ lam, ∀ c,
        infoLe (kripkeStageFrom M v₀ β c) (kripkeStageFrom M v₀ lam c) := by
      intro β hβ c
      rcases lt_or_eq_of_le hβ with hlt | heq
      · rw [kripkeStageFrom_limit M v₀ hlim]
        exact infoLe_limitVal_of_chain (fun γ _ => kripkeStageFrom M v₀ γ) hchain hlt c
      · subst heq
        exact infoLe_refl _
    refine ⟨hmono, limit_stage_prog M v₀ hlim (fun β hβ => hmono β (le_of_lt hβ))
      (fun β hβ => (ih β hβ).2)⟩

private lemma exists_new_code_of_ne {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (hprog : ∀ c, infoLe (v₀ c) (kripkeJump M v₀ c))
    {α : Ordinal.{u}} (hne : kripkeJump M (kripkeStageFrom M v₀ α) ≠ kripkeStageFrom M v₀ α) :
    ∃ c : Code,
      kripkeStageFrom M v₀ α c = .u ∧ kripkeStageFrom M v₀ (α + 1) c ≠ .u := by
  by_contra hall
  push Not at hall
  apply hne
  funext c
  have hle : infoLe (kripkeStageFrom M v₀ α c) (kripkeStageFrom M v₀ (α + 1) c) := by
    rw [kripkeStageFrom_add_one]
    exact (kripkeStageFrom_mono_and_progressive M v₀ hprog α).2 c
  rw [← kripkeStageFrom_add_one]
  cases hval : kripkeStageFrom M v₀ α c
  · exact infoLe_f_left_iff.mp (hval ▸ hle)
  · exact hall c hval
  · exact infoLe_t_left_iff.mp (hval ▸ hle)

/-- Transfinite Kripke iteration from any progressive seed stabilizes strictly below the
cardinal-successor initial ordinal `(Order.succ (Cardinal.mk Code)).ord` (zero large
cardinals). -/
theorem kripkeStageFrom_stabilizes {Code : Type u} (M : CodingModel Code)
    (v₀ : Code → Kleene3) (hprog : ∀ c, infoLe (v₀ c) (kripkeJump M v₀ c)) :
    ∃ α : Ordinal.{u},
      α < (Order.succ (Cardinal.mk Code)).ord ∧
      kripkeJump M (kripkeStageFrom M v₀ α) = kripkeStageFrom M v₀ α := by
  classical
  let θ : Ordinal.{u} := (Order.succ (Cardinal.mk Code)).ord
  let e : θ.ToType ≃o Set.Iio θ := Ordinal.ToType.mk.symm
  by_contra hnone
  push Not at hnone
  have hstep : ∀ i : θ.ToType, ∃ c : Code,
      kripkeStageFrom M v₀ (e i).val c = .u ∧
      kripkeStageFrom M v₀ ((e i).val + 1) c ≠ .u :=
    fun i => exists_new_code_of_ne M v₀ hprog (hnone (e i).val (e i).property)
  let f : θ.ToType → Code := fun i => Classical.choose (hstep i)
  have hf_spec : ∀ i : θ.ToType,
      kripkeStageFrom M v₀ (e i).val (f i) = .u ∧
      kripkeStageFrom M v₀ ((e i).val + 1) (f i) ≠ .u :=
    fun i => Classical.choose_spec (hstep i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt_or : (e i).val < (e j).val ∨ (e j).val < (e i).val := by
      rcases lt_or_gt_of_ne (fun heq => hne (e.injective (Subtype.ext heq))) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hlt_or with hlt | hlt
    · have hle : (e i).val + 1 ≤ (e j).val := Order.succ_le_iff.mpr hlt
      have hm := (kripkeStageFrom_mono_and_progressive M v₀ hprog (e j).val).1
        ((e i).val + 1) hle (f i)
      rw [hij, (hf_spec j).1] at hm
      exact (hf_spec i).2 (hij.symm ▸ infoLe_u_right_iff.mp hm)
    · have hle : (e j).val + 1 ≤ (e i).val := Order.succ_le_iff.mpr hlt
      have hm := (kripkeStageFrom_mono_and_progressive M v₀ hprog (e i).val).1
        ((e j).val + 1) hle (f j)
      rw [← hij, (hf_spec i).1] at hm
      exact (hf_spec j).2 (hij ▸ infoLe_u_right_iff.mp hm)
  have hcard : Cardinal.mk θ.ToType ≤ Cardinal.mk Code := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_ord_toType] at hcard
  exact not_lt_of_ge hcard (Order.lt_succ (Cardinal.mk Code))

/-- The grounded (least) Kripke fixed point of a coding model `M`. -/
noncomputable def groundedTruth {Code : Type u} (M : CodingModel Code) : Code → Kleene3 :=
  kripkeStage M (Classical.choose (kripkeStageFrom_stabilizes M (fun _ => .u) (fun _ => trivial)))

private lemma kripkeStage_le_fixedPoint {Code : Type u} (M : CodingModel Code)
    {v : Code → Kleene3} (hfix : kripkeJump M v = v) (α : Ordinal.{u}) :
    ∀ c, infoLe (kripkeStage M α c) (v c) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro c
    rw [kripkeStage, kripkeStageFrom_zero]
    exact infoLe_u_left _
  · intro β ih c
    rw [kripkeStage, kripkeStageFrom_add_one, ← hfix]
    exact kripkeJump_mono M ih c
  · intro lam hlim ih c
    rw [kripkeStage, kripkeStageFrom_limit M (fun _ => .u) hlim]
    exact limitVal_le_of_forall_le _ v ih c

/-- `groundedTruth M` is the least fixed point of `kripkeJump M` in the pointwise information
order. -/
theorem groundedTruth_isLeastFixedPoint {Code : Type u} (M : CodingModel Code) :
    kripkeJump M (groundedTruth M) = groundedTruth M ∧
    ∀ v : Code → Kleene3, kripkeJump M v = v → ∀ c, infoLe (groundedTruth M c) (v c) := by
  refine ⟨(Classical.choose_spec
    (kripkeStageFrom_stabilizes M (fun _ => .u) (fun _ => trivial))).2, ?_⟩
  intro v hv
  exact kripkeStage_le_fixedPoint M hv _

/-- `groundedTruth M` satisfies the exact Tarski T-schema inside Strong Kleene `K₃`. -/
theorem groundedTruth_tSchema {Code : Type u} (M : CodingModel Code) :
    ∀ c : Code, groundedTruth M c = evalK3 (groundedTruth M) (M.decode c) := by
  intro c
  exact (congrFun (groundedTruth_isLeastFixedPoint M).1 c).symm

/-- Every Liar code (`M.decode c = .neg (.truth c)`) is necessarily assigned `.u` in every fixed
point of `kripkeJump M`. -/
theorem liar_undefined_in_every_fixed_point {Code : Type u} (M : CodingModel Code)
    {v : Code → Kleene3} (hfix : kripkeJump M v = v)
    {c : Code} (hliar : M.decode c = .neg (.truth c)) :
    v c = .u := by
  have heq : v c = kNot (v c) := by
    have h := (congrFun hfix c).symm
    simpa [kripkeJump, hliar, evalK3] using h
  cases hvc : v c <;> simp [hvc, kNot] at heq ⊢

/-- On every truth-free formula, Strong Kleene evaluation under any valuation agrees identically
with classical Boolean evaluation. -/
theorem truthFree_classical_agree {Code : Type u} {φ : KFormula Code}
    (htf : IsTruthFree φ) (v : Code → Kleene3) :
    evalK3 v φ = ofBool (evalBoolClassical φ) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | neg φ ih =>
    simp only [evalK3, evalBoolClassical, evalBool, ih htf, kNot_ofBool]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalK3, evalBoolClassical, evalBool, ih₁ htf.1, ih₂ htf.2, kAnd_ofBool]
  | or φ ψ ih₁ ih₂ =>
    simp only [evalK3, evalBoolClassical, evalBool, ih₁ htf.1, ih₂ htf.2, kOr_ofBool]
  | existsNat f ih =>
    simp only [evalK3, evalBoolClassical, evalBool]
    have hfun : (fun n => evalK3 v (f n)) = fun n => ofBool (evalBoolClassical (f n)) :=
      funext fun n => ih n (htf n)
    rw [hfun]
    exact kExists_ofBool (fun n => evalBoolClassical (f n))
  | truth _ => exact absurd htf id

/-!
## Concrete Standard Model on `ℕ`: Truth-Teller Split and Closure Ordinal `> ω`
-/

/-- Concrete self-referential coding model on `ℕ`:
`0` is true, `1` is false, `2` is the Liar, `3` is the Truth-Teller, `4` is an `ω`-delayed
existential over the delay chain `5` (false) and `n + 6` (truth of `n + 5`). -/
def standardModel : CodingModel ℕ where
  decode
    | 0 => .tt
    | 1 => .ff
    | 2 => .neg (.truth 2)
    | 3 => .truth 3
    | 4 => .existsNat (fun n => .truth (n + 5))
    | 5 => .ff
    | n + 6 => .truth (n + 5)

private def standardFixedPoint (val : Kleene3) : ℕ → Kleene3
  | 0 => .t
  | 1 => .f
  | 2 => .u
  | 3 => val
  | 4 => .f
  | _ + 5 => .f

private lemma standardFixedPoint_is_fixed (val : Kleene3) :
    kripkeJump standardModel (standardFixedPoint val) = standardFixedPoint val := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 =>
    simp only [kripkeJump, standardModel, evalK3, standardFixedPoint]
    exact (kExists_eq_f_iff _).mpr (fun _ => rfl)
  | 5 => rfl
  | k + 6 => rfl

/-- The Truth-Teller code `3` in `standardModel` splits into three distinct fixed points taking
values `.u`, `.t`, and `.f` respectively, while all three assign `.u` to the Liar (`2`), `.t` to
`0`, and `.f` to `1`. -/
theorem truthTeller_three_fixed_points :
    ∃ v₀ v₁ v₂ : ℕ → Kleene3,
      kripkeJump standardModel v₀ = v₀ ∧
      kripkeJump standardModel v₁ = v₁ ∧
      kripkeJump standardModel v₂ = v₂ ∧
      v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₀ ≠ v₂ ∧
      v₀ 3 = .u ∧ v₁ 3 = .t ∧ v₂ 3 = .f ∧
      (v₀ 2 = .u ∧ v₁ 2 = .u ∧ v₂ 2 = .u) ∧
      (v₀ 0 = .t ∧ v₁ 0 = .t ∧ v₂ 0 = .t) ∧
      (v₀ 1 = .f ∧ v₁ 1 = .f ∧ v₂ 1 = .f) := by
  refine ⟨standardFixedPoint .u, standardFixedPoint .t, standardFixedPoint .f,
    standardFixedPoint_is_fixed .u, standardFixedPoint_is_fixed .t,
    standardFixedPoint_is_fixed .f, ?_, ?_, ?_, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro h; have := congrFun h 3; simp [standardFixedPoint] at this
  · intro h; have := congrFun h 3; simp [standardFixedPoint] at this
  · intro h; have := congrFun h 3; simp [standardFixedPoint] at this

private lemma standardModel_chain_nat (n : ℕ) :
    (∀ k < n, kripkeStage standardModel (n : Ordinal.{0}) (k + 5) = .f) ∧
    (∀ k ≥ n, kripkeStage standardModel (n : Ordinal.{0}) (k + 5) = .u) := by
  induction n with
  | zero =>
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => ?_⟩
    simp [kripkeStage, kripkeStageFrom_zero]
  | succ n ih =>
    have hstep : kripkeStage standardModel ((n + 1 : ℕ) : Ordinal.{0}) =
        kripkeJump standardModel (kripkeStage standardModel (n : Ordinal.{0})) := by
      rw [Nat.cast_succ, kripkeStage, kripkeStageFrom_add_one]
    constructor
    · intro k hk
      cases k with
      | zero =>
        rw [hstep]
        rfl
      | succ j =>
        rw [hstep]
        exact ih.1 j (Nat.lt_of_succ_lt_succ hk)
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        rw [hstep]
        exact ih.2 j (Nat.le_of_succ_le_succ hk)

private lemma standardModel_four_nat (n : ℕ) :
    kripkeStage standardModel (n : Ordinal.{0}) 4 = .u := by
  cases n with
  | zero => simp [kripkeStage, kripkeStageFrom_zero]
  | succ n =>
    have hstep : kripkeStage standardModel ((n + 1 : ℕ) : Ordinal.{0}) 4 =
        kExists (fun k => kripkeStage standardModel (n : Ordinal.{0}) (k + 5)) := by
      rw [Nat.cast_succ, kripkeStage, kripkeStageFrom_add_one]
      rfl
    rw [hstep]
    have hchain := standardModel_chain_nat n
    have hno_t : ¬ ∃ k, kripkeStage standardModel (n : Ordinal.{0}) (k + 5) = .t := by
      rintro ⟨k, hk⟩
      rcases lt_or_ge k n with hlt | hge
      · have := hchain.1 k hlt; simp_all
      · have := hchain.2 k hge; simp_all
    have hno_f : ¬ ∀ k, kripkeStage standardModel (n : Ordinal.{0}) (k + 5) = .f := by
      intro hall
      have h1 := hall n
      have h2 := hchain.2 n le_rfl
      simp_all
    classical
    unfold kExists
    split_ifs with ht
    · exact absurd ht hno_t
    · exact rfl

/-- The closure ordinal of `standardModel` strictly exceeds `Ordinal.omega0`: code `4` remains
`.u` at every finite stage and at `Ordinal.omega0`, then jumps to `.f` at `Ordinal.omega0 + 1`. -/
theorem kripke_closure_exceeds_omega :
    (∀ n : ℕ, kripkeStage standardModel (n : Ordinal.{0}) 4 = .u) ∧
    kripkeStage standardModel Ordinal.omega0 4 = .u ∧
    kripkeStage standardModel (Ordinal.omega0 + 1) 4 = .f ∧
    kripkeJump standardModel (kripkeStage standardModel Ordinal.omega0) ≠
      kripkeStage standardModel Ordinal.omega0 := by
  have hlim : kripkeStage standardModel Ordinal.omega0 =
      limitVal (lam := Ordinal.omega0) (fun β _ => kripkeStage standardModel β) := by
    rw [kripkeStage, kripkeStageFrom_limit standardModel (fun _ => .u) Ordinal.isSuccLimit_omega0]
  have h4ω : kripkeStage standardModel Ordinal.omega0 4 = .u := by
    rw [hlim]
    have hno_t : ¬ ∃ β, ∃ _ : β < Ordinal.omega0, kripkeStage standardModel β 4 = .t := by
      rintro ⟨β, hβ, ht⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
      have := standardModel_four_nat n
      simp_all
    have hno_f : ¬ ∃ β, ∃ _ : β < Ordinal.omega0, kripkeStage standardModel β 4 = .f := by
      rintro ⟨β, hβ, hf⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
      have := standardModel_four_nat n
      simp_all
    classical
    unfold limitVal
    split_ifs with ht
    · exact absurd ht hno_t
    · exact rfl
  have hchainω : ∀ k : ℕ, kripkeStage standardModel Ordinal.omega0 (k + 5) = .f := by
    intro k
    rw [hlim]
    refine (limitVal_eq_f_iff _ _).mpr ⟨?_, ?_⟩
    · rintro ⟨β, hβ, ht⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
      have hchain := standardModel_chain_nat n
      rcases lt_or_ge k n with hlt | hge
      · have := hchain.1 k hlt; simp_all
      · have := hchain.2 k hge; simp_all
    · exact ⟨((k + 1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 (k + 1),
        (standardModel_chain_nat (k + 1)).1 k (Nat.lt_succ_self k)⟩
  have h4ω1 : kripkeStage standardModel (Ordinal.omega0 + 1) 4 = .f := by
    rw [kripkeStage, kripkeStageFrom_add_one]
    exact (kExists_eq_f_iff _).mpr hchainω
  have hne : kripkeJump standardModel (kripkeStage standardModel Ordinal.omega0) ≠
      kripkeStage standardModel Ordinal.omega0 := by
    intro heq
    have h := congrFun heq 4
    rw [← kripkeStageFrom_add_one] at h
    have h' : kripkeStage standardModel (Ordinal.omega0 + 1) 4 =
        kripkeStage standardModel Ordinal.omega0 4 := h
    rw [h4ω1, h4ω] at h'
    cases h'
  exact ⟨standardModel_four_nat, h4ω, h4ω1, hne⟩

/-!
## Classical Tarski/Lawvere Obstruction vs. Strong Kleene `K₃` Recovery
-/

/-- Master contrast theorem: classical two-valued self-closure and Tarski truth satisfaction fail
under diagonal negation, whereas Strong Kleene `K₃` admits the grounded fixed point satisfying
the exact T-schema, assigning `.u` to every Liar code, and agreeing with classical Boolean
evaluation on every truth-free formula. -/
theorem classical_tarski_lawvere_vs_kripke_k3 {Code : Type u} (M : CodingModel Code) :
    (¬ ∃ f : Code → Code → Bool, Function.Surjective f) ∧
    ((∃ c : Code, M.decode c = .neg (.truth c)) →
      ¬ ∃ v : Code → Bool, ∀ d, v d = evalBool v (M.decode d)) ∧
    ((∀ d, groundedTruth M d = evalK3 (groundedTruth M) (M.decode d)) ∧
      (∀ c, M.decode c = .neg (.truth c) → groundedTruth M c = .u) ∧
      (∀ φ : KFormula Code, IsTruthFree φ →
        evalK3 (groundedTruth M) φ = ofBool (evalBoolClassical φ))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Dynamics.lawvere_self_closure_obstruction Bool.not (fun b => by cases b <;> decide)
  · rintro ⟨c, hc⟩ ⟨v, hv⟩
    have h := hv c
    rw [hc] at h
    simp only [evalBool] at h
    cases hvc : v c <;> simp [hvc] at h
  · exact ⟨groundedTruth_tSchema M,
      fun _ hc => liar_undefined_in_every_fixed_point M (groundedTruth_isLeastFixedPoint M).1 hc,
      fun _ htf => truthFree_classical_agree htf (groundedTruth M)⟩

end Extensions

end Indra
