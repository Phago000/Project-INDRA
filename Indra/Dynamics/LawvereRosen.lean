/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Basic

/-!
# Lawvere Fixed-Point Theorem and Rosen `(M, R)` Closure Results

This module formalizes the constructive Lawvere fixed-point theorem and its self-closure
obstruction corollary, followed by Rosen `(M, R)` closure results on the evaluation map
`rosenEval b₀ Φ := Φ b₀`:

1. `lawvere_fixed_point` — constructive (zero-axiom) Lawvere fixed-point theorem.
2. `lawvere_self_closure_obstruction` — constructive (zero-axiom) diagonal obstruction from any
   fixed-point-free endomap.
3. `rosen_eval_not_injective` — for all finite or infinite `[Nonempty A] [Nontrivial B]`,
   `rosenEval b₀` is not injective on the unrestricted repair space `B → A → B`.
4. `rosen_finite_card_obstruction` — for finite `[Nonempty A] [Nontrivial B]`, no surjection
   `(A → B) → (B → A → B)` exists.
5. `rosen_restricted_closure_exists` — for all `[Nonempty A] [Nontrivial B]`, there exists a
   nontrivial restricted repair subspace `R_sub ⊆ (B → A → B)` whose elements are strictly
   `b`-dependent and on which `rosenEval b₀` is bijective.
-/

@[expose] public section

namespace Indra

namespace Dynamics

/-- **Lawvere's fixed-point theorem** (constructive): if `f : α → α → β` is surjective, then every
endomap `g : β → β` has a fixed point. -/
theorem lawvere_fixed_point {α β : Type*} (f : α → α → β)
    (hsurj : Function.Surjective f) (g : β → β) : ∃ b : β, g b = b := by
  obtain ⟨a, ha⟩ := hsurj (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩

/-- **Lawvere self-closure obstruction** (constructive): if `β` admits a fixed-point-free endomap
`δ`, then no surjection `α → α → β` exists. -/
theorem lawvere_self_closure_obstruction {α β : Type*} (δ : β → β)
    (hno_fix : ∀ b, δ b ≠ b) : ¬ ∃ f : α → α → β, Function.Surjective f := by
  rintro ⟨f, hsurj⟩
  obtain ⟨b, hb⟩ := lawvere_fixed_point f hsurj δ
  exact hno_fix b hb

/-- The Rosen `(M, R)` evaluation map sending a repair map `Φ : B → A → B` to its metabolism
realization `Φ b₀ : A → B` at a base point `b₀ : B`. -/
def rosenEval {A B : Type*} (b₀ : B) (Φ : B → A → B) : A → B :=
  Φ b₀

/-- For any finite or infinite `[Nonempty A]` and `[Nontrivial B]`, the unrestricted Rosen
evaluation map `rosenEval b₀ : (B → A → B) → (A → B)` is not injective. -/
theorem rosen_eval_not_injective {A B : Type*} [Nonempty A] [Nontrivial B] (b₀ : B) :
    ¬ Function.Injective (rosenEval (A := A) (B := B) b₀) := by
  intro hinj
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₁, hb₁⟩ := exists_ne b₀
  let Φ₁ : B → A → B := fun _ _ => b₀
  let Φ₂ : B → A → B := fun b _ => if b = b₀ then b₀ else b₁
  have heq : rosenEval b₀ Φ₁ = rosenEval b₀ Φ₂ := by
    funext a
    simp [rosenEval, Φ₁, Φ₂]
  have hΦ : Φ₁ = Φ₂ := hinj heq
  have hcontra : Φ₁ b₁ a₀ = Φ₂ b₁ a₀ := congrFun (congrFun hΦ b₁) a₀
  simp [Φ₁, Φ₂, hb₁] at hcontra
  exact hb₁ hcontra.symm

set_option linter.unusedFintypeInType false in
/-- For finite `[Nonempty A]` and `[Nontrivial B]`, no surjection `(A → B) → (B → A → B)` exists,
since `|B|^|A| < (|B|^|A|)^|B|`. -/
theorem rosen_finite_card_obstruction {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nontrivial B] :
    ¬ ∃ β : (A → B) → (B → A → B), Function.Surjective β := by
  classical
  rintro ⟨β, hsurj⟩
  have hle : Fintype.card (B → A → B) ≤ Fintype.card (A → B) :=
    Fintype.card_le_of_surjective β hsurj
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hB : 1 < Fintype.card B := Fintype.one_lt_card
  have hbase : 1 < Fintype.card B ^ Fintype.card A :=
    Nat.one_lt_pow hA.ne' hB
  have hlt : Fintype.card (A → B) < Fintype.card (B → A → B) := by
    simp only [Fintype.card_fun]
    calc
      Fintype.card B ^ Fintype.card A
          = (Fintype.card B ^ Fintype.card A) ^ 1 := (Nat.pow_one _).symm
      _ < (Fintype.card B ^ Fintype.card A) ^ Fintype.card B :=
          Nat.pow_lt_pow_right hbase hB
  exact not_lt_of_ge hle hlt

/-- Positive witness for Rosen `(M, R)` closure under restriction: for any `[Nonempty A]`,
`[Nontrivial B]`, and base point `b₀ : B`, there exists a nontrivial repair subspace
`R_sub ⊆ (B → A → B)` whose elements are genuinely non-constant in their `B` argument and on
which `rosenEval b₀` is bijective. -/
theorem rosen_restricted_closure_exists {A B : Type*} [Nonempty A] [Nontrivial B] (b₀ : B) :
    ∃ R_sub : Set (B → A → B),
      Nontrivial R_sub ∧
      (∀ Φ ∈ R_sub, ∃ b₁ b₂ : B, Φ b₁ ≠ Φ b₂) ∧
      Function.Bijective (fun Φ : R_sub => rosenEval b₀ Φ.val) := by
  classical
  let flip : B → B := fun y => Classical.choose (exists_ne y)
  have hflip : ∀ y : B, flip y ≠ y := fun y => Classical.choose_spec (exists_ne y)
  let σ : (A → B) → (B → A → B) := fun f b a => if b = b₀ then f a else flip (f a)
  refine ⟨Set.range σ, ?_, ?_, ?_⟩
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    refine ⟨⟨σ (fun _ => b₀), ⟨_, rfl⟩⟩, ⟨σ (fun _ => b₁), ⟨_, rfl⟩⟩, ?_⟩
    intro h
    have hval := congrFun (congrFun (congrArg Subtype.val h) b₀) a₀
    simp [σ] at hval
    exact hb₁ hval.symm
  · rintro _ ⟨f, rfl⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    refine ⟨b₀, b₁, ?_⟩
    intro h
    have hval := congrFun h a₀
    simp [σ, hb₁] at hval
    exact hflip (f a₀) hval.symm
  · refine ⟨?_, ?_⟩
    · rintro ⟨_, f₁, rfl⟩ ⟨_, f₂, rfl⟩ h
      apply Subtype.ext
      have hf : f₁ = f₂ := by
        funext a
        have hval := congrFun h a
        simpa [rosenEval, σ] using hval
      rw [hf]
    · intro f
      refine ⟨⟨σ f, ⟨f, rfl⟩⟩, ?_⟩
      funext a
      simp [rosenEval, σ]

end Dynamics

end Indra
