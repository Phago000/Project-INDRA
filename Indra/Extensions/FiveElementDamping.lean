/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Dynamics.PhaseGapOptic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Five-Phase Dual-Cycle Topology, L4-Live Petri Net, and Lyapunov/Lens Trichotomy

This module formalizes a four-layer five-phase dynamical hierarchy together with the underlying
general combinatorial, Petri net, Lyapunov, and circulant theorems:

1. **Layer 1 (`Fin 5` dual-cycle topology & combinatorial uniqueness of `n = 5`)**: the cyclic
   shifts `genNext i = i + 1` and `ctrlNext i = i + 2` form two Hamiltonian cycles of exact minimal
   period `5` that partition the directed tournament on `K₅` (`fivePhase_hamiltonian_cycles`,
   `fivePhase_K5_tournament_decomposition`). Moreover, `n = 5` is the unique order `n ≥ 3` whose
   complete graph `K_n` has `2n` edges (`five_unique_dual_hamiltonian_complete`,
   `five_unique_dual_hamiltonian_edges`).
2. **Layer 2 (General Murata Petri net structural theory & coupled dual-advance net)**: for
   arbitrary `PetriNet P T`, positive P-invariants imply token conservation
   (`petri_pInvariant_conserved`), boundedness (`petri_pInvariant_bounded`), and finite reachability
   (`petri_pInvariant_finite_reachability`), while a transitive successor-enabling map yields exact
   L4 liveness (`petri_live_iff_of_cyclic_successor`). The five-phase Petri net `fivePhaseNet`
   instantiates all four results, contrasted with single-token and adjacent-token deadlocks and the
   unbounded `unregulatedGenNet`.
3. **Layer 3 (General Lyapunov/circulant theory & 3-regime affine dynamics on `Fin 5 → ℝ`)**:
   proves the general strict Lyapunov uniqueness/decay theorem (`lyapunov_unique_fix_and_decay`),
   its structural incompatibility with fixed-point-free `PutGetLens` dynamics
   (`lyapunov_incompatible_with_lens_no_fix`), and the general `ZMod n` circulant mass-balance
   bifurcation (`circulant_mass_step`, `circulant_runaway_of_supercritical`,
   `circulant_negativity_of_overdamped`). Holding `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)` fixed on
   `Fin 5 → ℝ` and varying only `β ∈ {0, 1/5, 3/2}` yields unbounded runaway (`β = 0`), one-step
   negativity (`β = 3/2`), and exact SOS Lyapunov contraction (`β = 1/5`) that beats the naive
   `ℓ¹` triangle bound `13/10 > 1` (`fiveStep_beats_l1_triangle_bound`).
4. **Layer 4 (Dissipative vs. conservative dynamical trichotomy & `PutGetLens` bridge)**:
   contrasts the dissipative contraction `T_bal` (which admits a zero-phase-gap lens fixed point),
   the zero-dissipation conservative dual-cycle shift `coupledAct` (exact minimal period `10`,
   conserved quadratic energy, and no zero-phase-gap lens fixed point on `NonUniformCoupledPair`),
   and the unbounded finite-depth hyperset spiral `Dynamics.finDepthStep` (no zero-phase-gap lens
   fixed point and no finite cycles).
-/

@[expose] public section

namespace Indra

namespace Extensions

universe u v

/-!
## Layer 1: `Fin 5` Dual-Cycle Topology and `K₅` Tournament Decomposition
-/

/-- The step-`1` cyclic shift on `Fin 5`. -/
def genNext (i : Fin 5) : Fin 5 := i + 1

/-- The step-`2` cyclic shift on `Fin 5`. -/
def ctrlNext (i : Fin 5) : Fin 5 := i + 2

/-- Both `genNext` and `ctrlNext` are Hamiltonian cycles on `Fin 5` with exact minimal period `5`
and transitive orbits covering all five elements. -/
theorem fivePhase_hamiltonian_cycles :
    ((∀ i : Fin 5, genNext^[5] i = i) ∧
      (∀ i : Fin 5, ∀ k : ℕ, 0 < k → k < 5 → genNext^[k] i ≠ i) ∧
      (∀ i j : Fin 5, ∃ k : ℕ, k < 5 ∧ genNext^[k] i = j)) ∧
    ((∀ i : Fin 5, ctrlNext^[5] i = i) ∧
      (∀ i : Fin 5, ∀ k : ℕ, 0 < k → k < 5 → ctrlNext^[k] i ≠ i) ∧
      (∀ i j : Fin 5, ∃ k : ℕ, k < 5 ∧ ctrlNext^[k] i = j)) := by
  refine ⟨⟨by decide, ?_, by decide⟩, ⟨by decide, ?_, by decide⟩⟩
  · intro i k hk0 hk5
    interval_cases k <;> revert i <;> decide
  · intro i k hk0 hk5
    interval_cases k <;> revert i <;> decide

/-- The directed graphs of `genNext` and `ctrlNext` decompose the complete graph `K₅` into a
directed tournament: for every pair `i ≠ j` in `Fin 5`, exactly one of `genNext i = j`,
`genNext j = i`, `ctrlNext i = j`, `ctrlNext j = i` holds. -/
theorem fivePhase_K5_tournament_decomposition (i j : Fin 5) (hij : i ≠ j) :
    (genNext i = j ∧ genNext j ≠ i ∧ ctrlNext i ≠ j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j = i ∧ ctrlNext i ≠ j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j ≠ i ∧ ctrlNext i = j ∧ ctrlNext j ≠ i) ∨
    (genNext i ≠ j ∧ genNext j ≠ i ∧ ctrlNext i ≠ j ∧ ctrlNext j = i) := by
  revert i j hij
  decide

/-- Arithmetic uniqueness of `n = 5` for partitioning all `n(n - 1)` directed edges of `K_n` into
two edge-disjoint directed Hamiltonian `n`-cycles and their reverses (`4n` directed edges). -/
theorem five_unique_dual_hamiltonian_complete (n : ℕ) (hn : 3 ≤ n) :
    n * (n - 1) = 4 * n ↔ n = 5 := by
  constructor
  · intro h
    have h' : n * (n - 1) = n * 4 := by
      simpa [mul_comm] using h
    have hsub : n - 1 = 4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) h'
    omega
  · rintro rfl
    norm_num

/-- Necessary arithmetic edge-count condition for `n = 5`: among all `n ≥ 3`, the complete graph
`K_n` has `n(n - 1)/2 = 2n` undirected edges (matching two edge-disjoint `n`-cycles, realized at
`n = 5` by `fivePhase_K5_tournament_decomposition`) if and only if `n = 5`. -/
theorem five_unique_dual_hamiltonian_edges (n : ℕ) (hn : 3 ≤ n) :
    n * (n - 1) / 2 = 2 * n ↔ n = 5 := by
  constructor
  · intro h
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hmul : n * (n - 1) = 4 * n := by
      calc
        n * (n - 1) = 2 * (n * (n - 1) / 2) := (Nat.mul_div_cancel' heven).symm
        _ = 2 * (2 * n) := by rw [h]
        _ = 4 * n := by ring
    exact (five_unique_dual_hamiltonian_complete n hn).mp hmul
  · rintro rfl
    norm_num

/-- **Finite-Graph Dual-Cycle Decomposition Uniqueness**: if `3 ≤ n` and two fixed-point-free maps
`f g : Fin n → Fin n` partition every off-diagonal pair `i ≠ j` into exactly one of the four
directed relations `f i = j`, `f j = i`, `g i = j`, or `g j = i` (the general `Fin n` analogue of
`fivePhase_K5_tournament_decomposition`), then `n = 5`. -/
theorem five_unique_dual_cycle_tournament (n : ℕ) (hn : 3 ≤ n)
    (f g : Fin n → Fin n)
    (hfix : ∀ i : Fin n, f i ≠ i ∧ g i ≠ i)
    (hpart : ∀ i j : Fin n, i ≠ j →
      (f i = j ∧ f j ≠ i ∧ g i ≠ j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j = i ∧ g i ≠ j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j ≠ i ∧ g i = j ∧ g j ≠ i) ∨
      (f i ≠ j ∧ f j ≠ i ∧ g i ≠ j ∧ g j = i)) :
    n = 5 := by
  classical
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.image fun i => (i, f i)
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.image fun i => (f i, i)
  let S₃ : Finset (Fin n × Fin n) := Finset.univ.image fun i => (i, g i)
  let S₄ : Finset (Fin n × Fin n) := Finset.univ.image fun i => (g i, i)
  have hmem₁ : ∀ p : Fin n × Fin n, p ∈ S₁ ↔ f p.1 = p.2 := fun ⟨i, j⟩ => by
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨k, hk1, hk2⟩ => hk1 ▸ hk2, fun h => ⟨i, rfl, h⟩⟩
  have hmem₂ : ∀ p : Fin n × Fin n, p ∈ S₂ ↔ f p.2 = p.1 := fun ⟨i, j⟩ => by
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨k, hk1, hk2⟩ => hk2 ▸ hk1, fun h => ⟨j, h, rfl⟩⟩
  have hmem₃ : ∀ p : Fin n × Fin n, p ∈ S₃ ↔ g p.1 = p.2 := fun ⟨i, j⟩ => by
    simp only [S₃, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨k, hk1, hk2⟩ => hk1 ▸ hk2, fun h => ⟨i, rfl, h⟩⟩
  have hmem₄ : ∀ p : Fin n × Fin n, p ∈ S₄ ↔ g p.2 = p.1 := fun ⟨i, j⟩ => by
    simp only [S₄, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨k, hk1, hk2⟩ => hk2 ▸ hk1, fun h => ⟨j, h, rfl⟩⟩
  have hne_of_mem : ∀ p, p ∈ S₁ ∨ p ∈ S₂ ∨ p ∈ S₃ ∨ p ∈ S₄ → p.1 ≠ p.2 := by
    rintro ⟨i, j⟩ (h | h | h | h) heq
    · rw [hmem₁] at h; exact (hfix i).1 (h.trans heq.symm)
    · rw [hmem₂] at h; exact (hfix j).1 (h.trans heq)
    · rw [hmem₃] at h; exact (hfix i).2 (h.trans heq.symm)
    · rw [hmem₄] at h; exact (hfix j).2 (h.trans heq)
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    have hij : i ≠ j := hne_of_mem (i, j) (Or.inl h1)
    rw [hmem₁] at h1; rw [hmem₂] at h2
    rcases hpart i j hij with ⟨_, h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
      contradiction
  have hd34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun ⟨i, j⟩ h3 h4 => by
    have hij : i ≠ j := hne_of_mem (i, j) (Or.inr (Or.inr (Or.inl h3)))
    rw [hmem₃] at h3; rw [hmem₄] at h4
    rcases hpart i j hij with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ <;>
      contradiction
  have hd1234 : Disjoint (S₁ ∪ S₂) (S₃ ∪ S₄) := Finset.disjoint_left.mpr fun ⟨i, j⟩ ha hb => by
    rcases Finset.mem_union.mp ha with h1 | h2 <;>
      rcases Finset.mem_union.mp hb with h3 | h4
    · have hij := hne_of_mem (i, j) (Or.inl h1)
      rw [hmem₁] at h1; rw [hmem₃] at h3
      rcases hpart i j hij with ⟨_, _, h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
        contradiction
    · have hij := hne_of_mem (i, j) (Or.inl h1)
      rw [hmem₁] at h1; rw [hmem₄] at h4
      rcases hpart i j hij with ⟨_, _, _, h⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
        contradiction
    · have hij := hne_of_mem (i, j) (Or.inr (Or.inl h2))
      rw [hmem₂] at h2; rw [hmem₃] at h3
      rcases hpart i j hij with ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;>
        contradiction
    · have hij := hne_of_mem (i, j) (Or.inr (Or.inl h2))
      rw [hmem₂] at h2; rw [hmem₄] at h4
      rcases hpart i j hij with ⟨_, h, _, _⟩ | ⟨_, _, _, h⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;>
        contradiction
  have hunion : (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_univ, true_and, hmem₁, hmem₂,
      hmem₃, hmem₄]
    constructor
    · rintro ((h | h) | (h | h))
      · exact hne_of_mem (i, j) (Or.inl ((hmem₁ (i, j)).mpr h))
      · exact hne_of_mem (i, j) (Or.inr (Or.inl ((hmem₂ (i, j)).mpr h)))
      · exact hne_of_mem (i, j) (Or.inr (Or.inr (Or.inl ((hmem₃ (i, j)).mpr h))))
      · exact hne_of_mem (i, j) (Or.inr (Or.inr (Or.inr ((hmem₄ (i, j)).mpr h))))
    · intro hij
      rcases hpart i j hij with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hcard₁ : S₁.card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_univ,
      Fintype.card_fin]
  have hcard₂ : S₂.card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, Finset.card_univ,
      Fintype.card_fin]
  have hcard₃ : S₃.card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_univ,
      Fintype.card_fin]
  have hcard₄ : S₄.card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, Finset.card_univ,
      Fintype.card_fin]
  have hcard_off : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  have hmul : n * (n - 1) = 4 * n := by
    calc
      n * (n - 1) = ((Finset.univ : Finset (Fin n)).offDiag).card := hcard_off.symm
      _ = ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card := by rw [hunion]
      _ = (S₁ ∪ S₂).card + (S₃ ∪ S₄).card := Finset.card_union_of_disjoint hd1234
      _ = (S₁.card + S₂.card) + (S₃.card + S₄.card) := by
        rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd34]
      _ = 4 * n := by rw [hcard₁, hcard₂, hcard₃, hcard₄]; ring
  exact (five_unique_dual_hamiltonian_complete n hn).mp hmul

/-!
## Layer 2: Coupled Dual-Advance Five-Phase Petri Net
-/

/-- A place/transition Petri net with preset `pre` and postset `post` multiplicities. -/
structure PetriNet (P T : Type*) where
  /-- Tokens consumed from each place when transition `t` fires. -/
  pre : T → P → ℕ
  /-- Tokens produced at each place when transition `t` fires. -/
  post : T → P → ℕ

/-- A marking assigns a natural-number token count to each place. -/
abbrev Marking (P : Type*) : Type _ := P → ℕ

/-- Transition `t` is enabled at marking `m` when every place holds at least `pre t p` tokens. -/
def PetriNet.Enabled {P T : Type*} (N : PetriNet P T) (m : Marking P) (t : T) : Prop :=
  ∀ p : P, N.pre t p ≤ m p

/-- Firing transition `t` from marking `m` consumes `pre t` and adds `post t`. -/
def fire {P T : Type*} (N : PetriNet P T) (m : Marking P) (t : T) : Marking P :=
  fun p => m p - N.pre t p + N.post t p

/-- Reflexive-transitive reachability relation generated by firing enabled transitions. -/
inductive Reachable {P T : Type*} (N : PetriNet P T) : Marking P → Marking P → Prop
  | refl (m : Marking P) : Reachable N m m
  | step {m₁ m₂ : Marking P} (t : T) :
      Reachable N m₁ m₂ → N.Enabled m₂ t → Reachable N m₁ (fire N m₂ t)

/-- Transitivity of Petri net reachability. -/
theorem Reachable.trans {P T : Type*} {N : PetriNet P T} {m₁ m₂ m₃ : Marking P}
    (h₁ : Reachable N m₁ m₂) (h₂ : Reachable N m₂ m₃) : Reachable N m₁ m₃ := by
  induction h₂ with
  | refl => exact h₁
  | step t _ hen ih => exact Reachable.step t ih hen

/-- L4 liveness: from every reachable marking, every transition can become enabled again. -/
def Live {P T : Type*} (N : PetriNet P T) (m₀ : Marking P) : Prop :=
  ∀ m : Marking P, Reachable N m₀ m → ∀ t : T, ∃ m' : Marking P, Reachable N m m' ∧ N.Enabled m' t

/-- A place weight vector `w : P → ℕ` is a P-invariant (place invariant) of `N` when every
transition preserves the `w`-weighted token count. -/
def IsPInvariant {P T : Type*} [Fintype P] (N : PetriNet P T) (w : P → ℕ) : Prop :=
  ∀ t : T, ∑ p : P, w p * N.pre t p = ∑ p : P, w p * N.post t p

private lemma petri_pInvariant_fire_eq {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) {m : Marking P} {t : T} (hen : N.Enabled m t) :
    ∑ p : P, w p * fire N m t p = ∑ p : P, w p * m p := by
  have hpoint : ∀ p : P,
      w p * fire N m t p + w p * N.pre t p = w p * m p + w p * N.post t p := by
    intro p
    have hle : N.pre t p ≤ m p := hen p
    dsimp only [fire]
    have hadd : m p - N.pre t p + N.post t p + N.pre t p = m p + N.post t p := by omega
    calc
      w p * (m p - N.pre t p + N.post t p) + w p * N.pre t p
          = w p * (m p - N.pre t p + N.post t p + N.pre t p) := by rw [← mul_add]
      _ = w p * (m p + N.post t p) := by rw [hadd]
      _ = w p * m p + w p * N.post t p := by rw [mul_add]
  have hsum :
      (∑ p : P, w p * fire N m t p) + ∑ p : P, w p * N.pre t p =
      (∑ p : P, w p * m p) + ∑ p : P, w p * N.post t p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hpoint p
  rw [hinv t] at hsum
  exact Nat.add_right_cancel hsum

/-- **Murata P-Invariant Conservation**: along every reachable firing sequence, any P-invariant
preserves the weighted token sum `∑ p, w p * m p`. -/
theorem petri_pInvariant_conserved {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) {m₁ m₂ : Marking P} (hr : Reachable N m₁ m₂) :
    ∑ p : P, w p * m₂ p = ∑ p : P, w p * m₁ p := by
  induction hr with
  | refl => rfl
  | step t _ hen ih => exact (petri_pInvariant_fire_eq hinv hen).trans ih

/-- **Murata Boundedness**: if `N` admits a strictly positive P-invariant `w`, every place of every
reachable marking is bounded by the initial `w`-weighted token count. -/
theorem petri_pInvariant_bounded {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) (hpos : ∀ p : P, 1 ≤ w p)
    {m₀ m : Marking P} (hr : Reachable N m₀ m) (p : P) :
    m p ≤ ∑ q : P, w q * m₀ q := by
  calc
    m p = 1 * m p := (one_mul _).symm
    _ ≤ w p * m p := Nat.mul_le_mul_right _ (hpos p)
    _ ≤ ∑ q : P, w q * m q :=
      Finset.single_le_sum (fun q _ => Nat.zero_le (w q * m q)) (Finset.mem_univ p)
    _ = ∑ q : P, w q * m₀ q := petri_pInvariant_conserved hinv hr

/-- **Murata Finite Reachability**: every conservative Petri net (admitting a strictly positive
P-invariant) has a finite reachable marking set from any initial marking `m₀`. -/
theorem petri_pInvariant_finite_reachability {P T : Type*} [Fintype P] {N : PetriNet P T}
    {w : P → ℕ} (hinv : IsPInvariant N w) (hpos : ∀ p : P, 1 ≤ w p) (m₀ : Marking P) :
    {m : Marking P | Reachable N m₀ m}.Finite := by
  let B : ℕ := ∑ q : P, w q * m₀ q
  have hfin : (Set.univ.pi fun _ : P => {k : ℕ | k ≤ B}).Finite :=
    Set.Finite.pi fun _ : P => Set.finite_le_nat B
  exact hfin.subset fun m hm p _ => petri_pInvariant_bounded hinv hpos hm p

private lemma reachable_eq_of_no_enabled {P T : Type*} {N : PetriNet P T} {m₀ m : Marking P}
    (hnone : ¬ ∃ t : T, N.Enabled m₀ t) (hr : Reachable N m₀ m) : m = m₀ := by
  induction hr with
  | refl => rfl
  | step t _ hen ih =>
    subst ih
    exact absurd ⟨t, hen⟩ hnone

/-- **Cyclic-Successor L4 Liveness Criterion**: on any nonempty transition type `T`, if a
successor map `step : T → T` acts transitively on `T` and firing any enabled transition `t`
enables `step t`, then a marking `m₀` is L4 live if and only if some transition is enabled at
`m₀`. -/
theorem petri_live_iff_of_cyclic_successor {P T : Type*} [Nonempty T]
    (N : PetriNet P T) (step : T → T)
    (htrans : ∀ t₁ t₂ : T, ∃ k : ℕ, step^[k] t₁ = t₂)
    (hsucc : ∀ m : Marking P, ∀ t : T, N.Enabled m t → N.Enabled (fire N m t) (step t))
    (m₀ : Marking P) :
    Live N m₀ ↔ ∃ t : T, N.Enabled m₀ t := by
  constructor
  · intro hlive
    let t₀ : T := Classical.arbitrary T
    by_contra hnone
    obtain ⟨m', hm', hen⟩ := hlive m₀ (Reachable.refl m₀) t₀
    have heq := reachable_eq_of_no_enabled hnone hm'
    subst heq
    exact hnone ⟨t₀, hen⟩
  · intro hex m hr t'
    have hpersist : ∀ {m₁ m₂ : Marking P},
        (∃ t : T, N.Enabled m₁ t) → Reachable N m₁ m₂ → ∃ t : T, N.Enabled m₂ t := by
      intro m₁ m₂ h0 hreach
      induction hreach with
      | refl => exact h0
      | step t _ hen _ => exact ⟨step t, hsucc _ t hen⟩
    obtain ⟨s, hs⟩ := hpersist hex hr
    have hiter : ∀ k : ℕ, ∃ m' : Marking P, Reachable N m m' ∧ N.Enabled m' (step^[k] s) := by
      intro k
      induction k with
      | zero => exact ⟨m, Reachable.refl m, hs⟩
      | succ k ih =>
        obtain ⟨mk, hmk, henk⟩ := ih
        refine ⟨fire N mk (step^[k] s), Reachable.step _ hmk henk, ?_⟩
        rw [Function.iterate_succ_apply']
        exact hsucc _ _ henk
    obtain ⟨k, hk⟩ := htrans s t'
    obtain ⟨m', hm', hen'⟩ := hiter k
    exact ⟨m', hm', hk ▸ hen'⟩

/-- The coupled dual-advance five-phase Petri net: transition `t` consumes one token at `t` and
one at `t + 2`, and produces one token at `t + 1` and one at `t + 4`. -/
def fivePhaseNet : PetriNet (Fin 5) (Fin 5) where
  pre t p := (if p = t then 1 else 0) + (if p = t + 2 then 1 else 0)
  post t p := (if p = t + 1 then 1 else 0) + (if p = t + 4 then 1 else 0)

/-- The unregulated positive-feedback generating net: transition `t` preserves its token at `t`
and spawns a new token at `t + 1`. -/
def unregulatedGenNet : PetriNet (Fin 5) (Fin 5) where
  pre t p := if p = t then 1 else 0
  post t p := (if p = t then 1 else 0) + (if p = t + 1 then 1 else 0)

/-- The all-ones weight vector is a P-invariant of `fivePhaseNet`. -/
theorem fivePhaseNet_isPInvariant_ones : IsPInvariant fivePhaseNet (fun _ => 1) := by
  intro t
  fin_cases t <;> simp [fivePhaseNet, Fin.sum_univ_five]

/-- Every firing sequence of `fivePhaseNet` preserves the total token count. -/
theorem fivePhaseNet_token_conservation (m₀ m : Marking (Fin 5))
    (hr : Reachable fivePhaseNet m₀ m) :
    ∑ p : Fin 5, m p = ∑ p : Fin 5, m₀ p := by
  simpa using petri_pInvariant_conserved fivePhaseNet_isPInvariant_ones hr

/-- Every place of every reachable marking of `fivePhaseNet` is bounded by the initial total token
count. -/
theorem fivePhaseNet_bounded (m₀ m : Marking (Fin 5))
    (hr : Reachable fivePhaseNet m₀ m) (p : Fin 5) :
    m p ≤ ∑ q : Fin 5, m₀ q := by
  simpa using petri_pInvariant_bounded fivePhaseNet_isPInvariant_ones (fun _ => le_rfl) hr p

/-- The reachable marking set of `fivePhaseNet` from any initial marking `m₀` is finite. -/
theorem fivePhaseNet_finite_reachability (m₀ : Marking (Fin 5)) :
    {m : Marking (Fin 5) | Reachable fivePhaseNet m₀ m}.Finite :=
  petri_pInvariant_finite_reachability fivePhaseNet_isPInvariant_ones (fun _ => le_rfl) m₀

private lemma fivePhaseNet_fire_enables_add_four {m : Marking (Fin 5)} (t : Fin 5) :
    fivePhaseNet.Enabled (fire fivePhaseNet m t) (t + 4) := by
  intro p
  fin_cases t <;> fin_cases p <;> simp [fire, fivePhaseNet]

/-- Starting from any marking `m` where transition `t` is enabled, the 5-step cyclic firing
sequence `t, t + 4, t + 3, t + 2, t + 1` is enabled at every step, enables every transition of
`Fin 5` along the cycle, and returns identically to `m`. -/
theorem fivePhaseNet_cyclic_T_invariant (m : Marking (Fin 5)) (t : Fin 5)
    (hen : fivePhaseNet.Enabled m t) :
    let m₁ := fire fivePhaseNet m t
    let m₂ := fire fivePhaseNet m₁ (t + 4)
    let m₃ := fire fivePhaseNet m₂ (t + 3)
    let m₄ := fire fivePhaseNet m₃ (t + 2)
    let m₅ := fire fivePhaseNet m₄ (t + 1)
    fivePhaseNet.Enabled m₁ (t + 4) ∧
    fivePhaseNet.Enabled m₂ (t + 3) ∧
    fivePhaseNet.Enabled m₃ (t + 2) ∧
    fivePhaseNet.Enabled m₄ (t + 1) ∧
    m₅ = m := by
  have h0 := hen 0
  have h1 := hen 1
  have h2 := hen 2
  have h3 := hen 3
  have h4 := hen 4
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fivePhaseNet_fire_enables_add_four t
  · intro p
    fin_cases t <;> fin_cases p <;>
      simp only [fire, fivePhaseNet] at h0 h1 h2 h3 h4 ⊢ <;>
      norm_num at h0 h1 h2 h3 h4 ⊢
  · intro p
    fin_cases t <;> fin_cases p <;>
      simp only [fire, fivePhaseNet] at h0 h1 h2 h3 h4 ⊢ <;>
      norm_num at h0 h1 h2 h3 h4 ⊢
  · intro p
    fin_cases t <;> fin_cases p <;>
      simp only [fire, fivePhaseNet] at h0 h1 h2 h3 h4 ⊢ <;>
      norm_num at h0 h1 h2 h3 h4 ⊢
  · funext p
    fin_cases t <;> fin_cases p <;>
      simp only [fire, fivePhaseNet] at h0 h1 h2 h3 h4 ⊢ <;>
      norm_num at h0 h1 h2 h3 h4 ⊢ <;>
      omega

/-- Exact L4 liveness characterization for `fivePhaseNet`: an initial marking is live if and only
if at least one transition is initially enabled. -/
theorem fivePhaseNet_live_iff (m₀ : Marking (Fin 5)) :
    Live fivePhaseNet m₀ ↔ ∃ t : Fin 5, fivePhaseNet.Enabled m₀ t := by
  refine petri_live_iff_of_cyclic_successor fivePhaseNet (fun t => t + 4) ?_ ?_ m₀
  · intro t₁ t₂
    have hfin : ∀ a b : Fin 5, ∃ k : Fin 5, (fun t : Fin 5 => t + 4)^[k.val] a = b := by
      decide
    obtain ⟨k, hk⟩ := hfin t₁ t₂
    exact ⟨k.val, hk⟩
  · intro m t _
    exact fivePhaseNet_fire_enables_add_four t

/-- Every strictly positive marking of `fivePhaseNet` is L4 live. -/
theorem fivePhaseNet_live_of_all_pos (m₀ : Marking (Fin 5)) (hpos : ∀ p : Fin 5, 0 < m₀ p) :
    Live fivePhaseNet m₀ := by
  rw [fivePhaseNet_live_iff]
  refine ⟨0, fun p => ?_⟩
  fin_cases p
  · simpa [fivePhaseNet] using Nat.succ_le_of_lt (hpos 0)
  · simp [fivePhaseNet]
  · simpa [fivePhaseNet] using Nat.succ_le_of_lt (hpos 2)
  · simp [fivePhaseNet]
  · simp [fivePhaseNet]

/-- Every single-token marking of `fivePhaseNet` is deadlocked and not live. -/
theorem fivePhaseNet_deadlock_single_token (p : Fin 5) :
    (¬ ∃ t : Fin 5, fivePhaseNet.Enabled (fun q => if q = p then 1 else 0) t) ∧
    ¬ Live fivePhaseNet (fun q => if q = p then 1 else 0) := by
  have hno : ¬ ∃ t : Fin 5, fivePhaseNet.Enabled (fun q => if q = p then 1 else 0) t := by
    rintro ⟨t, ht⟩
    have ht0 := ht t
    have ht2 := ht (t + 2)
    fin_cases p <;> fin_cases t <;> simp [fivePhaseNet] at ht0 ht2
  exact ⟨hno, fun hlive => hno ((fivePhaseNet_live_iff _).mp hlive)⟩

/-- Every marking supported on two adjacent places `(p, p + 1)` is deadlocked and not live for
every multiplicity `k : ℕ`. -/
theorem fivePhaseNet_deadlock_adjacent (k : ℕ) (p : Fin 5) :
    (¬ ∃ t : Fin 5, fivePhaseNet.Enabled (fun q => if q = p ∨ q = p + 1 then k else 0) t) ∧
    ¬ Live fivePhaseNet (fun q => if q = p ∨ q = p + 1 then k else 0) := by
  have hno : ¬ ∃ t : Fin 5,
      fivePhaseNet.Enabled (fun q => if q = p ∨ q = p + 1 then k else 0) t := by
    rintro ⟨t, ht⟩
    have hpair : (t ≠ p ∧ t ≠ p + 1) ∨ (t + 2 ≠ p ∧ t + 2 ≠ p + 1) := by
      clear ht k
      revert p t
      decide
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := ht t
      simp [fivePhaseNet, h1, h2] at this
    · have := ht (t + 2)
      simp [fivePhaseNet, h1, h2] at this
  exact ⟨hno, fun hlive => hno ((fivePhaseNet_live_iff _).mp hlive)⟩

private lemma unregulatedGenNet_fire_pos (p : Fin 5) (m : Marking (Fin 5)) (n : ℕ)
    (hp : 0 < m p) :
    ∃ m' : Marking (Fin 5),
      Reachable unregulatedGenNet m m' ∧ ∑ q : Fin 5, m' q = ∑ q : Fin 5, m q + n := by
  induction n with
  | zero => exact ⟨m, Reachable.refl m, by simp⟩
  | succ k ih =>
    obtain ⟨mk, hmk, hsum⟩ := ih
    have hpos_step : ∀ {m₁ m₂ : Marking (Fin 5)},
        Reachable unregulatedGenNet m₁ m₂ → 0 < m₁ p → 0 < m₂ p := by
      intro m₁ m₂ hr h0
      induction hr with
      | refl => exact h0
      | step t _ hen ihp =>
        have htp := hen t
        by_cases hpt : p = t
        · subst hpt
          simp only [fire, unregulatedGenNet, ↓reduceIte]
          norm_num at htp ⊢
        · simp only [fire, unregulatedGenNet, hpt, ↓reduceIte]
          omega
    have hmk_pos : 0 < mk p := hpos_step hmk hp
    have hen : unregulatedGenNet.Enabled mk p := by
      intro q
      by_cases hqp : q = p
      · subst hqp
        simp only [unregulatedGenNet, ↓reduceIte]
        exact hmk_pos
      · simp [unregulatedGenNet, hqp]
    refine ⟨fire unregulatedGenNet mk p, Reachable.step p hmk hen, ?_⟩
    have hsum_step :
        ∑ q : Fin 5, fire unregulatedGenNet mk p q = ∑ q : Fin 5, mk q + 1 := by
      fin_cases p <;>
        simp only [fire, unregulatedGenNet, Fin.sum_univ_five] at hmk_pos ⊢ <;>
        norm_num at hmk_pos ⊢ <;>
        omega
    rw [hsum_step, hsum]
    omega

/-- The unregulated generating net is unbounded from any nonempty initial marking. -/
theorem unregulatedGenNet_unbounded (m₀ : Marking (Fin 5)) (hne : ∃ p : Fin 5, 0 < m₀ p)
    (B : ℕ) :
    ∃ m : Marking (Fin 5), Reachable unregulatedGenNet m₀ m ∧ B < ∑ p : Fin 5, m p := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨m, hm, hsum⟩ := unregulatedGenNet_fire_pos p m₀ (B + 1) hp
  exact ⟨m, hm, by omega⟩

/-!
## Layer 3: General Lyapunov/Circulant Theory and 3-Regime Coupled Dynamics on `Fin 5 → ℝ`
-/

/-- **General Discrete Lyapunov Contraction**: any strict contraction `V (T x) ≤ q * V x`
(`0 ≤ q < 1`) with respect to a positive-definite functional `V` vanishing uniquely at `xStar`
forces `xStar` to be the unique fixed point of `T` and yields geometric decay `q^n * V x₀`. -/
theorem lyapunov_unique_fix_and_decay {X : Type*} (T : X → X) (xStar : X)
    (V : X → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero : ∀ x, V x = 0 ↔ x = xStar)
    (hcontract : ∀ x, V (T x) ≤ q * V x) :
    (∀ x, T x = x ↔ x = xStar) ∧
    (∀ x₀ n, V (T^[n] x₀) ≤ q ^ n * V x₀) := by
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · intro hfix
      have hcon := hcontract x
      rw [hfix] at hcon
      have hle0 : V x ≤ 0 := by nlinarith
      exact (hV_zero x).mp (le_antisymm hle0 (hV_nonneg x))
    · rintro rfl
      have hcon := hcontract x
      rw [(hV_zero x).mpr rfl, mul_zero] at hcon
      exact (hV_zero (T x)).mp (le_antisymm hcon (hV_nonneg (T x)))
  · intro x₀ n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc
        V (T (T^[k] x₀)) ≤ q * V (T^[k] x₀) := hcontract _
        _ ≤ q * (q ^ k * V x₀) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * V x₀ := by ring

/-- **Lyapunov vs. `PutGetLens` Structural Incompatibility**: any strict discrete Lyapunov
contraction induces a zero-phase-gap fixed point `(xStar, e)` for the product `PutGetLens` on
`X × E`, so strict contraction can never satisfy `Dynamics.lens_zero_phase_gap_impossible`. -/
theorem lyapunov_incompatible_with_lens_no_fix {X : Type*} (T : X → X) (xStar : X)
    (V : X → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero : ∀ x, V x = 0 ↔ x = xStar)
    (hcontract : ∀ x, V (T x) ≤ q * V x)
    {E : Type*} (e : E) :
    let L : Dynamics.PutGetLens (X × E) X :=
      ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
    ∃ m : X × E, m = L.put m (T (L.get m)) ∧ m.1 = xStar := by
  have hfix : T xStar = xStar :=
    ((lyapunov_unique_fix_and_decay T xStar V q hq0 hq1 hV_nonneg hV_zero hcontract).1
      xStar).mpr rfl
  exact ⟨(xStar, e), Prod.ext hfix.symm rfl, rfl⟩

/-- Uniform affine circulant map on `ZMod n → ℝ` with self-retention `γ`, step-`1` gain `α`,
step-`2` damping `β`, and constant drive `s`. -/
def circulantStep (n : ℕ) [NeZero n] (γ α β s : ℝ) (x : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  γ * x i + α * x (i - 1) - β * x (i - 2) + s

/-- Total mass (sum of components) of a state in `ZMod n → ℝ`. -/
def circulantMass (n : ℕ) [NeZero n] (x : ZMod n → ℝ) : ℝ :=
  ∑ i : ZMod n, x i

/-- Exact one-step mass-balance equation for the general `ZMod n` circulant map. -/
theorem circulant_mass_step (n : ℕ) [NeZero n] (γ α β s : ℝ) (x : ZMod n → ℝ) :
    circulantMass n (circulantStep n γ α β s x) =
      (γ + α - β) * circulantMass n x + (n : ℝ) * s := by
  have h1 : ∑ i : ZMod n, x (i - 1) = ∑ i : ZMod n, x i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) x
  have h2 : ∑ i : ZMod n, x (i - 2) = ∑ i : ZMod n, x i :=
    Equiv.sum_comp (Equiv.subRight (2 : ZMod n)) x
  have hs : ∑ _i : ZMod n, s = (n : ℝ) * s := by
    simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
  dsimp only [circulantMass, circulantStep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, hs]
  ring

/-- **Supercritical Circulant Runaway**: for any `n ≥ 1`, whenever `1 < γ + α - β` and `0 < s`,
the total mass diverges strictly above every real bound `M` from every initial state with
nonnegative total mass. -/
theorem circulant_runaway_of_supercritical (n : ℕ) [NeZero n] (γ α β s : ℝ)
    (hlam : 1 < γ + α - β) (hs : 0 < s) (x₀ : ZMod n → ℝ)
    (hx₀ : 0 ≤ circulantMass n x₀) :
    ∀ M : ℝ, ∃ k : ℕ, M < circulantMass n ((circulantStep n γ α β s)^[k] x₀) := by
  have hns : 0 < (n : ℝ) * s := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hs
  have hlb : ∀ k : ℕ,
      (k : ℝ) * ((n : ℝ) * s) ≤ circulantMass n ((circulantStep n γ α β s)^[k] x₀) := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', circulant_mass_step]
      have hnonneg : 0 ≤ (k : ℝ) * ((n : ℝ) * s) :=
        mul_nonneg (Nat.cast_nonneg k) hns.le
      push_cast
      nlinarith
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ((n : ℝ) * s))
  refine ⟨k, ?_⟩
  have hmul : M < (k : ℝ) * ((n : ℝ) * s) := (div_lt_iff₀ hns).mp hk
  exact lt_of_lt_of_le hmul (hlb k)

/-- **Over-Damped Circulant Positivity Breakdown**: for any `n ≥ 1`, whenever `γ + α - β < 0`,
every initial state with mass strictly above `n * s / (-(γ + α - β))` jumps to strictly negative
total mass in a single step. -/
theorem circulant_negativity_of_overdamped (n : ℕ) [NeZero n] (γ α β s : ℝ)
    (hlam : γ + α - β < 0) (x₀ : ZMod n → ℝ)
    (hx₀ : ((n : ℝ) * s) / (-(γ + α - β)) < circulantMass n x₀) :
    circulantMass n (circulantStep n γ α β s x₀) < 0 := by
  rw [circulant_mass_step]
  have hpos : 0 < -(γ + α - β) := by linarith
  have hmul : (n : ℝ) * s < circulantMass n x₀ * -(γ + α - β) :=
    (div_lt_iff₀ hpos).mp hx₀
  linarith

/-- The uniform affine coupled five-phase map with self-retention `γ`, step-`1` gain `α`,
step-`2` damping `β`, and constant drive `s`. -/
def fiveStep (γ α β s : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  γ * x i + α * x (i - 1) - β * x (i - 2) + s

/-- Total mass (sum of components) of a state in `Fin 5 → ℝ`. -/
def totalMass (x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, x i

/-- Squared Euclidean Lyapunov energy around a reference state `xStar`. -/
def lyapEnergy (xStar x : Fin 5 → ℝ) : ℝ := ∑ i : Fin 5, (x i - xStar i) ^ 2

/-- The uniform positive equilibrium state `x* = (1, 1, 1, 1, 1)`. -/
def eqState : Fin 5 → ℝ := fun _ => 1

/-- Regime 1 (`β = 0`): uncontrolled generating map with `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)`. -/
noncomputable abbrev T_gen : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) 0 (1 / 10)

/-- Regime 2 (`β = 3/2`): over-damped map with `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)`. -/
noncomputable abbrev T_over : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) (3 / 2) (1 / 10)

/-- Regime 3 (`β = 1/5`): balanced map with `(γ₀, α₀, s₀) = (3/5, 1/2, 1/10)`. -/
noncomputable abbrev T_bal : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fiveStep (3 / 5) (1 / 2) (1 / 5) (1 / 10)

private lemma fin5_neg_one : (-1 : Fin 5) = 4 := rfl
private lemma fin5_neg_two : (-2 : Fin 5) = 3 := rfl

private lemma totalMass_fiveStep (γ α β s : ℝ) (x : Fin 5 → ℝ) :
    totalMass (fiveStep γ α β s x) = (γ + α - β) * totalMass x + 5 * s := by
  simp only [totalMass, fiveStep, Fin.sum_univ_five]
  norm_num
  simp only [fin5_neg_one, fin5_neg_two]
  ring

/-- **Regime 1 (Uncontrolled Runaway, `β = 0`)**: with identical drive `(3/5, 1/2, 1/10)`,
`totalMass (T_gen x) = (11/10) * totalMass x + 1/2`, and from every initial state with
`0 ≤ totalMass x₀` the total mass diverges strictly above every real bound `M`. -/
theorem fiveStep_uncontrolled_runaway :
    (∀ x : Fin 5 → ℝ, totalMass (T_gen x) = (11 / 10) * totalMass x + 1 / 2) ∧
    (∀ x₀ : Fin 5 → ℝ, 0 ≤ totalMass x₀ →
      ∀ M : ℝ, ∃ n : ℕ, M < totalMass (T_gen^[n] x₀)) := by
  have hrec : ∀ x : Fin 5 → ℝ, totalMass (T_gen x) = (11 / 10) * totalMass x + 1 / 2 := by
    intro x
    rw [totalMass_fiveStep]
    ring
  refine ⟨hrec, ?_⟩
  intro x₀ hx₀ M
  have hlb : ∀ n : ℕ, (n : ℝ) / 2 ≤ totalMass (T_gen^[n] x₀) := by
    intro n
    induction n with
    | zero =>
      simpa using hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', hrec]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  exact ⟨n, by linarith [hlb n]⟩

/-- **Regime 2 (Over-Damped Positivity Breakdown, `β = 3/2`)**: with identical drive
`(3/5, 1/2, 1/10)`, `totalMass (T_over x) = -(2/5) * totalMass x + 1/2`. Every initial state with
`5/4 < totalMass x₀` jumps in one step to strictly negative total mass (and thus has a strictly
negative component); at `eqState`, every component equals `-3/10 < 0`. -/
theorem fiveStep_overdamped_negativity :
    (∀ x : Fin 5 → ℝ, totalMass (T_over x) = -(2 / 5) * totalMass x + 1 / 2) ∧
    (∀ x₀ : Fin 5 → ℝ, 5 / 4 < totalMass x₀ →
      totalMass (T_over x₀) < 0 ∧ ∃ i : Fin 5, T_over x₀ i < 0) ∧
    (∀ i : Fin 5, T_over eqState i = -(3 / 10) ∧ T_over eqState i < 0) := by
  have hrec : ∀ x : Fin 5 → ℝ, totalMass (T_over x) = -(2 / 5) * totalMass x + 1 / 2 := by
    intro x
    rw [totalMass_fiveStep]
    ring
  refine ⟨hrec, ?_, ?_⟩
  · intro x₀ hx₀
    have hneg : totalMass (T_over x₀) < 0 := by
      rw [hrec]
      linarith
    refine ⟨hneg, ?_⟩
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ totalMass (T_over x₀) :=
      Finset.sum_nonneg (fun i _ => hall i)
    linarith
  · intro i
    have heq : T_over eqState i = -(3 / 10) := by
      simp only [T_over, fiveStep, eqState]
      norm_num
    exact ⟨heq, by linarith⟩

/-- **Regime 3 (Exact SOS Lyapunov Contraction, `β = 1/5`)**: `T_bal` satisfies the exact
sum-of-squares dissipation identity and contracts `lyapEnergy eqState` by factor `99/100` in a
single step. -/
theorem fiveStep_lyapunov_contraction (x : Fin 5 → ℝ) :
    lyapEnergy eqState (T_bal x) ≤ (99 / 100) * lyapEnergy eqState x := by
  let y : Fin 5 → ℝ := fun i => x i - 1
  have hsos :
      (99 / 100) * lyapEnergy eqState x - lyapEnergy eqState (T_bal x) =
        (1 / 10) * ∑ i : Fin 5, (y i - y (i - 1) + y (i - 2)) ^ 2 +
        (1 / 50) * ∑ i : Fin 5, (y i + y (i - 2)) ^ 2 := by
    simp only [lyapEnergy, T_bal, fiveStep, eqState, y, Fin.sum_univ_five]
    norm_num
    simp only [fin5_neg_one, fin5_neg_two]
    ring
  have h1 : 0 ≤ ∑ i : Fin 5, (y i - y (i - 1) + y (i - 2)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin 5, (y i + y (i - 2)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- **Genuine `ℓ¹`-Expansion Witness vs. `ℓ²`-Lyapunov Contraction**: although `T_bal` globally
contracts `ℓ²` Lyapunov energy at rate `99/100 < 1` (`fiveStep_lyapunov_contraction`), it strictly
expands `ℓ¹` distance from `eqState` by factor `13/10 > 1` on the localized perturbation
`x := fun i => eqState i + if i = 0 then 1 else 0` (realizing the coefficient sum
`|3/5| + |1/2| + |-1/5| = 13/10`). -/
theorem fiveStep_beats_l1_triangle_bound :
    let x : Fin 5 → ℝ := fun i => eqState i + if i = 0 then 1 else 0
    |(3 / 5 : ℝ)| + |(1 / 2 : ℝ)| + |-(1 / 5 : ℝ)| = 13 / 10 ∧
    (∑ i : Fin 5, |x i - eqState i|) = 1 ∧
    (∑ i : Fin 5, |T_bal x i - eqState i|) = (13 / 10) * (∑ i : Fin 5, |x i - eqState i|) ∧
    (∑ i : Fin 5, |x i - eqState i|) < (∑ i : Fin 5, |T_bal x i - eqState i|) := by
  dsimp only
  have h1 : (∑ i : Fin 5, |(eqState i + if i = 0 then (1 : ℝ) else 0) - eqState i|) = 1 := by
    rw [Fin.sum_univ_five]
    norm_num [eqState]
  have h2 : (∑ i : Fin 5,
      |T_bal (fun j => eqState j + if j = 0 then 1 else 0) i - eqState i|) = 13 / 10 := by
    rw [Fin.sum_univ_five]
    norm_num [T_bal, fiveStep, eqState]
  refine ⟨by norm_num, h1, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num

private lemma lyapEnergy_nonneg (x : Fin 5 → ℝ) : 0 ≤ lyapEnergy eqState x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma lyapEnergy_eq_zero_iff (x : Fin 5 → ℝ) :
    lyapEnergy eqState x = 0 ↔ x = eqState := by
  constructor
  · intro hzero
    funext i
    have hterm : (x i - eqState i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - eqState j))).mp hzero i
        (Finset.mem_univ i)
    have hsub : x i - eqState i = 0 := sq_eq_zero_iff.mp hterm
    linarith
  · rintro rfl
    simp [lyapEnergy]

/-- **Regime 3 (Unique Strictly Positive Fixed Point)**: `eqState = fun _ => 1` is the unique
fixed point of `T_bal` on `Fin 5 → ℝ`. -/
theorem fiveStep_balanced_unique_fix (x : Fin 5 → ℝ) :
    T_bal x = x ↔ x = eqState :=
  (lyapunov_unique_fix_and_decay T_bal eqState (lyapEnergy eqState) (99 / 100)
    (by norm_num) (by norm_num) lyapEnergy_nonneg lyapEnergy_eq_zero_iff
    fiveStep_lyapunov_contraction).1 x

/-- **Regime 3 (Global Exponential Convergence)**: from every initial state `x₀ : Fin 5 → ℝ`,
`lyapEnergy eqState (T_bal^[n] x₀)` decays exponentially at rate `(99/100)^n`, and `T_bal^[n] x₀`
converges to `eqState` in the product topology. -/
theorem fiveStep_global_exponential_convergence (x₀ : Fin 5 → ℝ) :
    (∀ n : ℕ, lyapEnergy eqState (T_bal^[n] x₀) ≤ (99 / 100) ^ n * lyapEnergy eqState x₀) ∧
    Filter.Tendsto (fun n => T_bal^[n] x₀) Filter.atTop (nhds eqState) := by
  have hpow : ∀ n : ℕ,
      lyapEnergy eqState (T_bal^[n] x₀) ≤ (99 / 100) ^ n * lyapEnergy eqState x₀ :=
    (lyapunov_unique_fix_and_decay T_bal eqState (lyapEnergy eqState) (99 / 100)
      (by norm_num) (by norm_num) lyapEnergy_nonneg lyapEnergy_eq_zero_iff
      fiveStep_lyapunov_contraction).2 x₀
  refine ⟨hpow, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun n : ℕ => (99 / 100 : ℝ) ^ n * lyapEnergy eqState x₀)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (by norm_num : (99 / 100 : ℝ) < 1)
    simpa using h0.mul_const (lyapEnergy eqState x₀)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hbound : (99 / 100 : ℝ) ^ n * lyapEnergy eqState x₀ < ε ^ 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) n)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))] at hd
    exact hd
  have hsq : ((T_bal^[n] x₀) i - eqState i) ^ 2 < ε ^ 2 := by
    calc
      ((T_bal^[n] x₀) i - eqState i) ^ 2
          ≤ lyapEnergy eqState (T_bal^[n] x₀) := by
        dsimp only [lyapEnergy]
        exact Finset.single_le_sum (f := fun j => ((T_bal^[n] x₀) j - eqState j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ (99 / 100) ^ n * lyapEnergy eqState x₀ := hpow n
      _ < ε ^ 2 := hbound
  rw [Real.dist_eq]
  have habs_sq : |(T_bal^[n] x₀) i - eqState i| ^ 2 < ε ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg ((T_bal^[n] x₀) i - eqState i)]

/-!
## Layer 4: Dissipative vs. Conservative Dynamical Trichotomy & `PutGetLens` Bridge
-/

/-- Coupled pair of five-phase state vectors. -/
abbrev CoupledPhasePair : Type := (Fin 5 → ℝ) × (Fin 5 → ℝ)

/-- Conservative dual-cycle shift pairing `genNext` and `ctrlNext` (as pullbacks `i - 1` and
`i - 2`) across the two components. -/
def coupledAct (p : CoupledPhasePair) : CoupledPhasePair :=
  (fun i => p.2 (i - 1), fun i => p.1 (i - 2))

/-- Total quadratic energy of a coupled five-phase pair. -/
def pairEnergy (p : CoupledPhasePair) : ℝ :=
  (∑ i : Fin 5, p.1 i ^ 2) + ∑ i : Fin 5, p.2 i ^ 2

/-- Subtype of coupled five-phase pairs that are not jointly constant across all 10 entries. -/
abbrev NonUniformCoupledPair : Type :=
  {p : CoupledPhasePair // ¬ ∃ c : ℝ, p.1 = (fun _ => c) ∧ p.2 = (fun _ => c)}

/-- Restriction of `coupledAct` to the invariant subtype `NonUniformCoupledPair`. -/
def coupledActSub (p : NonUniformCoupledPair) : NonUniformCoupledPair :=
  ⟨coupledAct p.val, by
    rintro ⟨c, h1, h2⟩
    apply p.property
    refine ⟨c, ?_, ?_⟩
    · funext i
      have := congrFun h2 (i + 2)
      simpa [coupledAct] using this
    · funext i
      have := congrFun h1 (i + 1)
      simpa [coupledAct] using this⟩

/-- `coupledActSub` is strictly fixed-point-free on `NonUniformCoupledPair` (since `gcd(3, 5) = 1`
forces any fixed point to be jointly constant). -/
theorem coupledAct_no_fix (p : NonUniformCoupledPair) : coupledActSub p ≠ p := by
  intro heq
  have hact : coupledAct p.val = p.val := congrArg Subtype.val heq
  have h1 : ∀ i : Fin 5, p.val.2 (i - 1) = p.val.1 i := fun i => congrFun (congrArg Prod.fst hact) i
  have h2 : ∀ i : Fin 5, p.val.1 (i - 2) = p.val.2 i := fun i => congrFun (congrArg Prod.snd hact) i
  have hstep : ∀ i : Fin 5, p.val.1 (i + 2) = p.val.1 i := by
    intro i
    have ha := h1 (i + 5)
    have hb := h2 (i + 4)
    have hidx1 : i + 5 - 1 = i + 4 := by fin_cases i <;> decide
    have hidx2 : i + 4 - 2 = i + 2 := by fin_cases i <;> decide
    have hidx3 : i + 5 = i := by fin_cases i <;> decide
    rw [hidx1, hidx3] at ha
    rw [hidx2] at hb
    exact hb.trans ha
  have hx0 : ∀ i : Fin 5, p.val.1 i = p.val.1 0 := by
    have s2 : p.val.1 2 = p.val.1 0 := by simpa using hstep 0
    have s4 : p.val.1 4 = p.val.1 0 := (hstep 2).trans s2
    have s1 : p.val.1 1 = p.val.1 0 := (by simpa using hstep 4 : p.val.1 1 = p.val.1 4).trans s4
    have s3 : p.val.1 3 = p.val.1 0 := (by simpa using hstep 1 : p.val.1 3 = p.val.1 1).trans s1
    intro i
    fin_cases i
    · rfl
    · exact s1
    · exact s2
    · exact s3
    · exact s4
  apply p.property
  refine ⟨p.val.1 0, funext hx0, funext fun i => ?_⟩
  rw [← h2 i, hx0 (i - 2)]

/-- `coupledAct` strictly conserves `pairEnergy` along every orbit. -/
theorem coupledAct_energy_conserved (p : CoupledPhasePair) (n : ℕ) :
    pairEnergy (coupledAct^[n] p) = pairEnergy p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ q : CoupledPhasePair, pairEnergy (coupledAct q) = pairEnergy q := by
      intro q
      simp only [pairEnergy, coupledAct, Fin.sum_univ_five]
      norm_num
      simp only [fin5_neg_one, fin5_neg_two]
      ring
    exact (hstep _).trans ih

/-- Every coupled five-phase pair returns identically to itself after `10` steps of `coupledAct`. -/
theorem coupledAct_period_ten_universal (p : CoupledPhasePair) : coupledAct^[10] p = p := by
  rcases p with ⟨x, y⟩
  have h2 : ∀ a b : Fin 5 → ℝ,
      coupledAct (coupledAct (a, b)) = (fun i => a (i + 2), fun i => b (i + 2)) := by
    intro a b
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      fin_cases i <;> rfl
  change coupledAct (coupledAct (coupledAct (coupledAct (coupledAct (coupledAct
    (coupledAct (coupledAct (coupledAct (coupledAct (x, y)))))))))) = (x, y)
  simp only [h2]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> rfl

/-- The explicit non-uniform witness `w = (e₀, 0)` has exact minimal period `10` under
`coupledAct`. -/
theorem coupledAct_exact_minimal_period_ten :
    let w : CoupledPhasePair := (fun i => if i = 0 then 1 else 0, fun _ => 0)
    coupledAct^[10] w = w ∧
    (∀ k : ℕ, 0 < k → k < 10 → coupledAct^[k] w ≠ w) ∧
    (¬ ∃ c : ℝ, w.1 = (fun _ => c) ∧ w.2 = (fun _ => c)) := by
  dsimp only
  let w : CoupledPhasePair := (fun i => if i = 0 then 1 else 0, fun _ => 0)
  refine ⟨coupledAct_period_ten_universal w, ?_, ?_⟩
  · intro k hk0 hk10 heq
    have h0 : (coupledAct^[k] w).1 0 = 1 := by
      have := congrFun (congrArg Prod.fst heq) 0
      simpa [w] using this
    interval_cases k <;>
      simp only [w, coupledAct, Function.iterate_succ_apply', Function.iterate_zero_apply] at h0
    all_goals norm_num at h0
    all_goals exact absurd h0 (by decide)
  · rintro ⟨c, h1, h2⟩
    have c0 : c = 0 := by simpa [w] using (congrFun h2 0).symm
    have c1 : c = 1 := by simpa [w] using (congrFun h1 0).symm
    linarith

/-- **Dissipative vs. Conservative Dynamical Trichotomy**: for any distinct anchor atoms
`uA ≠ uM` in `A : Type u` and any environment `e : E` in `E : Type v`, the three dynamical poles
separate cleanly across `Dynamics.PutGetLens`:
1. **Dissipative pole (`T_bal`)**: admits a zero-phase-gap lens fixed point `(eqState, e)` and
   contracts `lyapEnergy eqState` exponentially at rate `(99/100)^n`.
2. **Conservative bounded pole (`coupledActSub`)**: admits no zero-phase-gap lens fixed point,
   strictly conserves `pairEnergy`, satisfies universal period `10` (every minimal period divides
   `10`), and has an explicit witness `w` of exact minimal period `10`.
3. **Aperiodic (non-repeating) `M3` hyperset pole (`Dynamics.finDepthStep`)**: admits no
   zero-phase-gap lens fixed point and has no finite cycles (`Dynamics.halfBeatOrbit_no_cycle`,
   strict pairwise distinctness across all `k < n`). -/
theorem fivePhase_dissipative_conservative_lens_trichotomy
    {A : Type u} {uA uM : A} (hne : uA ≠ uM) {E : Type v} (e : E) :
    ((let L : Dynamics.PutGetLens ((Fin 5 → ℝ) × E) (Fin 5 → ℝ) :=
        ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
      ∃ m : (Fin 5 → ℝ) × E, m = L.put m (T_bal (L.get m)) ∧ m.1 = eqState) ∧
      (∀ x₀ : Fin 5 → ℝ, ∀ n : ℕ,
        lyapEnergy eqState (T_bal^[n] x₀) ≤ (99 / 100) ^ n * lyapEnergy eqState x₀)) ∧
    ((let L : Dynamics.PutGetLens (NonUniformCoupledPair × E) NonUniformCoupledPair :=
        ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩
      ¬ ∃ m : NonUniformCoupledPair × E, m = L.put m (coupledActSub (L.get m))) ∧
      (∀ p : CoupledPhasePair, ∀ n : ℕ, pairEnergy (coupledAct^[n] p) = pairEnergy p) ∧
      (∀ p : CoupledPhasePair, coupledAct^[10] p = p) ∧
      (∃ w : NonUniformCoupledPair, ∀ k : ℕ, 0 < k → k < 10 → coupledActSub^[k] w ≠ w)) ∧
    ((¬ ∃ m : Dynamics.FinDepthState uA uM × E,
        m = (Dynamics.prodLens E).put m (Dynamics.finDepthStep ((Dynamics.prodLens E).get m))) ∧
      ∀ k n : ℕ, k < n →
        Dynamics.halfBeatOrbit (Dynamics.prodLens E).toRawLens Dynamics.finDepthStep
          (Dynamics.initFinDepthState hne, e) n ≠
        Dynamics.halfBeatOrbit (Dynamics.prodLens E).toRawLens Dynamics.finDepthStep
          (Dynamics.initFinDepthState hne, e) k) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, coupledAct_energy_conserved, coupledAct_period_ten_universal, ?_⟩,
    Dynamics.halfBeatOrbit_no_cycle hne E e⟩
  · exact lyapunov_incompatible_with_lens_no_fix T_bal eqState (lyapEnergy eqState) (99 / 100)
      (by norm_num) (by norm_num) lyapEnergy_nonneg lyapEnergy_eq_zero_iff
      fiveStep_lyapunov_contraction e
  · intro x₀ n
    exact (fiveStep_global_exponential_convergence x₀).1 n
  · exact Dynamics.lens_zero_phase_gap_impossible
      ⟨⟨Prod.fst, fun m a => (a, m.2)⟩, fun _ _ => rfl⟩ coupledActSub coupledAct_no_fix
  · obtain ⟨_, hmin, hnu⟩ := coupledAct_exact_minimal_period_ten
    let w : NonUniformCoupledPair := ⟨(fun i => if i = 0 then 1 else 0, fun _ => 0), hnu⟩
    refine ⟨w, fun k hk0 hk10 heq => ?_⟩
    have hval : ∀ m : ℕ, (coupledActSub^[m] w).val = coupledAct^[m] w.val := by
      intro m
      induction m with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg coupledAct ih
    exact hmin k hk0 hk10 ((hval k).symm.trans (congrArg Subtype.val heq))

end Extensions

end Indra
