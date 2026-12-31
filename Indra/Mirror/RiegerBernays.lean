/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Mirror.ZFCMinusModel
public import Indra.Hyperset.ZFAU
public import Indra.Mirror.CollapseDichotomy
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Three-Universe Separation Triad: Foundation, AFA, and Rieger–Bernays

This module instantiates the uniform `Indra.Mirror.ZFCMinusModel` interface on three distinct
models of Aczel's `ZFC⁻ = ZFC \ {Foundation}`, proving pairwise semantic separation of
Foundation, AFA, and neither:

1. **Standard Well-Founded Universe `(ZFSet.{u}, (· ∈ ·))`**: satisfies `ZFC⁻`, satisfies
   `Foundation`, and has **zero** Quine atoms.
2. **Aczel Hyperset Universe `(Hyperset.{u} PEmpty, Hyperset.Mem)`**: satisfies `ZFC⁻`, satisfies
   `AFA`, refutes `Foundation`, and has a **unique** Quine atom (`Ω = {Ω}`).
3. **Rieger–Bernays Permutation Model `(ZFSet.{u}, rbMem)`**: built via the involution `π`
   swapping `S α := V_{ω + 1 + α}` with `{S α}`, satisfies `ZFC⁻`, refutes `Foundation`, refutes
   `AFA`, and contains a **proper class** of pairwise distinct Quine atoms (`S α`).

This establishes semantic separation between `ZFC⁻ + Foundation`, `ZFC⁻ + AFA`, and
`ZFC⁻ + ¬Foundation + ¬AFA` with a proper class of Quine atoms. It does not assert that the
Rieger–Bernays model satisfies Boffa's full superuniversality axiom (BAFA).
-/

@[expose] public section

namespace Indra

universe u

namespace Mirror

/-! ### Model 1: Standard Well-Founded Universe `(ZFSet.{u}, (· ∈ ·))` -/

/-- `(ZFSet.{u}, (· ∈ ·))` is a model of Aczel's `ZFC⁻`. -/
theorem zfSet_zfcMinus : ZFCMinusModel ZFSet.{u} (· ∈ ·) :=
  ZFCMinusModel.mkOfZF
    (fun _ _ => ZFSet.ext)
    ⟨∅, ZFSet.notMem_empty⟩
    (fun a b => ⟨{a, b}, fun _ => ZFSet.mem_pair⟩)
    (fun x => ⟨ZFSet.sUnion x, fun _ => ZFSet.mem_sUnion⟩)
    (fun x P => ⟨x.sep P, fun _ => ZFSet.mem_sep⟩)
    (fun x => ⟨x.powerset, fun _ => ZFSet.mem_powerset⟩)
    (fun x f => ⟨ZFSet.range fun w : x => f w.val, fun z => by
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨⟨w, hw⟩, h⟩ => ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩⟩⟩)
    ⟨ZFSet.omega,
      ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩,
      fun x hx => ⟨insert x x,
        fun _ => by rw [ZFSet.mem_insert_iff, or_comm],
        ZFSet.omega_succ hx⟩⟩

/-- `(ZFSet.{u}, (· ∈ ·))` satisfies the Axiom of Foundation. -/
theorem zfSet_foundation : SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) := by
  intro x ⟨y₀, hy₀⟩
  have hne : x ≠ ∅ := fun h => ZFSet.notMem_empty y₀ (h ▸ hy₀)
  rcases ZFSet.regularity x hne with ⟨y, hyx, hdisj⟩
  refine ⟨y, hyx, fun z hzy hzx => ?_⟩
  have hmem : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [hdisj] at hmem
  exact ZFSet.notMem_empty z hmem

/-- `(ZFSet.{u}, (· ∈ ·))` contains no Quine atoms. -/
theorem zfSet_no_quineAtom : ¬ ∃ q : ZFSet.{u}, IsQuineAtom (· ∈ ·) q := by
  rintro ⟨q, hq⟩
  exact ZFSet.mem_irrefl q ((hq q).mpr rfl)

/-! ### Model 2: Aczel Hyperset Universe `(Hyperset.{u} PEmpty, Hyperset.Mem)` -/

private theorem isSet_of_pempty (x : Hyperset.{u} PEmpty.{u + 1}) : Hyperset.IsSet x := by
  rcases Hyperset.isSet_or_exists_atom x with hset | ⟨a, _⟩
  · exact hset
  · exact a.elim

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` is a model of Aczel's `ZFC⁻`. -/
theorem hyperset_zfcMinus :
    ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem :=
  ZFCMinusModel.mkOfZF
    (fun x y h => Hyperset.ext_set (isSet_of_pempty x) (isSet_of_pempty y) h)
    ⟨Hyperset.empty, Hyperset.not_mem_empty⟩
    (fun a b => ⟨Hyperset.pair a b, fun z => Hyperset.mem_pair_iff z a b⟩)
    (fun x => ⟨Hyperset.sUnion x, fun z => Hyperset.mem_sUnion_iff z x⟩)
    (fun x P => ⟨Hyperset.sep x P, fun z => Hyperset.mem_sep_iff z x P⟩)
    (fun x => ⟨Hyperset.powerset x, fun y => by
      rw [Hyperset.mem_powerset_iff]
      exact ⟨fun h => h.2, fun h => ⟨isSet_of_pempty y, h⟩⟩⟩)
    (fun x f => ⟨Hyperset.repl x f, fun z => Hyperset.mem_repl_iff z x f⟩)
    ⟨Hyperset.omega,
      ⟨Hyperset.empty, Hyperset.not_mem_empty, Hyperset.omega_inductive.1⟩,
      fun x hx => ⟨Hyperset.insert x x,
        fun z => by rw [Hyperset.mem_insert_iff, or_comm],
        Hyperset.omega_inductive.2 x hx⟩⟩

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` satisfies Aczel's Anti-Foundation Axiom (AFA),
including on empty graphs `IsEmpty V`. -/
theorem hyperset_afa :
    SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := by
  intro V R
  rcases Hyperset.afa_pure_unique_decoration (A := PEmpty.{u + 1}) V R with ⟨d, ⟨_, hd⟩, huniq⟩
  exact ⟨d, hd, fun d' hd' => huniq d' ⟨fun v => isSet_of_pempty (d' v), hd'⟩⟩

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` refutes the Axiom of Foundation. -/
theorem hyperset_not_foundation :
    ¬ SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) := by
  intro hfound
  let q : Hyperset.{u} PEmpty.{u + 1} := Hyperset.quineAtom
  let x : Hyperset.{u} PEmpty.{u + 1} := Hyperset.singleton q
  have hqx : Hyperset.Mem q x := (Hyperset.mem_singleton_iff q q).mpr rfl
  rcases hfound x ⟨q, hqx⟩ with ⟨y, hyx, hmin⟩
  have hyq : y = q := (Hyperset.mem_singleton_iff y q).mp hyx
  subst hyq
  exact hmin q ((Hyperset.mem_quineAtom_iff q).mpr rfl) hqx

/-- `(Hyperset.{u} PEmpty, Hyperset.Mem)` has a unique Quine atom. -/
theorem hyperset_unique_quineAtom :
    ∃! q : Hyperset.{u} PEmpty.{u + 1}, IsQuineAtom Hyperset.Mem q := by
  refine ⟨Hyperset.quineAtom, Hyperset.mem_quineAtom_iff, fun q hq => ?_⟩
  rcases hyperset_afa PUnit.{u + 1} (fun _ _ => True) with ⟨d, _, huniq⟩
  have hd₁ : (fun _ : PUnit.{u + 1} => q) = d := huniq (fun _ => q) fun _ z => by
    constructor
    · intro hz; exact ⟨PUnit.unit, trivial, (hq z).mp hz⟩
    · rintro ⟨_, _, hz⟩; exact (hq z).mpr hz
  have hd₂ : (fun _ : PUnit.{u + 1} => Hyperset.quineAtom) = d :=
    huniq (fun _ => Hyperset.quineAtom) fun _ z => by
      constructor
      · intro hz; exact ⟨PUnit.unit, trivial, (Hyperset.mem_quineAtom_iff z).mp hz⟩
      · rintro ⟨_, _, hz⟩; exact (Hyperset.mem_quineAtom_iff z).mpr hz
  exact congrFun (hd₁.trans hd₂.symm) PUnit.unit

/-! ### Model 3: Rieger–Bernays Permutation Model `(ZFSet.{u}, rbMem)` -/

/-- The Rieger–Bernays target family `S α := V_{ω + 1 + α}`, avoiding ordinal multiplication. -/
noncomputable def S (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann (Ordinal.omega0 + 1 + α)

/-- `S` is injective. -/
theorem S_injective : Function.Injective (S.{u}) := by
  intro α β h
  exact add_left_cancel (ZFSet.vonNeumann_injective h)

/-- Rank of `S α`. -/
theorem rank_S (α : Ordinal.{u}) : (S α).rank = Ordinal.omega0 + 1 + α :=
  ZFSet.rank_vonNeumann _

/-- Every `S α` has rank strictly greater than `ω`. -/
theorem rank_S_gt_omega (α : Ordinal.{u}) : Ordinal.omega0 < (S α).rank := by
  rw [rank_S]
  calc
    Ordinal.omega0 < Ordinal.omega0 + 1 := Order.lt_succ Ordinal.omega0
    _ ≤ Ordinal.omega0 + 1 + α := le_self_add

/-- No `S α` is a singleton `{S β}`, since `V_0` and `V_1` are two distinct elements of `S α`. -/
theorem S_ne_singleton (α β : Ordinal.{u}) : S α ≠ {S β} := by
  intro h
  have h0_lt : (0 : Ordinal.{u}) < Ordinal.omega0 + 1 + α :=
    lt_of_le_of_lt zero_le (by
      rw [← rank_S α]
      exact rank_S_gt_omega α)
  have h1_lt : (1 : Ordinal.{u}) < Ordinal.omega0 + 1 + α := by
    have h1_lt_w : (1 : Ordinal.{u}) < Ordinal.omega0 := by simp
    exact lt_trans h1_lt_w (by rw [← rank_S α]; exact rank_S_gt_omega α)
  have hv0 : ZFSet.vonNeumann 0 ∈ ({S β} : ZFSet.{u}) :=
    h ▸ ZFSet.vonNeumann_mem_of_lt h0_lt
  have hv1 : ZFSet.vonNeumann 1 ∈ ({S β} : ZFSet.{u}) :=
    h ▸ ZFSet.vonNeumann_mem_of_lt h1_lt
  have heq : ZFSet.vonNeumann (0 : Ordinal.{u}) = ZFSet.vonNeumann 1 :=
    (ZFSet.mem_singleton.mp hv0).trans (ZFSet.mem_singleton.mp hv1).symm
  exact zero_ne_one (ZFSet.vonNeumann_injective heq)

open Classical in
/-- The Rieger–Bernays involution swapping each `S α` with `{S α}` and fixing all other sets. -/
noncomputable def pi (x : ZFSet.{u}) : ZFSet.{u} :=
  if ∃ α : Ordinal.{u}, x = S α then {x}
  else if ∃ α : Ordinal.{u}, x = {S α} then ZFSet.sUnion x
  else x

/-- `pi` maps `S α` to `{S α}`. -/
theorem pi_S (α : Ordinal.{u}) : pi (S α) = {S α} := by
  classical
  unfold pi
  exact ite_eq_left ⟨α, rfl⟩

/-- `pi` maps `{S α}` back to `S α`. -/
theorem pi_singleton_S (α : Ordinal.{u}) : pi {S α} = S α := by
  classical
  unfold pi
  have hne : ¬ ∃ β : Ordinal.{u}, ({S α} : ZFSet.{u}) = S β := by
    rintro ⟨β, h⟩
    exact S_ne_singleton β α h.symm
  rw [ite_eq_right hne, ite_eq_left ⟨α, rfl⟩, ZFSet.sUnion_singleton]

/-- `pi` fixes every set outside the swapped pairs `{S α, {S α}}`. -/
theorem pi_of_not {x : ZFSet.{u}}
    (h₁ : ¬ ∃ α : Ordinal.{u}, x = S α)
    (h₂ : ¬ ∃ α : Ordinal.{u}, x = {S α}) : pi x = x := by
  classical
  unfold pi
  rw [ite_eq_right h₁, ite_eq_right h₂]

/-- `pi` is an involution (`pi (pi x) = x`). -/
theorem pi_involutive : Function.Involutive (pi.{u}) := by
  intro x
  by_cases h₁ : ∃ α : Ordinal.{u}, x = S α
  · rcases h₁ with ⟨α, rfl⟩
    rw [pi_S, pi_singleton_S]
  · by_cases h₂ : ∃ α : Ordinal.{u}, x = {S α}
    · rcases h₂ with ⟨α, rfl⟩
      rw [pi_singleton_S, pi_S]
    · rw [pi_of_not h₁ h₂, pi_of_not h₁ h₂]

/-- `pi` is injective. -/
theorem pi_injective : Function.Injective (pi.{u}) :=
  pi_involutive.injective

/-- `pi` fixes every set of rank `≤ ω`. -/
theorem pi_eq_self_of_rank_le_omega {x : ZFSet.{u}} (hx : x.rank ≤ Ordinal.omega0) :
    pi x = x := by
  refine pi_of_not ?_ ?_
  · rintro ⟨α, rfl⟩
    exact not_lt_of_ge hx (rank_S_gt_omega α)
  · rintro ⟨α, rfl⟩
    rw [ZFSet.rank_singleton] at hx
    have hgt : Ordinal.omega0 < Order.succ (S α).rank :=
      lt_trans (rank_S_gt_omega α) (Order.lt_succ _)
    exact not_lt_of_ge hx hgt

/-- The twisted membership relation `rbMem x y := x ∈ pi y` of the Rieger–Bernays model. -/
def rbMem (x y : ZFSet.{u}) : Prop := x ∈ pi y

private theorem rank_pset_ofNat (n : ℕ) : (PSet.ofNat.{u} n).rank = (n : Ordinal.{u}) := by
  induction n with
  | zero =>
    simp [PSet.ofNat]
  | succ n ih =>
    rw [PSet.ofNat, PSet.rank_insert, ih]
    have hle : (n : Ordinal.{u}) ≤ Order.succ (n : Ordinal.{u}) := Order.le_succ _
    rw [max_eq_left hle, Order.succ_eq_add_one]
    simp

private theorem rank_lt_omega_of_mem_omega {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega.{u}) :
    x.rank < Ordinal.omega0 := by
  refine Quotient.inductionOn x (fun p hp => ?_) hx
  rcases hp with ⟨⟨n⟩, heq⟩
  have hmk : ZFSet.mk p = ZFSet.mk (PSet.ofNat n) := ZFSet.sound heq
  change (ZFSet.mk p).rank < Ordinal.omega0
  rw [hmk, ZFSet.rank_mk, rank_pset_ofNat]
  exact Ordinal.natCast_lt_omega0 n

private theorem rank_omega_le : ZFSet.omega.{u}.rank ≤ Ordinal.omega0 :=
  ZFSet.rank_le_iff.mpr fun _ hx => rank_lt_omega_of_mem_omega hx

/-- The Rieger–Bernays model `(ZFSet.{u}, rbMem)` satisfies all nine axioms of Aczel's `ZFC⁻`. -/
theorem rbMem_zfcMinus : ZFCMinusModel ZFSet.{u} (rbMem.{u}) :=
  ZFCMinusModel.mkOfZF
    (fun x y h => pi_injective (ZFSet.ext h))
    ⟨∅, fun z => by
      change z ∉ pi ∅
      rw [pi_eq_self_of_rank_le_omega (by rw [ZFSet.rank_empty]; exact zero_le)]
      exact ZFSet.notMem_empty z⟩
    (fun a b => ⟨pi {a, b}, fun z => by
      change z ∈ pi (pi {a, b}) ↔ z = a ∨ z = b
      rw [pi_involutive, ZFSet.mem_pair]⟩)
    (fun x => ⟨pi (ZFSet.sUnion (ZFSet.range fun y : pi x => pi y.val)), fun z => by
      change z ∈ pi (pi (ZFSet.sUnion (ZFSet.range fun y : pi x => pi y.val))) ↔ _
      rw [pi_involutive, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨w, hw, hzw⟩
        rcases ZFSet.mem_range.mp hw with ⟨⟨y, hy⟩, rfl⟩
        exact ⟨y, hy, hzw⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨pi y, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩, hzy⟩⟩)
    (fun x P => ⟨pi ((pi x).sep P), fun z => by
      change z ∈ pi (pi ((pi x).sep P)) ↔ _
      rw [pi_involutive, ZFSet.mem_sep]
      rfl⟩)
    (fun x => ⟨pi (ZFSet.range fun w : (pi x).powerset => pi w.val), fun y => by
      change y ∈ pi (pi (ZFSet.range fun w : (pi x).powerset => pi w.val)) ↔ _
      rw [pi_involutive, ZFSet.mem_range]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩ z hz
        change z ∈ pi (pi w) at hz
        rw [pi_involutive] at hz
        exact ZFSet.mem_powerset.mp hw hz
      · intro hsub
        refine ⟨⟨pi y, ZFSet.mem_powerset.mpr fun z hz => hsub z hz⟩, pi_involutive y⟩⟩)
    (fun x f => ⟨pi (ZFSet.range fun w : pi x => f w.val), fun z => by
      change z ∈ pi (pi (ZFSet.range fun w : pi x => f w.val)) ↔ _
      rw [pi_involutive, ZFSet.mem_range]
      exact ⟨fun ⟨⟨w, hw⟩, h⟩ => ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩⟩⟩)
    ⟨ZFSet.omega,
      ⟨∅,
        fun z => by
          change z ∉ pi ∅
          rw [pi_eq_self_of_rank_le_omega (by rw [ZFSet.rank_empty]; exact zero_le)]
          exact ZFSet.notMem_empty z,
        by
          change ∅ ∈ pi ZFSet.omega
          rw [pi_eq_self_of_rank_le_omega rank_omega_le]
          exact ZFSet.omega_zero⟩,
      fun x hx => by
        change x ∈ pi ZFSet.omega at hx
        rw [pi_eq_self_of_rank_le_omega rank_omega_le] at hx
        have hxr : x.rank < Ordinal.omega0 := rank_lt_omega_of_mem_omega hx
        have hs_mem : insert x x ∈ ZFSet.omega.{u} := ZFSet.omega_succ hx
        have hsr : (insert x x).rank < Ordinal.omega0 := rank_lt_omega_of_mem_omega hs_mem
        refine ⟨insert x x, fun z => ?_, ?_⟩
        · change z ∈ pi (insert x x) ↔ z ∈ pi x ∨ z = x
          rw [pi_eq_self_of_rank_le_omega hsr.le,
              pi_eq_self_of_rank_le_omega hxr.le,
              ZFSet.mem_insert_iff, or_comm]
        · change insert x x ∈ pi ZFSet.omega
          rw [pi_eq_self_of_rank_le_omega rank_omega_le]
          exact hs_mem⟩

/-- Every `S α` is a Quine atom in `(ZFSet.{u}, rbMem)`. -/
theorem rbMem_quineAtom_S (α : Ordinal.{u}) : IsQuineAtom (rbMem.{u}) (S α) := by
  intro z
  change z ∈ pi (S α) ↔ z = S α
  rw [pi_S, ZFSet.mem_singleton]

/-- `(ZFSet.{u}, rbMem)` has a proper class of Quine atoms (unbounded in every set `u`). -/
theorem rbMem_properClass_quineAtoms : HasProperClassOfQuineAtoms (rbMem.{u}) := by
  intro u
  refine ⟨S (pi u).rank, rbMem_quineAtom_S _, ?_⟩
  intro hmem
  have hlt : (S (pi u).rank).rank < (pi u).rank := ZFSet.rank_lt_of_mem hmem
  have hge : (pi u).rank ≤ (S (pi u).rank).rank := by
    rw [rank_S]
    exact le_add_self
  exact not_lt_of_ge hge hlt

/-- `(ZFSet.{u}, rbMem)` refutes the Axiom of Foundation. -/
theorem rbMem_not_foundation : ¬ SatisfiesFoundation (rbMem.{u}) := by
  intro hfound
  have hself : rbMem (S (0 : Ordinal.{u})) (S 0) := (rbMem_quineAtom_S 0 (S 0)).mpr rfl
  rcases hfound (S 0) ⟨S 0, hself⟩ with ⟨y, hy, hmin⟩
  have heq : y = S 0 := (rbMem_quineAtom_S 0 y).mp hy
  subst heq
  exact hmin (S 0) hself hself

/-- `(ZFSet.{u}, rbMem)` refutes Aczel's Anti-Foundation Axiom (AFA), witnessed by the two
distinct Quine atoms `S 0 ≠ S 1`. -/
theorem rbMem_not_afa : ¬ SatisfiesAFA (rbMem.{u}) := by
  have hne : S (0 : Ordinal.{u}) ≠ S 1 := fun h => zero_ne_one (S_injective h)
  exact not_satisfiesAFA_of_two_quineAtoms (rbMem_quineAtom_S 0) (rbMem_quineAtom_S 1) hne

/-! ### Master Separation Triad Theorem -/

/-- **Three-Universe Separation Triad**: over the uniform `ZFCMinusModel` interface,
1. `(ZFSet.{u}, (· ∈ ·))` models `ZFC⁻ + Foundation` with no Quine atoms;
2. `(Hyperset.{u} PEmpty, Hyperset.Mem)` models `ZFC⁻ + AFA + ¬Foundation` with a unique Quine
   atom;
3. `(ZFSet.{u}, rbMem)` models `ZFC⁻ + ¬Foundation + ¬AFA` with a proper class of Quine atoms. -/
theorem foundation_afa_nonafa_triad :
    (ZFCMinusModel ZFSet.{u} (· ∈ ·) ∧
      SatisfiesFoundation (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) ∧
      ¬ ∃ q : ZFSet.{u}, IsQuineAtom (· ∈ ·) q) ∧
    (ZFCMinusModel (Hyperset.{u} PEmpty.{u + 1}) Hyperset.Mem ∧
      SatisfiesAFA (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ¬ SatisfiesFoundation (Hyperset.Mem : Hyperset.{u} PEmpty.{u + 1} → _ → Prop) ∧
      ∃! q : Hyperset.{u} PEmpty.{u + 1}, IsQuineAtom Hyperset.Mem q) ∧
    (ZFCMinusModel ZFSet.{u} (rbMem.{u}) ∧
      ¬ SatisfiesFoundation (rbMem.{u}) ∧
      ¬ SatisfiesAFA (rbMem.{u}) ∧
      HasProperClassOfQuineAtoms (rbMem.{u})) :=
  ⟨⟨zfSet_zfcMinus, zfSet_foundation, zfSet_no_quineAtom⟩,
   ⟨hyperset_zfcMinus, hyperset_afa, hyperset_not_foundation, hyperset_unique_quineAtom⟩,
   ⟨rbMem_zfcMinus, rbMem_not_foundation, rbMem_not_afa, rbMem_properClass_quineAtoms⟩⟩

end Mirror

end Indra
