/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.WFEmbed
public import Indra.Expansion.Fumigation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Chain

/-!
# Feedback Arc Set Severing and Well-Foundedness Characterization

This module formalizes Theorem 3C of Project INDRA (`M3`):

1. **Feedback Arc Sets & Closed Walks (`IsFeedbackArcSet`, `IsClosedWalk`)**: proves
   `isFeedbackArcSet_iff_hits_cycles`, identifying feedback arc sets with edge sets meeting every
   nonempty closed walk.
2. **Root-Local Severing (`root_sever_isWF_iff`)**: for any finite `MarkedGraph`, the root
   decoration after severing `F` is well-founded if and only if no `MemStep`-cycle is reachable
   from the root.
3. **Global Severing (`global_sever_isWF_iff`, `global_sever_pure_lands_in_zfSet`)**: for any
   finite `MarkedGraph`, every vertex decoration after severing `F` is well-founded if and only
   if `F` is a feedback arc set of `g.MemStep`. For pure graphs (`∀ v, g.label v = none`), every
   vertex therefore lands in `Hyperset.PureWFPart.{u} A` (isomorphic to `ZFSet.{u}` via
   `Hyperset.pureWFPartEquivZFSet`).
4. **Exact Global Entanglement of the 2-Atom Spiral (`spiralGraph`)**:
   - `spiralGraph_decorates_indraSpiral`: every stage node decorates to `Expansion.indraSpiral`.
   - `spiralGraph_minFAS_lower`: any cut `F` with `F.card ≤ n` leaves some vertex non-well-founded.
   - `spiralGraph_minFAS_upper`: `canonicalBackEdges n` has cardinality `n + 1` and makes every
     vertex well-founded (landing in `Hyperset.WFPart.{u} A`).
   - `spiralGraph_root_two_edge_contrast`: for `n ≥ 1`, cutting only 2 root-incident edges makes
     the root decoration well-founded while leaving `spiralAgent ⟨0, _⟩` non-well-founded.
-/

@[expose] public section

namespace Indra

namespace Dynamics

universe u

variable {A : Type u}

/-! ## 1. Feedback Arc Sets and Closed Walks -/

/-- An edge set `F` is a feedback arc set for a directed relation `R` if removing `F` eliminates
all directed cycles (no vertex can reach itself in one or more remaining `R`-steps). -/
def IsFeedbackArcSet {V : Type*} (R : V → V → Prop) (F : Set (V × V)) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun x y => R x y ∧ (x, y) ∉ F) v v

/-- The list of consecutive directed edges traversed by a vertex sequence. -/
def walkEdges {V : Type*} : List V → List (V × V)
  | a :: b :: rest => (a, b) :: walkEdges (b :: rest)
  | _ => []

/-- A nonempty closed `R`-walk of edge length at least 1 (at least 2 vertices, identical start and
end vertex, and consecutive vertices related by `R`). -/
def IsClosedWalk {V : Type*} (R : V → V → Prop) (w : List V) : Prop :=
  ∃ v, 2 ≤ w.length ∧ w.head? = some v ∧ w.getLast? = some v ∧ w.IsChain R

private theorem transGen_of_isChain {V : Type*} {R : V → V → Prop} {F : Set (V × V)} :
    ∀ (w : List V) (a b : V),
      2 ≤ w.length →
      w.head? = some a →
      w.getLast? = some b →
      w.IsChain R →
      (∀ e ∈ walkEdges w, e ∉ F) →
      Relation.TransGen (fun x y => R x y ∧ (x, y) ∉ F) a b
  | [], _, _, hlen, _, _, _, _ => by simp at hlen
  | [_], _, _, hlen, _, _, _, _ => by simp at hlen
  | x :: y :: rest, a, b, _, hhead, hlast, hchain, hno => by
    have hax : x = a := Option.some.inj hhead
    subst hax
    rcases List.isChain_cons_cons.mp hchain with ⟨hxy, htail⟩
    have hnf : (x, y) ∉ F := hno (x, y) (by simp [walkEdges])
    have hno_rest : ∀ e ∈ walkEdges (y :: rest), e ∉ F :=
      fun e he => hno e (by simp [walkEdges, he])
    cases rest with
    | nil =>
      have hyb : y = b := Option.some.inj hlast
      subst hyb
      exact Relation.TransGen.single ⟨hxy, hnf⟩
    | cons z zs =>
      have hlen' : 2 ≤ (y :: z :: zs).length := by simp
      have hlast' : (y :: z :: zs).getLast? = some b := by simpa using hlast
      exact Relation.TransGen.head ⟨hxy, hnf⟩
        (transGen_of_isChain (y :: z :: zs) y b hlen' rfl hlast' htail hno_rest)

private theorem exists_isChain_of_transGen {V : Type*} {R : V → V → Prop} {F : Set (V × V)}
    {a b : V} (h : Relation.TransGen (fun x y => R x y ∧ (x, y) ∉ F) a b) :
    ∃ w : List V,
      2 ≤ w.length ∧
      w.head? = some a ∧
      w.getLast? = some b ∧
      w.IsChain R ∧
      ∀ e ∈ walkEdges w, e ∉ F := by
  induction h using Relation.TransGen.head_induction_on with
  | @single x hstep =>
    refine ⟨[x, b], by simp, rfl, rfl, ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨hstep.1, List.isChain_singleton b⟩
    · intro e he
      simp only [walkEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      exact he ▸ hstep.2
  | @head x y hstep _ ih =>
    rcases ih with ⟨w, hlen, hhead, hlast, hchain, hno⟩
    cases w with
    | nil => simp at hlen
    | cons y' rest =>
      have hyy : y' = y := Option.some.inj hhead
      subst hyy
      refine ⟨x :: y' :: rest, by simp, rfl, ?_, ?_, ?_⟩
      · simpa using hlast
      · exact List.isChain_cons_cons.mpr ⟨hstep.1, hchain⟩
      · intro e he
        simp only [walkEdges, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hstep.2
        · exact hno e he'

/-- A set of edges `F` is a feedback arc set for `R` if and only if it hits at least one edge of
every nonempty closed `R`-walk. -/
theorem isFeedbackArcSet_iff_hits_cycles {V : Type*} (R : V → V → Prop) (F : Set (V × V)) :
    IsFeedbackArcSet R F ↔ ∀ w, IsClosedWalk R w → ∃ e ∈ walkEdges w, e ∈ F := by
  constructor
  · intro hfas w ⟨v, hlen, hhead, hlast, hchain⟩
    exact Classical.byContradiction fun hnone =>
      hfas v (transGen_of_isChain w v v hlen hhead hlast hchain
        (fun e he hmem => hnone ⟨e, he, hmem⟩))
  · intro hhit v ht
    rcases exists_isChain_of_transGen ht with ⟨w, hlen, hhead, hlast, hchain, hno⟩
    rcases hhit w ⟨v, hlen, hhead, hlast, hchain⟩ with ⟨e, he, hf⟩
    exact hno e he hf

/-! ## 2. Theorem 3C-1 & 3C-2: Root-Local and Global Severing Characterizations -/

private theorem acc_flip_memStep_imp_isWF {g : MarkedGraph.{u} A} {v : g.Node}
    (h : Acc (flip g.MemStep) v) : Hyperset.IsWF (Hyperset.mk (g.shift v)) := by
  induction h with
  | intro v _ ih =>
    refine Acc.intro _ fun z hz => ?_
    rcases Hyperset.mem_mk_iff.mp hz with ⟨w, hw, rfl⟩
    exact ih w hw

private theorem isWF_shift_of_reachable {g : MarkedGraph.{u} A} {v : g.Node}
    (hwf : Hyperset.IsWF (Hyperset.mk g)) (hreach : g.Reachable v) :
    Hyperset.IsWF (Hyperset.mk (g.shift v)) := by
  induction hreach with
  | refl => exact hwf
  | tail _ hstep ih => exact ih.inv (Hyperset.mem_of_memStep hstep)

private theorem transGen_memStep_to_mem {g : MarkedGraph.{u} A} {v w : g.Node}
    (h : Relation.TransGen g.MemStep v w) :
    Relation.TransGen Hyperset.Mem (Hyperset.mk (g.shift w)) (Hyperset.mk (g.shift v)) := by
  induction h with
  | single hstep => exact Relation.TransGen.single (Hyperset.mem_of_memStep hstep)
  | tail _ hstep ih =>
    exact Relation.TransGen.head (Hyperset.mem_of_memStep hstep) ih

private theorem not_acc_of_transGen_self {α : Type*} {r : α → α → Prop} {x : α}
    (h : Relation.TransGen r x x) : ¬ Acc r x := by
  intro hacc
  have htg : Acc (Relation.TransGen r) x := hacc.transGen
  have aux : ∀ y, Acc (Relation.TransGen r) y → y ≠ x := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hyx
      subst hyx
      exact ih y h rfl
  exact aux x htg rfl

private theorem transGen_of_path {V : Type*} {R : V → V → Prop} {p : ℕ → V}
    (hstep : ∀ k, R (p k) (p (k + 1))) {i : ℕ} :
    ∀ d : ℕ, Relation.TransGen R (p i) (p (i + d + 1))
  | 0 => Relation.TransGen.single (hstep i)
  | d + 1 => Relation.TransGen.tail (transGen_of_path hstep d) (hstep (i + d + 1))

private theorem reflTransGen_of_path {V : Type*} {R : V → V → Prop} {p : ℕ → V}
    (hstep : ∀ k, R (p k) (p (k + 1))) :
    ∀ i : ℕ, Relation.ReflTransGen R (p 0) (p i)
  | 0 => Relation.ReflTransGen.refl
  | i + 1 => Relation.ReflTransGen.tail (reflTransGen_of_path hstep i) (hstep i)

/-- **Theorem 3C-1 (Root-Local Severing Characterization)**: for a finite `MarkedGraph`, the root
decoration of `g.sever F` is well-founded if and only if no `MemStep`-cycle is reachable from the
root of `g.sever F`. -/
theorem root_sever_isWF_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node)) :
    Hyperset.IsWF (Hyperset.mk (g.sever F)) ↔
      ¬ ∃ v, (g.sever F).Reachable v ∧ Relation.TransGen (g.sever F).MemStep v v := by
  constructor
  · rintro hwf ⟨v, hreach, hcyc⟩
    have hv_wf : Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) :=
      isWF_shift_of_reachable hwf hreach
    exact not_acc_of_transGen_self (transGen_memStep_to_mem hcyc) hv_wf
  · intro hno_cyc
    have hacc : Acc (flip (g.sever F).MemStep) (g.sever F).root :=
      Classical.byContradiction fun hnot => by
        have hnext : ∀ v : g.Node, ¬ Acc (flip (g.sever F).MemStep) v →
            ∃ w : g.Node, (g.sever F).MemStep v w ∧ ¬ Acc (flip (g.sever F).MemStep) w :=
          fun v hv => Classical.byContradiction fun hall =>
            hv (Acc.intro v fun w hw =>
              Classical.byContradiction fun hnw => hall ⟨w, hw, hnw⟩)
        let seq : ℕ → {v : g.Node // ¬ Acc (flip (g.sever F).MemStep) v} :=
          Nat.rec ⟨(g.sever F).root, hnot⟩ fun _ cur =>
            ⟨Classical.choose (hnext cur.val cur.property),
             (Classical.choose_spec (hnext cur.val cur.property)).2⟩
        let p : ℕ → g.Node := fun k => (seq k).val
        have hstep : ∀ k, (g.sever F).MemStep (p k) (p (k + 1)) :=
          fun k => (Classical.choose_spec (hnext (seq k).val (seq k).property)).1
        obtain ⟨i, j, hij, hpij⟩ := Finite.exists_ne_map_eq_of_infinite p
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · refine hno_cyc ⟨p i, reflTransGen_of_path hstep i, ?_⟩
          have hd : i + (j - i - 1) + 1 = j := by omega
          have htg := transGen_of_path hstep (i := i) (j - i - 1)
          rw [hd, ← hpij] at htg
          exact htg
        · refine hno_cyc ⟨p j, reflTransGen_of_path hstep j, ?_⟩
          have hd : j + (i - j - 1) + 1 = i := by omega
          have htg := transGen_of_path hstep (i := j) (i - j - 1)
          rw [hd, hpij] at htg
          exact htg
    exact acc_flip_memStep_imp_isWF hacc

private theorem transGen_mono {V : Type*} {r s : V → V → Prop}
    (hrs : ∀ x y, r x y → s x y) {a b : V} (h : Relation.TransGen r a b) :
    Relation.TransGen s a b := by
  induction h with
  | single hxy => exact Relation.TransGen.single (hrs _ _ hxy)
  | tail _ hxy ih => exact Relation.TransGen.tail ih (hrs _ _ hxy)

/-- **Theorem 3C-2 (Global Feedback Arc Set Severing Characterization)**: for a finite
`MarkedGraph`, every vertex decoration of `g.sever F` is well-founded if and only if `F` is a
feedback arc set for `g.MemStep`. -/
theorem global_sever_isWF_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node)) :
    (∀ v : g.Node, Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v))) ↔
      IsFeedbackArcSet g.MemStep F := by
  have hiff : ∀ v : g.Node,
      Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) ↔
        ¬ ∃ w, ((g.sever F).shift v).Reachable w ∧
          Relation.TransGen (g.sever F).MemStep w w := by
    intro v
    have : Finite (g.shift v).Node := by
      change Finite g.Node
      infer_instance
    exact root_sever_isWF_iff (g.shift v) F
  constructor
  · intro hall w hcyc
    have hno := (hiff w).mp (hall w)
    have hcyc' : Relation.TransGen (g.sever F).MemStep w w :=
      transGen_mono (fun _ _ hxy => (MarkedGraph.sever_memStep_iff g F _ _).mpr hxy) hcyc
    exact hno ⟨w, Relation.ReflTransGen.refl, hcyc'⟩
  · intro hfas v
    refine (hiff v).mpr ?_
    rintro ⟨w, _, hcyc⟩
    exact hfas w
      (transGen_mono (fun _ _ hxy => (MarkedGraph.sever_memStep_iff g F _ _).mp hxy) hcyc)

private theorem isPure_of_all_none {g : MarkedGraph.{u} A}
    (hpure : ∀ v : g.Node, g.label v = none) (v : g.Node) :
    Hyperset.IsPure (Hyperset.mk (g.shift v)) := by
  intro y hy
  have hreach : ∃ w : g.Node, y = Hyperset.mk (g.shift w) := by
    induction hy with
    | refl => exact ⟨v, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, rfl⟩
      rcases Hyperset.mem_mk_iff.mp hstep with ⟨w', _, rfl⟩
      exact ⟨w', rfl⟩
  rcases hreach with ⟨w, rfl⟩
  exact hpure w

/-- **Pure-Graph Corollary**: if a finite `MarkedGraph` has no urelement labels and `F` is a
feedback arc set for `g.MemStep`, then every vertex decoration of `g.sever F` is both well-founded
and pure, hence lies in `Hyperset.PureWFPart.{u} A` (isomorphic to `ZFSet.{u}` via
`Hyperset.pureWFPartEquivZFSet`). -/
theorem global_sever_pure_lands_in_zfSet (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node))
    (hpure : ∀ v : g.Node, g.label v = none)
    (hfas : IsFeedbackArcSet g.MemStep F) (v : g.Node) :
    Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) ∧
      Hyperset.IsPure (Hyperset.mk ((g.sever F).shift v)) :=
  ⟨(global_sever_isWF_iff g F).mpr hfas v, isPure_of_all_none (g := g.sever F) hpure v⟩

/-- Exact iff characterization for pure finite graphs: every vertex decoration of `g.sever F`
lands in `Hyperset.PureWFPart.{u} A` (isomorphic to `ZFSet.{u}`) if and only if `F` is a
feedback arc set for `g.MemStep`. -/
theorem global_sever_pure_lands_in_zfSet_iff (g : MarkedGraph.{u} A) [Finite g.Node]
    (F : Set (g.Node × g.Node))
    (hpure : ∀ v : g.Node, g.label v = none) :
    (∀ v : g.Node,
      Hyperset.IsWF (Hyperset.mk ((g.sever F).shift v)) ∧
        Hyperset.IsPure (Hyperset.mk ((g.sever F).shift v))) ↔
      IsFeedbackArcSet g.MemStep F := by
  constructor
  · intro hall
    exact (global_sever_isWF_iff g F).mp (fun v => (hall v).1)
  · intro hfas v
    exact global_sever_pure_lands_in_zfSet g F hpure hfas v

/-! ## 3. Theorem 3C-3: Exact Global Entanglement of the 2-Atom Spiral -/

/-- Finite vertex type for the `n`-stage 2-atom spiral graph:
- `Sum.inl false`: atom `uA`,
- `Sum.inl true`: atom `uM`,
- `Sum.inr (false, k)`: agent set node `A_k`,
- `Sum.inr (true, k)`: macro set node `M_k`. -/
abbrev SpiralNode (n : ℕ) : Type u :=
  ULift.{u} (Bool ⊕ (Bool × Fin (n + 1)))

/-- Vertex for atom `uA` in `spiralGraph`. -/
def spiralAtomA {n : ℕ} : SpiralNode.{u} n := ⟨Sum.inl false⟩

/-- Vertex for atom `uM` in `spiralGraph`. -/
def spiralAtomM {n : ℕ} : SpiralNode.{u} n := ⟨Sum.inl true⟩

/-- Vertex for agent set node `A_k` in `spiralGraph`. -/
def spiralAgent {n : ℕ} (k : Fin (n + 1)) : SpiralNode.{u} n := ⟨Sum.inr (false, k)⟩

/-- Vertex for macro set node `M_k` in `spiralGraph`. -/
def spiralMacro {n : ℕ} (k : Fin (n + 1)) : SpiralNode.{u} n := ⟨Sum.inr (true, k)⟩

/-- Directed membership edges of the `n`-stage 2-atom spiral graph. -/
def spiralEdge {n : ℕ} : SpiralNode.{u} n → SpiralNode.{u} n → Prop
  | ⟨.inr (false, _)⟩, ⟨.inl false⟩ => True
  | ⟨.inr (false, k)⟩, ⟨.inr (true, k')⟩ => k = k'
  | ⟨.inr (false, k)⟩, ⟨.inr (false, k')⟩ => k'.val + 1 = k.val
  | ⟨.inr (true, _)⟩, ⟨.inl true⟩ => True
  | ⟨.inr (true, k)⟩, ⟨.inr (false, k')⟩ => k = k'
  | ⟨.inr (true, k)⟩, ⟨.inr (true, k')⟩ => k'.val + 1 = k.val
  | _, _ => False

/-- Optional urelement labels of the `n`-stage 2-atom spiral graph. -/
def spiralLabel (uA uM : A) {n : ℕ} : SpiralNode.{u} n → Option A
  | ⟨.inl false⟩ => some uA
  | ⟨.inl true⟩ => some uM
  | ⟨.inr _⟩ => none

/-- The explicit finite `MarkedGraph` realizing stages `0..n` of `Expansion.indraSpiral uA uM`. -/
def spiralGraph (uA uM : A) (n : ℕ) : MarkedGraph.{u} A where
  Node := SpiralNode.{u} n
  edge := spiralEdge
  label := spiralLabel uA uM
  root := spiralAgent ⟨n, Nat.lt_succ_self n⟩

private theorem spiralNode_mem_agent_iff (uA uM : A) (n : ℕ) (k : Fin (n + 1))
    (z : Hyperset.{u} A) :
    Hyperset.Mem z (Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent k))) ↔
      z = Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro k)) ∨
      z = Hyperset.atom uA ∨
      ∃ k' : Fin (n + 1), k'.val + 1 = k.val ∧
        z = Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent k')) := by
  rw [Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | inl b =>
      cases b with
      | false =>
        exact Or.inr (Or.inl (Hyperset.mk_eq_atom_iff.mpr rfl))
      | true =>
        exact he.elim
    | inr p =>
      rcases p with ⟨b, k'⟩
      cases b with
      | false =>
        exact Or.inr (Or.inr ⟨k', he, rfl⟩)
      | true =>
        change k = k' at he
        subst he
        exact Or.inl rfl
  · rintro (rfl | rfl | ⟨k', hk', rfl⟩)
    · exact ⟨spiralMacro k, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨spiralAtomA, ⟨rfl, trivial⟩, (Hyperset.mk_eq_atom_iff.mpr rfl).symm⟩
    · exact ⟨spiralAgent k', ⟨rfl, hk'⟩, rfl⟩

private theorem spiralNode_mem_macro_iff (uA uM : A) (n : ℕ) (k : Fin (n + 1))
    (z : Hyperset.{u} A) :
    Hyperset.Mem z (Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro k))) ↔
      z = Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent k)) ∨
      z = Hyperset.atom uM ∨
      ∃ k' : Fin (n + 1), k'.val + 1 = k.val ∧
        z = Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro k')) := by
  rw [Hyperset.mem_mk_iff]
  constructor
  · rintro ⟨⟨w⟩, ⟨_, he⟩, rfl⟩
    cases w with
    | inl b =>
      cases b with
      | false =>
        exact he.elim
      | true =>
        exact Or.inr (Or.inl (Hyperset.mk_eq_atom_iff.mpr rfl))
    | inr p =>
      rcases p with ⟨b, k'⟩
      cases b with
      | false =>
        change k = k' at he
        subst he
        exact Or.inl rfl
      | true =>
        exact Or.inr (Or.inr ⟨k', he, rfl⟩)
  · rintro (rfl | rfl | ⟨k', hk', rfl⟩)
    · exact ⟨spiralAgent k, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨spiralAtomM, ⟨rfl, trivial⟩, (Hyperset.mk_eq_atom_iff.mpr rfl).symm⟩
    · exact ⟨spiralMacro k', ⟨rfl, hk'⟩, rfl⟩

private def spiralSysParam (uA uM : A)
    (prev : Option (Hyperset.{u} A × Hyperset.{u} A))
    (i : ULift.{u} Bool) (p : ULift.{u} (Option Unit)) : Hyperset.{u} A :=
  match i.down, p.down, prev with
  | false, none, _ => Hyperset.atom uA
  | true, none, _ => Hyperset.atom uM
  | false, some (), none => Hyperset.atom uA
  | true, some (), none => Hyperset.atom uM
  | false, some (), some (prevA, _) => prevA
  | true, some (), some (_, prevM) => prevM

private theorem spiralPair_eq_step (uA uM : A)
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
      param := spiralSysParam uA uM prev }
  let s₁ : ULift.{u} Bool → Hyperset.{u} A :=
    fun i => if i.down then mS else aS
  let sp := Expansion.indraSpiralStep uA uM prev
  let s₂ : ULift.{u} Bool → Hyperset.{u} A :=
    fun i => if i.down then sp.2 else sp.1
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
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, spiralSysParam]; rw [hprev]⟩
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
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, spiralSysParam]; rw [hprev]⟩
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
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, spiralSysParam]; rw [hprev]⟩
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
        · exact Or.inr ⟨⟨some ()⟩, by dsimp [sys, spiralSysParam]; rw [hprev]⟩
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

/-- Every stage `k ≤ n` of `spiralGraph uA uM n` uniquely decorates to
`Expansion.indraSpiral uA uM k.val`. -/
theorem spiralGraph_decorates_indraSpiral (uA uM : A) (n : ℕ) (k : Fin (n + 1)) :
    Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent k)) =
      (Expansion.indraSpiral uA uM k.val).1 ∧
    Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro k)) =
      (Expansion.indraSpiral uA uM k.val).2 := by
  have aux : ∀ m (hm : m < n + 1),
      (Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent ⟨m, hm⟩)),
       Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro ⟨m, hm⟩))) =
      Expansion.indraSpiral uA uM m := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine spiralPair_eq_step uA uM _ _ none rfl rfl ?_ ?_
      · intro z
        rw [spiralNode_mem_agent_iff]
        simp
      · intro z
        rw [spiralNode_mem_macro_iff]
        simp
    | succ m ih =>
      intro hm
      have hm' : m < n + 1 := by omega
      have hprev := ih hm'
      have h1 : Hyperset.mk ((spiralGraph uA uM n).shift (spiralAgent ⟨m, hm'⟩)) =
          (Expansion.indraSpiral uA uM m).1 := congrArg Prod.fst hprev
      have h2 : Hyperset.mk ((spiralGraph uA uM n).shift (spiralMacro ⟨m, hm'⟩)) =
          (Expansion.indraSpiral uA uM m).2 := congrArg Prod.snd hprev
      refine spiralPair_eq_step uA uM _ _ (some (Expansion.indraSpiral uA uM m)) rfl rfl ?_ ?_
      · intro z
        rw [spiralNode_mem_agent_iff]
        constructor
        · rintro (h | h | ⟨k', hk', h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hk'_eq : k' = ⟨m, hm'⟩ := Fin.ext (by dsimp at hk' ⊢; omega)
            subst hk'_eq
            exact Or.inr (Or.inr ⟨_, rfl, h.trans h1⟩)
        · rintro (h | h | ⟨p, hp, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · cases hp
            exact Or.inr (Or.inr ⟨⟨m, hm'⟩, rfl, h.trans h1.symm⟩)
      · intro z
        rw [spiralNode_mem_macro_iff]
        constructor
        · rintro (h | h | ⟨k', hk', h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have hk'_eq : k' = ⟨m, hm'⟩ := Fin.ext (by dsimp at hk' ⊢; omega)
            subst hk'_eq
            exact Or.inr (Or.inr ⟨_, rfl, h.trans h2⟩)
        · rintro (h | h | ⟨p, hp, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · cases hp
            exact Or.inr (Or.inr ⟨⟨m, hm'⟩, rfl, h.trans h2.symm⟩)
  have h := aux k.val k.isLt
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Lower Bound (`minFAS ≥ n + 1`)**: any edge cut `F` of cardinality at most `n` misses at
least one of the `n + 1` pairwise edge-disjoint 2-cycles `(A_k, M_k), (M_k, A_k)`, leaving some
vertex decoration non-well-founded. -/
theorem spiralGraph_minFAS_lower (uA uM : A) (n : ℕ)
    (F : Finset (SpiralNode.{u} n × SpiralNode.{u} n)) (hcard : F.card ≤ n) :
    ∃ v : SpiralNode.{u} n,
      ¬ Hyperset.IsWF
        (Hyperset.mk
          (((spiralGraph uA uM n).sever (F : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift
            v)) := by
  have hex : ∃ k : Fin (n + 1),
      (spiralAgent k, spiralMacro k) ∉ F ∧ (spiralMacro k, spiralAgent k) ∉ F := by
    classical
    refine Classical.byContradiction fun hall => ?_
    let pick : Fin (n + 1) → SpiralNode.{u} n × SpiralNode.{u} n := fun k =>
      if (spiralAgent k, spiralMacro k) ∈ F then (spiralAgent k, spiralMacro k)
      else (spiralMacro k, spiralAgent k)
    have hmem : ∀ k : Fin (n + 1), pick k ∈ F := by
      intro k
      dsimp only [pick]
      split_ifs with h
      · exact h
      · exact Classical.byContradiction fun h' => hall ⟨k, h, h'⟩
    have hinj : Function.Injective pick := by
      intro k₁ k₂ heq
      dsimp only [pick] at heq
      split_ifs at heq
      · have h := congrArg Prod.fst heq
        exact (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h))).2
      · have h := congrArg Prod.fst heq
        cases Sum.inr.inj (ULift.up.inj h)
      · have h := congrArg Prod.fst heq
        cases Sum.inr.inj (ULift.up.inj h)
      · have h := congrArg Prod.fst heq
        exact (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h))).2
    have hsub : (Finset.univ.image pick) ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact hmem k
    have hle : n + 1 ≤ F.card := by
      calc
        n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := (Fintype.card_fin (n + 1)).symm
        _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ F.card := Finset.card_le_card hsub
    omega
  rcases hex with ⟨k, hAM, hMA⟩
  let g' := (spiralGraph uA uM n).sever (F : Set (SpiralNode.{u} n × SpiralNode.{u} n))
  have hstepAM : g'.MemStep (spiralAgent k) (spiralMacro k) :=
    (MarkedGraph.sever_memStep_iff (spiralGraph uA uM n) _ _ _).mpr
      ⟨⟨rfl, rfl⟩, fun h => hAM (Finset.mem_coe.mp h)⟩
  have hstepMA : g'.MemStep (spiralMacro k) (spiralAgent k) :=
    (MarkedGraph.sever_memStep_iff (spiralGraph uA uM n) _ _ _).mpr
      ⟨⟨rfl, rfl⟩, fun h => hMA (Finset.mem_coe.mp h)⟩
  exact ⟨spiralAgent k, Hyperset.not_isWF_of_two_cycle
    (Hyperset.mem_of_memStep hstepMA) (Hyperset.mem_of_memStep hstepAM)⟩

/-- Canonical feedback arc set of size `n + 1` for `spiralGraph`: the back-edges
`{(M_k, A_k) | k : Fin (n + 1)}`. -/
def canonicalBackEdges (n : ℕ) : Finset (SpiralNode.{u} n × SpiralNode.{u} n) :=
  Finset.univ.image fun k : Fin (n + 1) => (spiralMacro k, spiralAgent k)

theorem canonicalBackEdges_card (n : ℕ) :
    (canonicalBackEdges.{u} n).card = n + 1 := by
  have hinj : Function.Injective
      (fun k : Fin (n + 1) => (spiralMacro.{u} k, spiralAgent.{u} k)) := by
    intro k₁ k₂ heq
    have h := congrArg Prod.fst heq
    exact (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h))).2
  rw [canonicalBackEdges, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Strict ranking function witnessing acyclicity after removing `canonicalBackEdges n`. -/
def spiralRank {n : ℕ} : SpiralNode.{u} n → ℕ
  | ⟨.inl _⟩ => 0
  | ⟨.inr (true, k)⟩ => 2 * k.val + 1
  | ⟨.inr (false, k)⟩ => 2 * k.val + 2

/-- **Upper Bound (`minFAS ≤ n + 1`)**: removing the `n + 1` edges in `canonicalBackEdges n`
strictly decreases `spiralRank` along every remaining `MemStep`, so every vertex decoration is
well-founded (lands in `Hyperset.WFPart.{u} A`). -/
theorem spiralGraph_minFAS_upper (uA uM : A) (n : ℕ) (v : SpiralNode.{u} n) :
    Hyperset.IsWF
      (Hyperset.mk
        (((spiralGraph uA uM n).sever
          (canonicalBackEdges.{u} n : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift v)) := by
  have hsub : Subrelation
      (flip ((spiralGraph uA uM n).sever
        (canonicalBackEdges.{u} n : Set (SpiralNode.{u} n × SpiralNode.{u} n))).MemStep)
      (InvImage (· < ·) spiralRank) := by
    intro w x h
    rcases (MarkedGraph.sever_memStep_iff (spiralGraph uA uM n)
      (canonicalBackEdges.{u} n : Set (SpiralNode.{u} n × SpiralNode.{u} n)) x w).mp h with
      ⟨⟨hl, he⟩, hnf⟩
    cases x with
    | up xu =>
      cases xu with
      | inl xb =>
        cases xb <;> cases hl
      | inr xp =>
        rcases xp with ⟨xb, xk⟩
        cases xb with
        | false =>
          cases w with
          | up wu =>
            cases wu with
            | inl wb =>
              cases wb with
              | false =>
                change 0 < 2 * xk.val + 2
                omega
              | true => exact he.elim
            | inr wp =>
              rcases wp with ⟨wb, wk⟩
              cases wb with
              | false =>
                change wk.val + 1 = xk.val at he
                change 2 * wk.val + 2 < 2 * xk.val + 2
                omega
              | true =>
                change xk = wk at he
                subst he
                change 2 * xk.val + 1 < 2 * xk.val + 2
                omega
        | true =>
          cases w with
          | up wu =>
            cases wu with
            | inl wb =>
              cases wb with
              | false => exact he.elim
              | true =>
                change 0 < 2 * xk.val + 1
                omega
            | inr wp =>
              rcases wp with ⟨wb, wk⟩
              cases wb with
              | false =>
                change xk = wk at he
                subst he
                have hin : (spiralMacro xk, spiralAgent xk) ∈ canonicalBackEdges.{u} n :=
                  Finset.mem_image.mpr ⟨xk, Finset.mem_univ xk, rfl⟩
                exact absurd (Finset.mem_coe.mpr hin) hnf
              | true =>
                change wk.val + 1 = xk.val at he
                change 2 * wk.val + 1 < 2 * xk.val + 1
                omega
  exact acc_flip_memStep_imp_isWF
    (hsub.accessible ((InvImage.wf spiralRank Nat.lt_wfRel.wf).apply v))

/-- The 2 root-incident edges `(A_n, M_n)` and `(A_n, A_{n-1})` for `n ≥ 1`. -/
def rootTwoEdges {n : ℕ} (hn : 1 ≤ n) : Finset (SpiralNode.{u} n × SpiralNode.{u} n) :=
  {(spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralMacro ⟨n, Nat.lt_succ_self n⟩),
   (spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralAgent ⟨n - 1, by omega⟩)}

/-- **Root-Local 2-Edge Contrast**: for `n ≥ 1`, severing only the 2 edges in `rootTwoEdges hn`
makes the root decoration well-founded (in `Hyperset.WFPart.{u} A`), while the lower vertex
`spiralAgent ⟨0, _⟩` remains non-well-founded. -/
theorem spiralGraph_root_two_edge_contrast (uA uM : A) {n : ℕ} (hn : 1 ≤ n) :
    (rootTwoEdges.{u} hn).card = 2 ∧
    Hyperset.IsWF
      (Hyperset.mk ((spiralGraph uA uM n).sever
        (rootTwoEdges.{u} hn : Set (SpiralNode.{u} n × SpiralNode.{u} n)))) ∧
    ¬ Hyperset.IsWF
      (Hyperset.mk
        (((spiralGraph uA uM n).sever
          (rootTwoEdges.{u} hn : Set (SpiralNode.{u} n × SpiralNode.{u} n))).shift
          (spiralAgent ⟨0, Nat.zero_lt_succ n⟩))) := by
  let g' := (spiralGraph uA uM n).sever
    (rootTwoEdges.{u} hn : Set (SpiralNode.{u} n × SpiralNode.{u} n))
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_pair ?_
    intro h
    have h2 := congrArg Prod.snd h
    cases Sum.inr.inj (ULift.up.inj h2)
  · refine acc_flip_memStep_imp_isWF (Acc.intro g'.root fun w hw => ?_)
    rcases (MarkedGraph.sever_memStep_iff _ _ _ _).mp hw with ⟨⟨_, he⟩, hnf⟩
    cases w with
    | up wu =>
      cases wu with
      | inl wb =>
        cases wb with
        | false =>
          refine Acc.intro _ fun z hz => ?_
          rcases (MarkedGraph.sever_memStep_iff _ _ _ _).mp hz with ⟨⟨hl, _⟩, _⟩
          cases hl
        | true => exact he.elim
      | inr wp =>
        rcases wp with ⟨wb, wk⟩
        cases wb with
        | false =>
          change wk.val + 1 = n at he
          have hwk : wk = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hwk] at hnf
          have hin : (spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralAgent ⟨n - 1, by omega⟩) ∈
              rootTwoEdges.{u} hn := by
            simp only [rootTwoEdges, Finset.mem_insert, Finset.mem_singleton, or_true]
          exact absurd (Finset.mem_coe.mpr hin) hnf
        | true =>
          change (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = wk at he
          subst he
          have hin : (spiralAgent ⟨n, Nat.lt_succ_self n⟩, spiralMacro ⟨n, Nat.lt_succ_self n⟩) ∈
              rootTwoEdges.{u} hn := by
            simp only [rootTwoEdges, Finset.mem_insert, Finset.mem_singleton, true_or]
          exact absurd (Finset.mem_coe.mpr hin) hnf
  · have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    have hAM_nf : (spiralAgent ⟨0, Nat.zero_lt_succ n⟩, spiralMacro ⟨0, Nat.zero_lt_succ n⟩) ∉
        rootTwoEdges.{u} hn := by
      intro h
      simp only [rootTwoEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne0 (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h1))).2
      · exact hne0 (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h1))).2
    have hMA_nf : (spiralMacro ⟨0, Nat.zero_lt_succ n⟩, spiralAgent ⟨0, Nat.zero_lt_succ n⟩) ∉
        rootTwoEdges.{u} hn := by
      intro h
      simp only [rootTwoEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases Sum.inr.inj (ULift.up.inj h1)
      · cases Sum.inr.inj (ULift.up.inj h1)
    have hstepAM : g'.MemStep
        (spiralAgent ⟨0, Nat.zero_lt_succ n⟩) (spiralMacro ⟨0, Nat.zero_lt_succ n⟩) :=
      (MarkedGraph.sever_memStep_iff (spiralGraph uA uM n) _ _ _).mpr
        ⟨⟨rfl, rfl⟩, fun h => hAM_nf (Finset.mem_coe.mp h)⟩
    have hstepMA : g'.MemStep
        (spiralMacro ⟨0, Nat.zero_lt_succ n⟩) (spiralAgent ⟨0, Nat.zero_lt_succ n⟩) :=
      (MarkedGraph.sever_memStep_iff (spiralGraph uA uM n) _ _ _).mpr
        ⟨⟨rfl, rfl⟩, fun h => hMA_nf (Finset.mem_coe.mp h)⟩
    exact Hyperset.not_isWF_of_two_cycle
      (Hyperset.mem_of_memStep hstepMA) (Hyperset.mem_of_memStep hstepAM)

end Dynamics

end Indra
