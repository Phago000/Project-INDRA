/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions
public import Indra.Extensions.TransfiniteSurge
public import Indra.Extensions.WinskelCategory
public import Indra.Extensions.PetriUnfolding
public import Indra.Extensions.KripkeTruth

/-!
# Project INDRA (`v0.3.0`) — Additive Synthesis Root

Public additive root importing `Indra.Extensions` together with all four verified `v0.3.0`
synthesis modules without modifying any of the `26` frozen `v0.1.0` + `v0.2.0` source or
configuration files:

- `E5` (`Indra.Extensions.TransfiniteSurge`): Small member cardinality on `Hyperset.{u} A`,
  two-atom and multi-agent transfinite mutual-inclusion spirals climbing `tetration2 n`
  (`2 ↑↑ (n + 1)`) through the full `Cardinal.beth` tower over `Ordinal.{u}`, escape from
  `Dynamics.HImageFinite` precisely at `Ordinal.omega0`, anti-Hilbert duplication domination,
  diagonal rule-family escalation, and the dual-mode damping vs. transfinite-surge switch with `E3`.
- `E6` (`Indra.Extensions.WinskelCategory`): Diagrammatic Cartesian monoidal and monoidal-closed
  Lawvere fixed-point theorems (`ccc_lawvere_fixed_point`, `ccc_lawvere_exponential`,
  `ccc_lawvere_recovers_type`), categorical `PutGetLens` obstruction, and Winskel's (1986) full
  category-level equivalence `winskelEquivalence : PESCat.{u} ≌ PrimeAlgDomCat.{u}` (and derived
  `winskelAdjunction`) on general partial morphisms.
- `E7` (`Indra.Extensions.PetriUnfolding`): Occurrence nets ⇄ prime event structures
  (`occNetToPES_pesToOccNet_iso`), Engelfriet (1991) canonical branching-process unfolding of
  arbitrary `[Finite P]` 1-safe Petri nets (`unfoldOccNet`, `unfoldPES`, `unfold_soundness_step`,
  `unfold_soundness_reachable`, `unfold_completeness_reachable`), and concrete instantiations on
  1-safe L4-live `fivePhaseNet` (lifting its cyclic chain via `principalCause` and `winskelUnitIso`
  into `PrimeAlgDomCat`), a concurrent diamond net, and a conflict choice net.
- `E8` (`Indra.Extensions.KripkeTruth`): Kripke (1975) Strong Kleene `K₃` algebra with countable
  existential quantification `existsNat`, transfinite monotone iteration stabilizing strictly below
  `(Order.succ (Cardinal.mk Code)).ord`, minimal grounded fixed point (`groundedTruth_tSchema`),
  universal Liar undefinedness, three-fixed-point Truth-Teller split, closure ordinal `> ω`
  witness, and classical Lawvere/Tarski contrast.

Note: `Indra.AuditSynthesis` is intentionally excluded from this root so downstream consumers are
not polluted by `#print axioms` output.
-/
