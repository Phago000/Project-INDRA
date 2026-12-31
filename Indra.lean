/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Hyperset.Graph
public import Indra.Hyperset.Bisim
public import Indra.Hyperset.SolutionLemma
public import Indra.Hyperset.ZFAU
public import Indra.Hyperset.WFEmbed
public import Indra.Mirror.CollapseDichotomy
public import Indra.Mirror.ZFCMinusModel
public import Indra.Mirror.RiegerBernays
public import Indra.Expansion.HilbertCollapse
public import Indra.Expansion.ModalLogic
public import Indra.Expansion.Fumigation
public import Indra.Dynamics.LawvereRosen
public import Indra.Dynamics.PhaseGapOptic
public import Indra.Dynamics.SeveringWF
public import Indra.Epistemic.SituationFrame
public import Indra.Epistemic.BarwiseCommonKnowledge

/-!
# Project INDRA (`v0.1.0`)

Public library root importing all verified `M0`–`M4` modules:
- `M0` (`Indra.Hyperset.*`): Universe-polymorphic marked Aczel hypersets (`ZFAU`),
  coinduction, Aczel's flat `SolutionLemma`, unique decoration (`AFA`), and the
  order/membership isomorphism `PureWFPart.{u} A ≃∈ ZFSet.{u}`.
- `M1` (`Indra.Mirror.*`): Reachable-subgraph collapse dichotomy (`Ω`, `Ω_{u₀}`,
  distinct-atom mutual nets), uniform `ZFCMinusModel` (`ZFC \ {Foundation}`), and
  the 3-universe Foundation / AFA / Rieger-Bernays proper-class Quine-atom separation triad.
- `M2` (`Indra.Expansion.*`): Graph-covering Hilbert-hotel nullification (copy-product,
  acyclic Hilbert shift, unraveling tree), Hennessy-Milner modal logic, and the
  counter-free 2-atom mutual-inclusion spiral with exact modal depth.
- `M3` (`Indra.Dynamics.*`): Lawvere fixed-point theorem, faithful Rosen `(M, R)` closure
  obstructions and restricted witness, `PutGetLens` zero-phase-gap obstruction vs half-beat
  `FinDepthState` resonance spiral (contrasted with the saturated `ω`-attractor), and
  feedback-arc-set severing characterizations (`minFAS = n + 1` + 2-edge root contrast).
- `M4` (`Indra.Epistemic.*`): Barwise (1988) three views of common knowledge — full 2-agent
  S4 topological and S5 opaque-situation 3-way strict separations, non-circular Kripke and
  finite transparent 3-way equivalences, and the Aczel circular hyperset situation bridge.

Note: `Indra.Audit` is intentionally excluded from the public root so downstream consumers
are not polluted by `#print axioms` output.
-/
