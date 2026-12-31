/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra.Extensions.FullBoffaModel
public import Indra.Extensions.PrimeEventNet
public import Indra.Extensions.FiveElementDamping

/-!
# Project INDRA (`v0.2.0`) — Additive Extensions Root

Public additive root importing all verified `v0.2.0` extension modules without modifying any
frozen `v0.1.0` source or configuration file:

- `E1` (`Indra.Extensions.FullBoffaModel`): General bijection permutation model
  `permModel_zfcMinus`, transfinite Rieger-Bernays construction of a full Boffa Anti-Foundation
  Axiom (`BAFA`) model `(ZFSet.{u}, boffaMem)`, minimal-hypothesis consequences of `BAFA`,
  separation of `M1`'s `rbMem` from `BAFA` via `¬ HasPureTwoCycle`, and the four-universe
  separation tetrad (`Foundation` / `AFA` / `Rieger-Bernays` / `BAFA`).
- `E2` (`Indra.Extensions.PrimeEventNet`): Winskel (1986) Prime Event Structures, complete
  Winskel Representation Theorem (`PrimeEventStructure ⇔ PrimeAlgebraicDomain` via
  `winskel_domain_representation` and `winskel_eventStructure_representation`), concurrent
  1-bounded-skew spiral event net, conflict-branching maximal configurations, and exact injective
  hyperset / HML / `MarkedGraph.sever` bridge to `M0`/`M2`/`M3`.
- `E3` (`Indra.Extensions.FiveElementDamping`): Combinatorial uniqueness of `n = 5` for complete
  dual Hamiltonian cycle decomposition of `K_n`, general Murata Petri-net P-invariant conservation,
  finite reachability, and cyclic-successor L4 liveness criterion, general discrete Lyapunov vs.
  `PutGetLens` structural incompatibility, general `ZMod n` circulant mass-balance bifurcation,
  the `Fin 5` coupled generating/controlling flagship instantiations (including phase-cancellation
  contraction beating the `ℓ¹` triangle bound), and the 3-pole dissipative/conservative/aperiodic
  lens trichotomy.

Note: `Indra.AuditExtensions` is intentionally excluded from this root so downstream consumers
are not polluted by `#print axioms` output.
-/
