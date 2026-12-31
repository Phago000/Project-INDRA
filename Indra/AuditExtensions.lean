/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
import Indra.Extensions

/-!
# Project INDRA (`v0.2.0`) — Extensions Axiom Audit

Standalone `#print axioms` verification for all public flagship theorems and constructions across
`E1` (`FullBoffaModel`), `E2` (`PrimeEventNet`), and `E3` (`FiveElementDamping`). Every entry
must depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` — zero custom axioms,
zero `sorryAx`, zero large-cardinal assumptions.

Run standalone via:
```
lake env lean Indra/AuditExtensions.lean
```
-/

-- ============================================================================
-- E1: Full Boffa Anti-Foundation Model (BAFA) & Four-Universe Tetrad
-- ============================================================================
#print axioms Indra.Extensions.permModel_zfcMinus
#print axioms Indra.Extensions.boffa_zfcMinus
#print axioms Indra.Extensions.boffa_satisfiesBAFA
#print axioms Indra.Extensions.hasPureTwoCycle_of_bafa
#print axioms Indra.Extensions.not_foundation_of_bafa
#print axioms Indra.Extensions.not_afa_of_bafa
#print axioms Indra.Extensions.properClass_quineAtoms_of_bafa
#print axioms Indra.Extensions.boffa_not_foundation
#print axioms Indra.Extensions.boffa_not_afa
#print axioms Indra.Extensions.boffa_hasPureTwoCycle
#print axioms Indra.Extensions.boffa_properClass_quineAtoms
#print axioms Indra.Extensions.zfSet_no_pureTwoCycle
#print axioms Indra.Extensions.zfSet_not_bafa
#print axioms Indra.Extensions.zfSet_not_afa
#print axioms Indra.Extensions.hyperset_no_pureTwoCycle
#print axioms Indra.Extensions.hyperset_not_bafa
#print axioms Indra.Extensions.S_ne_any_singleton
#print axioms Indra.Extensions.rbMem_no_pureTwoCycle
#print axioms Indra.Extensions.rbMem_not_bafa
#print axioms Indra.Extensions.foundation_afa_rb_bafa_tetrad

-- ============================================================================
-- E2: Winskel Prime Event Structures, Representation Theorem & Hyperset Bridge
-- ============================================================================
#print axioms Indra.Extensions.principalCause_isConfig
#print axioms Indra.Extensions.principalCause_mem_finConfig
#print axioms Indra.Extensions.principalCause_complete_join_prime
#print axioms Indra.Extensions.configStep_iff_enabled
#print axioms Indra.Extensions.conflict_excludes_future_cone
#print axioms Indra.Extensions.spiralEventNet_concurrent
#print axioms Indra.Extensions.spiralEventNet_not_linear
#print axioms Indra.Extensions.spiralEventNet_finConfig_classification
#print axioms Indra.Extensions.spiralEventNet_concurrency_diamond
#print axioms Indra.Extensions.branchingEventNet_maximal_configs
#print axioms Indra.Extensions.configEvent_recovers_indraSpiral
#print axioms Indra.Extensions.configHyp_injective
#print axioms Indra.Extensions.balanced_configHyp_not_wf
#print axioms Indra.Extensions.causalGraph_isWF
#print axioms Indra.Extensions.PrimeAlgebraicDomain.le_sup
#print axioms Indra.Extensions.PrimeAlgebraicDomain.not_isCompletePrime_bot
#print axioms Indra.Extensions.configDomain
#print axioms Indra.Extensions.configDomain_isCompletePrime_iff
#print axioms Indra.Extensions.domainToES
#print axioms Indra.Extensions.winskel_domain_representation
#print axioms Indra.Extensions.winskel_eventStructure_representation

-- ============================================================================
-- E3: General Petri/Lyapunov/Circulant Theory & Five-Phase Damping Flagships
-- ============================================================================
#print axioms Indra.Extensions.five_unique_dual_hamiltonian_complete
#print axioms Indra.Extensions.five_unique_dual_hamiltonian_edges
#print axioms Indra.Extensions.five_unique_dual_cycle_tournament
#print axioms Indra.Extensions.fivePhase_hamiltonian_cycles
#print axioms Indra.Extensions.fivePhase_K5_tournament_decomposition
#print axioms Indra.Extensions.petri_pInvariant_conserved
#print axioms Indra.Extensions.petri_pInvariant_bounded
#print axioms Indra.Extensions.petri_pInvariant_finite_reachability
#print axioms Indra.Extensions.petri_live_iff_of_cyclic_successor
#print axioms Indra.Extensions.fivePhaseNet_isPInvariant_ones
#print axioms Indra.Extensions.fivePhaseNet_token_conservation
#print axioms Indra.Extensions.fivePhaseNet_bounded
#print axioms Indra.Extensions.fivePhaseNet_finite_reachability
#print axioms Indra.Extensions.fivePhaseNet_cyclic_T_invariant
#print axioms Indra.Extensions.fivePhaseNet_live_iff
#print axioms Indra.Extensions.fivePhaseNet_live_of_all_pos
#print axioms Indra.Extensions.fivePhaseNet_deadlock_single_token
#print axioms Indra.Extensions.fivePhaseNet_deadlock_adjacent
#print axioms Indra.Extensions.unregulatedGenNet_unbounded
#print axioms Indra.Extensions.lyapunov_unique_fix_and_decay
#print axioms Indra.Extensions.lyapunov_incompatible_with_lens_no_fix
#print axioms Indra.Extensions.circulant_mass_step
#print axioms Indra.Extensions.circulant_runaway_of_supercritical
#print axioms Indra.Extensions.circulant_negativity_of_overdamped
#print axioms Indra.Extensions.fiveStep_beats_l1_triangle_bound
#print axioms Indra.Extensions.fiveStep_uncontrolled_runaway
#print axioms Indra.Extensions.fiveStep_overdamped_negativity
#print axioms Indra.Extensions.fiveStep_lyapunov_contraction
#print axioms Indra.Extensions.fiveStep_balanced_unique_fix
#print axioms Indra.Extensions.fiveStep_global_exponential_convergence
#print axioms Indra.Extensions.coupledAct_no_fix
#print axioms Indra.Extensions.coupledAct_energy_conserved
#print axioms Indra.Extensions.coupledAct_period_ten_universal
#print axioms Indra.Extensions.coupledAct_exact_minimal_period_ten
#print axioms Indra.Extensions.fivePhase_dissipative_conservative_lens_trichotomy
