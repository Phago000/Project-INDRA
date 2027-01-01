/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
import Indra.Synthesis

/-!
# Project INDRA (`v0.3.0`) — Synthesis Axiom Audit

Standalone `#print axioms` verification for all `107` public theorems and flagship constructions
across `E5` (`TransfiniteSurge`), `E6` (`WinskelCategory`), `E7` (`PetriUnfolding`), and `E8`
(`KripkeTruth`). Every entry must depend strictly on subsets of
`{propext, Classical.choice, Quot.sound}` — zero custom axioms, zero `sorryAx`, zero large-cardinal
assumptions.

Run standalone via:
```
lake env lean Indra/AuditSynthesis.lean
```
-/

-- ============================================================================
-- E5: Transfinite Mutual-Inclusion Surge, Multi-Agent Network & Rule Escalation
-- ============================================================================
#print axioms Indra.Extensions.small_members
#print axioms Indra.Extensions.memberCard_le_of_mem_imp
#print axioms Indra.Extensions.two_pow_memberCard_le_powerset
#print axioms Indra.Extensions.memberCard_lt_powerset
#print axioms Indra.Extensions.memberCard_not_surj_of_lt
#print axioms Indra.Extensions.transfiniteSpiral_isSet
#print axioms Indra.Extensions.transfiniteSpiral_mutual_mem
#print axioms Indra.Extensions.transfiniteSpiral_not_wf
#print axioms Indra.Extensions.transfiniteSpiral_atom_separation
#print axioms Indra.Extensions.transfiniteSpiral_succ_cantor_jump
#print axioms Indra.Extensions.transfiniteSpiral_limit_absorbs
#print axioms Indra.Extensions.transfiniteSpiral_strictMono_card
#print axioms Indra.Extensions.transfiniteSpiral_all_distinct
#print axioms Indra.Extensions.transfiniteSpiral_finite_tetration
#print axioms Indra.Extensions.transfiniteSpiral_omega_infinite
#print axioms Indra.Extensions.transfiniteSpiral_beth_dominates
#print axioms Indra.Extensions.transfiniteSpiral_beats_hilbert_duplication
#print axioms Indra.Extensions.transfiniteSpiral_no_ceiling
#print axioms Indra.Extensions.transfiniteSpiral_finite_hImageFinite
#print axioms Indra.Extensions.transfiniteSpiral_escapes_hImageFinite
#print axioms Indra.Extensions.multiAgent_mutual_mem
#print axioms Indra.Extensions.multiAgent_atom_isolation
#print axioms Indra.Extensions.multiAgent_pairwise_distinct
#print axioms Indra.Extensions.multiAgent_beth_surge
#print axioms Indra.Extensions.diagonalRuleStep_mutual_mem
#print axioms Indra.Extensions.diagonalRuleStep_dominates_family
#print axioms Indra.Extensions.ruleSpace_strict_escalation
#print axioms Indra.Extensions.damping_vs_transfiniteSurge_switch

-- ============================================================================
-- E6: Categorical Lawvere/Lens Foundations & Winskel (1986) Category Equivalence
-- ============================================================================
#print axioms Indra.Extensions.ccc_lawvere_fixed_point
#print axioms Indra.Extensions.ccc_lawvere_exponential
#print axioms Indra.Extensions.ccc_lawvere_obstruction
#print axioms Indra.Extensions.ccc_lawvere_exponential_obstruction
#print axioms Indra.Extensions.ccc_lawvere_recovers_type
#print axioms Indra.Extensions.cat_lens_zero_phase_gap_impossible
#print axioms Indra.Extensions.primePred_le
#print axioms Indra.Extensions.primePred_configDomain_val
#print axioms Indra.Extensions.PrimeAlgDomHom.mono
#print axioms Indra.Extensions.prime_le_map_sup_iff
#print axioms Indra.Extensions.prime_le_map_iff
#print axioms Indra.Extensions.dom_le_of_primes
#print axioms Indra.Extensions.prime_step_comp_subsingleton
#print axioms Indra.Extensions.pes_hom_map_isConfig
#print axioms Indra.Extensions.configFunctor
#print axioms Indra.Extensions.domToESFun_eq_some_iff
#print axioms Indra.Extensions.exists_minimal_prime_above
#print axioms Indra.Extensions.domToES_map_comp_iff
#print axioms Indra.Extensions.domainToESFunctor
#print axioms Indra.Extensions.winskelUnitIso
#print axioms Indra.Extensions.orderIso_isCompletePrime_iff
#print axioms Indra.Extensions.winskelCounitIso
#print axioms Indra.Extensions.winskelEquivalence
#print axioms Indra.Extensions.winskelAdjunction
#print axioms Indra.Extensions.spiralTrackProjection_partial
#print axioms Indra.Extensions.configFunctor_map_spiralTrackProjection_balanced

-- ============================================================================
-- E7: Occurrence Nets & Engelfriet (1991) 1-Safe Petri Net Unfolding
-- ============================================================================
#print axioms Indra.Extensions.occNetToPES
#print axioms Indra.Extensions.pesToOccNet_step_iff
#print axioms Indra.Extensions.pesToOccNet_transGen_iff
#print axioms Indra.Extensions.pesToOccNet_le_iff
#print axioms Indra.Extensions.pesToOccNet_conflict_iff
#print axioms Indra.Extensions.pesToOccNet
#print axioms Indra.Extensions.occNetToPES_pesToOccNet_iso
#print axioms Indra.Extensions.rawEventStep_wf
#print axioms Indra.Extensions.rawEventStep_acyclic
#print axioms Indra.Extensions.rawEventLe_antisymm
#print axioms Indra.Extensions.rawEvent_finite_causes
#print axioms Indra.Extensions.rawEventConflict_symm
#print axioms Indra.Extensions.rawCo_symm
#print axioms Indra.Extensions.isValidEvent_of_step
#print axioms Indra.Extensions.isValidEvent_of_le
#print axioms Indra.Extensions.isValidCond_of_mem_rawPre
#print axioms Indra.Extensions.isValidEvent_co_of_ne
#print axioms Indra.Extensions.rawEvent_no_self_conflict
#print axioms Indra.Extensions.unfold_step_iff
#print axioms Indra.Extensions.unfold_le_iff
#print axioms Indra.Extensions.unfold_conflict_iff
#print axioms Indra.Extensions.unfoldOccNet
#print axioms Indra.Extensions.unfoldPES
#print axioms Indra.Extensions.cutConds_finite
#print axioms Indra.Extensions.unfold_soundness_step
#print axioms Indra.Extensions.unfold_soundness_reachable
#print axioms Indra.Extensions.unfold_completeness_reachable
#print axioms Indra.Extensions.fivePhaseNet_twoToken_oneSafe
#print axioms Indra.Extensions.fivePhaseNet_twoToken_live
#print axioms Indra.Extensions.fivePhaseNet_twoToken_oneSafe_and_live
#print axioms Indra.Extensions.concurrentDiamondNet_unfold_concurrent
#print axioms Indra.Extensions.choiceConflictNet_unfold_conflict

-- ============================================================================
-- E8: Kripke (1975) Strong Kleene K₃ Transfinite Truth Fixed-Point Theory
-- ============================================================================
#print axioms Indra.Extensions.kNot_u
#print axioms Indra.Extensions.kNot_mono
#print axioms Indra.Extensions.kAnd_mono
#print axioms Indra.Extensions.kOr_mono
#print axioms Indra.Extensions.kExists_mono
#print axioms Indra.Extensions.kNot_ofBool
#print axioms Indra.Extensions.kAnd_ofBool
#print axioms Indra.Extensions.kOr_ofBool
#print axioms Indra.Extensions.kExists_ofBool
#print axioms Indra.Extensions.evalK3_mono
#print axioms Indra.Extensions.kripkeJump_mono
#print axioms Indra.Extensions.kripkeStageFrom_mono_and_progressive
#print axioms Indra.Extensions.kripkeStageFrom_stabilizes
#print axioms Indra.Extensions.groundedTruth
#print axioms Indra.Extensions.groundedTruth_isLeastFixedPoint
#print axioms Indra.Extensions.groundedTruth_tSchema
#print axioms Indra.Extensions.liar_undefined_in_every_fixed_point
#print axioms Indra.Extensions.truthFree_classical_agree
#print axioms Indra.Extensions.truthTeller_three_fixed_points
#print axioms Indra.Extensions.kripke_closure_exceeds_omega
#print axioms Indra.Extensions.classical_tarski_lawvere_vs_kripke_k3
