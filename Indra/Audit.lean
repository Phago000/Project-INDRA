/-
Copyright (c) 2026 Project INDRA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project INDRA Contributors
-/
module

public import Indra

/-!
# Project INDRA (`v0.1.0`) — Comprehensive Axiom Audit

Independent `#print axioms` ledger for every flagship public theorem across `M0`–`M4`.
Verify directly via `lake env lean Indra/Audit.lean`.
-/

-- M0: Hyperset Core, ZFAU, Solution Lemma & Mathlib ZFSet Bridge
#print axioms Indra.Hyperset.bisim_eq
#print axioms Indra.Hyperset.ext_set
#print axioms Indra.Hyperset.isSet_or_exists_atom
#print axioms Indra.Hyperset.not_mem_atom
#print axioms Indra.Hyperset.solution_exists
#print axioms Indra.Hyperset.solution_unique
#print axioms Indra.Hyperset.solution_exists_unique
#print axioms Indra.Hyperset.afa_unique_decoration
#print axioms Indra.Hyperset.afa_pure_unique_decoration
#print axioms Indra.Hyperset.mem_pair_iff
#print axioms Indra.Hyperset.mem_sUnion_iff
#print axioms Indra.Hyperset.mem_sep_iff
#print axioms Indra.Hyperset.mem_powerset_iff
#print axioms Indra.Hyperset.omega_inductive
#print axioms Indra.Hyperset.mem_repl_iff
#print axioms Indra.Hyperset.kpair_inj
#print axioms Indra.Hyperset.choice_transversal
#print axioms Indra.Hyperset.choice_function
#print axioms Indra.Hyperset.small_mem
#print axioms Indra.Hyperset.pureWFPartEquivZFSet
#print axioms Indra.Hyperset.pureWFPartEquivZFSet_mem_iff
#print axioms Indra.Hyperset.wfPartPEmptyEquivZFSet
#print axioms Indra.Hyperset.wfPartPEmptyEquivZFSet_mem_iff
#print axioms Indra.Hyperset.isWF_iff_no_descending_chain

-- M1: Collapse Dichotomy & 3-Universe Axiom Separation Triad
#print axioms Indra.Hyperset.eq_quineAtom_iff
#print axioms Indra.Hyperset.collapse_to_quineAtom
#print axioms Indra.Hyperset.eq_uniformQuine_iff
#print axioms Indra.Hyperset.collapse_uniform_atom
#print axioms Indra.Hyperset.distinct_atom_mutual_net
#print axioms Indra.Hyperset.two_atom_mutual_witness
#print axioms Indra.Mirror.isKPair_inj
#print axioms Indra.Mirror.not_satisfiesAFA_of_two_quineAtoms
#print axioms Indra.Mirror.zfSet_zfcMinus
#print axioms Indra.Mirror.zfSet_foundation
#print axioms Indra.Mirror.zfSet_no_quineAtom
#print axioms Indra.Mirror.hyperset_zfcMinus
#print axioms Indra.Mirror.hyperset_afa
#print axioms Indra.Mirror.hyperset_not_foundation
#print axioms Indra.Mirror.hyperset_unique_quineAtom
#print axioms Indra.Mirror.rbMem_zfcMinus
#print axioms Indra.Mirror.rbMem_quineAtom_S
#print axioms Indra.Mirror.rbMem_properClass_quineAtoms
#print axioms Indra.Mirror.rbMem_not_foundation
#print axioms Indra.Mirror.rbMem_not_afa
#print axioms Indra.Mirror.foundation_afa_nonafa_triad

-- M2: Hilbert-Hotel Nullification & Counter-Free Modal Expansion
#print axioms Indra.Expansion.covering_nullification
#print axioms Indra.Expansion.copyProduct_nullification
#print axioms Indra.Expansion.hilbertShift_acyclic
#print axioms Indra.Expansion.acyclicHilbertShift_nullification
#print axioms Indra.Expansion.unravelingTree_acyclic
#print axioms Indra.Expansion.unravelingTree_nullification
#print axioms Indra.Expansion.HMLFormula.satGraph_iff_sat
#print axioms Indra.Expansion.HMLFormula.satGraph_bisim_invariant
#print axioms Indra.Expansion.indraSpiral_mutual_mem
#print axioms Indra.Expansion.indraSpiral_not_wf
#print axioms Indra.Expansion.indraSpiral_collapse_of_eq
#print axioms Indra.Expansion.indraSpiral_modalDepth_iff
#print axioms Indra.Expansion.indraSpiral_macro_modalDepth_iff
#print axioms Indra.Expansion.indraSpiral_all_distinct

-- M3: Lawvere/Rosen Obstructions, Phase-Gap Spiral & Feedback Arc Severing
#print axioms Indra.Dynamics.lawvere_fixed_point
#print axioms Indra.Dynamics.lawvere_self_closure_obstruction
#print axioms Indra.Dynamics.rosen_eval_not_injective
#print axioms Indra.Dynamics.rosen_finite_card_obstruction
#print axioms Indra.Dynamics.rosen_restricted_closure_exists
#print axioms Indra.Dynamics.passive_container_stagnation
#print axioms Indra.Dynamics.lens_zero_phase_gap_impossible
#print axioms Indra.Dynamics.halfBeatOrbit_strict_step
#print axioms Indra.Dynamics.saturated_fixed_point_exists
#print axioms Indra.Dynamics.bisimUpTo_refl
#print axioms Indra.Dynamics.bisimUpTo_mono
#print axioms Indra.Dynamics.bisimUpTo_symm
#print axioms Indra.Dynamics.bisimUpTo_trans
#print axioms Indra.Dynamics.bisimUpTo_zero_of_isSet
#print axioms Indra.Dynamics.bisimUpTo_hml_agree
#print axioms Indra.Dynamics.hImageFinite_of_mem
#print axioms Indra.Dynamics.hImageFinite_atom
#print axioms Indra.Dynamics.bisimUpTo_eq_of_hImageFinite
#print axioms Indra.Dynamics.hImageFinite_saturatedPair
#print axioms Indra.Dynamics.hImageFinite_indraSpiralStep
#print axioms Indra.Dynamics.hImageFinite_indraSpiral
#print axioms Indra.Dynamics.saturated_fixed_point_unique
#print axioms Indra.Dynamics.indraSpiralStep_contraction
#print axioms Indra.Dynamics.indraSpiralStep_pairwise_contraction
#print axioms Indra.Dynamics.spiralIter_cauchy_pairwise
#print axioms Indra.Dynamics.saturated_global_attractor
#print axioms Indra.Dynamics.finDepthState_atoms_ne
#print axioms Indra.Dynamics.finDepthStep_no_fix
#print axioms Indra.Dynamics.halfBeatOrbit_spiral_eq
#print axioms Indra.Dynamics.halfBeatOrbit_no_cycle
#print axioms Indra.Dynamics.isFeedbackArcSet_iff_hits_cycles
#print axioms Indra.Dynamics.root_sever_isWF_iff
#print axioms Indra.Dynamics.global_sever_isWF_iff
#print axioms Indra.Dynamics.global_sever_pure_lands_in_zfSet
#print axioms Indra.Dynamics.global_sever_pure_lands_in_zfSet_iff
#print axioms Indra.Dynamics.spiralGraph_decorates_indraSpiral
#print axioms Indra.Dynamics.spiralGraph_minFAS_lower
#print axioms Indra.Dynamics.canonicalBackEdges_card
#print axioms Indra.Dynamics.spiralGraph_minFAS_upper
#print axioms Indra.Dynamics.spiralGraph_root_two_edge_contrast

-- M4: Barwise (1988) Three Views of Common Knowledge
#print axioms Indra.Epistemic.SitFrame.ck_iter_eq_sInf_iterate
#print axioms Indra.Epistemic.SitFrame.ck_fix_eq_self
#print axioms Indra.Epistemic.SitFrame.ck_shared_implies_ck_fix
#print axioms Indra.Epistemic.SitFrame.ck_fix_implies_ck_iter
#print axioms Indra.Epistemic.s4CounterFrame_isS4
#print axioms Indra.Epistemic.s4CounterFrame_ck_iter_eq
#print axioms Indra.Epistemic.s4CounterFrame_ck_fix_eq
#print axioms Indra.Epistemic.ck_fix_ssubset_ck_iter_S4
#print axioms Indra.Epistemic.s5OpaqueFrame_isS5
#print axioms Indra.Epistemic.ck_shared_ssubset_ck_fix_S5
#print axioms Indra.Epistemic.kripke_three_views_equiv
#print axioms Indra.Epistemic.finite_ck_iter_iff_ck_fix
#print axioms Indra.Epistemic.finite_transparent_three_views_equiv
#print axioms Indra.Epistemic.aczelCommonSit_spec
#print axioms Indra.Epistemic.aczelCommonSit_not_wf
#print axioms Indra.Epistemic.aczelTruncSit_isWF
#print axioms Indra.Epistemic.aczelCommon_sat_all
#print axioms Indra.Epistemic.aczelTrunc_sat_iff
#print axioms Indra.Epistemic.aczelCommon_ne_trunc
#print axioms Indra.Epistemic.aczelRel_refl
#print axioms Indra.Epistemic.aczelRel_common_iff
#print axioms Indra.Epistemic.aczelRel_trunc_zero
#print axioms Indra.Epistemic.aczelRel_trunc_succ_iff
#print axioms Indra.Epistemic.aczelCommonSit_all_three_views
#print axioms Indra.Epistemic.aczelTruncSit_iter_iff
#print axioms Indra.Epistemic.aczelTruncSit_no_common_knowledge
#print axioms Indra.Epistemic.aczelSitFrame_hml_semantic_bridge
#print axioms Indra.Epistemic.barwise_three_views_summary
#print axioms Indra.Epistemic.barwise_three_views_bridged_summary
