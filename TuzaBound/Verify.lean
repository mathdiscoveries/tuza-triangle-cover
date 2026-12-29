/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Kernel axiom and type-signature audit for `TuzaBound`.
-/
module

public import TuzaBound

/-!
# Kernel Type and Axiom Verification Audit for `TuzaBound`

Issues `681` explicit `#print axioms` queries and `261` `#check` type checks (`241` declarations
receive both; `20` receive `#check` type checks only without an individual `#print axioms` query,
including `TuzaBound.IsValidInfiniteHierarchyPoint8129` and `TuzaBound.triangleBearingComponents`),
covering `701` distinct selected declarations across `TuzaBound` (all main theorems, structural
lemmas, intermediate cover bounds, the `29 * tau G ≤ 81 * nu G` bound, non-vacuity witnesses on
`K_4`, the Stage-1 fixed-point recurrence, and selected core definitions; some auxiliary
public definitions such as `TuzaBound.triangleEdges` and `TuzaBound.support` are not individually
queried here). Every `#check`-queried declaration type-checks cleanly, and the recorded
per-declaration axiom guarantee applies specifically to the `681` declarations queried with
`#print axioms`, verifying that each depends ONLY on Lean 4's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or
any custom axiom.
-/

-- 1. Graph Definitions, Equivalence Lemmas, and Non-Vacuity Witnesses on K_4 (Graph.lean, Main.lean)
#check @TuzaBound.nu
#check @TuzaBound.tau
#check @TuzaBound.graphEdges
#check @TuzaBound.graphTriangles
#check @TuzaBound.mem_graphTriangles_iff
#check @TuzaBound.triangleEdges_mem_graphTriangles_iff
#check @TuzaBound.graph_trivial_bound
#check @TuzaBound.graph_cover_iff_adj
#check @TuzaBound.exists_graph_minimumCover
#check @TuzaBound.tau_le_iff
#check @TuzaBound.le_nu_iff
#check @TuzaBound.complete4_triangles_not_disjoint
#check @TuzaBound.nu_complete4
#check @TuzaBound.tau_complete4

#print axioms TuzaBound.nu
#print axioms TuzaBound.tau
#print axioms TuzaBound.graphEdges
#print axioms TuzaBound.graphTriangles
#print axioms TuzaBound.mem_graphTriangles_iff
#print axioms TuzaBound.triangleEdges_mem_graphTriangles_iff
#print axioms TuzaBound.graph_trivial_bound
#print axioms TuzaBound.graph_cover_iff_adj
#print axioms TuzaBound.exists_graph_minimumCover
#print axioms TuzaBound.tau_le_iff
#print axioms TuzaBound.le_nu_iff
#print axioms TuzaBound.complete4_triangles_not_disjoint
#print axioms TuzaBound.nu_complete4
#print axioms TuzaBound.tau_complete4

-- 2. Packings, Covers, Triangle Geometry, Coloring, and Arithmetic (Basic/*)
#check @TuzaBound.IsPacking
#check @TuzaBound.IsMaximumPacking
#check @TuzaBound.IsLexMaximumPacking
#check @TuzaBound.IsCover
#check @TuzaBound.packingNumber
#check @TuzaBound.transversalNumber
#check @TuzaBound.IsMaximumPacking.no_two_for_one
#check @TuzaBound.two_page_triangle
#check @TuzaBound.two_page_opposite_mem
#check @TuzaBound.three_page_spine
#check @TuzaBound.second_colored_cover
#check @TuzaBound.colored_bound_arithmetic
#check @TuzaBound.colored_refined_arithmetic
#check @TuzaBound.four_bounds_arithmetic
#check @TuzaBound.five_bounds_arithmetic
#check @TuzaBound.five_bounds_arithmetic_250_699
#check @TuzaBound.six_bounds_arithmetic_29_81
#check @TuzaBound.six_bounds_arithmetic_29_81_simple

#print axioms TuzaBound.IsMaximumPacking.no_two_for_one
#print axioms TuzaBound.two_page_triangle
#print axioms TuzaBound.two_page_opposite_mem
#print axioms TuzaBound.three_page_spine
#print axioms TuzaBound.second_colored_cover
#print axioms TuzaBound.colored_bound_arithmetic
#print axioms TuzaBound.colored_refined_arithmetic
#print axioms TuzaBound.four_bounds_arithmetic
#print axioms TuzaBound.five_bounds_arithmetic
#print axioms TuzaBound.five_bounds_arithmetic_250_699
#print axioms TuzaBound.six_bounds_arithmetic_29_81
#print axioms TuzaBound.six_bounds_arithmetic_29_81_simple

-- 3. Books and Colored Exchange / Covers (Books/*, Colored/*)
#check @TuzaBound.Book.meets_cover
#check @TuzaBound.exists_cover_of_small_common_spine_books
#check @TuzaBound.unique_residual_triangle
#check @TuzaBound.exists_first_colored_cover
#check @TuzaBound.first_colored_cover
#check @TuzaBound.colored_bound
#check @TuzaBound.recursive_colored_cover
#check @TuzaBound.colored_refined

#print axioms TuzaBound.Book.meets_cover
#print axioms TuzaBound.exists_cover_of_small_common_spine_books
#print axioms TuzaBound.unique_residual_triangle
#print axioms TuzaBound.exists_first_colored_cover
#print axioms TuzaBound.first_colored_cover
#print axioms TuzaBound.colored_bound
#print axioms TuzaBound.recursive_colored_cover
#print axioms TuzaBound.colored_refined

-- 4. Finite Boolean Averages, Random Cuts, and Arborescence Combinatorics (Probability/*)
#check @TuzaBound.finiteAverage
#check @TuzaBound.bitAverage
#check @TuzaBound.exists_le_finiteAverage
#check @TuzaBound.bitAverage_restrict
#check @TuzaBound.allConstColor_average
#check @TuzaBound.sameColor_average
#check @TuzaBound.spineEvent_average
#check @TuzaBound.bookEvent_average
#check @TuzaBound.cutCover_covers
#check @TuzaBound.selectedOld_average
#check @TuzaBound.cutAddedEdges_book_witness
#check @TuzaBound.random_book_cover
#check @TuzaBound.Arborescence.reachIn_sink_unique
#check @TuzaBound.Arborescence.exists_chain_from_sink
#check @TuzaBound.Arborescence.basin_disjoint
#check @TuzaBound.Arborescence.biUnion_childrenOf_eq_erase
#check @TuzaBound.Arborescence.sum_childrenOf_card
#check @TuzaBound.Arborescence.fourth_pow_secant
#check @TuzaBound.Arborescence.basin_prob_sum_le
#check @TuzaBound.Arborescence.global_prob_sum_le

#print axioms TuzaBound.exists_le_finiteAverage
#print axioms TuzaBound.bitAverage_restrict
#print axioms TuzaBound.allConstColor_average
#print axioms TuzaBound.sameColor_average
#print axioms TuzaBound.spineEvent_average
#print axioms TuzaBound.bookEvent_average
#print axioms TuzaBound.cutCover_covers
#print axioms TuzaBound.selectedOld_average
#print axioms TuzaBound.cutAddedEdges_book_witness
#print axioms TuzaBound.random_book_cover
#print axioms TuzaBound.Arborescence.reachIn_sink_unique
#print axioms TuzaBound.Arborescence.exists_chain_from_sink
#print axioms TuzaBound.Arborescence.basin_disjoint
#print axioms TuzaBound.Arborescence.biUnion_childrenOf_eq_erase
#print axioms TuzaBound.Arborescence.sum_childrenOf_card
#print axioms TuzaBound.Arborescence.fourth_pow_secant
#print axioms TuzaBound.Arborescence.basin_prob_sum_le
#print axioms TuzaBound.Arborescence.global_prob_sum_le

-- 5. Haxell–Wang Construction, Lemma 1.2 (Unmerged Covers), and Lemma 1.1 (Helper Arborescence)
#check @TuzaBound.exists_construction
#check @TuzaBound.exists_refinedConstruction
#check @TuzaBound.Construction.first_cover
#check @TuzaBound.Construction.full_book_cover
#check @TuzaBound.Construction.exists_unmerged_cover_6a
#check @TuzaBound.Construction.exists_unmerged_cover_6b
#check @TuzaBound.Construction.exists_unmerged_cover_6c
#check @TuzaBound.Construction.unmerged_cover_6a
#check @TuzaBound.Construction.unmerged_cover_6b
#check @TuzaBound.Construction.unmerged_cover_6c
#check @TuzaBound.Construction.unmerged_colored_covers
#check @TuzaBound.Construction.elementary_colored_covers
#check @TuzaBound.Construction.fourth_cover
#check @TuzaBound.TwoLayer.random_cover
#check @TuzaBound.HelperArborescence.exists_disjoint_spokes
#check @TuzaBound.HelperArborescence.spine_injective
#check @TuzaBound.HelperArborescence.helperNext_eq_some_iff
#check @TuzaBound.HelperArborescence.helperNext_eq_none_of_roots
#check @TuzaBound.HelperArborescence.cand_properties
#check @TuzaBound.HelperArborescence.basin_third_vertex_child
#check @TuzaBound.HelperArborescence.spine_prob_le_in_basin
#check @TuzaBound.HelperArborescence.remaining_helper_random_cover_unrelaxed
#check @TuzaBound.HelperArborescence.remaining_helper_random_cover
#check @TuzaBound.HelperArborescence.helper_arborescence_random_cover_unrelaxed
#check @TuzaBound.HelperArborescence.helper_arborescence_random_cover
#check @TuzaBound.Construction.helper_arborescence_random_cover_unrelaxed
#check @TuzaBound.Construction.helper_arborescence_random_cover
#check @TuzaBound.IsLexMaximumPacking.no_one_to_two
#check @TuzaBound.IsLexMaximumPacking.no_two_to_three
#check @TuzaBound.OppositeElimination.rootPages_subset_privPages
#check @TuzaBound.OppositeElimination.rootPages_card_eq
#check @TuzaBound.OppositeElimination.helperRoots_add_privZeroPages_card
#check @TuzaBound.OppositeElimination.step3_nonprivate_obstruction
#check @TuzaBound.OppositeElimination.step4_bout_obstruction
#check @TuzaBound.OppositeElimination.remainingCoreCover_covers
#check @TuzaBound.Construction.helperRoots_add_privZeroPages_card
#check @TuzaBound.Construction.exists_opposite_elimination_cover
#check @TuzaBound.Construction.opposite_elimination_cover

#print axioms TuzaBound.exists_construction
#print axioms TuzaBound.exists_refinedConstruction
#print axioms TuzaBound.Construction.first_cover
#print axioms TuzaBound.Construction.full_book_cover
#print axioms TuzaBound.Construction.exists_unmerged_cover_6a
#print axioms TuzaBound.Construction.exists_unmerged_cover_6b
#print axioms TuzaBound.Construction.exists_unmerged_cover_6c
#print axioms TuzaBound.Construction.unmerged_cover_6a
#print axioms TuzaBound.Construction.unmerged_cover_6b
#print axioms TuzaBound.Construction.unmerged_cover_6c
#print axioms TuzaBound.Construction.unmerged_colored_covers
#print axioms TuzaBound.Construction.elementary_colored_covers
#print axioms TuzaBound.Construction.fourth_cover
#print axioms TuzaBound.TwoLayer.random_cover
#print axioms TuzaBound.HelperArborescence.exists_disjoint_spokes
#print axioms TuzaBound.HelperArborescence.spine_injective
#print axioms TuzaBound.HelperArborescence.helperNext_eq_some_iff
#print axioms TuzaBound.HelperArborescence.helperNext_eq_none_of_roots
#print axioms TuzaBound.HelperArborescence.cand_properties
#print axioms TuzaBound.HelperArborescence.basin_third_vertex_child
#print axioms TuzaBound.HelperArborescence.spine_prob_le_in_basin
#print axioms TuzaBound.HelperArborescence.remaining_helper_random_cover_unrelaxed
#print axioms TuzaBound.HelperArborescence.remaining_helper_random_cover
#print axioms TuzaBound.HelperArborescence.helper_arborescence_random_cover_unrelaxed
#print axioms TuzaBound.HelperArborescence.helper_arborescence_random_cover
#print axioms TuzaBound.Construction.helper_arborescence_random_cover_unrelaxed
#print axioms TuzaBound.Construction.helper_arborescence_random_cover
#print axioms TuzaBound.IsLexMaximumPacking.no_one_to_two
#print axioms TuzaBound.IsLexMaximumPacking.no_two_to_three
#print axioms TuzaBound.OppositeElimination.rootPages_subset_privPages
#print axioms TuzaBound.OppositeElimination.rootPages_card_eq
#print axioms TuzaBound.OppositeElimination.helperRoots_add_privZeroPages_card
#print axioms TuzaBound.OppositeElimination.step3_nonprivate_obstruction
#print axioms TuzaBound.OppositeElimination.step4_bout_obstruction
#print axioms TuzaBound.OppositeElimination.remainingCoreCover_covers
#print axioms TuzaBound.Construction.helperRoots_add_privZeroPages_card
#print axioms TuzaBound.Construction.exists_opposite_elimination_cover
#print axioms TuzaBound.Construction.opposite_elimination_cover

-- 6. Main Theorems: 29 * τ(G) ≤ 81 * ν(G), 250 * τ(G) ≤ 699 * ν(G), and Wang (Main.lean)
#check @TuzaBound.Construction.four_covers
#check @TuzaBound.Construction.five_covers
#check @TuzaBound.Construction.six_covers_81_29
#check @TuzaBound.Construction.bound_with_private_slack
#check @TuzaBound.Construction.bound_with_residual
#check @TuzaBound.Construction.bound_81_29_with_slack
#check @TuzaBound.Construction.bound_81_29
#check @TuzaBound.triangles_bound
#check @TuzaBound.triangles_bound_81_29
#check @TuzaBound.tuza_bound_nat
#check @TuzaBound.tuza_bound
#check @TuzaBound.exists_small_triangle_transversal
#check @TuzaBound.tuza_bound_81_29_nat
#check @TuzaBound.tuza_bound_81_29
#check @TuzaBound.exists_small_triangle_transversal_81_29
#check @TuzaBound.bound_699_250_from_81_29
#check @TuzaBound.wang_bound_from_699_250

#print axioms TuzaBound.Construction.four_covers
#print axioms TuzaBound.Construction.five_covers
#print axioms TuzaBound.Construction.six_covers_81_29
#print axioms TuzaBound.Construction.bound_with_private_slack
#print axioms TuzaBound.Construction.bound_with_residual
#print axioms TuzaBound.Construction.bound_81_29_with_slack
#print axioms TuzaBound.Construction.bound_81_29
#print axioms TuzaBound.triangles_bound
#print axioms TuzaBound.triangles_bound_81_29
#print axioms TuzaBound.tuza_bound_nat
#print axioms TuzaBound.tuza_bound
#print axioms TuzaBound.exists_small_triangle_transversal
#print axioms TuzaBound.tuza_bound_81_29_nat
#print axioms TuzaBound.tuza_bound_81_29
#print axioms TuzaBound.exists_small_triangle_transversal_81_29
#print axioms TuzaBound.bound_699_250_from_81_29
#print axioms TuzaBound.wang_bound_from_699_250

-- 7. Stage-1 LP (Proposition 8): Algebraic (8/3, 2/3) Fixed-Point Recurrence & Infinite-Depth LP Invariance
#check @TuzaBound.book2_le_book3
#check @TuzaBound.fixed_point_recurrence_eq
#check @TuzaBound.fixed_point_recurrence
#check @TuzaBound.IsValidInfiniteHierarchyPoint
#check @TuzaBound.infinite_depth_lp_upper
#check @TuzaBound.infinite_depth_lp_attained
#check @TuzaBound.infinite_depth_lp_exact_699_250

#print axioms TuzaBound.book2_le_book3
#print axioms TuzaBound.fixed_point_recurrence_eq
#print axioms TuzaBound.fixed_point_recurrence
#print axioms TuzaBound.infinite_depth_lp_upper
#print axioms TuzaBound.infinite_depth_lp_attained
#print axioms TuzaBound.infinite_depth_lp_exact_699_250

-- 8. Exact 81/29 LP Barrier, Primal & Dual Uniqueness, Conditional Slices, and Tightness Families (ExtremalAndDuality.lean)
#check @TuzaBound.IsValidInfiniteHierarchyPoint8129
#check @TuzaBound.primalP8129
#check @TuzaBound.primalU8129
#check @TuzaBound.infinite_depth_lp_81_29_upper_with_slack
#check @TuzaBound.infinite_depth_lp_81_29_upper_with_d_slack
#check @TuzaBound.infinite_depth_lp_81_29_upper
#check @TuzaBound.bluePrefix_primalP8129_succ
#check @TuzaBound.infinite_depth_lp_81_29_attained
#check @TuzaBound.primal8129_satisfies_tuza_S
#check @TuzaBound.infinite_depth_lp_81_29_exact
#check @TuzaBound.infinite_depth_lp_81_29_primal_unique
#check @TuzaBound.dual_certificate_81_29_unique
#check @TuzaBound.Construction.full_book_cover_unrelaxed
#check @TuzaBound.Construction.opposite_elimination_cover_unrelaxed
#check @TuzaBound.Construction.transversalNumber_le_add_specialFamily_unrelaxed
#check @TuzaBound.Construction.unmerged_cover_6a_unrelaxed
#check @TuzaBound.Construction.unmerged_cover_6b_unrelaxed
#check @TuzaBound.Construction.unmerged_cover_6c_unrelaxed
#check @TuzaBound.Construction.second_card_le_typeTwo_card
#check @TuzaBound.Construction.third_priv_card_le_third_card
#check @TuzaBound.Construction.second_priv_card_le_second_card
#check @TuzaBound.Construction.third_card_eq_zero_of_second_eq_zero
#check @TuzaBound.Construction.bound_81_29_full_slack
#check @TuzaBound.Construction.bound_81_29_with_d_slack
#check @TuzaBound.Construction.bound_36_13_parametrized
#check @TuzaBound.Construction.bound_zero_privPages
#check @TuzaBound.Construction.bound_282_101_parametrized
#check @TuzaBound.Construction.bound_zero_helperRoots
#check @TuzaBound.Construction.bound_zero_typeOne
#check @TuzaBound.Construction.bound_zero_second
#check @TuzaBound.Construction.bound_zero_typeTwo
#check @TuzaBound.Construction.bound_zero_typeOne_zero_privPages
#check @TuzaBound.Construction.bound_zero_third_zero_privPages
#check @TuzaBound.Construction.bound_zero_third_zero_helperRoots
#check @TuzaBound.disjointCopy
#check @TuzaBound.copyVertEmb
#check @TuzaBound.copyEdgeEmb
#check @TuzaBound.copyTriEmb
#check @TuzaBound.copyEdgeEmb_apply
#check @TuzaBound.copyTriEmb_apply
#check @TuzaBound.copyEdgeEmb_disjoint
#check @TuzaBound.copyTriEmb_triangleEdges
#check @TuzaBound.copyTriEmb_mem_graphTriangles
#check @TuzaBound.mem_graphTriangles_disjointCopy
#check @TuzaBound.copyTriEmb_disjoint_of_ne
#check @TuzaBound.nu_disjointCopy
#check @TuzaBound.tau_disjointCopy
#check @TuzaBound.disjointK4
#check @TuzaBound.nu_disjointK4
#check @TuzaBound.tau_disjointK4
#check @TuzaBound.tuza_tight_disjointK4
#check @TuzaBound.complete5_edge_card
#check @TuzaBound.nu_complete5
#check @TuzaBound.mantel_five
#check @TuzaBound.tau_complete5
#check @TuzaBound.tuza_tight_complete5
#check @TuzaBound.disjointK5
#check @TuzaBound.nu_disjointK5
#check @TuzaBound.tau_disjointK5
#check @TuzaBound.tuza_tight_disjointK5

#print axioms TuzaBound.infinite_depth_lp_81_29_upper_with_slack
#print axioms TuzaBound.infinite_depth_lp_81_29_upper_with_d_slack
#print axioms TuzaBound.infinite_depth_lp_81_29_upper
#print axioms TuzaBound.bluePrefix_primalP8129_succ
#print axioms TuzaBound.infinite_depth_lp_81_29_attained
#print axioms TuzaBound.primal8129_satisfies_tuza_S
#print axioms TuzaBound.infinite_depth_lp_81_29_exact
#print axioms TuzaBound.infinite_depth_lp_81_29_primal_unique
#print axioms TuzaBound.dual_certificate_81_29_unique
#print axioms TuzaBound.Construction.full_book_cover_unrelaxed
#print axioms TuzaBound.Construction.opposite_elimination_cover_unrelaxed
#print axioms TuzaBound.Construction.transversalNumber_le_add_specialFamily_unrelaxed
#print axioms TuzaBound.Construction.unmerged_cover_6a_unrelaxed
#print axioms TuzaBound.Construction.unmerged_cover_6b_unrelaxed
#print axioms TuzaBound.Construction.unmerged_cover_6c_unrelaxed
#print axioms TuzaBound.Construction.second_card_le_typeTwo_card
#print axioms TuzaBound.Construction.third_priv_card_le_third_card
#print axioms TuzaBound.Construction.second_priv_card_le_second_card
#print axioms TuzaBound.Construction.third_card_eq_zero_of_second_eq_zero
#print axioms TuzaBound.Construction.bound_81_29_full_slack
#print axioms TuzaBound.Construction.bound_81_29_with_d_slack
#print axioms TuzaBound.Construction.bound_36_13_parametrized
#print axioms TuzaBound.Construction.bound_zero_privPages
#print axioms TuzaBound.Construction.bound_282_101_parametrized
#print axioms TuzaBound.Construction.bound_zero_helperRoots
#print axioms TuzaBound.Construction.bound_zero_typeOne
#print axioms TuzaBound.Construction.bound_zero_second
#print axioms TuzaBound.Construction.bound_zero_typeTwo
#print axioms TuzaBound.Construction.bound_zero_typeOne_zero_privPages
#print axioms TuzaBound.Construction.bound_zero_third_zero_privPages
#print axioms TuzaBound.Construction.bound_zero_third_zero_helperRoots
#print axioms TuzaBound.copyEdgeEmb_apply
#print axioms TuzaBound.copyTriEmb_apply
#print axioms TuzaBound.copyEdgeEmb_disjoint
#print axioms TuzaBound.copyTriEmb_triangleEdges
#print axioms TuzaBound.copyTriEmb_mem_graphTriangles
#print axioms TuzaBound.mem_graphTriangles_disjointCopy
#print axioms TuzaBound.copyTriEmb_disjoint_of_ne
#print axioms TuzaBound.nu_disjointCopy
#print axioms TuzaBound.tau_disjointCopy
#print axioms TuzaBound.nu_disjointK4
#print axioms TuzaBound.tau_disjointK4
#print axioms TuzaBound.tuza_tight_disjointK4
#print axioms TuzaBound.complete5_edge_card
#print axioms TuzaBound.nu_complete5
#print axioms TuzaBound.mantel_five
#print axioms TuzaBound.tau_complete5
#print axioms TuzaBound.tuza_tight_complete5
#print axioms TuzaBound.nu_disjointK5
#print axioms TuzaBound.tau_disjointK5
#print axioms TuzaBound.tuza_tight_disjointK5

-- 9. Corollary 3: Strict Finite-Graph Slack & Connected-Component Strengthening (Strictness.lean)
#check @TuzaBound.lt_finiteAverage_of_le_of_exists_lt
#check @TuzaBound.cutCover_const_false
#check @TuzaBound.erase_old_covers
#check @TuzaBound.HelperArborescence.remaining_helper_random_cover_avg_le
#check @TuzaBound.HelperArborescence.remaining_helper_random_cover_unrelaxed_strict
#check @TuzaBound.HelperArborescence.helper_arborescence_random_cover_unrelaxed_strict
#check @TuzaBound.Construction.bound_81_29_full_slack_strict
#check @TuzaBound.triangles_bound_81_29_strict
#check @TuzaBound.tuza_bound_81_29_strict
#check @TuzaBound.tuza_bound_81_29_strict_sub
#check @TuzaBound.triangleBearingComponents
#check @TuzaBound.tuza_bound_81_29_components
#check @TuzaBound.tuza_bound_81_29_components_sub
#check @TuzaBound.cor_strict

#print axioms TuzaBound.lt_finiteAverage_of_le_of_exists_lt
#print axioms TuzaBound.cutCover_const_false
#print axioms TuzaBound.erase_old_covers
#print axioms TuzaBound.HelperArborescence.remaining_helper_random_cover_avg_le
#print axioms TuzaBound.HelperArborescence.remaining_helper_random_cover_unrelaxed_strict
#print axioms TuzaBound.HelperArborescence.helper_arborescence_random_cover_unrelaxed_strict
#print axioms TuzaBound.Construction.bound_81_29_full_slack_strict
#print axioms TuzaBound.triangles_bound_81_29_strict
#print axioms TuzaBound.tuza_bound_81_29_strict
#print axioms TuzaBound.tuza_bound_81_29_strict_sub
#print axioms TuzaBound.tuza_bound_81_29_components
#print axioms TuzaBound.tuza_bound_81_29_components_sub
#print axioms TuzaBound.cor_strict

-- 10. Proposition 11(i): Companion 32-Vertex Gadget H_{14,3,1} (Gadget.lean)
#check @TuzaBound.Gadget.gadgetGraph
#check @TuzaBound.Gadget.gadgetRed_card
#check @TuzaBound.Gadget.gadgetBlue_card
#check @TuzaBound.Gadget.gadgetRed_disjoint_blue
#check @TuzaBound.Gadget.gadgetGraph_edge_card
#check @TuzaBound.Gadget.gadgetGraph_triangle_card
#check @TuzaBound.Gadget.gadgetGraph_colored
#check @TuzaBound.Gadget.nu_gadgetGraph
#check @TuzaBound.Gadget.tau_gadgetGraph
#check @TuzaBound.Gadget.gadgetP0_maximum
#check @TuzaBound.Gadget.gadgetP0_private_card
#check @TuzaBound.Gadget.gadgetP1_maximum
#check @TuzaBound.Gadget.gadgetP1_private_card
#check @TuzaBound.Gadget.gadgetP2_maximum
#check @TuzaBound.Gadget.gadgetP2_private_card
#check @TuzaBound.Gadget.prop_gadget_part_i

#print axioms TuzaBound.Gadget.gadgetRed_card
#print axioms TuzaBound.Gadget.gadgetBlue_card
#print axioms TuzaBound.Gadget.gadgetRed_disjoint_blue
#print axioms TuzaBound.Gadget.gadgetGraph_edge_card
#print axioms TuzaBound.Gadget.gadgetGraph_triangle_card
#print axioms TuzaBound.Gadget.gadgetGraph_colored
#print axioms TuzaBound.Gadget.nu_gadgetGraph
#print axioms TuzaBound.Gadget.tau_gadgetGraph
#print axioms TuzaBound.Gadget.gadgetP0_maximum
#print axioms TuzaBound.Gadget.gadgetP0_private_card
#print axioms TuzaBound.Gadget.gadgetP1_maximum
#print axioms TuzaBound.Gadget.gadgetP1_private_card
#print axioms TuzaBound.Gadget.gadgetP2_maximum
#print axioms TuzaBound.Gadget.gadgetP2_private_card
#print axioms TuzaBound.Gadget.prop_gadget_part_i

-- 11. Proposition 11(ii): Real LP ablations, deletions, slices and primal uniqueness,
--     rational dual slack identity and Wang-point gaps (LPCertificates.lean)
#check @TuzaBound.LPCertificates.ablation_699_250
#check @TuzaBound.LPCertificates.ablation_3687_1319
#check @TuzaBound.LPCertificates.ablation_109_39
#check @TuzaBound.LPCertificates.ablation_4071_1457
#check @TuzaBound.LPCertificates.ablation_81_29
#check @TuzaBound.LPCertificates.del_row3_opt
#check @TuzaBound.LPCertificates.del_row4dd_opt
#check @TuzaBound.LPCertificates.del_row5_opt
#check @TuzaBound.LPCertificates.del_row5dd_opt
#check @TuzaBound.LPCertificates.del_row6a_opt
#check @TuzaBound.LPCertificates.del_row6b_opt
#check @TuzaBound.LPCertificates.del_row6c_opt
#check @TuzaBound.LPCertificates.slice_hh_zero
#check @TuzaBound.LPCertificates.slice_d_hh_zero
#check @TuzaBound.LPCertificates.slice_h_zero
#check @TuzaBound.LPCertificates.slice_d_h_zero
#check @TuzaBound.LPCertificates.slice_c_zero
#check @TuzaBound.LPCertificates.slice_a_zero
#check @TuzaBound.LPCertificates.slice_a_h_zero
#check @TuzaBound.LPCertificates.slice_b_zero
#check @TuzaBound.LPCertificates.neutral_slices_81_29
#check @TuzaBound.LPCertificates.finite_primal_face_unique
#check @TuzaBound.LPCertificates.dual_uniqueness_slack_identity
#check @TuzaBound.LPCertificates.wang_point_and_gaps

#print axioms TuzaBound.LPCertificates.ablation_699_250
#print axioms TuzaBound.LPCertificates.ablation_3687_1319
#print axioms TuzaBound.LPCertificates.ablation_109_39
#print axioms TuzaBound.LPCertificates.ablation_4071_1457
#print axioms TuzaBound.LPCertificates.ablation_81_29
#print axioms TuzaBound.LPCertificates.del_row3_opt
#print axioms TuzaBound.LPCertificates.del_row4dd_opt
#print axioms TuzaBound.LPCertificates.del_row5_opt
#print axioms TuzaBound.LPCertificates.del_row5dd_opt
#print axioms TuzaBound.LPCertificates.del_row6a_opt
#print axioms TuzaBound.LPCertificates.del_row6b_opt
#print axioms TuzaBound.LPCertificates.del_row6c_opt
#print axioms TuzaBound.LPCertificates.slice_hh_zero
#print axioms TuzaBound.LPCertificates.slice_d_hh_zero
#print axioms TuzaBound.LPCertificates.slice_h_zero
#print axioms TuzaBound.LPCertificates.slice_d_h_zero
#print axioms TuzaBound.LPCertificates.slice_c_zero
#print axioms TuzaBound.LPCertificates.slice_a_zero
#print axioms TuzaBound.LPCertificates.slice_a_h_zero
#print axioms TuzaBound.LPCertificates.slice_b_zero
#print axioms TuzaBound.LPCertificates.neutral_slices_81_29
#print axioms TuzaBound.LPCertificates.finite_primal_face_unique
#print axioms TuzaBound.LPCertificates.dual_uniqueness_slack_identity
#print axioms TuzaBound.LPCertificates.wang_point_and_gaps

-- 12. Proposition 11(iii): Exhaustive Two-Book Set-Partition Checks (TwoBookPartitions.lean)
#check @TuzaBound.TwoBookPartitions.bell_10_card
#check @TuzaBound.TwoBookPartitions.nonPrivate10_admissible_card
#check @TuzaBound.TwoBookPartitions.nonPrivate10_no_obstruction
#check @TuzaBound.TwoBookPartitions.bell_9_card
#check @TuzaBound.TwoBookPartitions.root9_admissible_card
#check @TuzaBound.TwoBookPartitions.root9_no_obstruction
#check @TuzaBound.TwoBookPartitions.prop_gadget_part_iii

#print axioms TuzaBound.TwoBookPartitions.bell_10_card
#print axioms TuzaBound.TwoBookPartitions.nonPrivate10_admissible_card
#print axioms TuzaBound.TwoBookPartitions.nonPrivate10_no_obstruction
#print axioms TuzaBound.TwoBookPartitions.bell_9_card
#print axioms TuzaBound.TwoBookPartitions.root9_admissible_card
#print axioms TuzaBound.TwoBookPartitions.root9_no_obstruction
#print axioms TuzaBound.TwoBookPartitions.prop_gadget_part_iii

-- 13. Proposition 11: named graph, assembled LP statement, set partitions
#check @TuzaBound.Gadget.gadgetGraph_no_isolated
#check @TuzaBound.Gadget.gadgetGraph_prop11i
#check @TuzaBound.Gadget.gadgetGraph_cover_formulas
#check @TuzaBound.LPCertificates.ray_sevenRow
#check @TuzaBound.LPCertificates.wang_point_rows
#check @TuzaBound.LPCertificates.lp_max_seven_unique
#check @TuzaBound.LPCertificates.Certifies.bound
#check @TuzaBound.LPCertificates.prop11_ii
#check @TuzaBound.TwoBookPartitions.rgsEquivSetoid
#check @TuzaBound.TwoBookPartitions.card_setPartitions_ten
#check @TuzaBound.TwoBookPartitions.card_setPartitions_nine
#check @TuzaBound.TwoBookPartitions.card_nonPrivate_admissible
#check @TuzaBound.TwoBookPartitions.card_root_admissible
#check @TuzaBound.TwoBookPartitions.nonPrivate_exchange
#check @TuzaBound.TwoBookPartitions.root_exchange
#check @TuzaBound.TwoBookPartitions.prop11_iii
#check @TuzaBound.prop_gadget
#check @TuzaBound.prop_gadget_part_ii

#print axioms TuzaBound.Gadget.gadgetGraph_no_isolated
#print axioms TuzaBound.Gadget.gadgetGraph_prop11i
#print axioms TuzaBound.Gadget.gadgetGraph_cover_formulas
#print axioms TuzaBound.LPCertificates.ray_sevenRow
#print axioms TuzaBound.LPCertificates.wang_point_rows
#print axioms TuzaBound.LPCertificates.lp_max_seven_unique
#print axioms TuzaBound.LPCertificates.Certifies.bound
#print axioms TuzaBound.LPCertificates.prop11_ii
#print axioms TuzaBound.TwoBookPartitions.rgsEquivSetoid
#print axioms TuzaBound.TwoBookPartitions.card_setPartitions_ten
#print axioms TuzaBound.TwoBookPartitions.card_setPartitions_nine
#print axioms TuzaBound.TwoBookPartitions.card_nonPrivate_admissible
#print axioms TuzaBound.TwoBookPartitions.card_root_admissible
#print axioms TuzaBound.TwoBookPartitions.nonPrivate_exchange
#print axioms TuzaBound.TwoBookPartitions.root_exchange
#print axioms TuzaBound.TwoBookPartitions.prop11_iii
#print axioms TuzaBound.prop_gadget
#print axioms TuzaBound.prop_gadget_part_ii

-- 14. Remaining public theorems in TuzaBound closure (full Verify.lean coverage)
#print axioms TuzaBound.Arborescence.childrenOf_pairwise_disjoint
#print axioms TuzaBound.Arborescence.mem_basin
#print axioms TuzaBound.Arborescence.mem_childrenOf
#print axioms TuzaBound.Arborescence.one_le_card_basin
#print axioms TuzaBound.Arborescence.self_mem_basin
#print axioms TuzaBound.Book.cover_card_add_pages_card_le_four
#print axioms TuzaBound.Book.cover_double
#print axioms TuzaBound.Book.cutEvent_average
#print axioms TuzaBound.Book.exists_double_of_opposite
#print axioms TuzaBound.Book.exists_representation
#print axioms TuzaBound.Book.meets_cover_of_not_disjoint
#print axioms TuzaBound.Book.opposite_double
#print axioms TuzaBound.Book.page_isTriangle
#print axioms TuzaBound.Book.pages_card
#print axioms TuzaBound.Book.pages_card_le_three
#print axioms TuzaBound.Book.pages_card_of_opposite
#print axioms TuzaBound.Book.pages_ne
#print axioms TuzaBound.Book.pages_nonempty
#print axioms TuzaBound.Book.spine_mem_page
#print axioms TuzaBound.Books.card_choice
#print axioms TuzaBound.Books.choice_injective
#print axioms TuzaBound.Books.choice_isMaximumPacking
#print axioms TuzaBound.Books.choice_isPacking
#print axioms TuzaBound.Books.choices_pairwise_disjoint
#print axioms TuzaBound.Books.everyChoiceMeets_of_maximum
#print axioms TuzaBound.Books.exists_book_all_pages_meet
#print axioms TuzaBound.Books.exists_book_all_pages_meet_of_maximum
#print axioms TuzaBound.Books.exists_choice
#print axioms TuzaBound.Books.mem_choice
#print axioms TuzaBound.Books.page_subset_support
#print axioms TuzaBound.ColoredFamily.member_blue_card
#print axioms TuzaBound.ColoredFamily.member_nonempty
#print axioms TuzaBound.ColoredFamily.red_eq_singleton
#print axioms TuzaBound.ColoredFamily.residual
#print axioms TuzaBound.ColoredFamily.subfamily
#print axioms TuzaBound.Construction.card_newEdges
#print axioms TuzaBound.Construction.exists_fourth_cover
#print axioms TuzaBound.Construction.exists_full_book_cover
#print axioms TuzaBound.Construction.exists_lifted_special_cover
#print axioms TuzaBound.Construction.first_packing
#print axioms TuzaBound.Construction.first_rest_card_le
#print axioms TuzaBound.Construction.inter_oldRemaining
#print axioms TuzaBound.Construction.newEdges_disjoint_old
#print axioms TuzaBound.Construction.newEdges_eq_red_typeTwo
#print axioms TuzaBound.Construction.newEdges_not_diag
#print axioms TuzaBound.Construction.newEdges_subset_remaining
#print axioms TuzaBound.Construction.oldRemaining_card
#print axioms TuzaBound.Construction.oldRemaining_subset_remaining
#print axioms TuzaBound.Construction.old_not_diag
#print axioms TuzaBound.Construction.old_subset_edges
#print axioms TuzaBound.Construction.remaining_new_le_one
#print axioms TuzaBound.Construction.remaining_oldRemaining_ge_two
#print axioms TuzaBound.Construction.remaining_old_ge_two
#print axioms TuzaBound.Construction.remaining_sdiff_oldRemaining
#print axioms TuzaBound.Construction.rest_covers
#print axioms TuzaBound.Construction.rest_packing
#print axioms TuzaBound.Construction.rest_red_eq_sdiff
#print axioms TuzaBound.Construction.rest_support_subset
#print axioms TuzaBound.Construction.specialFamily_colored
#print axioms TuzaBound.Construction.specialFamily_eq_residual
#print axioms TuzaBound.Construction.specialFamily_subset_triangles
#print axioms TuzaBound.Construction.specialFamily_subset_typeTwo
#print axioms TuzaBound.Construction.specialFamily_subset_typeTwo_residual
#print axioms TuzaBound.Construction.special_edges_subset
#print axioms TuzaBound.Construction.transversalNumber_le_add_specialFamily
#print axioms TuzaBound.Construction.typeFamily_oldRemaining
#print axioms TuzaBound.Construction.typeTwoSpine_mem
#print axioms TuzaBound.Construction.typeTwo_maximum
#print axioms TuzaBound.Construction.typeTwo_red_card
#print axioms TuzaBound.Construction.typeTwo_red_nonempty
#print axioms TuzaBound.Construction.typeTwo_subset_rest
#print axioms TuzaBound.FirstCover.book_inter_parent_subset
#print axioms TuzaBound.FirstCover.child_not_parent
#print axioms TuzaBound.FirstCover.children_biUnion
#print axioms TuzaBound.FirstCover.children_card_le_one
#print axioms TuzaBound.FirstCover.children_pairwise_disjoint
#print axioms TuzaBound.FirstCover.choices_maximum
#print axioms TuzaBound.FirstCover.everyChoiceMeets
#print axioms TuzaBound.FirstCover.exists_first_cover
#print axioms TuzaBound.FirstCover.exists_parent
#print axioms TuzaBound.FirstCover.mem_children
#print axioms TuzaBound.FirstCover.mem_pages
#print axioms TuzaBound.FirstCover.old_inter_nonempty
#print axioms TuzaBound.FirstCover.owner_unique
#print axioms TuzaBound.FirstCover.pages_card_le_two
#print axioms TuzaBound.FirstCover.pages_common_edge
#print axioms TuzaBound.FirstCover.pages_nonempty
#print axioms TuzaBound.FirstCover.pages_subset_family
#print axioms TuzaBound.FirstCover.parent_injective
#print axioms TuzaBound.FirstCover.parent_not_child
#print axioms TuzaBound.FirstCover.parent_spec
#print axioms TuzaBound.FirstCover.parent_unique
#print axioms TuzaBound.FirstCover.sum_children_card
#print axioms TuzaBound.FirstCover.sum_pages_card
#print axioms TuzaBound.FirstCover.supports_disjoint
#print axioms TuzaBound.FirstCover.transversalNumber_add_typeOne_packing_le
#print axioms TuzaBound.Gadget.gadgetF1_eq
#print axioms TuzaBound.Gadget.gadgetF2_eq_gadgetP2
#print axioms TuzaBound.Gadget.gadgetP0_card
#print axioms TuzaBound.Gadget.gadgetP0_packing
#print axioms TuzaBound.Gadget.gadgetP1_card
#print axioms TuzaBound.Gadget.gadgetP1_packing
#print axioms TuzaBound.Gadget.gadgetP2_card
#print axioms TuzaBound.Gadget.gadgetRed_covers
#print axioms TuzaBound.Gadget.gadgetTris_card
#print axioms TuzaBound.Gadget.graphEdges_gadgetGraph
#print axioms TuzaBound.Gadget.graphTriangles_gadgetGraph
#print axioms TuzaBound.Gadget.mem_gadgetBlue_iff
#print axioms TuzaBound.Gadget.mem_gadgetRed_iff
#print axioms TuzaBound.HelperArborescence.card_edgeVerts_le_two
#print axioms TuzaBound.HelperArborescence.exists_book_with_spine
#print axioms TuzaBound.HelperArborescence.mem_edgeVerts
#print axioms TuzaBound.HelperArborescence.pair_spokes_forced
#print axioms TuzaBound.HelperArborescence.spokes_disjoint
#print axioms TuzaBound.HelperArborescence.support_book_not_old_eq_spine
#print axioms TuzaBound.HelperArborescence.third_vertex_spokes_oldRemaining
#print axioms TuzaBound.IsCover.inter_support
#print axioms TuzaBound.IsCover.mono
#print axioms TuzaBound.IsCover.mono_family
#print axioms TuzaBound.IsCover.number_le
#print axioms TuzaBound.IsCover.sdiff_privateRed
#print axioms TuzaBound.IsLexMaximumPacking.meets_support
#print axioms TuzaBound.IsLexMaximumPacking.of_same_counts
#print axioms TuzaBound.IsLexMaximumPacking.support_covers
#print axioms TuzaBound.IsLexMaximumPacking.typePart_maximum
#print axioms TuzaBound.IsMaximumPacking.card_eq
#print axioms TuzaBound.IsMaximumPacking.meets_support
#print axioms TuzaBound.IsMaximumPacking.support_covers
#print axioms TuzaBound.IsPacking.blueEdges_disjoint_parent_support
#print axioms TuzaBound.IsPacking.card_blueEdges
#print axioms TuzaBound.IsPacking.card_le
#print axioms TuzaBound.IsPacking.card_redEdges
#print axioms TuzaBound.IsPacking.card_support
#print axioms TuzaBound.IsPacking.card_support_uniform
#print axioms TuzaBound.IsPacking.disjoint_support_erase
#print axioms TuzaBound.IsPacking.maximum_of_card_eq
#print axioms TuzaBound.IsPacking.mono_family
#print axioms TuzaBound.IsPacking.redEdges_subset_parent
#print axioms TuzaBound.IsPacking.red_inter_injective
#print axioms TuzaBound.IsPacking.subfamily
#print axioms TuzaBound.IsPacking.support_inter_parent_eq_redEdges
#print axioms TuzaBound.IsPacking.union
#print axioms TuzaBound.IsTriangle.card_eq_three
#print axioms TuzaBound.IsTriangle.edges_incident
#print axioms TuzaBound.IsTriangle.eq_of_spokes
#print axioms TuzaBound.IsTriangle.eq_of_two_common_edges
#print axioms TuzaBound.IsTriangle.exists_noncrossing
#print axioms TuzaBound.IsTriangle.exists_third_of_mem
#print axioms TuzaBound.IsTriangle.inter_card_le_one
#print axioms TuzaBound.IsTriangle.ne_of_mem
#print axioms TuzaBound.IsTriangle.not_mem_diag
#print axioms TuzaBound.LPCertificates.certifies_slice_a_h_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_a_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_b_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_c_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_d_h_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_d_hh_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_h_zero
#print axioms TuzaBound.LPCertificates.certifies_slice_hh_zero
#print axioms TuzaBound.LPCertificates.feasible_sevenRows_iff
#print axioms TuzaBound.LPCertificates.feasible_sixRows_iff
#print axioms TuzaBound.LPCertificates.lp_max_drop_row3
#print axioms TuzaBound.LPCertificates.lp_max_drop_row4dd
#print axioms TuzaBound.LPCertificates.lp_max_drop_row5
#print axioms TuzaBound.LPCertificates.lp_max_drop_row5dd
#print axioms TuzaBound.LPCertificates.lp_max_drop_row6a
#print axioms TuzaBound.LPCertificates.lp_max_drop_row6b
#print axioms TuzaBound.LPCertificates.lp_max_drop_row6c
#print axioms TuzaBound.LPCertificates.lp_max_ladder_five
#print axioms TuzaBound.LPCertificates.lp_max_ladder_four
#print axioms TuzaBound.LPCertificates.lp_max_ladder_one
#print axioms TuzaBound.LPCertificates.lp_max_ladder_three
#print axioms TuzaBound.LPCertificates.lp_max_ladder_two
#print axioms TuzaBound.LPCertificates.lp_max_neutral_d
#print axioms TuzaBound.LPCertificates.lp_max_neutral_h0
#print axioms TuzaBound.LPCertificates.lp_max_neutral_h1
#print axioms TuzaBound.LPCertificates.lp_max_slice_a_h_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_a_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_b_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_c_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_d_h_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_d_hh_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_h_zero
#print axioms TuzaBound.LPCertificates.lp_max_slice_hh_zero
#print axioms TuzaBound.LPCertificates.wang_point_rows_scaled
#print axioms TuzaBound.Layered.book_inter_parent_subset
#print axioms TuzaBound.Layered.children_card_le_one
#print axioms TuzaBound.Layered.children_nonempty_iff_paired
#print axioms TuzaBound.Layered.choices_maximum
#print axioms TuzaBound.Layered.exists_parent
#print axioms TuzaBound.Layered.mem_children
#print axioms TuzaBound.Layered.mem_pairedParents
#print axioms TuzaBound.Layered.mem_twoLayerPages
#print axioms TuzaBound.Layered.pages_card_paired
#print axioms TuzaBound.Layered.pages_card_unpaired
#print axioms TuzaBound.Layered.pages_eq_pair
#print axioms TuzaBound.Layered.pages_eq_singleton_unpaired
#print axioms TuzaBound.Layered.pages_members_nonempty
#print axioms TuzaBound.Layered.pages_nonempty
#print axioms TuzaBound.Layered.pages_subset_family
#print axioms TuzaBound.Layered.pairedParents_card
#print axioms TuzaBound.Layered.pairedParents_eq_image
#print axioms TuzaBound.Layered.pairedParents_subset
#print axioms TuzaBound.Layered.parent_injective
#print axioms TuzaBound.Layered.parent_not_child
#print axioms TuzaBound.Layered.parent_spec
#print axioms TuzaBound.Layered.parent_unique
#print axioms TuzaBound.Layered.residual_member_not_parent
#print axioms TuzaBound.Layered.residual_packing_card_le
#print axioms TuzaBound.Layered.supports_disjoint
#print axioms TuzaBound.Layered.unique_red_parent_unpaired
#print axioms TuzaBound.OppositeEdges.book_child_private
#print axioms TuzaBound.OppositeEdges.count_books_le_privateRed
#print axioms TuzaBound.OppositeEdges.pair_mem_privateRed
#print axioms TuzaBound.OppositeEdges.pair_unique_in_special
#print axioms TuzaBound.OppositeEdges.random_books_card_le_privateRed
#print axioms TuzaBound.OppositeEdges.special_member_not_typeTwo
#print axioms TuzaBound.OppositeElimination.activePages_add_privZeroPages_card
#print axioms TuzaBound.OppositeElimination.activePages_packing
#print axioms TuzaBound.OppositeElimination.activePages_subset_Q
#print axioms TuzaBound.OppositeElimination.blue_candidate_in_remaining
#print axioms TuzaBound.OppositeElimination.coreBase_card_le
#print axioms TuzaBound.OppositeElimination.coreBook_inter_rest_subset
#print axioms TuzaBound.OppositeElimination.coreChoices_lexMaximum
#print axioms TuzaBound.OppositeElimination.coreEveryChoiceMeets
#print axioms TuzaBound.OppositeElimination.corePage_typeTwo_iff_parent
#print axioms TuzaBound.OppositeElimination.corePages_subset_family
#print axioms TuzaBound.OppositeElimination.coreSupports_disjoint
#print axioms TuzaBound.OppositeElimination.mem_activePages_iff
#print axioms TuzaBound.OppositeElimination.mem_pairedRest
#print axioms TuzaBound.OppositeElimination.mem_rootPages
#print axioms TuzaBound.OppositeElimination.newEdges_subset_coreBase
#print axioms TuzaBound.OppositeElimination.nonprivate_third_vertex
#print axioms TuzaBound.OppositeElimination.oppOutEdges_card_le
#print axioms TuzaBound.OppositeElimination.pairedRest_card
#print axioms TuzaBound.OppositeElimination.pairedRest_subset_rest
#print axioms TuzaBound.OppositeElimination.pairedRest_subset_typeTwo
#print axioms TuzaBound.OppositeElimination.paired_book_geometry
#print axioms TuzaBound.OppositeElimination.privZeroPages_subset_Q
#print axioms TuzaBound.OppositeElimination.remainingCoreCover_card_le
#print axioms TuzaBound.OppositeElimination.special_triangle_blue_and_disjoint
#print axioms TuzaBound.OppositeElimination.triangleEdges_swap_first
#print axioms TuzaBound.ThreeLayer.book_inter_rest_subset
#print axioms TuzaBound.ThreeLayer.child_actual
#print axioms TuzaBound.ThreeLayer.children_biUnion
#print axioms TuzaBound.ThreeLayer.children_card_le_one
#print axioms TuzaBound.ThreeLayer.children_pairwise_disjoint
#print axioms TuzaBound.ThreeLayer.children_union
#print axioms TuzaBound.ThreeLayer.choices_card
#print axioms TuzaBound.ThreeLayer.choices_lexMaximum
#print axioms TuzaBound.ThreeLayer.choices_packing
#print axioms TuzaBound.ThreeLayer.choices_typeTwo_card
#print axioms TuzaBound.ThreeLayer.everyChoiceMeets
#print axioms TuzaBound.ThreeLayer.exists_parent
#print axioms TuzaBound.ThreeLayer.exists_third_cover
#print axioms TuzaBound.ThreeLayer.mem_pages
#print axioms TuzaBound.ThreeLayer.overlapping_children_red_eq
#print axioms TuzaBound.ThreeLayer.owner_unique
#print axioms TuzaBound.ThreeLayer.page_typeTwo_iff_parent
#print axioms TuzaBound.ThreeLayer.pages_card_le_three
#print axioms TuzaBound.ThreeLayer.pages_common_edge
#print axioms TuzaBound.ThreeLayer.pages_nonempty
#print axioms TuzaBound.ThreeLayer.pages_subset_family
#print axioms TuzaBound.ThreeLayer.parent_mem_pages
#print axioms TuzaBound.ThreeLayer.parent_not_child
#print axioms TuzaBound.ThreeLayer.parent_typeTwo_iff_red_nonempty
#print axioms TuzaBound.ThreeLayer.rest_red_card_le_one
#print axioms TuzaBound.ThreeLayer.rest_red_eq_singleton
#print axioms TuzaBound.ThreeLayer.second_packing
#print axioms TuzaBound.ThreeLayer.second_third_disjoint
#print axioms TuzaBound.ThreeLayer.second_third_overlap_red
#print axioms TuzaBound.ThreeLayer.special_inter_rest
#print axioms TuzaBound.ThreeLayer.special_not_rest
#print axioms TuzaBound.ThreeLayer.sum_children_card
#print axioms TuzaBound.ThreeLayer.sum_pages_card
#print axioms TuzaBound.ThreeLayer.supports_disjoint
#print axioms TuzaBound.ThreeLayer.third_packing
#print axioms TuzaBound.TwoBookPartitions.IsRGS.eq_of_ker
#print axioms TuzaBound.TwoBookPartitions.card_filter_isRGS
#print axioms TuzaBound.TwoBookPartitions.card_rgsFrom
#print axioms TuzaBound.TwoBookPartitions.card_setoid_fin
#print axioms TuzaBound.TwoBookPartitions.classRep_eq_iff
#print axioms TuzaBound.TwoBookPartitions.classRep_idem
#print axioms TuzaBound.TwoBookPartitions.classRep_le
#print axioms TuzaBound.TwoBookPartitions.classRep_rel
#print axioms TuzaBound.TwoBookPartitions.funToRGSFrom_left_inv
#print axioms TuzaBound.TwoBookPartitions.isAdmissibleNonPrivate10_iff
#print axioms TuzaBound.TwoBookPartitions.isAdmissibleRoot9_iff
#print axioms TuzaBound.TwoBookPartitions.isRGSSuffix_zero_iff
#print axioms TuzaBound.TwoBookPartitions.isRGS_rgsOf
#print axioms TuzaBound.TwoBookPartitions.ker_rgsOf
#print axioms TuzaBound.TwoBookPartitions.mem_admissible10_of_rgs
#print axioms TuzaBound.TwoBookPartitions.mem_admissible9_of_rgs
#print axioms TuzaBound.TwoBookPartitions.mem_repsBelow
#print axioms TuzaBound.TwoBookPartitions.nonPrivateConfig_comp_iff
#print axioms TuzaBound.TwoBookPartitions.nonPrivateExchange_comp_iff
#print axioms TuzaBound.TwoBookPartitions.nonPrivate_no_obstruction
#print axioms TuzaBound.TwoBookPartitions.partitionNonPrivateConfig_ker
#print axioms TuzaBound.TwoBookPartitions.partitionNonPrivateExchange_ker
#print axioms TuzaBound.TwoBookPartitions.partitionRootConfig_ker
#print axioms TuzaBound.TwoBookPartitions.partitionRootExchange_ker
#print axioms TuzaBound.TwoBookPartitions.repsBelow_card_lt
#print axioms TuzaBound.TwoBookPartitions.repsBelow_card_lt_of_lt
#print axioms TuzaBound.TwoBookPartitions.rgsEquivSetoid_apply
#print axioms TuzaBound.TwoBookPartitions.rgsFromToFun_right_inv
#print axioms TuzaBound.TwoBookPartitions.rgsFromToFun_valid
#print axioms TuzaBound.TwoBookPartitions.rgsOf_eq_iff
#print axioms TuzaBound.TwoBookPartitions.rootConfig_comp_iff
#print axioms TuzaBound.TwoBookPartitions.rootExchange_comp_iff
#print axioms TuzaBound.TwoBookPartitions.root_no_obstruction
#print axioms TuzaBound.TwoLayer.book_blue_old
#print axioms TuzaBound.TwoLayer.book_child_of_opposite
#print axioms TuzaBound.TwoLayer.book_pages
#print axioms TuzaBound.TwoLayer.book_parent_mem
#print axioms TuzaBound.TwoLayer.book_single_fixedOld
#print axioms TuzaBound.TwoLayer.book_spine
#print axioms TuzaBound.TwoLayer.book_spine_mem
#print axioms TuzaBound.TwoLayer.books_disjoint
#print axioms TuzaBound.TwoLayer.books_everyChoiceMeets
#print axioms TuzaBound.TwoLayer.exists_book
#print axioms TuzaBound.TwoLayer.fixedOld_card
#print axioms TuzaBound.TwoLayer.fixedOld_subset
#print axioms TuzaBound.TwoLayer.oppositeBooks_card_le_privateRed
#print axioms TuzaBound.TwoLayer.pages_card_le_two
#print axioms TuzaBound.TwoLayer.pages_common_spine
#print axioms TuzaBound.TwoLayer.pages_subset
#print axioms TuzaBound.TwoLayer.remaining_random_cover
#print axioms TuzaBound.TwoLayer.residual_packing
#print axioms TuzaBound.blueEdges_disjoint_red
#print axioms TuzaBound.blueEdges_subset_support
#print axioms TuzaBound.bluePrefix_primalP_add_three
#print axioms TuzaBound.bluePrefix_primalP_one
#print axioms TuzaBound.bluePrefix_primalP_two
#print axioms TuzaBound.bluePrefix_succ
#print axioms TuzaBound.bluePrefix_zero
#print axioms TuzaBound.bookEvent_average_of_injective
#print axioms TuzaBound.bookFamilyCover_card
#print axioms TuzaBound.bookFamilyCover_covers
#print axioms TuzaBound.book_events_average_le
#print axioms TuzaBound.card_blueEdges_add_card_redEdges
#print axioms TuzaBound.card_le_book_events
#print axioms TuzaBound.card_sdiff_privateRed
#print axioms TuzaBound.componentSubgraph_edge_component
#print axioms TuzaBound.componentSubgraph_triangle_subset
#print axioms TuzaBound.componentSubgraph_triangles_disjoint
#print axioms TuzaBound.cover_union_residual
#print axioms TuzaBound.cutAddedEdges_inter_subset_noncrossing
#print axioms TuzaBound.cutAddedEdges_noncrossing
#print axioms TuzaBound.cutAddedEdges_subset
#print axioms TuzaBound.cutCover_card_le
#print axioms TuzaBound.cutCover_card_split_le
#print axioms TuzaBound.cutCover_charge_le
#print axioms TuzaBound.cutCover_subset
#print axioms TuzaBound.deleted_packing_card_add_le
#print axioms TuzaBound.disjoint_of_support_disjoint
#print axioms TuzaBound.exists_component_of_mem_graphTriangles
#print axioms TuzaBound.exists_first_cover_base
#print axioms TuzaBound.exists_le_sum_of_average_le
#print axioms TuzaBound.exists_lexMaximumPacking
#print axioms TuzaBound.exists_maximumPacking
#print axioms TuzaBound.exists_minimumCover
#print axioms TuzaBound.exists_minimumCover_subset_support
#print axioms TuzaBound.finiteAverage_add
#print axioms TuzaBound.finiteAverage_const
#print axioms TuzaBound.finiteAverage_equiv
#print axioms TuzaBound.finiteAverage_finset_sum
#print axioms TuzaBound.finiteAverage_mono
#print axioms TuzaBound.finiteAverage_prod_fst
#print axioms TuzaBound.finiteAverage_sum
#print axioms TuzaBound.graphTriangles_support_subset
#print axioms TuzaBound.isTriangle_triangleEdges
#print axioms TuzaBound.maximumPacking_old_nonempty
#print axioms TuzaBound.maximumPacking_spec
#print axioms TuzaBound.mem_blueEdges
#print axioms TuzaBound.mem_cutAddedEdges
#print axioms TuzaBound.mem_graphEdges
#print axioms TuzaBound.mem_oneRedTriangles
#print axioms TuzaBound.mem_oppositeBooks
#print axioms TuzaBound.mem_privateRedPages
#print axioms TuzaBound.mem_redEdges
#print axioms TuzaBound.mem_residual
#print axioms TuzaBound.mem_residual_blueEdges_iff
#print axioms TuzaBound.mem_support
#print axioms TuzaBound.mem_triangleBearingComponents_iff
#print axioms TuzaBound.mem_triangleEdges
#print axioms TuzaBound.mem_trianglesOn
#print axioms TuzaBound.mem_typeFamily
#print axioms TuzaBound.new_edge_forces_typeTwo
#print axioms TuzaBound.noncrossingEdge_average
#print axioms TuzaBound.noncrossingEdge_const_false
#print axioms TuzaBound.noncrossingEdge_pair
#print axioms TuzaBound.noncrossingEdges_average
#print axioms TuzaBound.noncrossingGraphEdges_average
#print axioms TuzaBound.nonempty_ne_of_disjoint
#print axioms TuzaBound.notMem_of_disjoint_support
#print axioms TuzaBound.nu_componentSubgraph_pos
#print axioms TuzaBound.old_card_ge_two_after_typeOne
#print axioms TuzaBound.oneRedTriangles_colored
#print axioms TuzaBound.oneRedTriangles_sdiff
#print axioms TuzaBound.oneRedTriangles_subset
#print axioms TuzaBound.packing_empty
#print axioms TuzaBound.packing_insert
#print axioms TuzaBound.pair_mem_graphEdges
#print axioms TuzaBound.paired_extra
#print axioms TuzaBound.paired_geometry
#print axioms TuzaBound.privateRedPages_subset
#print axioms TuzaBound.redEdges_disjoint_blueEdges
#print axioms TuzaBound.redEdges_eq_biUnion
#print axioms TuzaBound.redEdges_subset_red
#print axioms TuzaBound.redEdges_subset_support
#print axioms TuzaBound.redEdges_union_blueEdges
#print axioms TuzaBound.red_edges_eq
#print axioms TuzaBound.remaining_old_card
#print axioms TuzaBound.residual_inter_support_eq_inter_red
#print axioms TuzaBound.residual_new_edges_nonempty
#print axioms TuzaBound.residual_noncrossing_not_old
#print axioms TuzaBound.residual_red_subset_parent_red
#print axioms TuzaBound.selectedOld_average_le
#print axioms TuzaBound.selectedOld_card
#print axioms TuzaBound.selectedOld_const_false
#print axioms TuzaBound.selectedOld_eq_union_sdiff
#print axioms TuzaBound.selectedOld_subset_old
#print axioms TuzaBound.sum_nu_componentSubgraph_le
#print axioms TuzaBound.support_covers
#print axioms TuzaBound.support_insert
#print axioms TuzaBound.support_mono
#print axioms TuzaBound.tau_le_sum_tau_componentSubgraph
#print axioms TuzaBound.transversalNumber_le_add_residual
#print axioms TuzaBound.transversalNumber_le_three_packingNumber
#print axioms TuzaBound.triangleEdges_card
#print axioms TuzaBound.triangleEdges_disjoint_of_five_distinct
#print axioms TuzaBound.trianglesOn_card
#print axioms TuzaBound.trianglesOn_mono
#print axioms TuzaBound.trianglesOn_nonempty
#print axioms TuzaBound.trianglesOn_sdiff
#print axioms TuzaBound.typeFamily_sdiff
#print axioms TuzaBound.typeFamily_subset
#print axioms TuzaBound.typeOne_colored
#print axioms TuzaBound.typeTwo_colored
#print axioms TuzaBound.typeTwo_eq_oneRed
