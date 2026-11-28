/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.Main
public import TuzaBound.ExtremalAndDuality
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Corollary 3: Strict Finite-Graph Slack (`29 * τ(G) + 1 ≤ 81 * ν(G)` and Component Strengthening)

Formalizes Corollary 3 (`cor:strict`) of the companion paper in pure-kernel Lean 4:

1. **Constant-Coloring Strictness (`remaining_helper_random_cover_unrelaxed_strict`)**:
   Under the constant vertex coloring `χ₀ := fun _ => false`, every edge is noncrossing,
   so `selectedOld W O' χ₀ = O'` and `cutCover A' W O' χ₀ = O'`. Whenever `ν(G) > 0`,
   `|O'| = 3n - a ≥ 2n > 0`; deleting any edge `e₀ ∈ O'` still leaves a valid cover of
   `trianglesOn A'` because every triangle in `G'` uses at least two edges of `O'`.
   Hence `τ(G') + 1 ≤ |cutCover χ₀|` while `τ(G') ≤ |cutCover χ|` for every `χ`, giving
   strict inequality `τ(G') < bitAverage (|cutCover χ|)` and therefore
   `4 * τ(G) + 4 * |Q| + 1 ≤ 6 * n + 10 * a + 6 * b + |B_out|`.
2. **Part (a) (`tuza_bound_81_29_strict`)**:
   For every finite simple graph `G` with `0 < ν(G)`, `29 * τ(G) + 1 ≤ 81 * ν(G)`
   (equivalently `29 * τ(G) ≤ 81 * ν(G) - 1`).
3. **Part (b) (`tuza_bound_81_29_components`)**:
   If `triangleBearingComponents G` is the set of connected components of `G` containing
   at least one triangle, then `29 * τ(G) + (triangleBearingComponents G).card ≤ 81 * ν(G)`.
-/

@[expose] public section

namespace TuzaBound

open Finset
open scoped BigOperators

section StrictAveraging

/-- If a function on a nonempty finite type is everywhere `≥ c` and strictly `> c`
at some point `ω₀`, then its uniform average is strictly greater than `c`. -/
theorem lt_finiteAverage_of_le_of_exists_lt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℚ) (c : ℚ) (hle : ∀ ω, c ≤ f ω) (hlt : ∃ ω₀, c < f ω₀) :
    c < finiteAverage f := by
  obtain ⟨ω₀, hω₀⟩ := hlt
  have hpos : (0 : ℚ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  unfold finiteAverage
  rw [lt_div_iff₀ hpos]
  have hsum : ∑ _ : Ω, c < ∑ ω : Ω, f ω :=
    Finset.sum_lt_sum (fun ω _ => hle ω) ⟨ω₀, Finset.mem_univ ω₀, hω₀⟩
  simpa [mul_comm] using hsum

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Every edge is noncrossing under the constant `false` vertex coloring. -/
theorem noncrossingEdge_const_false (e : Sym2 V) :
    noncrossingEdge (fun _ : V => false) e := by
  refine Sym2.inductionOn e (fun u v => ?_)
  simp [noncrossingEdge_pair]

omit [Fintype V] in
/-- Under the constant `false` coloring, `selectedOld W O` equals `O` whenever `W ⊆ O`. -/
theorem selectedOld_const_false {W O : Finset (Sym2 V)} (hW : W ⊆ O) :
    selectedOld W O (fun _ : V => false) = O := by
  unfold selectedOld
  have hfilt : O.filter (noncrossingEdge (fun _ : V => false)) = O :=
    filter_true_of_mem (fun e _ => noncrossingEdge_const_false e)
  rw [hfilt, union_eq_right.mpr hW]

/-- Under the constant `false` coloring, `cutCover A W O` equals `O` whenever `W ⊆ O`
and every triangle on `A` has at least two edges in `O`. -/
theorem cutCover_const_false {A W O : Finset (Sym2 V)} (hW : W ⊆ O)
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card) :
    cutCover A W O (fun _ : V => false) = O := by
  have hsel : selectedOld W O (fun _ : V => false) = O := selectedOld_const_false hW
  have hres : residual (trianglesOn A) O = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTA, hdisj⟩ := mem_residual.mp hT
    have hcard := hOld T hTA
    have hempty : T ∩ O = ∅ := disjoint_iff_inter_eq_empty.mp hdisj
    rw [hempty, card_empty] at hcard
    omega
  have hadd : cutAddedEdges A W O (fun _ : V => false) = ∅ := by
    simp [cutAddedEdges, hsel, hres]
  simp [cutCover, hsel, hadd]

/-- Deleting any single edge from `O` still leaves a cover of `trianglesOn A`
when every triangle on `A` contains at least two edges of `O`. -/
theorem erase_old_covers {A O : Finset (Sym2 V)}
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card) (e₀ : Sym2 V) :
    IsCover (trianglesOn A) (O.erase e₀) := by
  intro T hT
  have heq : T ∩ O.erase e₀ = (T ∩ O).erase e₀ := by
    ext e
    simp only [mem_inter, mem_erase]
    tauto
  rw [heq]
  have hcard : 2 ≤ (T ∩ O).card := hOld T hT
  have hpos : 0 < ((T ∩ O).erase e₀).card := by
    by_cases hm : e₀ ∈ T ∩ O
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  exact card_pos.mp hpos

namespace HelperArborescence

variable {edges : Finset (Sym2 V)} (c : Construction edges)
variable {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)

include hQ in
/-- Strict version of the helper-arborescence random-cover estimate in `G'`
whenever `c.oldRemaining` is nonempty. -/
theorem remaining_helper_random_cover_unrelaxed_strict (hOne : c.oldRemaining.Nonempty) :
    4 * transversalNumber (trianglesOn c.remainingEdges) + 4 * Q.card + 1 ≤
      2 * c.oldRemaining.card + 6 * c.typeTwo.card +
        (helperRoots c hQ).card := by
  let A' := c.remainingEdges
  let O' := c.oldRemaining
  let W := TwoLayer.fixedOld c Q
  let f : (V → Bool) → ℚ := fun χ => ((cutCover A' W O' χ).card : ℚ)
  have hW : W ⊆ O' := TwoLayer.fixedOld_subset c
  have hOld : ∀ T ∈ trianglesOn A', 2 ≤ (T ∩ O').card :=
    fun _ hT => c.remaining_oldRemaining_ge_two hT
  have hle_all : ∀ χ : V → Bool, (transversalNumber (trianglesOn A') : ℚ) ≤ f χ := fun χ => by
    change (transversalNumber (trianglesOn A') : ℚ) ≤ ((cutCover A' W O' χ).card : ℚ)
    exact_mod_cast (cutCover_covers A' W O' χ).number_le
  obtain ⟨e₀, he₀⟩ := hOne
  have hlt_const : (transversalNumber (trianglesOn A') : ℚ) < f (fun _ => false) := by
    have hcov : IsCover (trianglesOn A') (O'.erase e₀) := erase_old_covers hOld e₀
    have hnum : transversalNumber (trianglesOn A') ≤ (O'.erase e₀).card := hcov.number_le
    have herase : (O'.erase e₀).card + 1 = O'.card := card_erase_add_one he₀
    have hcc : cutCover A' W O' (fun _ => false) = O' := cutCover_const_false hW hOld
    have hlt_nat : transversalNumber (trianglesOn A') < (cutCover A' W O' (fun _ => false)).card := by
      rw [hcc]; omega
    change (transversalNumber (trianglesOn A') : ℚ) < ((cutCover A' W O' (fun _ => false)).card : ℚ)
    exact_mod_cast hlt_nat
  have hlt_avg : (transversalNumber (trianglesOn A') : ℚ) < bitAverage f :=
    lt_finiteAverage_of_le_of_exists_lt f _ hle_all ⟨fun _ => false, hlt_const⟩
  have havg := remaining_helper_random_cover_avg_le c hQ
  have hfour_lt : (4 : ℚ) * transversalNumber (trianglesOn A') <
      2 * (O'.card : ℚ) + 2 * (W.card : ℚ) + 2 * (c.typeTwo.card : ℚ) +
        ((helperRoots c hQ).card : ℚ) := by
    linarith
  have hfour_nat : 4 * transversalNumber (trianglesOn c.remainingEdges) <
      2 * c.oldRemaining.card + 2 * (TwoLayer.fixedOld c Q).card +
        2 * c.typeTwo.card + (helperRoots c hQ).card := by
    exact_mod_cast hfour_lt
  have hWcard := TwoLayer.fixedOld_card c hQ
  omega

include hQ in
/-- Strict unrelaxed `(4'')` when `0 < c.initial.card`:
`4 * τ(G) + 4 * |Q| + 1 ≤ 6 * n + 10 * a + 6 * b + |B_out|`. -/
theorem helper_arborescence_random_cover_unrelaxed_strict (hn : 0 < c.initial.card) :
    4 * transversalNumber (trianglesOn edges) + 4 * Q.card + 1 ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (helperRoots c hQ).card := by
  have hOld := c.oldRemaining_card
  have ham := c.first_rest_card_le
  have hOne : c.oldRemaining.Nonempty := card_pos.mp (by omega)
  have hdelete := transversalNumber_le_add_residual
    (trianglesOn edges) (support c.first) (fun _ hT => trianglesOn_nonempty hT)
  rw [← trianglesOn_sdiff] at hdelete
  have hfirst : (support c.first).card = 3 * c.first.card :=
    c.first_packing.card_support_uniform (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hrem := remaining_helper_random_cover_unrelaxed_strict c hQ hOne
  change transversalNumber (trianglesOn edges) ≤
    (support c.first).card + transversalNumber (trianglesOn c.remainingEdges) at hdelete
  omega

end HelperArborescence

namespace Construction

variable {edges : Finset (Sym2 V)} (c : Construction edges)

/-- Strict full-slack `81/29` bound on `(c, r)` when `0 < c.initial.card`:
`29 * τ(G) + 45 * (n - (a + m)) + 2 * h_1 + 1 ≤ 81 * n`. -/
theorem bound_81_29_full_slack_strict (r : RefinedConstruction c) (hn : 0 < c.initial.card) :
    29 * transversalNumber (trianglesOn edges) +
      45 * (c.initial.card - (c.first.card + c.rest.card)) +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card + 1 ≤
      81 * c.initial.card := by
  have ham := c.first_rest_card_le
  have hh := c.helperRoots_add_privZeroPages_card r
  have hb3 := c.first_cover
  have hb4pp := HelperArborescence.helper_arborescence_random_cover_unrelaxed_strict
    c r.second_maximum.1 hn
  have hb5 := c.full_book_cover_unrelaxed r
  have hb5pp := c.opposite_elimination_cover_unrelaxed r
  have hb6a := c.unmerged_cover_6a_unrelaxed r
  have hb6b := c.unmerged_cover_6b_unrelaxed r
  omega

end Construction

/-- Strict `81/29` bound for any finite edge set containing at least one triangle. -/
theorem triangles_bound_81_29_strict (edges : Finset (Sym2 V))
    (hpos : 0 < packingNumber (trianglesOn edges)) :
    29 * transversalNumber (trianglesOn edges) + 1 ≤ 81 * packingNumber (trianglesOn edges) := by
  obtain ⟨c⟩ := exists_construction edges
  obtain ⟨r⟩ := exists_refinedConstruction c
  have hcard : c.initial.card = packingNumber (trianglesOn edges) := c.initial_maximum.card_eq
  have hn : 0 < c.initial.card := hcard.symm ▸ hpos
  have h := c.bound_81_29_full_slack_strict r hn
  omega

/-- **Corollary 3(a) (Additive Form):** Every finite simple graph `G` with `0 < ν(G)`
satisfies `29 * τ(G) + 1 ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_strict (G : SimpleGraph V) (hnu : 0 < nu G) :
    29 * tau G + 1 ≤ 81 * nu G :=
  triangles_bound_81_29_strict (graphEdges G) hnu

/-- **Corollary 3(a) (Subtracted Form):** Every finite simple graph `G` with `0 < ν(G)`
satisfies `29 * τ(G) ≤ 81 * ν(G) - 1`. -/
theorem tuza_bound_81_29_strict_sub (G : SimpleGraph V) (hnu : 0 < nu G) :
    29 * tau G ≤ 81 * nu G - 1 := by
  have h := tuza_bound_81_29_strict G hnu
  omega

end StrictAveraging

section ConnectedComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Connected components of `G` that contain at least one triangle. -/
noncomputable def triangleBearingComponents (G : SimpleGraph V) :
    Finset G.ConnectedComponent :=
  (univ.image G.connectedComponentMk).filter (fun C =>
    ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ G.connectedComponentMk u = C)

/-- The subgraph of `G` keeping only edges inside connected component `C`. -/
def componentSubgraph (G : SimpleGraph V) (C : G.ConnectedComponent) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.connectedComponentMk u = C
  symm := ⟨fun _ _ ⟨huv, huC⟩ =>
    ⟨huv.symm, (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable).trans huC⟩⟩
  loopless := ⟨fun u ⟨huu, _⟩ => G.loopless.irrefl u huu⟩

omit [DecidableEq V] in
theorem mem_triangleBearingComponents_iff {G : SimpleGraph V} {C : G.ConnectedComponent} :
    C ∈ triangleBearingComponents G ↔
      ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ G.connectedComponentMk u = C := by
  classical
  simp only [triangleBearingComponents, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · exact And.right
  · rintro ⟨u, v, w, huv, huw, hvw, huC⟩
    exact ⟨⟨u, huC⟩, u, v, w, huv, huw, hvw, huC⟩

theorem componentSubgraph_triangle_subset {G : SimpleGraph V} (C : G.ConnectedComponent) :
    graphTriangles (componentSubgraph G C) ⊆ graphTriangles G := by
  intro T hT
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := mem_graphTriangles_iff.mp hT
  exact mem_graphTriangles_iff.mpr ⟨u, v, w, huv.1, huw.1, hvw.1, rfl⟩

theorem componentSubgraph_edge_component {G : SimpleGraph V} {C : G.ConnectedComponent}
    {T : Finset (Sym2 V)} (hT : T ∈ graphTriangles (componentSubgraph G C))
    {e : Sym2 V} (he : e ∈ T) {x : V} (hx : x ∈ e) :
    G.connectedComponentMk x = C := by
  obtain ⟨u, v, w, ⟨huv, huC⟩, ⟨huw, _⟩, ⟨_, hvC⟩, rfl⟩ := mem_graphTriangles_iff.mp hT
  have hwC : G.connectedComponentMk w = C :=
    (SimpleGraph.ConnectedComponent.eq.mpr huw.symm.reachable).trans huC
  rcases mem_triangleEdges.mp he with rfl | rfl | rfl <;>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
    assumption

theorem componentSubgraph_triangles_disjoint {G : SimpleGraph V}
    {C₁ C₂ : G.ConnectedComponent} (hne : C₁ ≠ C₂)
    {T₁ T₂ : Finset (Sym2 V)}
    (hT₁ : T₁ ∈ graphTriangles (componentSubgraph G C₁))
    (hT₂ : T₂ ∈ graphTriangles (componentSubgraph G C₂)) :
    Disjoint T₁ T₂ := by
  apply disjoint_left.mpr
  intro e he₁ he₂
  refine Sym2.inductionOn e (fun u v he₁ he₂ => ?_) he₁ he₂
  have h1 : G.connectedComponentMk u = C₁ :=
    componentSubgraph_edge_component hT₁ he₁ (Sym2.mem_mk_left u v)
  have h2 : G.connectedComponentMk u = C₂ :=
    componentSubgraph_edge_component hT₂ he₂ (Sym2.mem_mk_left u v)
  exact hne (h1.symm.trans h2)

theorem exists_component_of_mem_graphTriangles {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : T ∈ graphTriangles G) :
    ∃ C ∈ triangleBearingComponents G, T ∈ graphTriangles (componentSubgraph G C) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := mem_graphTriangles_iff.mp hT
  let C := G.connectedComponentMk u
  have hvC : G.connectedComponentMk v = C :=
    SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable
  refine ⟨C, mem_triangleBearingComponents_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩, ?_⟩
  exact mem_graphTriangles_iff.mpr ⟨u, v, w, ⟨huv, rfl⟩, ⟨huw, rfl⟩, ⟨hvw, hvC⟩, rfl⟩

theorem nu_componentSubgraph_pos {G : SimpleGraph V} {C : G.ConnectedComponent}
    (hC : C ∈ triangleBearingComponents G) :
    0 < nu (componentSubgraph G C) := by
  obtain ⟨u, v, w, huv, huw, hvw, huC⟩ := mem_triangleBearingComponents_iff.mp hC
  have hvC : G.connectedComponentMk v = C :=
    (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable).trans huC
  have hT : triangleEdges u v w ∈ graphTriangles (componentSubgraph G C) :=
    mem_graphTriangles_iff.mpr ⟨u, v, w, ⟨huv, huC⟩, ⟨huw, huC⟩, ⟨hvw, hvC⟩, rfl⟩
  have hpack : IsPacking (graphTriangles (componentSubgraph G C)) {triangleEdges u v w} :=
    ⟨singleton_subset_iff.mpr hT, by simp [Set.Pairwise]⟩
  have hge : 1 ≤ nu (componentSubgraph G C) :=
    (le_nu_iff (componentSubgraph G C) 1).mpr ⟨{triangleEdges u v w}, hpack, by simp⟩
  omega

theorem sum_nu_componentSubgraph_le (G : SimpleGraph V) :
    ∑ C ∈ triangleBearingComponents G, nu (componentSubgraph G C) ≤ nu G := by
  classical
  let Pcomp (C : G.ConnectedComponent) : Finset (Finset (Sym2 V)) :=
    maximumPacking (graphTriangles (componentSubgraph G C))
  let Pall : Finset (Finset (Sym2 V)) :=
    (triangleBearingComponents G).biUnion Pcomp
  have hdisjComp :
      (triangleBearingComponents G : Set G.ConnectedComponent).Pairwise
        (fun C₁ C₂ => Disjoint (Pcomp C₁) (Pcomp C₂)) := by
    intro C₁ _ C₂ _ hne
    apply disjoint_left.mpr
    intro T hT₁ hT₂
    have hm₁ := (maximumPacking_spec (graphTriangles (componentSubgraph G C₁))).1.1 hT₁
    have hm₂ := (maximumPacking_spec (graphTriangles (componentSubgraph G C₂))).1.1 hT₂
    obtain ⟨e, he⟩ := trianglesOn_nonempty hm₁
    exact disjoint_left.mp (componentSubgraph_triangles_disjoint hne hm₁ hm₂) he he
  have hpack : IsPacking (graphTriangles G) Pall := by
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨C, _, hTC⟩ := mem_biUnion.mp hT
      exact componentSubgraph_triangle_subset C
        ((maximumPacking_spec (graphTriangles (componentSubgraph G C))).1.1 hTC)
    · intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨C₁, _, hT₁C⟩ := mem_biUnion.mp hT₁
      obtain ⟨C₂, _, hT₂C⟩ := mem_biUnion.mp hT₂
      by_cases hC : C₁ = C₂
      · subst hC
        exact (maximumPacking_spec (graphTriangles (componentSubgraph G C₁))).1.2 hT₁C hT₂C hne
      · exact componentSubgraph_triangles_disjoint hC
          ((maximumPacking_spec (graphTriangles (componentSubgraph G C₁))).1.1 hT₁C)
          ((maximumPacking_spec (graphTriangles (componentSubgraph G C₂))).1.1 hT₂C)
  have hcard : Pall.card = ∑ C ∈ triangleBearingComponents G, nu (componentSubgraph G C) := by
    rw [card_biUnion hdisjComp]
    rfl
  exact hcard ▸ hpack.card_le

theorem tau_le_sum_tau_componentSubgraph (G : SimpleGraph V) :
    tau G ≤ ∑ C ∈ triangleBearingComponents G, tau (componentSubgraph G C) := by
  classical
  choose cov hcov_sub hcov_is hcov_card using
    fun C : G.ConnectedComponent => exists_graph_minimumCover (componentSubgraph G C)
  let Call : Finset (Sym2 V) := (triangleBearingComponents G).biUnion cov
  have hCall : IsCover (graphTriangles G) Call := by
    intro T hT
    obtain ⟨C, hC, hTC⟩ := exists_component_of_mem_graphTriangles hT
    obtain ⟨e, he⟩ := hcov_is C T hTC
    obtain ⟨heT, heC⟩ := mem_inter.mp he
    exact ⟨e, mem_inter.mpr ⟨heT, mem_biUnion.mpr ⟨C, hC, heC⟩⟩⟩
  calc
    tau G ≤ Call.card := hCall.number_le
    _ ≤ ∑ C ∈ triangleBearingComponents G, (cov C).card := card_biUnion_le
    _ = ∑ C ∈ triangleBearingComponents G, tau (componentSubgraph G C) :=
      sum_congr rfl (fun C _ => hcov_card C)

/-- **Corollary 3(b) (Additive Form):** If `q = (triangleBearingComponents G).card` is the
number of connected components of `G` containing a triangle, then
`29 * τ(G) + q ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_components (G : SimpleGraph V) :
    29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G := by
  have hsum :
      ∑ C ∈ triangleBearingComponents G, (29 * tau (componentSubgraph G C) + 1) ≤
        ∑ C ∈ triangleBearingComponents G, (81 * nu (componentSubgraph G C)) :=
    sum_le_sum (fun C hC => tuza_bound_81_29_strict _ (nu_componentSubgraph_pos hC))
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, ← mul_sum] at hsum
  have htau := tau_le_sum_tau_componentSubgraph G
  have hnu := sum_nu_componentSubgraph_le G
  omega

/-- **Corollary 3(b) (Subtracted Form):**
`29 * τ(G) ≤ 81 * ν(G) - (triangleBearingComponents G).card`. -/
theorem tuza_bound_81_29_components_sub (G : SimpleGraph V) :
    29 * tau G ≤ 81 * nu G - (triangleBearingComponents G).card := by
  have h := tuza_bound_81_29_components G
  omega

/-- **Corollary 3 (Combined Form):** Both the single-component strict bound for `ν(G) > 0`
and the connected-component strengthening `- q`. -/
theorem cor_strict (G : SimpleGraph V) :
    (0 < nu G → 29 * tau G + 1 ≤ 81 * nu G) ∧
    (29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G) :=
  ⟨tuza_bound_81_29_strict G, tuza_bound_81_29_components G⟩

end ConnectedComponents

end TuzaBound
