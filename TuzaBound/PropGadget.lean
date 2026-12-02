/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.Gadget
public import TuzaBound.LPCertificates
public import TuzaBound.TwoBookPartitions
public import TuzaBound.TwoBookModel

/-!
# Proposition 11

The conjunction of `Gadget.gadgetGraph_prop11i` with the cover formulas, `LPCertificates.prop11_ii`
and `TwoBookPartitions.prop11_iii`, in one theorem.
-/

@[expose] public section

namespace TuzaBound

open Finset
open Gadget LPCertificates TwoBookPartitions

/-- **Proposition 11.** (i) The graph `H_{14,3,1}`: its edges, triangles, residual maximum packings
of sizes `14, 3, 1` with private counts `0, 0, 1`, the three cover formulas, and `ν = τ = 14`.
(ii) The maxima, uniqueness and multipliers of the linear programs. (iii) The set partitions of ten
and nine roles and their exchanges. -/
theorem prop_gadget :
    (Disjoint gadgetRed gadgetBlue ∧
      graphEdges gadgetGraph = gadgetRed ∪ gadgetBlue ∧
      (∀ v : Fin 32, ∃ w, gadgetGraph.Adj v w) ∧
      gadgetRed.card = 14 ∧ gadgetBlue.card = 48 ∧ (graphEdges gadgetGraph).card = 62 ∧
      (graphTriangles gadgetGraph).card = 32 ∧
      (∀ T ∈ graphTriangles gadgetGraph, (T ∩ gadgetRed).card = 1) ∧
      (∃ P₀ P₁ P₂ : Finset (Finset (Sym2 (Fin 32))),
        IsMaximumPacking (graphTriangles gadgetGraph) P₀ ∧
        IsMaximumPacking (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀)) P₁ ∧
        IsMaximumPacking
          (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
            (blueEdges gadgetRed P₁)) P₂ ∧
        P₀.card = 14 ∧ P₁.card = 3 ∧ P₂.card = 1 ∧
        (privateRedPages (graphTriangles gadgetGraph) gadgetRed P₀).card = 0 ∧
        (privateRedPages (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
          gadgetRed P₁).card = 0 ∧
        (privateRedPages
          (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
            (blueEdges gadgetRed P₁)) gadgetRed P₂).card = 1 ∧
        (3 * (P₀.card : ℤ) - 2 * P₁.card +
          (privateRedPages (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
            gadgetRed P₁).card -
          (privateRedPages (graphTriangles gadgetGraph) gadgetRed P₀).card = 36) ∧
        (2 * (P₀.card : ℤ) + 3 * P₁.card - 2 * P₂.card +
          (privateRedPages
            (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
              (blueEdges gadgetRed P₁)) gadgetRed P₂).card -
          (privateRedPages (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
            gadgetRed P₁).card = 36) ∧
        (2 * (P₀.card : ℤ) + 2 * P₁.card + 3 * P₂.card -
          (privateRedPages
            (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed P₀))
              (blueEdges gadgetRed P₁)) gadgetRed P₂).card = 36)) ∧
      nu gadgetGraph = 14 ∧ tau gadgetGraph = 14) ∧
    ((IsLPMax (Feasible true [Row3, Row4p, Row5, Row6a, Row6c]) (699 / 250) ∧
        IsLPMax (Feasible true [Row3, Row4p, Row5, Row3h, Row6a, Row6c]) (3687 / 1319) ∧
        IsLPMax (Feasible true [Row3, Row4p, Row5, Row2h, Row6a, Row6c]) (109 / 39) ∧
        IsLPMax (Feasible true [Row3, Row4wang, Row4depth, Row5, Row5dd, Row6a, Row6b, Row6c]) (4071 / 1457) ∧
        IsLPMax (Feasible true sixRows) (81 / 29)) ∧
      (IsLPMax (Feasible true sevenRows) (81 / 29) ∧
        ∀ a m b c d hh h0 h1, Feasible true sevenRows a m b c d hh h0 h1 (81 / 29) ↔
          a = 6 / 29 ∧ m = 23 / 29 ∧ b = 18 / 29 ∧ c = 6 / 29 ∧
          d = 0 ∧ hh = 6 / 29 ∧ h0 = 0 ∧ h1 = 0) ∧
      (IsLPMax (Feasible false [Row4dd, Row5, Row5dd, Row6a, Row6b, Row6c]) (3) ∧
        IsLPMax (Feasible false [Row3, Row5, Row5dd, Row6a, Row6b, Row6c]) (3) ∧
        IsLPMax (Feasible false [Row3, Row4dd, Row5dd, Row6a, Row6b, Row6c]) (37 / 13) ∧
        IsLPMax (Feasible false [Row3, Row4dd, Row5, Row6a, Row6b, Row6c]) (699 / 250) ∧
        IsLPMax (Feasible false [Row3, Row4dd, Row5, Row5dd, Row6b, Row6c]) (45 / 16) ∧
        IsLPMax (Feasible false [Row3, Row4dd, Row5, Row5dd, Row6a, Row6c]) (81 / 29) ∧
        IsLPMax (Feasible false sixRows) (81 / 29)) ∧
      ((IsLPMax (SevenOn (fun _a _m _b _c _d hh _h0 _h1 => hh = 0)) (282 / 101) ∧
          Certifies (fun _a _m _b _c _d hh _h0 _h1 => hh = 0) (282 / 101) 35 14 28 3 6 0 15) ∧
        (IsLPMax (SevenOn (fun _a _m _b _c d hh _h0 _h1 => d = 0 ∧ hh = 0)) (39 / 14) ∧
          Certifies (fun _a _m _b _c d hh _h0 _h1 => d = 0 ∧ hh = 0) (39 / 14) 5 2 4 0 0 3 0) ∧
        (IsLPMax (SevenOn (fun _a _m _b _c _d hh h0 _h1 => hh + h0 = 0)) (36 / 13) ∧
          Certifies (fun _a _m _b _c _d hh h0 _h1 => hh + h0 = 0) (36 / 13) 5 2 0 3 2 1 0) ∧
        (IsLPMax (SevenOn (fun _a _m _b _c d hh h0 _h1 => d = 0 ∧ hh + h0 = 0)) (11 / 4) ∧
          Certifies (fun _a _m _b _c d hh h0 _h1 => d = 0 ∧ hh + h0 = 0) (11 / 4) 5 2 0 2 0 3 0) ∧
        (IsLPMax (SevenOn (fun _a _m _b c _d _hh _h0 _h1 => c = 0)) (27 / 10) ∧
          Certifies (fun _a _m _b c _d _hh _h0 _h1 => c = 0) (27 / 10) 5 2 0 0 3 0 0) ∧
        (IsLPMax (SevenOn (fun a _m _b _c _d _hh _h0 _h1 => a = 0)) (51 / 19) ∧
          Certifies (fun a _m _b _c _d _hh _h0 _h1 => a = 0) (51 / 19) 0 4 8 1 2 4 0) ∧
        (IsLPMax (SevenOn (fun a _m _b _c _d hh h0 _h1 => a = 0 ∧ hh + h0 = 0)) (21 / 8) ∧
          Certifies (fun a _m _b _c _d hh h0 _h1 => a = 0 ∧ hh + h0 = 0) (21 / 8) 0 2 0 3 2 1 0) ∧
        (IsLPMax (SevenOn (fun _a _m b _c _d _hh _h0 _h1 => b = 0)) (18 / 7) ∧
          Certifies (fun _a _m b _c _d _hh _h0 _h1 => b = 0) (18 / 7) 5 2 0 0 0 0 0)) ∧
      (IsLPMax (SevenOn (fun _a _m _b _c d _hh _h0 _h1 => d = 0)) (81 / 29) ∧
        IsLPMax (SevenOn (fun _a _m _b _c _d _hh h0 _h1 => h0 = 0)) (81 / 29) ∧
        IsLPMax (SevenOn (fun _a _m _b _c _d _hh _h0 h1 => h1 = 0)) (81 / 29)) ∧
      (∀ t : ℝ, Row3 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ t ≤ 165 / 59) ∧
      (∀ t : ℝ, Row5 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ t ≤ 141 / 59)) ∧
    ((Nat.card (Setoid (Fin 10)) = 115975 ∧
        Nat.card {C : Set (Set (Fin 10)) // Setoid.IsPartition C} = 115975 ∧
        Nat.card {r : Setoid (Fin 10) // PartitionNonPrivateConfig r} = 28 ∧
        ∀ r : Setoid (Fin 10), PartitionNonPrivateConfig r → PartitionNonPrivateExchange r) ∧
      (Nat.card (Setoid (Fin 9)) = 21147 ∧
        Nat.card {C : Set (Set (Fin 9)) // Setoid.IsPartition C} = 21147 ∧
        Nat.card {r : Setoid (Fin 9) // PartitionRootConfig r} = 12 ∧
        ∀ r : Setoid (Fin 9), PartitionRootConfig r → PartitionRootExchange r)) := by
  obtain ⟨hiso, hdisj, hE, hr, hb, he, ht, h1, hP0, hP1, hP2, c0, c1, c2, u0, u1, u2, hnu, htau⟩ :=
    gadgetGraph_prop11i
  obtain ⟨f0, f1, f2⟩ := gadgetGraph_cover_formulas
  exact ⟨⟨hdisj, hE, hiso, hr, hb, he, ht, h1,
    ⟨gadgetP0, gadgetP1, gadgetP2, hP0, hP1, hP2, c0, c1, c2, u0, u1, u2, f0, f1, f2⟩,
    hnu, htau⟩, prop11_ii, prop11_iii⟩

end TuzaBound
