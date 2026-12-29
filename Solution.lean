/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Finite
public import TuzaBound

/-!
# Palomar Solution: Universal `81 / 29` Bound and Complete Companion Results for Tuza's Conjecture

Bridges every pure-Mathlib definition and theorem in `TuzaChallenge` to the full
`TuzaBound` proof library (all 10 of 10 main results + `K_4` non-vacuity checks,
zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace TuzaChallenge

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three unoriented edges on vertices `u, v, w`. -/
def triangleEdges (u v w : V) : Finset (Sym2 V) :=
  {s(u, v), s(u, w), s(v, w)}

/-- An edge set is a triangle when it consists of the three edges on three distinct vertices. -/
def IsTriangle (T : Finset (Sym2 V)) : Prop :=
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ T = triangleEdges u v w

open Classical in
/-- All triangles whose edges lie in `A`. -/
noncomputable def trianglesOn (A : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  univ.filter (fun T => IsTriangle T ∧ T ⊆ A)

open Classical in
/-- The edge set of a finite simple graph as a `Finset`. -/
noncomputable def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeSet.toFinset

/-- All triangles of a finite simple graph `G`. -/
noncomputable def graphTriangles (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  trianglesOn (graphEdges G)

/-- A triangle packing is a subset of `F` whose members are pairwise edge-disjoint. -/
def IsPacking (F P : Finset (Finset (Sym2 V))) : Prop :=
  P ⊆ F ∧ (P : Set (Finset (Sym2 V))).Pairwise Disjoint

/-- A triangle cover (transversal) meets every triangle in `F` in at least one edge. -/
def IsCover (F : Finset (Finset (Sym2 V))) (C : Finset (Sym2 V)) : Prop :=
  ∀ T ∈ F, (T ∩ C).Nonempty

/-- Maximum number of pairwise edge-disjoint triangles in `G`. -/
noncomputable def nu (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ P : Finset (Finset (Sym2 V)), IsPacking (graphTriangles G) P ∧ P.card = n}

/-- Minimum number of edges meeting every triangle in `G`. -/
noncomputable def tau (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ C : Finset (Sym2 V), IsCover (graphTriangles G) C ∧ C.card = n}

open Classical in
/-- Connected components of `G` that contain at least one triangle. -/
noncomputable def triangleBearingComponents (G : SimpleGraph V) :
    Finset G.ConnectedComponent :=
  (univ.image G.connectedComponentMk).filter (fun C =>
    ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ G.connectedComponentMk u = C)

/-- Union of the edges used by a triangle family. -/
def support (P : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  P.biUnion id

/-- Maximum packing of a finite triangle family. -/
def IsMaximumPacking (F P : Finset (Finset (Sym2 V))) : Prop :=
  IsPacking F P ∧ ∀ Q, IsPacking F Q → Q.card ≤ P.card

/-- Residual family after deleting all triangles meeting `C`. -/
def residual (F : Finset (Finset (Sym2 V))) (C : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  F.filter (fun T => Disjoint T C)

/-- Blue edges used by a packing `P` relative to red edge set `R`. -/
def blueEdges (R : Finset (Sym2 V)) (P : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  support P \ R

open Classical in
/-- Members `T` of `P` for which no `U ∈ F` distinct from `T` satisfies `U ∩ R = T ∩ R`.
In Proposition 11(i), `P` is a packing in `F` and each member of `F` has exactly one red
edge. In that setting the filter selects precisely the packing members whose red edge
occurs in no other member of `F`. -/
noncomputable def privateRedPages (F : Finset (Finset (Sym2 V))) (R : Finset (Sym2 V))
    (P : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 V)) :=
  P.filter (fun T => ∀ U ∈ F, U ∩ R = T ∩ R → U = T)

/-- Cumulative blue-edge prefix `∑_{j < r} 2 * p_j` deleted prior to depth `r`. -/
def bluePrefix (p : ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range r, 2 * p j

/-- Full unrelaxed infinite-depth `81/29` LP hierarchy. -/
structure IsValidInfiniteHierarchyPoint8129
    (n t a m b h_hat h0 : ℚ) (p u : ℕ → ℚ) : Prop where
  nonneg_n : 0 ≤ n
  nonneg_t : 0 ≤ t
  nonneg_a : 0 ≤ a
  nonneg_m : 0 ≤ m
  nonneg_b : 0 ≤ b
  nonneg_h_hat : 0 ≤ h_hat
  nonneg_h0 : 0 ≤ h0
  nonneg_p : ∀ r, 0 ≤ p r
  nonneg_u : ∀ r, 0 ≤ u r
  pack_am : a + m ≤ n
  pack_bm : b ≤ m
  pack_p0 : p 0 ≤ b
  split_u0 : h_hat + h0 = u 0
  disj_pu : ∀ r, p (r + 1) + u r ≤ p r
  blue_budget : ∀ K, a + 3 * m - b + bluePrefix p K ≤ 3 * n
  hit_degree : n - a ≤ 3 * m - b - 2 * h_hat
  bound_3 : t ≤ 3 * n - a
  bound_4'' : t ≤ (3 / 2 : ℚ) * n + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - p 0 +
    (1 / 4 : ℚ) * h_hat
  bound_5 : t ≤ 3 * a + 3 * m - p 0 - p 1
  bound_5'' : t ≤ 3 * a + 3 * m - 2 * p 0 + h_hat + 2 * h0
  triv_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - u r
  col_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + (8 / 3 : ℚ) * p r - (2 / 3 : ℚ) * u r
  book2_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - 2 * p (r + 1) + u (r + 1) - u r
  book3_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - p (r + 1) - p (r + 2) - u r

/-- Pre-elimination Stage-1 infinite-depth `699/250` LP hierarchy. -/
structure IsValidInfiniteHierarchyPoint
    (n t a m b : ℚ) (p u : ℕ → ℚ) : Prop where
  nonneg_n : 0 ≤ n
  nonneg_t : 0 ≤ t
  nonneg_a : 0 ≤ a
  nonneg_m : 0 ≤ m
  nonneg_b : 0 ≤ b
  nonneg_p : ∀ r, 0 ≤ p r
  nonneg_u : ∀ r, 0 ≤ u r
  pack_am : a + m ≤ n
  pack_bm : b ≤ m
  pack_p0 : p 0 ≤ b
  disj_pu : ∀ r, p (r + 1) + u r ≤ p r
  bound_3 : t ≤ 3 * n - a
  bound_4' : t ≤ (3 / 2 : ℚ) * n + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - p 0 + (1 / 4 : ℚ) * u 0
  bound_5 : t ≤ 3 * a + 3 * m - p 0 - p 1
  triv_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - u r
  col_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + (8 / 3 : ℚ) * p r - (2 / 3 : ℚ) * u r
  book2_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - 2 * p (r + 1) + u (r + 1) - u r
  book3_r : ∀ r, t ≤ 3 * a + 3 * m - b + bluePrefix p r + 3 * p r - p (r + 1) - p (r + 2) - u r

/-- Disjoint union of `k` isomorphic copies of a simple graph `G` on `Fin k × W`. -/
def disjointCopy {W : Type*} (k : ℕ) (G : SimpleGraph W) : SimpleGraph (Fin k × W) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.2 h.2⟩

/-- Disjoint union of `k` copies of `K_4`. -/
def disjointK4 (k : ℕ) : SimpleGraph (Fin k × Fin 4) :=
  disjointCopy k (⊤ : SimpleGraph (Fin 4))

/-- Disjoint union of `k` copies of `K_5`. -/
def disjointK5 (k : ℕ) : SimpleGraph (Fin k × Fin 5) :=
  disjointCopy k (⊤ : SimpleGraph (Fin 5))

/-- Base normalized (`n = 1`) real finite LP domain for ablation, deletion, and slice checks. -/
structure FiniteLPBase (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℝ) : Prop where
  nonneg_a : 0 ≤ a
  nonneg_m : 0 ≤ m
  nonneg_b : 0 ≤ b
  nonneg_c : 0 ≤ c
  nonneg_d : 0 ≤ d
  nonneg_hh : 0 ≤ hh
  nonneg_h0 : 0 ≤ h0
  nonneg_h1 : 0 ≤ h1
  nonneg_t : 0 ≤ t
  pack_am : a + m ≤ 1
  pack_bm : b ≤ m
  pack_cb : c ≤ b
  pack_dhh : d + hh + h0 ≤ c
  pack_h1d : h1 ≤ d
  blue_budget : a + 3 * m - b + 2 * c + (if deeperBudget then 2 * d else 0) ≤ 3

def Row3 (a _m _b _c _d _hh _h0 _h1 t : ℝ) : Prop :=
  t ≤ 3 - a
def Row4dd (a _m b c _d hh _h0 _h1 t : ℝ) : Prop :=
  t ≤ (3 / 2 : ℝ) + (5 / 2 : ℝ) * a + (3 / 2 : ℝ) * b - c + (1 / 4 : ℝ) * hh
def Row5 (a m _b c d _hh _h0 _h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - c - d
def Row5dd (a m _b c _d hh h0 _h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + hh + 2 * h0
def Row6a (a m b c d hh h0 h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 3 * c - 2 * d - hh - h0 + h1
def Row6b (a m b c d _hh _h0 h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 2 * c + 3 * d - h1
def Row6c (a m b c d _hh _h0 h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 2 * c + (8 / 3 : ℝ) * d - (2 / 3 : ℝ) * h1
def Row4p (a _m b c _d hh h0 _h1 t : ℝ) : Prop :=
  t ≤ (3 / 2 : ℝ) + (5 / 2 : ℝ) * a + (3 / 2 : ℝ) * b - c + (1 / 4 : ℝ) * hh + (1 / 4 : ℝ) * h0
def Row3h (a m _b c _d hh h0 _h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + 3 * hh + 3 * h0
def Row2h (a m _b c _d hh h0 _h1 t : ℝ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + 2 * hh + 2 * h0
def Row4wang (a _m b c _d hh _h0 _h1 t : ℝ) : Prop :=
  t ≤ (3 / 2 : ℝ) + (5 / 2 : ℝ) * a + (3 / 2 : ℝ) * b - c + (3 / 8 : ℝ) * hh
def Row4depth (a _m b c d hh _h0 _h1 t : ℝ) : Prop :=
  t ≤ (3 / 2 : ℝ) + (5 / 2 : ℝ) * a + (3 / 2 : ℝ) * b - (7 / 8 : ℝ) * c -
    (1 / 8 : ℝ) * d + (1 / 8 : ℝ) * hh

def SevenRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℝ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t ∧
  Row6c a m b c d hh h0 h1 t

def SixRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℝ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t

/-- The 14 red edges of `H_{14,3,1}` as pairs of vertices. Index table: `0 = a`, `1 = b`, `2 = p`,
`3 = q`, `4 = r`, `5 = s`, `6 = v_1`, `7 = x_1`, `8 = y_1`, `9 = v_2`, `10 = x_2`, `11 = y_2`, and
`12 + 2 k = v_{k+4}`, `13 + 2 k = x_{k+4}` for `k = 0, ..., 9`. -/
def redPairs : List (Fin 32 × Fin 32) :=
  [ (0, 1), (3, 6), (3, 9), (3, 4),
    (2, 12), (2, 14), (2, 16), (2, 18), (2, 20),
    (2, 22), (2, 24), (2, 26), (2, 28), (2, 30) ]

/-- The 48 blue edges of `H_{14,3,1}` as strictly ordered pairs (`u < v`). -/
def bluePairs : List (Fin 32 × Fin 32) :=
  [ -- book(a, b, [p, q, r])
    (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4),
    -- book(q, v1, [x1, y1]) + (a, v1)
    (3, 7), (6, 7), (3, 8), (6, 8), (0, 6),
    -- book(q, v2, [x2, y2]) + (a, v2)
    (3, 10), (9, 10), (3, 11), (9, 11), (0, 9),
    -- book(q, r, [s])
    (3, 5), (4, 5),
    -- books(p, v_i, [x_i]) + (a, v_i) for i = 4..13
    (2, 13), (12, 13), (0, 12),
    (2, 15), (14, 15), (0, 14),
    (2, 17), (16, 17), (0, 16),
    (2, 19), (18, 19), (0, 18),
    (2, 21), (20, 21), (0, 20),
    (2, 23), (22, 23), (0, 22),
    (2, 25), (24, 25), (0, 24),
    (2, 27), (26, 27), (0, 26),
    (2, 29), (28, 29), (0, 28),
    (2, 31), (30, 31), (0, 30) ]

/-- Red edges of `H_{14,3,1}`. -/
def gadgetRed : Finset (Sym2 (Fin 32)) := (redPairs.map (fun p => s(p.1, p.2))).toFinset

/-- Blue edges of `H_{14,3,1}`. -/
def gadgetBlue : Finset (Sym2 (Fin 32)) := (bluePairs.map (fun p => s(p.1, p.2))).toFinset

/-- The graph `H_{14,3,1}`. -/
def gadgetGraph : SimpleGraph (Fin 32) :=
  SimpleGraph.fromEdgeSet ((gadgetRed ∪ gadgetBlue : Finset (Sym2 (Fin 32))) : Set (Sym2 (Fin 32)))

/-- A row, as a condition on a point `(a, m, b, c, d, hh, h0, h1)` and a value `t`. -/
abbrev LPRow := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop

/-- The point with value `t` lies in the domain (`P` for `db = false`, its part with the deeper
blue budget for `db = true`) and satisfies every listed row. -/
def Feasible (db : Bool) (rows : List LPRow) (a m b c d hh h0 h1 t : ℝ) : Prop :=
  FiniteLPBase db a m b c d hh h0 h1 t ∧ ∀ R ∈ rows, R a m b c d hh h0 h1 t

/-- The largest value of `t` on the set `S` is `v`, and it is attained. -/
def IsLPMax (S : LPRow) (v : ℝ) : Prop :=
  (∀ a m b c d hh h0 h1 t, S a m b c d hh h0 h1 t → t ≤ v) ∧
  ∃ a m b c d hh h0 h1, S a m b c d hh h0 h1 v

/-- The six rows `(3, 4'', 5, 5'', 6a, 6b)`. -/
def sixRows : List LPRow := [Row3, Row4dd, Row5, Row5dd, Row6a, Row6b]

/-- The seven rows `(3, 4'', 5, 5'', 6a, 6b, 6c)`. -/
def sevenRows : List LPRow := [Row3, Row4dd, Row5, Row5dd, Row6a, Row6b, Row6c]

/-- The points of `P` that satisfy the seven rows and the condition `Z`. -/
def SevenOn (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : LPRow :=
  fun a m b c d hh h0 h1 t => Feasible false sevenRows a m b c d hh h0 h1 t ∧ Z a m b c d hh h0 h1

/-- The multipliers certify the bound `v` on the points of `P` with `Z`: they are nonnegative and
not all zero, and the combination of the right sides of the seven rows with these multipliers is
at most `v` times their sum. Each `t`-variable is any value allowed by its row, so it may be the
right side itself. -/
def Certifies (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (v : ℝ)
    (w3 w4 w5 w5dd w6a w6b w6c : ℝ) : Prop :=
  (0 ≤ w3 ∧ 0 ≤ w4 ∧ 0 ≤ w5 ∧ 0 ≤ w5dd ∧ 0 ≤ w6a ∧ 0 ≤ w6b ∧ 0 ≤ w6c) ∧
  0 < w3 + w4 + w5 + w5dd + w6a + w6b + w6c ∧
  ∀ a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c,
    FiniteLPBase false a m b c d hh h0 h1 t → Z a m b c d hh h0 h1 →
    Row3 a m b c d hh h0 h1 t3 → Row4dd a m b c d hh h0 h1 t4 → Row5 a m b c d hh h0 h1 t5 →
    Row5dd a m b c d hh h0 h1 t5dd → Row6a a m b c d hh h0 h1 t6a →
    Row6b a m b c d hh h0 h1 t6b → Row6c a m b c d hh h0 h1 t6c →
    w3 * t3 + w4 * t4 + w5 * t5 + w5dd * t5dd + w6a * t6a + w6b * t6b + w6c * t6c ≤
      v * (w3 + w4 + w5 + w5dd + w6a + w6b + w6c)

/-- The two edges of the page `uvx` other than the spine `uv`. -/
def pageEdges {V : Type*} [DecidableEq V] (u v x : V) : Finset (Sym2 V) :=
  {s(u, x), s(v, x)}

/-- Case 1 admissibility of ten role vertices, which may coincide, in any vertex type. -/
def NonPrivateConfig {V : Type*} [DecidableEq V] (g : Fin 10 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8; let zk := g 9
  let base8 : Finset (Sym2 V) :=
    pageEdges ui vi wi ∪ pageEdges uk vk wk ∪ pageEdges ui vi xi ∪ pageEdges uk vk xk
  ({ui, vi, wi, xi, zi} : Finset V).card = 5 ∧
  ({uk, vk, wk, xk, zk} : Finset V).card = 5 ∧
  s(ui, vi) ≠ s(uk, vk) ∧
  base8.card = 8 ∧
  Disjoint (pageEdges ui vi zi) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  Disjoint (pageEdges uk vk zk) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  s(ui, vi) ∉ base8 ∪ pageEdges ui vi zi ∪ pageEdges uk vk zk ∧
  s(uk, vk) ∉ base8 ∪ pageEdges ui vi zi ∪ pageEdges uk vk zk ∧
  s(wi, xi) ∈ pageEdges uk vk wk

/-- Case 1 exchange: for `t` one of `uᵢ, vᵢ`, the cross triangle of book `i` on `t`, the third page
`Zᵢ`, and one of the second page `Qₖ` and the third page `Zₖ` are pairwise edge-disjoint. -/
def NonPrivateExchange {V : Type*} [DecidableEq V] (g : Fin 10 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let xk := g 8; let zk := g 9
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk zk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk zk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk zk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk zk))

/-- Case 2 admissibility of nine role vertices, which may coincide, in any vertex type. -/
def RootConfig {V : Type*} [DecidableEq V] (g : Fin 9 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8
  let base8 : Finset (Sym2 V) :=
    pageEdges ui vi wi ∪ pageEdges uk vk wk ∪ pageEdges ui vi xi ∪ pageEdges uk vk xk
  ({ui, vi, wi, xi, zi} : Finset V).card = 5 ∧
  ({uk, vk, wk, xk} : Finset V).card = 4 ∧
  ({s(ui, vi), s(uk, vk), s(wk, xk)} : Finset (Sym2 V)).card = 3 ∧
  base8.card = 8 ∧
  Disjoint (pageEdges ui vi zi) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  Disjoint ({s(ui, vi), s(uk, vk), s(wk, xk)} : Finset (Sym2 V))
    (base8 ∪ pageEdges ui vi zi) ∧
  s(wi, xi) ∈ pageEdges uk vk wk

/-- Case 2 exchange: for `t` one of `uᵢ, vᵢ`, the cross triangle of book `i` on `t`, the third page
`Zᵢ`, and one of the second page `Qₖ` and the two cross triangles of book `k` are pairwise
edge-disjoint. -/
def RootExchange {V : Type*} [DecidableEq V] (g : Fin 9 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk wk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges vk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges vk wk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk wk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges vk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges vk wk xk))

/-- The roles as vertices of the quotient: two roles share a vertex when they share a block. -/
def partitionMap {n : ℕ} (r : Setoid (Fin n)) : Fin n → Quotient r :=
  fun i => Quotient.mk r i

open Classical in
/-- The set partition `r` of ten roles is admissible in Case 1. -/
def PartitionNonPrivateConfig (r : Setoid (Fin 10)) : Prop := NonPrivateConfig (partitionMap r)

open Classical in
/-- The set partition `r` of ten roles has a Case 1 exchange. -/
def PartitionNonPrivateExchange (r : Setoid (Fin 10)) : Prop :=
  NonPrivateExchange (partitionMap r)

open Classical in
/-- The set partition `r` of nine roles is admissible in Case 2. -/
def PartitionRootConfig (r : Setoid (Fin 9)) : Prop := RootConfig (partitionMap r)

open Classical in
/-- The set partition `r` of nine roles has a Case 2 exchange. -/
def PartitionRootExchange (r : Setoid (Fin 9)) : Prop := RootExchange (partitionMap r)

/-! ### Private Bridge Lemmas (`TuzaChallenge` <-> `TuzaBound`) -/

private theorem nu_eq_tuzaBound (G : SimpleGraph V) : nu G = TuzaBound.nu G := by
  unfold nu
  let S : Set ℕ :=
    {n : ℕ | ∃ P : Finset (Finset (Sym2 V)), IsPacking (graphTriangles G) P ∧ P.card = n}
  have hmem : TuzaBound.nu G ∈ S := by
    obtain ⟨P, hP, hcard⟩ := (TuzaBound.le_nu_iff G (TuzaBound.nu G)).mp (le_refl _)
    have hle : P.card ≤ TuzaBound.nu G := hP.card_le
    exact ⟨P, hP, Nat.le_antisymm hle hcard⟩
  have hbdd : BddAbove S := by
    refine ⟨TuzaBound.nu G, ?_⟩
    rintro n ⟨P, hP, rfl⟩
    exact TuzaBound.IsPacking.card_le hP
  exact Nat.le_antisymm (csSup_le ⟨TuzaBound.nu G, hmem⟩ (by
    rintro n ⟨P, hP, rfl⟩
    exact TuzaBound.IsPacking.card_le hP)) (le_csSup hbdd hmem)

private theorem tau_eq_tuzaBound (G : SimpleGraph V) : tau G = TuzaBound.tau G := rfl

private theorem privateRedPages_eq_tuzaBound (F : Finset (Finset (Sym2 V)))
    (R : Finset (Sym2 V)) (P : Finset (Finset (Sym2 V))) :
    privateRedPages F R P = TuzaBound.privateRedPages F R P := by
  classical
  ext T
  simp only [privateRedPages, TuzaBound.mem_privateRedPages, mem_filter]

private theorem hier8129_to_tuzaBound {n t a m b h_hat h0 : ℚ} {p u : ℕ → ℚ}
    (h : IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u) :
    TuzaBound.IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u :=
  ⟨h.nonneg_n, h.nonneg_t, h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_h_hat, h.nonneg_h0,
   h.nonneg_p, h.nonneg_u, h.pack_am, h.pack_bm, h.pack_p0, h.split_u0, h.disj_pu,
   h.blue_budget, h.hit_degree, h.bound_3, h.bound_4'', h.bound_5, h.bound_5'',
   h.triv_r, h.col_r, h.book2_r, h.book3_r⟩

private theorem hier8129_of_tuzaBound {n t a m b h_hat h0 : ℚ} {p u : ℕ → ℚ}
    (h : TuzaBound.IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u) :
    IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u :=
  ⟨h.nonneg_n, h.nonneg_t, h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_h_hat, h.nonneg_h0,
   h.nonneg_p, h.nonneg_u, h.pack_am, h.pack_bm, h.pack_p0, h.split_u0, h.disj_pu,
   h.blue_budget, h.hit_degree, h.bound_3, h.bound_4'', h.bound_5, h.bound_5'',
   h.triv_r, h.col_r, h.book2_r, h.book3_r⟩

private theorem hier699_to_tuzaBound {n t a m b : ℚ} {p u : ℕ → ℚ}
    (h : IsValidInfiniteHierarchyPoint n t a m b p u) :
    TuzaBound.IsValidInfiniteHierarchyPoint n t a m b p u :=
  ⟨h.nonneg_n, h.nonneg_t, h.nonneg_a, h.nonneg_m, h.nonneg_b,
   h.nonneg_p, h.nonneg_u, h.pack_am, h.pack_bm, h.pack_p0, h.disj_pu,
   h.bound_3, h.bound_4', h.bound_5, h.triv_r, h.col_r, h.book2_r, h.book3_r⟩

private theorem hier699_of_tuzaBound {n t a m b : ℚ} {p u : ℕ → ℚ}
    (h : TuzaBound.IsValidInfiniteHierarchyPoint n t a m b p u) :
    IsValidInfiniteHierarchyPoint n t a m b p u :=
  ⟨h.nonneg_n, h.nonneg_t, h.nonneg_a, h.nonneg_m, h.nonneg_b,
   h.nonneg_p, h.nonneg_u, h.pack_am, h.pack_bm, h.pack_p0, h.disj_pu,
   h.bound_3, h.bound_4', h.bound_5, h.triv_r, h.col_r, h.book2_r, h.book3_r⟩

private theorem lpBase_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : FiniteLPBase db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.FiniteLPBase db a m b c d hh h0 h1 t :=
  ⟨h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_c, h.nonneg_d, h.nonneg_hh, h.nonneg_h0,
   h.nonneg_h1, h.nonneg_t, h.pack_am, h.pack_bm, h.pack_cb, h.pack_dhh, h.pack_h1d,
   h.blue_budget⟩

private theorem lpBase_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : TuzaBound.LPCertificates.FiniteLPBase db a m b c d hh h0 h1 t) :
    FiniteLPBase db a m b c d hh h0 h1 t :=
  ⟨h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_c, h.nonneg_d, h.nonneg_hh, h.nonneg_h0,
   h.nonneg_h1, h.nonneg_t, h.pack_am, h.pack_bm, h.pack_cb, h.pack_dhh, h.pack_h1d,
   h.blue_budget⟩

private theorem sevenRow_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : SevenRowLP db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.SevenRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_to_tuzaBound h.1, h.2⟩

private theorem sevenRow_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : TuzaBound.LPCertificates.SevenRowLP db a m b c d hh h0 h1 t) :
    SevenRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_of_tuzaBound h.1, h.2⟩

private theorem sixRow_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : SixRowLP db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.SixRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_to_tuzaBound h.1, h.2⟩

private theorem sixRow_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℝ}
    (h : TuzaBound.LPCertificates.SixRowLP db a m b c d hh h0 h1 t) :
    SixRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_of_tuzaBound h.1, h.2⟩

private theorem gadgetGraph_eq : gadgetGraph = TuzaBound.Gadget.gadgetGraph := by
  ext u v
  have hmem : s(u, v) ∈ ((gadgetRed ∪ gadgetBlue : Finset (Sym2 (Fin 32))) : Set (Sym2 (Fin 32))) ↔
      TuzaBound.Gadget.gadgetGraph.Adj u v := by
    rw [Finset.mem_coe, Finset.mem_union]
    exact or_congr TuzaBound.Gadget.mem_gadgetRed_iff TuzaBound.Gadget.mem_gadgetBlue_iff
  unfold gadgetGraph
  rw [SimpleGraph.fromEdgeSet_adj, hmem]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

private theorem feasible_iff {db : Bool} {rows : List LPRow} {a m b c d hh h0 h1 t : ℝ} :
    Feasible db rows a m b c d hh h0 h1 t ↔
      TuzaBound.LPCertificates.Feasible db rows a m b c d hh h0 h1 t :=
  ⟨fun h => ⟨lpBase_to_tuzaBound h.1, h.2⟩, fun h => ⟨lpBase_of_tuzaBound h.1, h.2⟩⟩

private theorem isLPMax_feasible {db : Bool} {rows : List LPRow} {v : ℝ}
    (h : TuzaBound.LPCertificates.IsLPMax (TuzaBound.LPCertificates.Feasible db rows) v) :
    IsLPMax (Feasible db rows) v := by
  refine ⟨fun a m b c d hh h0 h1 t ht => h.1 a m b c d hh h0 h1 t (feasible_iff.1 ht), ?_⟩
  obtain ⟨a, m, b, c, d, hh, h0, h1, hv⟩ := h.2
  exact ⟨a, m, b, c, d, hh, h0, h1, feasible_iff.2 hv⟩

private theorem isLPMax_sevenOn {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {v : ℝ}
    (h : TuzaBound.LPCertificates.IsLPMax (TuzaBound.LPCertificates.SevenOn Z) v) :
    IsLPMax (SevenOn Z) v := by
  refine ⟨fun a m b c d hh h0 h1 t ht =>
    h.1 a m b c d hh h0 h1 t ⟨feasible_iff.1 ht.1, ht.2⟩, ?_⟩
  obtain ⟨a, m, b, c, d, hh, h0, h1, hv⟩ := h.2
  exact ⟨a, m, b, c, d, hh, h0, h1, feasible_iff.2 hv.1, hv.2⟩

private theorem certifies_of {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    {v w3 w4 w5 w5dd w6a w6b w6c : ℝ}
    (h : TuzaBound.LPCertificates.Certifies Z v w3 w4 w5 w5dd w6a w6b w6c) :
    Certifies Z v w3 w4 w5 w5dd w6a w6b w6c :=
  ⟨h.1, h.2.1, fun a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB =>
    h.2.2 a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c (lpBase_to_tuzaBound hB)⟩

/-! ### Compared Theorems -/

theorem tuza_bound_81_29_nat (G : SimpleGraph V) :
    29 * tau G ≤ 81 * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_bound_81_29_nat G

theorem tuza_bound_81_29 (G : SimpleGraph V) :
    (tau G : ℚ) ≤ (81 / 29 : ℚ) * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_bound_81_29 G

theorem exists_small_triangle_transversal_81_29 (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      29 * C.card ≤ 81 * nu G := by
  rw [nu_eq_tuzaBound]
  exact TuzaBound.exists_small_triangle_transversal_81_29 G

theorem nu_complete4 : nu (⊤ : SimpleGraph (Fin 4)) = 1 := by
  rw [nu_eq_tuzaBound]
  exact TuzaBound.nu_complete4

theorem tau_complete4 : tau (⊤ : SimpleGraph (Fin 4)) = 2 := by
  rw [tau_eq_tuzaBound]
  exact TuzaBound.tau_complete4

theorem tuza_bound_81_29_strict (G : SimpleGraph V) (hnu : 0 < nu G) :
    29 * tau G + 1 ≤ 81 * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound] at *
  exact TuzaBound.tuza_bound_81_29_strict G hnu

theorem tuza_bound_81_29_components (G : SimpleGraph V) :
    29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_bound_81_29_components G

theorem cor_strict (G : SimpleGraph V) :
    (0 < nu G → 29 * tau G + 1 ≤ 81 * nu G) ∧
    (29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G) :=
  ⟨tuza_bound_81_29_strict G, tuza_bound_81_29_components G⟩

theorem tuza_bound_nat (G : SimpleGraph V) :
    250 * tau G ≤ 699 * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_bound_nat G

theorem tuza_bound (G : SimpleGraph V) :
    (tau G : ℚ) ≤ (699 / 250 : ℚ) * nu G := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_bound G

theorem exists_small_triangle_transversal (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      250 * C.card ≤ 699 * nu G := by
  rw [nu_eq_tuzaBound]
  exact TuzaBound.exists_small_triangle_transversal G

theorem infinite_depth_lp_81_29_exact :
    (∀ n t a m b h_hat h0 p u,
      IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u →
        t ≤ (81 / 29 : ℚ) * n) ∧
    (∃ n t a m b h_hat h0 p u,
      0 < n ∧ IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u ∧
        t = (81 / 29 : ℚ) * n) := by
  obtain ⟨hup, n, t, a, m, b, h_hat, h0, p, u, hn, hfeas, heq⟩ :=
    TuzaBound.infinite_depth_lp_81_29_exact
  exact ⟨fun _ _ _ _ _ _ _ _ _ h => hup _ _ _ _ _ _ _ _ _ (hier8129_to_tuzaBound h),
    ⟨n, t, a, m, b, h_hat, h0, p, u, hn, hier8129_of_tuzaBound hfeas, heq⟩⟩

theorem infinite_depth_lp_81_29_primal_unique
    {n t a m b h_hat h0 : ℚ} {p u : ℕ → ℚ}
    (h : IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u)
    (ht : t = (81 / 29 : ℚ) * n) :
    a = (6 / 29 : ℚ) * n ∧
    m = (23 / 29 : ℚ) * n ∧
    b = (18 / 29 : ℚ) * n ∧
    p 0 = (6 / 29 : ℚ) * n ∧
    h_hat = (6 / 29 : ℚ) * n ∧
    h0 = 0 ∧
    u 0 = (6 / 29 : ℚ) * n ∧
    ∀ k : ℕ, p (k + 1) = 0 ∧ u (k + 1) = 0 :=
  TuzaBound.infinite_depth_lp_81_29_primal_unique (hier8129_to_tuzaBound h) ht

theorem dual_certificate_81_29_unique
    {y3 y4 y5 y5p y6a y6b : ℚ}
    (hsum : y3 + y4 + y5 + y5p + y6a + y6b = 1)
    (h_a : -y3 + (5 / 2 : ℚ) * y4 ≤ 0)
    (h_b : (3 / 2 : ℚ) * y4 - y6a - y6b ≤ 0)
    (h_c : -y4 - y5 - 2 * y5p + 3 * y6a + 2 * y6b ≤ 0)
    (h_d : -y5 - 2 * y6a + 3 * y6b ≤ 0)
    (h_h0 : 2 * y5p - y6a ≤ 0)
    (h_obj : 3 * y3 + (3 / 2 : ℚ) * y4 + 3 * y5 + 3 * y5p + 3 * y6a + 3 * y6b ≤ 81 / 29) :
    y3 = 10 / 29 ∧ y4 = 4 / 29 ∧ y5 = 8 / 29 ∧
      y5p = 1 / 29 ∧ y6a = 2 / 29 ∧ y6b = 4 / 29 :=
  TuzaBound.dual_certificate_81_29_unique hsum h_a h_b h_c h_d h_h0 h_obj

theorem infinite_depth_lp_exact_699_250 :
    (∀ n t a m b p u, IsValidInfiniteHierarchyPoint n t a m b p u →
      t ≤ (699 / 250 : ℚ) * n) ∧
    (∃ n t a m b p u, 0 < n ∧ IsValidInfiniteHierarchyPoint n t a m b p u ∧
      t = (699 / 250 : ℚ) * n) := by
  obtain ⟨hup, n, t, a, m, b, p, u, hn, hfeas, heq⟩ :=
    TuzaBound.infinite_depth_lp_exact_699_250
  exact ⟨fun _ _ _ _ _ _ _ h => hup _ _ _ _ _ _ _ (hier699_to_tuzaBound h),
    ⟨n, t, a, m, b, p, u, hn, hier699_of_tuzaBound hfeas, heq⟩⟩

theorem nu_disjointK4 (k : ℕ) : nu (disjointK4 k) = k := by
  rw [nu_eq_tuzaBound]
  exact TuzaBound.nu_disjointK4 k

theorem tau_disjointK4 (k : ℕ) : tau (disjointK4 k) = 2 * k := by
  rw [tau_eq_tuzaBound]
  exact TuzaBound.tau_disjointK4 k

theorem tuza_tight_disjointK4 (k : ℕ) :
    tau (disjointK4 k) = 2 * nu (disjointK4 k) := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_tight_disjointK4 k

theorem nu_disjointK5 (k : ℕ) : nu (disjointK5 k) = 2 * k := by
  rw [nu_eq_tuzaBound]
  exact TuzaBound.nu_disjointK5 k

theorem tau_disjointK5 (k : ℕ) : tau (disjointK5 k) = 4 * k := by
  rw [tau_eq_tuzaBound]
  exact TuzaBound.tau_disjointK5 k

theorem tuza_tight_disjointK5 (k : ℕ) :
    tau (disjointK5 k) = 2 * nu (disjointK5 k) := by
  rw [tau_eq_tuzaBound, nu_eq_tuzaBound]
  exact TuzaBound.tuza_tight_disjointK5 k

theorem prop_gadget_part_i :
    Disjoint gadgetRed gadgetBlue ∧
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
    nu gadgetGraph = 14 ∧ tau gadgetGraph = 14 := by
  refine ⟨TuzaBound.Gadget.gadgetRed_disjoint_blue, ?_⟩
  rw [gadgetGraph_eq]
  simp only [privateRedPages_eq_tuzaBound, nu_eq_tuzaBound, tau_eq_tuzaBound]
  obtain ⟨hiso, _, hE, hr, hb, he, ht, h1, hP0, hP1, hP2, c0, c1, c2, u0, u1, u2, hnu, htau⟩ :=
    TuzaBound.Gadget.gadgetGraph_prop11i
  obtain ⟨f0, f1, f2⟩ := TuzaBound.Gadget.gadgetGraph_cover_formulas
  exact ⟨hE, hiso, hr, hb, he, ht, h1,
    ⟨TuzaBound.Gadget.gadgetP0, TuzaBound.Gadget.gadgetP1, TuzaBound.Gadget.gadgetP2,
      hP0, hP1, hP2, c0, c1, c2, u0, u1, u2, f0, f1, f2⟩, hnu, htau⟩

theorem prop_gadget_part_ii :
    (IsLPMax (Feasible true [Row3, Row4p, Row5, Row6a, Row6c]) (699 / 250) ∧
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
    (∀ t : ℝ, Row5 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ t ≤ 141 / 59) :=
  ⟨⟨isLPMax_feasible TuzaBound.LPCertificates.lp_max_ladder_one,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_ladder_two,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_ladder_three,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_ladder_four,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_ladder_five⟩,
    ⟨isLPMax_feasible TuzaBound.LPCertificates.lp_max_seven_unique.1, fun a m b c d hh h0 h1 =>
      feasible_iff.trans (TuzaBound.LPCertificates.lp_max_seven_unique.2 a m b c d hh h0 h1)⟩,
    ⟨isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row3,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row4dd,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row5,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row5dd,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row6a,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row6b,
      isLPMax_feasible TuzaBound.LPCertificates.lp_max_drop_row6c⟩,
    ⟨⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_hh_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_hh_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_d_hh_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_d_hh_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_h_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_h_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_d_h_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_d_h_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_c_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_c_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_a_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_a_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_a_h_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_a_h_zero⟩,
      ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_slice_b_zero, certifies_of TuzaBound.LPCertificates.certifies_slice_b_zero⟩⟩,
    ⟨isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_neutral_d,
      isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_neutral_h0,
      isLPMax_sevenOn TuzaBound.LPCertificates.lp_max_neutral_h1⟩,
    TuzaBound.LPCertificates.wang_point_rows.2.1, TuzaBound.LPCertificates.wang_point_rows.2.2⟩

theorem prop_gadget_part_iii :
    (Nat.card (Setoid (Fin 10)) = 115975 ∧
      Nat.card {C : Set (Set (Fin 10)) // Setoid.IsPartition C} = 115975 ∧
      Nat.card {r : Setoid (Fin 10) // PartitionNonPrivateConfig r} = 28 ∧
      ∀ r : Setoid (Fin 10), PartitionNonPrivateConfig r → PartitionNonPrivateExchange r) ∧
    (Nat.card (Setoid (Fin 9)) = 21147 ∧
      Nat.card {C : Set (Set (Fin 9)) // Setoid.IsPartition C} = 21147 ∧
      Nat.card {r : Setoid (Fin 9) // PartitionRootConfig r} = 12 ∧
      ∀ r : Setoid (Fin 9), PartitionRootConfig r → PartitionRootExchange r) :=
  TuzaBound.TwoBookPartitions.prop11_iii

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
        ∀ r : Setoid (Fin 9), PartitionRootConfig r → PartitionRootExchange r)) :=
  ⟨prop_gadget_part_i, prop_gadget_part_ii, prop_gadget_part_iii⟩

end TuzaChallenge
