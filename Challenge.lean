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
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Palomar Challenge: Universal `81 / 29` Bound and Complete Companion Results for Tuza's Conjecture

Exposes all 10 main results of the companion paper
("An 81/29 Upper Bound for Tuza's Conjecture via Helper Arborescences and Opposite-Edge Elimination",
https://mathdiscoveries.org/results/tuza-triangle-cover) together with the `K_4` non-vacuity checks:

- **Theorem 2 (`tuza_bound_81_29_nat`, `tuza_bound_81_29`, `exists_small_triangle_transversal_81_29`)**:
  Unconditional `29 * τ(G) ≤ 81 * ν(G)` for every finite simple graph `G`.
- **Corollary 3 (`tuza_bound_81_29_strict`, `tuza_bound_81_29_components`, `cor_strict`)**:
  Strict slack `29 * τ(G) + 1 ≤ 81 * ν(G)` when `0 < ν(G)`, and `29 * τ(G) + q ≤ 81 * ν(G)`
  where `q` is the number of triangle-bearing connected components of `G`.
- **Theorem 4 (`tuza_bound_nat`, `tuza_bound`, `exists_small_triangle_transversal`)**:
  Stage-1 helper-coupling bound `250 * τ(G) ≤ 699 * ν(G)`.
- **Theorem 5 (`infinite_depth_lp_81_29_exact`)**:
  Exact `81 / 29` optimality of the unrelaxed infinite-depth rational hierarchy.
- **Theorem 6 (`infinite_depth_lp_81_29_primal_unique`)**:
  Primal extreme-ray uniqueness across all coordinates and depths.
- **Theorem 7 (`dual_certificate_81_29_unique`)**:
  Six-row dual certificate uniqueness `(10, 4, 8, 1, 2, 4) / 29`.
- **Proposition 8 (`infinite_depth_lp_exact_699_250`)**:
  Exact `699 / 250` Stage-1 infinite-depth LP barrier.
- **Proposition 9 (`nu_disjointK4`, `tau_disjointK4`, `tuza_tight_disjointK4`)**:
  Infinite sharpness family `k · K_4` with `ν = k`, `τ = 2k`, `τ = 2ν`.
- **Proposition 10 (`nu_disjointK5`, `tau_disjointK5`, `tuza_tight_disjointK5`)**:
  Infinite sharpness family `k · K_5` with `ν = 2k`, `τ = 4k`, `τ = 2ν`.
- **Proposition 11 (`prop_gadget_part_i`, `prop_gadget_part_ii`, `prop_gadget_part_iii`, `prop_gadget`)**:
  32-vertex gadget `H_{14,3,1}`, exact rational LP ablation ladder / one-row deletions /
  conditional slices / face-width uniqueness / Wang's point, and exhaustive two-book
  set-partition checks (`Bell_10 = 115,975` -> 28 admissible, 0 obstructions;
  `Bell_9 = 21,147` -> 12 admissible, 0 obstructions).
- **Non-vacuity (`nu_complete4`, `tau_complete4`)**: `ν(K_4) = 1`, `τ(K_4) = 2`.

All definitions here use only Mathlib primitives in term mode (no `by` blocks or destructuring lambdas).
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
/-- Packing members whose red edge occurs in no other member of `F`. -/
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

/-- Base normalized (`n = 1`) finite LP domain for ablation, deletion, and slice checks. -/
structure FiniteLPBase (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℚ) : Prop where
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

def Row3 (a _m _b _c _d _hh _h0 _h1 t : ℚ) : Prop :=
  t ≤ 3 - a
def Row4dd (a _m b c _d hh _h0 _h1 t : ℚ) : Prop :=
  t ≤ (3 / 2 : ℚ) + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - c + (1 / 4 : ℚ) * hh
def Row5 (a m _b c d _hh _h0 _h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - c - d
def Row5dd (a m _b c _d hh h0 _h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + hh + 2 * h0
def Row6a (a m b c d hh h0 h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 3 * c - 2 * d - hh - h0 + h1
def Row6b (a m b c d _hh _h0 h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 2 * c + 3 * d - h1
def Row6c (a m b c d _hh _h0 h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - b + 2 * c + (8 / 3 : ℚ) * d - (2 / 3 : ℚ) * h1
def Row4p (a _m b c _d hh h0 _h1 t : ℚ) : Prop :=
  t ≤ (3 / 2 : ℚ) + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - c + (1 / 4 : ℚ) * hh + (1 / 4 : ℚ) * h0
def Row3h (a m _b c _d hh h0 _h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + 3 * hh + 3 * h0
def Row2h (a m _b c _d hh h0 _h1 t : ℚ) : Prop :=
  t ≤ 3 * a + 3 * m - 2 * c + 2 * hh + 2 * h0
def Row4wang (a _m b c _d hh _h0 _h1 t : ℚ) : Prop :=
  t ≤ (3 / 2 : ℚ) + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - c + (3 / 8 : ℚ) * hh
def Row4depth (a _m b c d hh _h0 _h1 t : ℚ) : Prop :=
  t ≤ (3 / 2 : ℚ) + (5 / 2 : ℚ) * a + (3 / 2 : ℚ) * b - (7 / 8 : ℚ) * c -
    (1 / 8 : ℚ) * d + (1 / 8 : ℚ) * hh

def SevenRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℚ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t ∧
  Row6c a m b c d hh h0 h1 t

def SixRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℚ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t

/-- A canonical set partition (restricted-growth string) of `Fin n`:
every color `k < (f i).val` has already appeared at some earlier index `j < i`. -/
def IsRGS {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ, k < (f i).val → ∃ j : Fin n, j < i ∧ (f j).val = k

/-- Admissibility predicate for 10-role non-private two-book configurations (Case 1). -/
def IsAdmissibleNonPrivate10 (f : Fin 10 → Fin 10) : Prop :=
  let ui := f 0; let vi := f 1; let wi := f 2; let xi := f 3; let zi := f 4
  let uk := f 5; let vk := f 6; let wk := f 7; let xk := f 8; let zk := f 9
  let ei : Sym2 (Fin 10) := s(ui, vi)
  let ek : Sym2 (Fin 10) := s(uk, vk)
  let bti : Finset (Sym2 (Fin 10)) := {s(ui, wi), s(vi, wi)}
  let btk : Finset (Sym2 (Fin 10)) := {s(uk, wk), s(vk, wk)}
  let bqi : Finset (Sym2 (Fin 10)) := {s(ui, xi), s(vi, xi)}
  let bqk : Finset (Sym2 (Fin 10)) := {s(uk, xk), s(vk, xk)}
  let bzi : Finset (Sym2 (Fin 10)) := {s(ui, zi), s(vi, zi)}
  let bzk : Finset (Sym2 (Fin 10)) := {s(uk, zk), s(vk, zk)}
  let base8 : Finset (Sym2 (Fin 10)) := bti ∪ btk ∪ bqi ∪ bqk
  ({ui, vi, wi, xi, zi} : Finset (Fin 10)).card = 5 ∧
  ({uk, vk, wk, xk, zk} : Finset (Fin 10)).card = 5 ∧
  ei ≠ ek ∧
  base8.card = 8 ∧
  Disjoint bzi (bti ∪ btk) ∧
  Disjoint bzk (bti ∪ btk) ∧
  ei ∉ base8 ∪ bzi ∪ bzk ∧
  ek ∉ base8 ∪ bzi ∪ bzk ∧
  s(wi, xi) ∈ btk

/-- Valid 2-for-3 exchange witness for 10-role non-private configurations (Case 1). -/
def HasNonPrivateExchange10 (f : Fin 10 → Fin 10) : Prop :=
  let ui := f 0; let vi := f 1; let wi := f 2; let xi := f 3; let zi := f 4
  let uk := f 5; let vk := f 6; let xk := f 8; let zk := f 9
  let ei : Sym2 (Fin 10) := s(ui, vi)
  let ek : Sym2 (Fin 10) := s(uk, vk)
  let fi : Sym2 (Fin 10) := s(wi, xi)
  let uu : Finset (Sym2 (Fin 10)) := {s(ui, wi), s(ui, xi), fi}
  let uv : Finset (Sym2 (Fin 10)) := {s(vi, wi), s(vi, xi), fi}
  let zi_t : Finset (Sym2 (Fin 10)) := {ei, s(ui, zi), s(vi, zi)}
  let qk_t : Finset (Sym2 (Fin 10)) := {ek, s(uk, xk), s(vk, xk)}
  let zk_t : Finset (Sym2 (Fin 10)) := {ek, s(uk, zk), s(vk, zk)}
  (Disjoint uu zi_t ∧ Disjoint uu qk_t ∧ Disjoint zi_t qk_t) ∨
  (Disjoint uu zi_t ∧ Disjoint uu zk_t ∧ Disjoint zi_t zk_t) ∨
  (Disjoint uv zi_t ∧ Disjoint uv qk_t ∧ Disjoint zi_t qk_t) ∨
  (Disjoint uv zi_t ∧ Disjoint uv zk_t ∧ Disjoint zi_t zk_t)

/-- Admissibility predicate for 9-role root two-book configurations (Case 2). -/
def IsAdmissibleRoot9 (f : Fin 9 → Fin 9) : Prop :=
  let ui := f 0; let vi := f 1; let wi := f 2; let xi := f 3; let zi := f 4
  let uk := f 5; let vk := f 6; let wk := f 7; let xk := f 8
  let ei : Sym2 (Fin 9) := s(ui, vi)
  let ek : Sym2 (Fin 9) := s(uk, vk)
  let fk : Sym2 (Fin 9) := s(wk, xk)
  let bti : Finset (Sym2 (Fin 9)) := {s(ui, wi), s(vi, wi)}
  let btk : Finset (Sym2 (Fin 9)) := {s(uk, wk), s(vk, wk)}
  let bqi : Finset (Sym2 (Fin 9)) := {s(ui, xi), s(vi, xi)}
  let bqk : Finset (Sym2 (Fin 9)) := {s(uk, xk), s(vk, xk)}
  let bzi : Finset (Sym2 (Fin 9)) := {s(ui, zi), s(vi, zi)}
  let base8 : Finset (Sym2 (Fin 9)) := bti ∪ btk ∪ bqi ∪ bqk
  ({ui, vi, wi, xi, zi} : Finset (Fin 9)).card = 5 ∧
  ({uk, vk, wk, xk} : Finset (Fin 9)).card = 4 ∧
  ({ei, ek, fk} : Finset (Sym2 (Fin 9))).card = 3 ∧
  base8.card = 8 ∧
  Disjoint bzi (bti ∪ btk) ∧
  Disjoint ({ei, ek, fk} : Finset (Sym2 (Fin 9))) (base8 ∪ bzi) ∧
  s(wi, xi) ∈ btk

/-- Valid 2-for-3 exchange witness for 9-role root configurations (Case 2). -/
def HasRootExchange9 (f : Fin 9 → Fin 9) : Prop :=
  let ui := f 0; let vi := f 1; let wi := f 2; let xi := f 3; let zi := f 4
  let uk := f 5; let vk := f 6; let wk := f 7; let xk := f 8
  let ei : Sym2 (Fin 9) := s(ui, vi)
  let ek : Sym2 (Fin 9) := s(uk, vk)
  let fk : Sym2 (Fin 9) := s(wk, xk)
  let fi : Sym2 (Fin 9) := s(wi, xi)
  let uu : Finset (Sym2 (Fin 9)) := {s(ui, wi), s(ui, xi), fi}
  let uv : Finset (Sym2 (Fin 9)) := {s(vi, wi), s(vi, xi), fi}
  let zi_t : Finset (Sym2 (Fin 9)) := {ei, s(ui, zi), s(vi, zi)}
  let qk_t : Finset (Sym2 (Fin 9)) := {ek, s(uk, xk), s(vk, xk)}
  let cku : Finset (Sym2 (Fin 9)) := {fk, s(uk, wk), s(uk, xk)}
  let ckv : Finset (Sym2 (Fin 9)) := {fk, s(vk, wk), s(vk, xk)}
  (Disjoint uu zi_t ∧ Disjoint uu qk_t ∧ Disjoint zi_t qk_t) ∨
  (Disjoint uu zi_t ∧ Disjoint uu cku ∧ Disjoint zi_t cku) ∨
  (Disjoint uu zi_t ∧ Disjoint uu ckv ∧ Disjoint zi_t ckv) ∨
  (Disjoint uv zi_t ∧ Disjoint uv qk_t ∧ Disjoint zi_t qk_t) ∨
  (Disjoint uv zi_t ∧ Disjoint uv cku ∧ Disjoint zi_t cku) ∨
  (Disjoint uv zi_t ∧ Disjoint uv ckv ∧ Disjoint zi_t ckv)

open Classical in
/-- Finite set of all restricted-growth strings (canonical set partitions) of `Fin n`. -/
noncomputable def rgsSet (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter (fun f : Fin n → Fin n => IsRGS f)

open Classical in
/-- Finite set of admissible 10-role non-private restricted-growth strings. -/
noncomputable def admissibleNonPrivate10Set : Finset (Fin 10 → Fin 10) :=
  univ.filter (fun f : Fin 10 → Fin 10 => IsRGS f ∧ IsAdmissibleNonPrivate10 f)

open Classical in
/-- Finite set of admissible 9-role root restricted-growth strings. -/
noncomputable def admissibleRoot9Set : Finset (Fin 9 → Fin 9) :=
  univ.filter (fun f : Fin 9 → Fin 9 => IsRGS f ∧ IsAdmissibleRoot9 f)

/-- **Theorem 2 (Natural-Number Form):** Every finite simple graph `G`
satisfies `29 * τ(G) ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_nat (G : SimpleGraph V) :
    29 * tau G ≤ 81 * nu G := by
  sorry

/-- **Theorem 2 (Rational Form):** Every finite simple graph `G`
satisfies `τ(G) ≤ (81 / 29) * ν(G)`. -/
theorem tuza_bound_81_29 (G : SimpleGraph V) :
    (tau G : ℚ) ≤ (81 / 29 : ℚ) * nu G := by
  sorry

/-- **Theorem 2 (Explicit Transversal Witness):** Every finite simple graph `G` has an edge
subset `C ⊆ E(G)` hitting every triangle of `G` with `29 * |C| ≤ 81 * ν(G)`. -/
theorem exists_small_triangle_transversal_81_29 (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      29 * C.card ≤ 81 * nu G := by
  sorry

/-- **Non-Vacuity (`ν(K_4) = 1`)** -/
theorem nu_complete4 : nu (⊤ : SimpleGraph (Fin 4)) = 1 := by
  sorry

/-- **Non-Vacuity (`τ(K_4) = 2`)** -/
theorem tau_complete4 : tau (⊤ : SimpleGraph (Fin 4)) = 2 := by
  sorry

/-- **Corollary 3(a):** Every finite simple graph `G` with `0 < ν(G)` satisfies
`29 * τ(G) + 1 ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_strict (G : SimpleGraph V) (hnu : 0 < nu G) :
    29 * tau G + 1 ≤ 81 * nu G := by
  sorry

/-- **Corollary 3(b):** If `q = (triangleBearingComponents G).card` is the number of
connected components of `G` containing a triangle, then `29 * τ(G) + q ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_components (G : SimpleGraph V) :
    29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G := by
  sorry

/-- **Corollary 3 (Combined):** Strict finite-graph slack and connected-component strengthening. -/
theorem cor_strict (G : SimpleGraph V) :
    (0 < nu G → 29 * tau G + 1 ≤ 81 * nu G) ∧
    (29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G) := by
  sorry

/-- **Theorem 4 (Natural-Number Form):** Every finite simple graph `G`
satisfies `250 * τ(G) ≤ 699 * ν(G)`. -/
theorem tuza_bound_nat (G : SimpleGraph V) :
    250 * tau G ≤ 699 * nu G := by
  sorry

/-- **Theorem 4 (Rational Form):** Every finite simple graph `G`
satisfies `τ(G) ≤ (699 / 250) * ν(G)`. -/
theorem tuza_bound (G : SimpleGraph V) :
    (tau G : ℚ) ≤ (699 / 250 : ℚ) * nu G := by
  sorry

/-- **Theorem 4 (Explicit Transversal Witness):** Every finite simple graph `G` has an edge
subset `C ⊆ E(G)` hitting every triangle of `G` with `250 * |C| ≤ 699 * ν(G)`. -/
theorem exists_small_triangle_transversal (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      250 * C.card ≤ 699 * nu G := by
  sorry

/-- **Theorem 5 (Exact `81/29` Infinite-Depth LP Barrier):**
Every feasible point of the infinite-depth `81/29` hierarchy satisfies `t ≤ (81 / 29) * n`,
and equality is attained at positive scale `n > 0`. -/
theorem infinite_depth_lp_81_29_exact :
    (∀ n t a m b h_hat h0 p u,
      IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u →
        t ≤ (81 / 29 : ℚ) * n) ∧
    (∃ n t a m b h_hat h0 p u,
      0 < n ∧ IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u ∧
        t = (81 / 29 : ℚ) * n) := by
  sorry

/-- **Theorem 6 (Primal Extreme-Ray Uniqueness):**
Every feasible point of the infinite-depth `81/29` hierarchy attaining `t = (81 / 29) * n`
is uniquely determined across all coordinates and all depths `k : ℕ`. -/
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
    ∀ k : ℕ, p (k + 1) = 0 ∧ u (k + 1) = 0 := by
  sorry

/-- **Theorem 7 (Six-Row Dual Certificate Uniqueness):**
Any normalized dual vector satisfying the five elimination inequalities for `a, b, c, d, h_0`
and objective `≤ 81 / 29` equals `(10, 4, 8, 1, 2, 4) / 29`. -/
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
      y5p = 1 / 29 ∧ y6a = 2 / 29 ∧ y6b = 4 / 29 := by
  sorry

/-- **Proposition 8 (Pre-Elimination Stage-1 LP Barrier):**
`699 / 250` is exact on the Stage-1 infinite-depth rational hierarchy. -/
theorem infinite_depth_lp_exact_699_250 :
    (∀ n t a m b p u, IsValidInfiniteHierarchyPoint n t a m b p u →
      t ≤ (699 / 250 : ℚ) * n) ∧
    (∃ n t a m b p u, 0 < n ∧ IsValidInfiniteHierarchyPoint n t a m b p u ∧
      t = (699 / 250 : ℚ) * n) := by
  sorry

/-- **Proposition 9 (`ν(k · K_4) = k`)** -/
theorem nu_disjointK4 (k : ℕ) : nu (disjointK4 k) = k := by
  sorry

/-- **Proposition 9 (`τ(k · K_4) = 2 * k`)** -/
theorem tau_disjointK4 (k : ℕ) : tau (disjointK4 k) = 2 * k := by
  sorry

/-- **Proposition 9 (Infinite `K_4` Sharpness Family):** `τ(k · K_4) = 2 * ν(k · K_4)`. -/
theorem tuza_tight_disjointK4 (k : ℕ) :
    tau (disjointK4 k) = 2 * nu (disjointK4 k) := by
  sorry

/-- **Proposition 10 (`ν(k · K_5) = 2 * k`)** -/
theorem nu_disjointK5 (k : ℕ) : nu (disjointK5 k) = 2 * k := by
  sorry

/-- **Proposition 10 (`τ(k · K_5) = 4 * k`)** -/
theorem tau_disjointK5 (k : ℕ) : tau (disjointK5 k) = 4 * k := by
  sorry

/-- **Proposition 10 (Infinite `K_5` Sharpness Family):** `τ(k · K_5) = 2 * ν(k · K_5)`. -/
theorem tuza_tight_disjointK5 (k : ℕ) :
    tau (disjointK5 k) = 2 * nu (disjointK5 k) := by
  sorry

/-- **Proposition 11(i) (Companion 32-Vertex Gadget `H_{14,3,1}`):**
Existence on `Fin 32` of the 62-edge (14 red, 48 blue), 32-triangle one-red graph with
three-layer maximum packings of sizes `(14, 3, 1)`, private counts `(0, 0, 1)`,
three local cover formulas equal to `(36, 36, 36)`, and `ν = τ = 14`. -/
theorem prop_gadget_part_i :
    ∃ (H : SimpleGraph (Fin 32)) (R B : Finset (Sym2 (Fin 32)))
      (P₀ P₁ P₂ : Finset (Finset (Sym2 (Fin 32)))),
      Disjoint R B ∧
      graphEdges H = R ∪ B ∧
      R.card = 14 ∧ B.card = 48 ∧ (graphEdges H).card = 62 ∧
      (graphTriangles H).card = 32 ∧
      (∀ T ∈ graphTriangles H, (T ∩ R).card = 1) ∧
      IsMaximumPacking (graphTriangles H) P₀ ∧
      IsMaximumPacking (residual (graphTriangles H) (blueEdges R P₀)) P₁ ∧
      IsMaximumPacking
        (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) P₂ ∧
      P₀.card = 14 ∧ P₁.card = 3 ∧ P₂.card = 1 ∧
      (privateRedPages (graphTriangles H) R P₀).card = 0 ∧
      (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card = 0 ∧
      (privateRedPages
        (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card = 1 ∧
      (3 * P₀.card - 2 * P₁.card +
        (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card -
        (privateRedPages (graphTriangles H) R P₀).card = 36) ∧
      (2 * P₀.card + 3 * P₁.card - 2 * P₂.card +
        (privateRedPages
          (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card -
        (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card = 36) ∧
      (2 * P₀.card + 2 * P₁.card + 3 * P₂.card -
        (privateRedPages
          (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card = 36) ∧
      nu H = 14 ∧ tau H = 14 := by
  sorry

/-- **Proposition 11(ii) (Exact Rational LP Ablation Ladder, One-Row Deletions,
Conditional Slices, Primal Face-Width Uniqueness, and Wang-Point Row Values):**
Exact primal-dual optima for the 5-step ablation ladder starting at `699/250` (`699/250`,
`3687/1319`, `109/39`, `4071/1457`, `81/29`), all 7 one-row deletions (`3, 3, 37/13, 699/250,
45/16, 81/29, 81/29`), all 8 conditional slices plus the 3 neutral coordinates, primal
face-width uniqueness of the seven-row `81/29` optimum (uniqueness of the six-row dual
certificate is Theorem 7, `dual_certificate_81_29_unique`), and the numeric values of rows (3)
and (5) at Wang's point `(12, 39, 39, 12, 0, 0) / 59` (`3 · 59 - 12 = 165` vs
`3 · 12 + 3 · 39 - 12 - 0 = 141`) together with the gaps `165/59 - 699/250`,
`699/250 - 81/29`, and `165/59 - 81/29`. -/
theorem prop_gadget_part_ii :
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6c a m b c d hh h0 h1 t → t ≤ 699 / 250) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6c a m b c d hh h0 h1 t ∧ t = 699 / 250)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row3h a m b c d hh h0 h1 t →
        Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3687 / 1319) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row3h a m b c d hh h0 h1 t ∧
        Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3687 / 1319)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row2h a m b c d hh h0 h1 t →
        Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 109 / 39) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row2h a m b c d hh h0 h1 t ∧
        Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 109 / 39)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4wang a m b c d hh h0 h1 t →
        Row4depth a m b c d hh h0 h1 t → Row5 a m b c d hh h0 h1 t →
        Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 4071 / 1457) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase true a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4wang a m b c d hh h0 h1 t ∧
        Row4depth a m b c d hh h0 h1 t ∧ Row5 a m b c d hh h0 h1 t ∧
        Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 4071 / 1457)) ∧
    ((∀ a m b c d hh h0 h1 t, SixRowLP true a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
      (∃ a m b c d hh h0 h1 t, SixRowLP true a m b c d hh h0 h1 t ∧ t = 81 / 29)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row4dd a m b c d hh h0 h1 t → Row5 a m b c d hh h0 h1 t →
        Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row4dd a m b c d hh h0 h1 t ∧ Row5 a m b c d hh h0 h1 t ∧
        Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row5 a m b c d hh h0 h1 t →
        Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row5 a m b c d hh h0 h1 t ∧
        Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
        Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 37 / 13) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
        Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 37 / 13)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 699 / 250) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 699 / 250)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row5dd a m b c d hh h0 h1 t →
        Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 45 / 16) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row5dd a m b c d hh h0 h1 t ∧
        Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 45 / 16)) ∧
    ((∀ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t →
        Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
        Row5 a m b c d hh h0 h1 t → Row5dd a m b c d hh h0 h1 t →
        Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
      (∃ a m b c d hh h0 h1 t,
        FiniteLPBase false a m b c d hh h0 h1 t ∧
        Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
        Row5 a m b c d hh h0 h1 t ∧ Row5dd a m b c d hh h0 h1 t ∧
        Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 81 / 29)) ∧
    ((∀ a m b c d hh h0 h1 t, SixRowLP false a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
      (∃ a m b c d hh h0 h1 t, SixRowLP false a m b c d hh h0 h1 t ∧ t = 81 / 29)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → hh = 0 → t ≤ 282 / 101) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ hh = 0 ∧ t = 282 / 101)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → d = 0 → hh = 0 → t ≤ 39 / 14) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ d = 0 ∧ hh = 0 ∧ t = 39 / 14)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → hh = 0 → h0 = 0 → t ≤ 36 / 13) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ hh = 0 ∧ h0 = 0 ∧ t = 36 / 13)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → d = 0 → hh = 0 → h0 = 0 → t ≤ 11 / 4) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ d = 0 ∧ hh = 0 ∧ h0 = 0 ∧ t = 11 / 4)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → c = 0 → t ≤ 27 / 10) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ c = 0 ∧ t = 27 / 10)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → a = 0 → t ≤ 51 / 19) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ a = 0 ∧ t = 51 / 19)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → a = 0 → hh = 0 → h0 = 0 → t ≤ 21 / 8) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ a = 0 ∧ hh = 0 ∧ h0 = 0 ∧ t = 21 / 8)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → b = 0 → t ≤ 18 / 7) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ b = 0 ∧ t = 18 / 7)) ∧
    ((∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
      (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ d = 0 ∧ h0 = 0 ∧ h1 = 0 ∧ t = 81 / 29)) ∧
    (∀ a m b c d hh h0 h1 t, SevenRowLP true a m b c d hh h0 h1 t → 81 / 29 ≤ t →
      a = 6 / 29 ∧ m = 23 / 29 ∧ b = 18 / 29 ∧ c = 6 / 29 ∧
      d = 0 ∧ hh = 6 / 29 ∧ h0 = 0 ∧ h1 = 0 ∧ t = 81 / 29 ∧
      1 - a ≤ 3 * m - b - 2 * hh) ∧
    ((3 * (59 : ℚ) - 12 = 165) ∧
      (3 * (12 : ℚ) + 3 * 39 - 12 - 0 = 141) ∧
      ((165 / 59 : ℚ) - 699 / 250 = 9 / 14750) ∧
      ((699 / 250 : ℚ) - 81 / 29 = 21 / 7250) ∧
      ((165 / 59 : ℚ) - 81 / 29 = 6 / 1711)) := by
  sorry

/-- **Proposition 11(iii) (Exhaustive Two-Book Set-Partition Checks):**
All `Bell_10 = 115,975` set partitions of 10 roles yield `28` admissible non-private
configurations and `0` obstructions; all `Bell_9 = 21,147` set partitions of 9 roles yield
`12` admissible root configurations and `0` obstructions. -/
theorem prop_gadget_part_iii :
    (rgsSet 10).card = 115975 ∧
    admissibleNonPrivate10Set.card = 28 ∧
    (∀ f : Fin 10 → Fin 10, IsRGS f → IsAdmissibleNonPrivate10 f → HasNonPrivateExchange10 f) ∧
    (rgsSet 9).card = 21147 ∧
    admissibleRoot9Set.card = 12 ∧
    (∀ f : Fin 9 → Fin 9, IsRGS f → IsAdmissibleRoot9 f → HasRootExchange9 f) := by
  sorry

/-- **Proposition 11 (Combined Summary Statement):**
Companion 32-vertex gadget `H_{14,3,1}`, exhaustive two-book set-partition verification,
the six-row `81/29` LP bound, seven-row primal-face uniqueness, and the Wang-point row
values (the full ablation ladder, one-row deletions, and conditional slices are in
`prop_gadget_part_ii`). -/
theorem prop_gadget :
    (∃ (H : SimpleGraph (Fin 32)) (R B : Finset (Sym2 (Fin 32)))
      (P₀ P₁ P₂ : Finset (Finset (Sym2 (Fin 32)))),
      Disjoint R B ∧
      graphEdges H = R ∪ B ∧
      R.card = 14 ∧ B.card = 48 ∧ (graphEdges H).card = 62 ∧
      (graphTriangles H).card = 32 ∧
      (∀ T ∈ graphTriangles H, (T ∩ R).card = 1) ∧
      IsMaximumPacking (graphTriangles H) P₀ ∧
      IsMaximumPacking (residual (graphTriangles H) (blueEdges R P₀)) P₁ ∧
      IsMaximumPacking
        (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) P₂ ∧
      P₀.card = 14 ∧ P₁.card = 3 ∧ P₂.card = 1 ∧
      (privateRedPages (graphTriangles H) R P₀).card = 0 ∧
      (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card = 0 ∧
      (privateRedPages
        (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card = 1 ∧
      (3 * P₀.card - 2 * P₁.card +
        (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card -
        (privateRedPages (graphTriangles H) R P₀).card = 36) ∧
      (2 * P₀.card + 3 * P₁.card - 2 * P₂.card +
        (privateRedPages
          (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card -
        (privateRedPages (residual (graphTriangles H) (blueEdges R P₀)) R P₁).card = 36) ∧
      (2 * P₀.card + 2 * P₁.card + 3 * P₂.card -
        (privateRedPages
          (residual (residual (graphTriangles H) (blueEdges R P₀)) (blueEdges R P₁)) R P₂).card = 36) ∧
      nu H = 14 ∧ tau H = 14) ∧
    ((rgsSet 10).card = 115975 ∧
      admissibleNonPrivate10Set.card = 28 ∧
      (∀ f : Fin 10 → Fin 10, IsRGS f → IsAdmissibleNonPrivate10 f → HasNonPrivateExchange10 f) ∧
      (rgsSet 9).card = 21147 ∧
      admissibleRoot9Set.card = 12 ∧
      (∀ f : Fin 9 → Fin 9, IsRGS f → IsAdmissibleRoot9 f → HasRootExchange9 f)) ∧
    ((∀ a m b c d hh h0 h1 t, SixRowLP true a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
      (∀ a m b c d hh h0 h1 t, SevenRowLP true a m b c d hh h0 h1 t → 81 / 29 ≤ t →
        a = 6 / 29 ∧ m = 23 / 29 ∧ b = 18 / 29 ∧ c = 6 / 29 ∧
        d = 0 ∧ hh = 6 / 29 ∧ h0 = 0 ∧ h1 = 0 ∧ t = 81 / 29 ∧
        1 - a ≤ 3 * m - b - 2 * hh) ∧
      (3 * (59 : ℚ) - 12 = 165) ∧
      (3 * (12 : ℚ) + 3 * 39 - 12 - 0 = 141)) := by
  sorry

end TuzaChallenge
