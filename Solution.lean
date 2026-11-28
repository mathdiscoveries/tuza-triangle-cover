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

private theorem lpBase_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : FiniteLPBase db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.FiniteLPBase db a m b c d hh h0 h1 t :=
  ⟨h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_c, h.nonneg_d, h.nonneg_hh, h.nonneg_h0,
   h.nonneg_h1, h.nonneg_t, h.pack_am, h.pack_bm, h.pack_cb, h.pack_dhh, h.pack_h1d,
   h.blue_budget⟩

private theorem lpBase_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : TuzaBound.LPCertificates.FiniteLPBase db a m b c d hh h0 h1 t) :
    FiniteLPBase db a m b c d hh h0 h1 t :=
  ⟨h.nonneg_a, h.nonneg_m, h.nonneg_b, h.nonneg_c, h.nonneg_d, h.nonneg_hh, h.nonneg_h0,
   h.nonneg_h1, h.nonneg_t, h.pack_am, h.pack_bm, h.pack_cb, h.pack_dhh, h.pack_h1d,
   h.blue_budget⟩

private theorem sevenRow_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : SevenRowLP db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.SevenRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_to_tuzaBound h.1, h.2⟩

private theorem sevenRow_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : TuzaBound.LPCertificates.SevenRowLP db a m b c d hh h0 h1 t) :
    SevenRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_of_tuzaBound h.1, h.2⟩

private theorem sixRow_to_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : SixRowLP db a m b c d hh h0 h1 t) :
    TuzaBound.LPCertificates.SixRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_to_tuzaBound h.1, h.2⟩

private theorem sixRow_of_tuzaBound {db : Bool} {a m b c d hh h0 h1 t : ℚ}
    (h : TuzaBound.LPCertificates.SixRowLP db a m b c d hh h0 h1 t) :
    SixRowLP db a m b c d hh h0 h1 t :=
  ⟨lpBase_of_tuzaBound h.1, h.2⟩

private theorem rgsSet_eq (n : ℕ) :
    rgsSet n = univ.filter (TuzaBound.TwoBookPartitions.IsRGS (n := n)) := by
  ext f
  simp only [rgsSet, mem_filter, mem_univ, true_and]
  rfl

private theorem admissibleNonPrivate10Set_eq :
    admissibleNonPrivate10Set =
      univ.filter (fun f : Fin 10 → Fin 10 =>
        TuzaBound.TwoBookPartitions.IsRGS f ∧
        TuzaBound.TwoBookPartitions.IsAdmissibleNonPrivate10 f) := by
  ext f
  simp only [admissibleNonPrivate10Set, mem_filter, mem_univ, true_and]
  rfl

private theorem admissibleRoot9Set_eq :
    admissibleRoot9Set =
      univ.filter (fun f : Fin 9 → Fin 9 =>
        TuzaBound.TwoBookPartitions.IsRGS f ∧
        TuzaBound.TwoBookPartitions.IsAdmissibleRoot9 f) := by
  ext f
  simp only [admissibleRoot9Set, mem_filter, mem_univ, true_and]
  rfl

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
  obtain ⟨H, R, B, P₀, P₁, P₂, h⟩ := TuzaBound.Gadget.prop_gadget_part_i
  refine ⟨H, R, B, P₀, P₁, P₂, ?_⟩
  simp only [privateRedPages_eq_tuzaBound, nu_eq_tuzaBound, tau_eq_tuzaBound]
  exact h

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.ablation_699_250.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.ablation_699_250.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.ablation_3687_1319.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.ablation_3687_1319.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.ablation_109_39.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.ablation_109_39.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.ablation_4071_1457.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.ablation_4071_1457.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.ablation_81_29.1 _ _ _ _ _ _ _ _ _ (sixRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, he⟩ := TuzaBound.LPCertificates.ablation_81_29.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sixRow_of_tuzaBound h, he⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row3_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row3_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row4dd_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row4dd_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row5_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row5_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row5dd_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row5dd_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row6a_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row6a_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ hB => TuzaBound.LPCertificates.del_row6b_opt.1 _ _ _ _ _ _ _ _ _ (lpBase_to_tuzaBound hB), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, hr⟩ := TuzaBound.LPCertificates.del_row6b_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, lpBase_of_tuzaBound hB, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.del_row6c_opt.1 _ _ _ _ _ _ _ _ _ (sixRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, he⟩ := TuzaBound.LPCertificates.del_row6c_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sixRow_of_tuzaBound h, he⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_hh_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_hh_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_d_hh_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_d_hh_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_h_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_d_h_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_d_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_c_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_c_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_a_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_a_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_a_h_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_a_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.slice_b_zero.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.slice_b_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ _ h => TuzaBound.LPCertificates.neutral_slices_81_29.1 _ _ _ _ _ _ _ _ _ (sevenRow_to_tuzaBound h), ?_⟩
    obtain ⟨a, m, b, c, d, hh, h0, h1, t, h, hr⟩ := TuzaBound.LPCertificates.neutral_slices_81_29.2
    exact ⟨a, m, b, c, d, hh, h0, h1, t, sevenRow_of_tuzaBound h, hr⟩
  · exact fun _ _ _ _ _ _ _ _ _ h ht =>
      TuzaBound.LPCertificates.finite_primal_face_unique (sevenRow_to_tuzaBound h) ht
  · exact TuzaBound.LPCertificates.wang_point_and_gaps

theorem prop_gadget_part_iii :
    (rgsSet 10).card = 115975 ∧
    admissibleNonPrivate10Set.card = 28 ∧
    (∀ f : Fin 10 → Fin 10, IsRGS f → IsAdmissibleNonPrivate10 f → HasNonPrivateExchange10 f) ∧
    (rgsSet 9).card = 21147 ∧
    admissibleRoot9Set.card = 12 ∧
    (∀ f : Fin 9 → Fin 9, IsRGS f → IsAdmissibleRoot9 f → HasRootExchange9 f) := by
  rw [rgsSet_eq 10, admissibleNonPrivate10Set_eq, rgsSet_eq 9, admissibleRoot9Set_eq]
  exact TuzaBound.TwoBookPartitions.prop_gadget_part_iii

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
      (3 * (12 : ℚ) + 3 * 39 - 12 - 0 = 141)) :=
  ⟨prop_gadget_part_i, prop_gadget_part_iii,
   ⟨prop_gadget_part_ii.2.2.2.2.1.1,
    prop_gadget_part_ii.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    prop_gadget_part_ii.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    prop_gadget_part_ii.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end TuzaChallenge
