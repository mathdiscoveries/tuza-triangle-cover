/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.Basic.Graph
public import TuzaBound.Basic.Coloring
public import TuzaBound.Main

/-!
# Proposition 11(i): Companion 32-Vertex Residual Gadget `H_{14,3,1}`

Constructs the 32-vertex, 62-edge (14 red, 48 blue), 32-triangle colored graph
`H_{14,3,1}` directly in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`,
standard axioms only) and verifies every invariant of Proposition 11(i):

- `32` vertices (`Fin 32`), `14` red edges, `48` blue edges, `62` total edges;
- Blue edges cross the `blueSide` bipartition (`blueSide_ne_of_blue`), red edges stay
  within its sides (`blueSide_eq_of_red`), and the red subgraph is bipartite under
  `redCenter` (`redCenter_ne_of_red`), ruling out all-blue, two-red-one-blue, and
  all-red triangles and forcing every triangle in `H_{14,3,1}` to have exactly one red
  edge and two blue edges (`32` triangles total);
- Three-layer maximum packing sequence `(P₀, P₁, P₂)` with sizes `(14, 3, 1)` and
  private red-page counts `(0, 0, 1)`;
- All three local Lemma 2.3 cover formulas evaluate to `(36, 36, 36)`:
  - `3*14 - 2*3 + 0 - 0 = 36`
  - `2*14 + 3*3 - 2*1 + 1 - 0 = 36`
  - `2*14 + 2*3 + 3*1 - 1 = 36`
- Exact global invariants `ν(H_{14,3,1}) = 14` and `τ(H_{14,3,1}) = 14`.

All finite checks are performed on plain `List (Fin 32 × ...)` structures and lifted to
`Finset (Sym2 (Fin 32))` via injectivity lemmas, keeping kernel reduction instantaneous.
-/

@[expose] public section

namespace TuzaBound

open Finset

namespace Gadget

/-- Vertex index table for `H_{14,3,1}` on `Fin 32`:
`0=a, 1=b, 2=p, 3=q, 4=r, 5=s, 6=v1, 7=x1, 8=y1, 9=v2, 10=x2, 11=y2`,
and `12 + 2*k = v_{k+4}`, `13 + 2*k = x_{k+4}` for `k = 0..9`. -/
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

/-- The 32 one-red triangles of `H_{14,3,1}`, each listed as `(u, v, w)` where `u < v`
and `s(u, v)` is the unique red edge. -/
def triTriples : List (Fin 32 × Fin 32 × Fin 32) :=
  [ -- on ab (0, 1)
    (0, 1, 2), (0, 1, 3), (0, 1, 4),
    -- on qv1 (3, 6)
    (3, 6, 7), (3, 6, 8), (3, 6, 0),
    -- on qv2 (3, 9)
    (3, 9, 10), (3, 9, 11), (3, 9, 0),
    -- on qr (3, 4)
    (3, 4, 5), (3, 4, 0), (3, 4, 1),
    -- on pv_i (2, 12+2k)
    (2, 12, 13), (2, 12, 0),
    (2, 14, 15), (2, 14, 0),
    (2, 16, 17), (2, 16, 0),
    (2, 18, 19), (2, 18, 0),
    (2, 20, 21), (2, 20, 0),
    (2, 22, 23), (2, 22, 0),
    (2, 24, 25), (2, 24, 0),
    (2, 26, 27), (2, 26, 0),
    (2, 28, 29), (2, 28, 0),
    (2, 30, 31), (2, 30, 0) ]

/-- Layer-0 maximum packing `P₀` (14 triangles). -/
def p0Triples : List (Fin 32 × Fin 32 × Fin 32) :=
  [ (0, 1, 2), (3, 6, 7), (3, 9, 10), (3, 4, 5),
    (2, 12, 13), (2, 14, 15), (2, 16, 17), (2, 18, 19), (2, 20, 21),
    (2, 22, 23), (2, 24, 25), (2, 26, 27), (2, 28, 29), (2, 30, 31) ]

/-- Explicit 8-triangle residual family `F₁ = residual F₀ (blueEdges R P₀)`. -/
def f1Triples : List (Fin 32 × Fin 32 × Fin 32) :=
  [ (0, 1, 3), (0, 1, 4), (3, 6, 8), (3, 6, 0),
    (3, 9, 11), (3, 9, 0), (3, 4, 0), (3, 4, 1) ]

/-- Layer-1 maximum packing `P₁` (3 triangles). -/
def p1Triples : List (Fin 32 × Fin 32 × Fin 32) :=
  [ (0, 1, 3), (3, 6, 8), (3, 9, 11) ]

/-- Layer-2 maximum packing `P₂` (1 triangle, equal to `F₂`). -/
def p2Triples : List (Fin 32 × Fin 32 × Fin 32) :=
  [ (0, 1, 4) ]

/-- Boolean adjacency helper for an undirected edge list. -/
def hasEdge (pairs : List (Fin 32 × Fin 32)) (u v : Fin 32) : Bool :=
  pairs.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

/-- Canonical ordered pair for an undirected edge on `Fin 32`. -/
def normPair (u v : Fin 32) : Fin 32 × Fin 32 :=
  if u ≤ v then (u, v) else (v, u)

/-- The three canonical edges of a triple `(u, v, w)`. -/
def triEdgesList (t : Fin 32 × Fin 32 × Fin 32) : List (Fin 32 × Fin 32) :=
  [normPair t.1 t.2.1, normPair t.1 t.2.2, normPair t.2.1 t.2.2]

/-- The two canonical blue edges of a triple `(u, v, w)` (whose red spine is `(u, v)`). -/
def triBlueEdgesList (t : Fin 32 × Fin 32 × Fin 32) : List (Fin 32 × Fin 32) :=
  [normPair t.1 t.2.2, normPair t.2.1 t.2.2]

/-- Boolean check that two triples are edge-disjoint. -/
def triDisjointBool (t₁ t₂ : Fin 32 × Fin 32 × Fin 32) : Bool :=
  (triEdgesList t₁).all (fun e => !(triEdgesList t₂).contains e)

/-- Boolean check that a triple avoids all blue edges of a packing list. -/
def avoidsPackingBlue (pk : List (Fin 32 × Fin 32 × Fin 32))
    (t : Fin 32 × Fin 32 × Fin 32) : Bool :=
  (triEdgesList t).all (fun e => pk.all (fun p => !(triBlueEdgesList p).contains e))

/-- Bipartition of the blue subgraph (`true` on `{a, b, s, x1, y1, x2, y2, x4..x13}`). -/
def blueSide (v : Fin 32) : Bool :=
  match v.val with
  | 0 | 1 | 5 | 7 | 8 | 10 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 => true
  | _ => false

/-- Bipartition of the red subgraph (`true` on star centers `{a, p, q}`). -/
def redCenter (v : Fin 32) : Bool :=
  v.val == 0 || v.val == 2 || v.val == 3

def toEdge (p : Fin 32 × Fin 32) : Sym2 (Fin 32) := s(p.1, p.2)

def toTri (t : Fin 32 × Fin 32 × Fin 32) : Finset (Sym2 (Fin 32)) :=
  triangleEdges t.1 t.2.1 t.2.2

/-- Red edge set `R` of `H_{14,3,1}`. -/
def gadgetRed : Finset (Sym2 (Fin 32)) := (redPairs.map toEdge).toFinset

/-- Blue edge set `B` of `H_{14,3,1}`. -/
def gadgetBlue : Finset (Sym2 (Fin 32)) := (bluePairs.map toEdge).toFinset

/-- Explicit triangle family of `H_{14,3,1}`. -/
def gadgetTris : Finset (Finset (Sym2 (Fin 32))) := (triTriples.map toTri).toFinset

/-- Layer-0 packing `P₀` of `H_{14,3,1}`. -/
def gadgetP0 : Finset (Finset (Sym2 (Fin 32))) := (p0Triples.map toTri).toFinset

/-- Layer-1 packing `P₁` of `H_{14,3,1}`. -/
def gadgetP1 : Finset (Finset (Sym2 (Fin 32))) := (p1Triples.map toTri).toFinset

/-- Layer-2 packing `P₂` of `H_{14,3,1}`. -/
def gadgetP2 : Finset (Finset (Sym2 (Fin 32))) := (p2Triples.map toTri).toFinset

private theorem hasEdge_symm (pairs : List (Fin 32 × Fin 32)) (u v : Fin 32) :
    hasEdge pairs u v = hasEdge pairs v u := by
  unfold hasEdge
  congr 1
  funext p
  exact Bool.or_comm _ _

private theorem hasEdge_red_irrefl : ∀ u : Fin 32, hasEdge redPairs u u = false := by decide
private theorem hasEdge_blue_irrefl : ∀ u : Fin 32, hasEdge bluePairs u u = false := by decide

/-- The 32-vertex simple graph `H_{14,3,1}`. -/
def gadgetGraph : SimpleGraph (Fin 32) where
  Adj u v := hasEdge redPairs u v = true ∨ hasEdge bluePairs u v = true
  symm := ⟨fun u v h => by
    rw [hasEdge_symm redPairs u v, hasEdge_symm bluePairs u v] at h
    exact h⟩
  loopless := ⟨fun u h => by
    rcases h with hr | hb
    · rw [hasEdge_red_irrefl u] at hr; cases hr
    · rw [hasEdge_blue_irrefl u] at hb; cases hb⟩

private theorem hasEdge_iff_mem_finset (pairs : List (Fin 32 × Fin 32)) (u v : Fin 32) :
    hasEdge pairs u v = true ↔ s(u, v) ∈ (pairs.map toEdge).toFinset := by
  simp only [hasEdge, List.any_eq_true, List.mem_toFinset, List.mem_map, toEdge,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]

theorem mem_gadgetRed_iff {u v : Fin 32} :
    s(u, v) ∈ gadgetRed ↔ hasEdge redPairs u v = true :=
  (hasEdge_iff_mem_finset redPairs u v).symm

theorem mem_gadgetBlue_iff {u v : Fin 32} :
    s(u, v) ∈ gadgetBlue ↔ hasEdge bluePairs u v = true :=
  (hasEdge_iff_mem_finset bluePairs u v).symm

theorem graphEdges_gadgetGraph :
    graphEdges gadgetGraph = gadgetRed ∪ gadgetBlue := by
  ext e
  refine Sym2.inductionOn e (fun u v => ?_)
  simp only [pair_mem_graphEdges, mem_union, mem_gadgetRed_iff, mem_gadgetBlue_iff]
  rfl

-- Instant List-level certificates (pure `Fin 32` tuples, zero `Finset`/`Sym2` inside `decide`)
private theorem redPairs_lt : redPairs.all (fun p => decide (p.1 < p.2)) = true := by decide
private theorem bluePairs_lt : bluePairs.all (fun p => decide (p.1 < p.2)) = true := by decide
private theorem redPairs_nodup : redPairs.Nodup := by decide
private theorem bluePairs_nodup : bluePairs.Nodup := by decide
private theorem redPairs_len : redPairs.length = 14 := by decide
private theorem bluePairs_len : bluePairs.length = 48 := by decide
private theorem redPairs_disj_bluePairs :
    redPairs.all (fun p => !bluePairs.contains p) = true := by decide

private theorem toEdge_eq_of_lt {p₁ p₂ : Fin 32 × Fin 32}
    (h₁ : p₁.1 < p₁.2) (h₂ : p₂.1 < p₂.2) (heq : toEdge p₁ = toEdge p₂) : p₁ = p₂ := by
  simp only [toEdge, Sym2.eq_iff] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · exfalso; exact absurd (lt_trans h₁ (hb.symm ▸ (ha.symm ▸ h₂))) (lt_irrefl _)

private theorem toEdge_nodup_of_lt {L : List (Fin 32 × Fin 32)}
    (hnd : L.Nodup) (hlt : L.all (fun p => decide (p.1 < p.2)) = true) :
    (L.map toEdge).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro p₁ hp₁ p₂ hp₂ heq
  exact toEdge_eq_of_lt
    (of_decide_eq_true (List.all_eq_true.mp hlt p₁ hp₁))
    (of_decide_eq_true (List.all_eq_true.mp hlt p₂ hp₂)) heq

theorem gadgetRed_card : gadgetRed.card = 14 := by
  rw [gadgetRed, List.toFinset_card_of_nodup (toEdge_nodup_of_lt redPairs_nodup redPairs_lt),
    List.length_map, redPairs_len]

theorem gadgetBlue_card : gadgetBlue.card = 48 := by
  rw [gadgetBlue, List.toFinset_card_of_nodup (toEdge_nodup_of_lt bluePairs_nodup bluePairs_lt),
    List.length_map, bluePairs_len]

theorem gadgetRed_disjoint_blue : Disjoint gadgetRed gadgetBlue := by
  apply disjoint_left.mpr
  intro e heR heB
  obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heR)
  obtain ⟨p₂, hp₂, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp heB)
  have hpeq := toEdge_eq_of_lt
    (of_decide_eq_true (List.all_eq_true.mp redPairs_lt p₁ hp₁))
    (of_decide_eq_true (List.all_eq_true.mp bluePairs_lt p₂ hp₂)) heq.symm
  subst hpeq
  have hnc := List.all_eq_true.mp redPairs_disj_bluePairs p₁ hp₁
  simp only [Bool.not_eq_true'] at hnc
  have hmem := List.contains_iff_mem.mpr hp₂
  rw [hnc] at hmem
  cases hmem

theorem gadgetGraph_edge_card : (graphEdges gadgetGraph).card = 62 := by
  rw [graphEdges_gadgetGraph, card_union_of_disjoint gadgetRed_disjoint_blue,
    gadgetRed_card, gadgetBlue_card]

-- Bipartiteness certificates (instant kernel `decide` over 14 and 48 edges)
private theorem redPairs_blueSide :
    redPairs.all (fun p => blueSide p.1 == blueSide p.2) = true := by decide

private theorem redPairs_redCenter :
    redPairs.all (fun p => redCenter p.1 != redCenter p.2) = true := by decide

private theorem bluePairs_blueSide :
    bluePairs.all (fun p => blueSide p.1 != blueSide p.2) = true := by decide

private theorem blueSide_eq_of_red {u v : Fin 32} (h : hasEdge redPairs u v = true) :
    blueSide u = blueSide v := by
  have hall := List.all_eq_true.mp redPairs_blueSide
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact beq_iff_eq.mp (hall p hp)
  · exact (beq_iff_eq.mp (hall p hp)).symm

private theorem redCenter_ne_of_red {u v : Fin 32} (h : hasEdge redPairs u v = true) :
    redCenter u ≠ redCenter v := by
  have hall := List.all_eq_true.mp redPairs_redCenter
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simpa using hall p hp
  · simpa [ne_comm] using hall p hp

private theorem blueSide_ne_of_blue {u v : Fin 32} (h : hasEdge bluePairs u v = true) :
    blueSide u ≠ blueSide v := by
  have hall := List.all_eq_true.mp bluePairs_blueSide
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simpa using hall p hp
  · simpa [ne_comm] using hall p hp

/-- Exhaustive check over all `14 * 32 = 448` pairs `(red edge, apex vertex)`:
every blue-spoke triangle on a red edge lies in `triTriples`. -/
private theorem red_blue_blue_mem_triTriples :
    redPairs.all (fun p =>
      (List.finRange 32).all (fun w =>
        !(hasEdge bluePairs p.1 w && hasEdge bluePairs p.2 w) ||
          triTriples.any (fun t => t == (p.1, p.2, w)))) = true := by
  decide

private theorem triTriples_valid :
    triTriples.all (fun t =>
      decide (t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) &&
      hasEdge redPairs t.1 t.2.1 &&
      hasEdge bluePairs t.1 t.2.2 &&
      hasEdge bluePairs t.2.1 t.2.2) = true := by
  decide

private theorem triTriples_nodup : triTriples.Nodup := by decide
private theorem triTriples_len : triTriples.length = 32 := by decide

private theorem mem_gadgetTris_of_red_blue_blue {u v w : Fin 32}
    (huv : hasEdge redPairs u v = true)
    (huw : hasEdge bluePairs u w = true)
    (hvw : hasEdge bluePairs v w = true) :
    triangleEdges u v w ∈ gadgetTris := by
  have hall := List.all_eq_true.mp red_blue_blue_mem_triTriples
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
  · have hcheck := List.all_eq_true.mp (hall p hp) w (List.mem_finRange w)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.any_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with (h | h) | ⟨t, ht, rfl⟩
    · rw [huw] at h; cases h
    · rw [hvw] at h; cases h
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p.1, p.2, w), ht, rfl⟩)
  · have hcheck := List.all_eq_true.mp (hall p hp) w (List.mem_finRange w)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.any_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with (h | h) | ⟨t, ht, rfl⟩
    · rw [hvw] at h; cases h
    · rw [huw] at h; cases h
    · have hswap : triangleEdges p.2 p.1 w = triangleEdges p.1 p.2 w := by
        ext e; simp only [mem_triangleEdges]
        constructor <;> rintro (rfl | rfl | rfl)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      rw [hswap]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p.1, p.2, w), ht, rfl⟩)

/-- Exact enumeration of all 32 triangles of `H_{14,3,1}`. -/
theorem graphTriangles_gadgetGraph :
    graphTriangles gadgetGraph = gadgetTris := by
  ext T
  constructor
  · intro hT
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := mem_graphTriangles_iff.mp hT
    rcases huv with huvR | huvB <;> rcases huw with huwR | huwB <;> rcases hvw with hvwR | hvwB
    · exfalso
      have h1 := redCenter_ne_of_red huvR
      have h2 := redCenter_ne_of_red huwR
      have h3 := redCenter_ne_of_red hvwR
      cases hcu : redCenter u <;> cases hcv : redCenter v <;> cases hcw : redCenter w <;>
        simp_all
    · exfalso
      have h1 := blueSide_eq_of_red huvR
      have h2 := blueSide_eq_of_red huwR
      exact blueSide_ne_of_blue hvwB (h1.symm.trans h2)
    · exfalso
      have h1 := blueSide_eq_of_red huvR
      have h3 := blueSide_eq_of_red hvwR
      exact blueSide_ne_of_blue huwB (h1.trans h3)
    · exact mem_gadgetTris_of_red_blue_blue huvR huwB hvwB
    · exfalso
      have h2 := blueSide_eq_of_red huwR
      have h3 := blueSide_eq_of_red hvwR
      exact blueSide_ne_of_blue huvB (h2.trans h3.symm)
    · have hperm : triangleEdges u v w = triangleEdges u w v := by
        ext e; simp only [mem_triangleEdges]
        constructor <;> rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr Sym2.eq_swap)
      rw [hperm]
      exact mem_gadgetTris_of_red_blue_blue huwR huvB (by rwa [hasEdge_symm])
    · have hperm : triangleEdges u v w = triangleEdges v w u := by
        ext e; simp only [mem_triangleEdges]
        constructor <;> rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
      rw [hperm]
      exact mem_gadgetTris_of_red_blue_blue hvwR (by rwa [hasEdge_symm]) (by rwa [hasEdge_symm])
    · exfalso
      have h1 := blueSide_ne_of_blue huvB
      have h2 := blueSide_ne_of_blue huwB
      have h3 := blueSide_ne_of_blue hvwB
      cases hsu : blueSide u <;> cases hsv : blueSide v <;> cases hsw : blueSide w <;>
        simp_all
  · intro hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    have hval := List.all_eq_true.mp triTriples_valid t ht
    simp only [Bool.and_eq_true] at hval
    exact mem_graphTriangles_iff.mpr
      ⟨t.1, t.2.1, t.2.2, Or.inl hval.1.1.2, Or.inr hval.1.2, Or.inr hval.2, rfl⟩

/-- For any `t ∈ triTriples`, `toTri t ∩ gadgetRed = {s(t.1, t.2.1)}`. -/
private theorem toTri_inter_red {t : Fin 32 × Fin 32 × Fin 32} (ht : t ∈ triTriples) :
    toTri t ∩ gadgetRed = {s(t.1, t.2.1)} := by
  have hval := List.all_eq_true.mp triTriples_valid t ht
  simp only [Bool.and_eq_true] at hval
  have hred : s(t.1, t.2.1) ∈ gadgetRed := mem_gadgetRed_iff.mpr hval.1.1.2
  have hblue1 : s(t.1, t.2.2) ∉ gadgetRed :=
    disjoint_right.mp gadgetRed_disjoint_blue (mem_gadgetBlue_iff.mpr hval.1.2)
  have hblue2 : s(t.2.1, t.2.2) ∉ gadgetRed :=
    disjoint_right.mp gadgetRed_disjoint_blue (mem_gadgetBlue_iff.mpr hval.2)
  ext e
  simp only [toTri, mem_inter, mem_triangleEdges, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, heR⟩
    · rfl
    · exact (hblue1 heR).elim
    · exact (hblue2 heR).elim
  · rintro rfl
    exact ⟨Or.inl rfl, hred⟩

/-- `toTri` is injective on `triTriples`. -/
private theorem toTri_inj_on_triTriples :
    ∀ t₁ ∈ triTriples, ∀ t₂ ∈ triTriples, toTri t₁ = toTri t₂ → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hv₁ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triTriples_valid t₁ ht₁)).1).1).1
  have hv₂ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triTriples_valid t₂ ht₂)).1).1).1
  have hredEq : ({s(t₁.1, t₁.2.1)} : Finset (Sym2 (Fin 32))) = {s(t₂.1, t₂.2.1)} := by
    rw [← toTri_inter_red ht₁, ← toTri_inter_red ht₂, heq]
  have hspEq : s(t₁.1, t₁.2.1) = s(t₂.1, t₂.2.1) :=
    mem_singleton.mp (hredEq ▸ mem_singleton_self _)
  have hpairEq : (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) := toEdge_eq_of_lt hv₁.1 hv₂.1 hspEq
  have h1 : t₁.1 = t₂.1 := (Prod.mk.inj hpairEq).1
  have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj hpairEq).2
  have hmem : s(t₁.1, t₁.2.2) ∈ toTri t₂ := heq ▸ (by simp [toTri])
  simp only [toTri, mem_triangleEdges, Sym2.eq_iff] at hmem
  have h3 : t₁.2.2 = t₂.2.2 := by
    rcases hmem with (⟨_, hb⟩ | ⟨ha, _⟩) | (⟨_, hb⟩ | ⟨_, hb⟩) | (⟨_, hb⟩ | ⟨_, hb⟩)
    · exact absurd (hb.trans h2.symm) hv₁.2.2.symm
    · exact absurd (ha.trans h2.symm) (ne_of_lt hv₁.1)
    · exact hb
    · exact absurd (hb.trans h1.symm) hv₁.2.1.symm
    · exact hb
    · exact absurd (hb.trans h2.symm) hv₁.2.2.symm
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  dsimp at h1 h2 h3
  subst h1; subst h2; subst h3
  rfl

theorem gadgetTris_card : gadgetTris.card = 32 := by
  have hnd : (triTriples.map toTri).Nodup :=
    (List.nodup_map_iff_inj_on triTriples_nodup).mpr toTri_inj_on_triTriples
  rw [gadgetTris, List.toFinset_card_of_nodup hnd, List.length_map, triTriples_len]

theorem gadgetGraph_triangle_card : (graphTriangles gadgetGraph).card = 32 := by
  rw [graphTriangles_gadgetGraph, gadgetTris_card]

theorem gadgetGraph_colored : ColoredFamily (graphTriangles gadgetGraph) gadgetRed := by
  rw [graphTriangles_gadgetGraph]
  intro T hT
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  have hv := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triTriples_valid t ht)).1).1).1
  refine ⟨triangleEdges_card (ne_of_lt hv.1) hv.2.1 hv.2.2, ?_⟩
  rw [toTri_inter_red ht, card_singleton]

theorem gadgetRed_covers : IsCover (graphTriangles gadgetGraph) gadgetRed := by
  intro T hT
  have hc := (gadgetGraph_colored T hT).2
  exact card_pos.mp (by omega)

-- Bridge between `normPair` / `triEdgesList` and `Sym2 (Fin 32)`
private theorem toEdge_normPair (u v : Fin 32) : toEdge (normPair u v) = s(u, v) := by
  unfold normPair toEdge
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private theorem normPair_eq_iff (u₁ v₁ u₂ v₂ : Fin 32) :
    normPair u₁ v₁ = normPair u₂ v₂ ↔ s(u₁, v₁) = s(u₂, v₂) := by
  constructor
  · intro h
    rw [← toEdge_normPair u₁ v₁, ← toEdge_normPair u₂ v₂, h]
  · intro h
    unfold normPair
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · split_ifs with h1 h2 h3
      · have heq := le_antisymm h1 h2; subst heq; rfl
      · rfl
      · rfl
      · exact absurd (le_total u₁ v₁) (by simp [h1, h3])

private theorem mem_triEdgesList_iff {t : Fin 32 × Fin 32 × Fin 32} {e : Sym2 (Fin 32)} :
    e ∈ toTri t ↔ ∃ p ∈ triEdgesList t, toEdge p = e := by
  simp only [toTri, mem_triangleEdges, triEdgesList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨normPair t.1 t.2.1, Or.inl rfl, toEdge_normPair _ _⟩
    · exact ⟨normPair t.1 t.2.2, Or.inr (Or.inl rfl), toEdge_normPair _ _⟩
    · exact ⟨normPair t.2.1 t.2.2, Or.inr (Or.inr rfl), toEdge_normPair _ _⟩
  · rintro ⟨p, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (toEdge_normPair _ _)
    · exact Or.inr (Or.inl (toEdge_normPair _ _))
    · exact Or.inr (Or.inr (toEdge_normPair _ _))

private theorem normPair_idem (a b : Fin 32) :
    normPair (normPair a b).1 (normPair a b).2 = normPair a b := by
  by_cases h : a ≤ b
  · simp [normPair, h]
  · simp [normPair, h, le_of_not_ge h]

private theorem triDisjointBool_iff {t₁ t₂ : Fin 32 × Fin 32 × Fin 32} :
    triDisjointBool t₁ t₂ = true ↔ Disjoint (toTri t₁) (toTri t₂) := by
  have hnorm : ∀ p ∈ triEdgesList t₁, p = normPair p.1 p.2 := by
    intro p hp
    simp only [triEdgesList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact (normPair_idem _ _).symm
  have hnorm2 : ∀ p ∈ triEdgesList t₂, p = normPair p.1 p.2 := by
    intro p hp
    simp only [triEdgesList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact (normPair_idem _ _).symm
  simp only [triDisjointBool, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    apply disjoint_left.mpr
    intro e he1 he2
    obtain ⟨p₁, hp₁, rfl⟩ := mem_triEdgesList_iff.mp he1
    obtain ⟨p₂, hp₂, heq⟩ := mem_triEdgesList_iff.mp he2
    have hp12 : p₁ = p₂ := by
      rw [hnorm p₁ hp₁, hnorm2 p₂ hp₂]
      exact (normPair_eq_iff _ _ _ _).mpr heq.symm
    have hmem := List.contains_iff_mem.mpr (hp12 ▸ hp₂)
    rw [h p₁ hp₁] at hmem
    cases hmem
  · intro hd p hp1
    cases hc : (triEdgesList t₂).contains p
    · rfl
    · exfalso
      have hp2 := List.contains_iff_mem.mp hc
      exact disjoint_left.mp hd
        (mem_triEdgesList_iff.mpr ⟨p, hp1, rfl⟩)
        (mem_triEdgesList_iff.mpr ⟨p, hp2, rfl⟩)

-- Instant List-level checks for P0, F1, P1, F2, P2
private theorem p0_sub_tri : p0Triples.all (fun t => triTriples.contains t) = true := by decide
private theorem p0_nodup : p0Triples.Nodup := by decide
private theorem p0_len : p0Triples.length = 14 := by decide
private theorem p0_pair_disj :
    p0Triples.all (fun t₁ => p0Triples.all (fun t₂ => (t₁ == t₂) || triDisjointBool t₁ t₂)) = true := by
  decide

private theorem f1_sub_tri : f1Triples.all (fun t => triTriples.contains t) = true := by decide
private theorem f1_exact :
    triTriples.filter (avoidsPackingBlue p0Triples) = f1Triples := by decide

private theorem p1_sub_f1 : p1Triples.all (fun t => f1Triples.contains t) = true := by decide
private theorem p1_nodup : p1Triples.Nodup := by decide
private theorem p1_len : p1Triples.length = 3 := by decide
private theorem p1_pair_disj :
    p1Triples.all (fun t₁ => p1Triples.all (fun t₂ => (t₁ == t₂) || triDisjointBool t₁ t₂)) = true := by
  decide

private theorem f2_exact :
    f1Triples.filter (avoidsPackingBlue p1Triples) = p2Triples := by decide

private theorem p2_sub_f1 : p2Triples.all (fun t => f1Triples.contains t) = true := by decide
private theorem p2_nodup : p2Triples.Nodup := by decide
private theorem p2_len : p2Triples.length = 1 := by decide

private theorem p0_not_priv :
    p0Triples.all (fun t => triTriples.any (fun u =>
      u.1 == t.1 && u.2.1 == t.2.1 && u.2.2 != t.2.2)) = true := by decide

private theorem p1_not_priv :
    p1Triples.all (fun t => f1Triples.any (fun u =>
      u.1 == t.1 && u.2.1 == t.2.1 && u.2.2 != t.2.2)) = true := by decide

private def clusterOfTriple (t : Fin 32 × Fin 32 × Fin 32) : Fin 3 :=
  if t.1 == 3 && t.2.1 == 6 then 1 else if t.1 == 3 && t.2.1 == 9 then 2 else 0

private theorem f1_same_cluster_not_disj :
    f1Triples.all (fun t₁ => f1Triples.all (fun t₂ =>
      !(clusterOfTriple t₁ == clusterOfTriple t₂) || !triDisjointBool t₁ t₂)) = true := by
  decide

private theorem card_toTri_list {L : List (Fin 32 × Fin 32 × Fin 32)}
    (hnd : L.Nodup) (hsub : ∀ t ∈ L, t ∈ triTriples) :
    (L.map toTri).toFinset.card = L.length := by
  have hnd' : (L.map toTri).Nodup :=
    (List.nodup_map_iff_inj_on hnd).mpr (fun t₁ ht₁ t₂ ht₂ =>
      toTri_inj_on_triTriples t₁ (hsub t₁ ht₁) t₂ (hsub t₂ ht₂))
  rw [List.toFinset_card_of_nodup hnd', List.length_map]

theorem gadgetP0_card : gadgetP0.card = 14 := by
  rw [gadgetP0, card_toTri_list p0_nodup (fun t ht =>
    List.contains_iff_mem.mp (List.all_eq_true.mp p0_sub_tri t ht)), p0_len]

theorem gadgetP0_packing : IsPacking (graphTriangles gadgetGraph) gadgetP0 := by
  rw [graphTriangles_gadgetGraph]
  refine ⟨?_, ?_⟩
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨t, List.contains_iff_mem.mp (List.all_eq_true.mp p0_sub_tri t ht), rfl⟩)
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT₁)
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT₂)
    have hdisj := List.all_eq_true.mp (List.all_eq_true.mp p0_pair_disj t₁ ht₁) t₂ ht₂
    simp only [Bool.or_eq_true, beq_iff_eq] at hdisj
    rcases hdisj with rfl | hd
    · exact (hne rfl).elim
    · exact triDisjointBool_iff.mp hd

/-- Any packing of a family covered by `C` has size at most `C.card`. -/
private theorem packing_card_le_cover_card {E : Type*} [DecidableEq E]
    {F P : Finset (Finset E)} {C : Finset E} (hP : IsPacking F P) (hC : IsCover F C) :
    P.card ≤ C.card := by
  classical
  choose f hf using fun T : {x // x ∈ P} => hC T.val (hP.1 T.property)
  have hinj : Function.Injective f := by
    intro T₁ T₂ heq
    by_contra hne
    have hvne : T₁.val ≠ T₂.val := fun h => hne (Subtype.ext h)
    exact disjoint_left.mp (hP.2 T₁.property T₂.property hvne)
      (mem_inter.mp (hf T₁)).1 (heq ▸ (mem_inter.mp (hf T₂)).1)
  have hsub : univ.image f ⊆ C := by
    intro e he
    obtain ⟨T, _, rfl⟩ := mem_image.mp he
    exact (mem_inter.mp (hf T)).2
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hc
  exact hc

theorem nu_gadgetGraph : nu gadgetGraph = 14 := by
  have hge : 14 ≤ nu gadgetGraph :=
    (le_nu_iff gadgetGraph 14).mpr ⟨gadgetP0, gadgetP0_packing, by rw [gadgetP0_card]⟩
  have hle : nu gadgetGraph ≤ 14 := by
    have hP := (maximumPacking_spec (graphTriangles gadgetGraph)).1
    exact (packing_card_le_cover_card hP gadgetRed_covers).trans_eq gadgetRed_card
  exact Nat.le_antisymm hle hge

theorem tau_gadgetGraph : tau gadgetGraph = 14 := by
  have hle : tau gadgetGraph ≤ 14 :=
    gadgetRed_covers.number_le.trans_eq gadgetRed_card
  have hge : 14 ≤ tau gadgetGraph := by
    obtain ⟨C, _, hC, hCcard⟩ := exists_graph_minimumCover gadgetGraph
    have hp := packing_card_le_cover_card gadgetP0_packing hC
    rw [gadgetP0_card, hCcard] at hp
    exact hp
  exact Nat.le_antisymm hle hge

theorem gadgetP0_maximum : IsMaximumPacking (graphTriangles gadgetGraph) gadgetP0 :=
  gadgetP0_packing.maximum_of_card_eq (by rw [gadgetP0_card]; exact nu_gadgetGraph.symm)

theorem gadgetP0_private_card :
    (privateRedPages (graphTriangles gadgetGraph) gadgetRed gadgetP0).card = 0 := by
  rw [graphTriangles_gadgetGraph]
  have heq : privateRedPages gadgetTris gadgetRed gadgetP0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTP, hpriv⟩ := mem_privateRedPages.mp hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hTP)
    have htTri : t ∈ triTriples :=
      List.contains_iff_mem.mp (List.all_eq_true.mp p0_sub_tri t ht)
    have hany := List.all_eq_true.mp p0_not_priv t ht
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hany
    obtain ⟨u, hu, ⟨h1, h2⟩, h3⟩ := hany
    have huMem : toTri u ∈ gadgetTris := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have hredEq : toTri u ∩ gadgetRed = toTri t ∩ gadgetRed := by
      rw [toTri_inter_red hu, toTri_inter_red htTri, h1, h2]
    have hutEq : u = t := toTri_inj_on_triTriples u hu t htTri (hpriv (toTri u) huMem hredEq)
    exact h3 (congrArg (fun x => x.2.2) hutEq)
  rw [heq, card_empty]

/-- Helper connecting `avoidsPackingBlue` to `Disjoint (toTri t) (blueEdges gadgetRed ...)`. -/
private theorem avoidsPackingBlue_iff {pk : List (Fin 32 × Fin 32 × Fin 32)}
    (hpk : ∀ p ∈ pk, p ∈ triTriples) {t : Fin 32 × Fin 32 × Fin 32} :
    avoidsPackingBlue pk t = true ↔
      Disjoint (toTri t) (blueEdges gadgetRed (pk.map toTri).toFinset) := by
  have hblueMem (p : Fin 32 × Fin 32 × Fin 32) (hp : p ∈ triTriples) (e : Sym2 (Fin 32)) :
      (e ∈ toTri p ∧ e ∉ gadgetRed) ↔ ∃ q ∈ triBlueEdgesList p, toEdge q = e := by
    have hval := List.all_eq_true.mp triTriples_valid p hp
    simp only [Bool.and_eq_true] at hval
    have hred : s(p.1, p.2.1) ∈ gadgetRed := mem_gadgetRed_iff.mpr hval.1.1.2
    have hblue1 : s(p.1, p.2.2) ∉ gadgetRed :=
      disjoint_right.mp gadgetRed_disjoint_blue (mem_gadgetBlue_iff.mpr hval.1.2)
    have hblue2 : s(p.2.1, p.2.2) ∉ gadgetRed :=
      disjoint_right.mp gadgetRed_disjoint_blue (mem_gadgetBlue_iff.mpr hval.2)
    simp only [toTri, mem_triangleEdges, triBlueEdgesList, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl | rfl, heNR⟩
      · exact (heNR hred).elim
      · exact ⟨normPair p.1 p.2.2, Or.inl rfl, toEdge_normPair _ _⟩
      · exact ⟨normPair p.2.1 p.2.2, Or.inr rfl, toEdge_normPair _ _⟩
    · rintro ⟨q, rfl | rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl (toEdge_normPair _ _)), (toEdge_normPair _ _).symm ▸ hblue1⟩
      · exact ⟨Or.inr (Or.inr (toEdge_normPair _ _)), (toEdge_normPair _ _).symm ▸ hblue2⟩
  have hnormE : ∀ q ∈ triEdgesList t, q = normPair q.1 q.2 := by
    intro q hq
    simp only [triEdgesList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact (normPair_idem _ _).symm
  have hnormB : ∀ p, ∀ q ∈ triBlueEdgesList p, q = normPair q.1 q.2 := by
    intro p q hq
    simp only [triBlueEdgesList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact (normPair_idem _ _).symm
  simp only [avoidsPackingBlue, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    apply disjoint_left.mpr
    intro e heT heBlue
    obtain ⟨q₁, hq₁, rfl⟩ := mem_triEdgesList_iff.mp heT
    obtain ⟨heSup, heNR⟩ := mem_blueEdges.mp heBlue
    obtain ⟨U, hU, heU⟩ := mem_support.mp heSup
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hU)
    obtain ⟨q₂, hq₂, heq⟩ := (hblueMem p (hpk p hp) _).mp ⟨heU, heNR⟩
    have hqeq : q₁ = q₂ := by
      rw [hnormE q₁ hq₁, hnormB p q₂ hq₂]
      exact (normPair_eq_iff _ _ _ _).mpr heq.symm
    have hmem := List.contains_iff_mem.mpr (hqeq ▸ hq₂)
    rw [h q₁ hq₁ p hp] at hmem
    cases hmem
  · intro hd q₁ hq₁ p hp
    cases hc : (triBlueEdgesList p).contains q₁
    · rfl
    · exfalso
      have hq₂ := List.contains_iff_mem.mp hc
      have heT : toEdge q₁ ∈ toTri t := mem_triEdgesList_iff.mpr ⟨q₁, hq₁, rfl⟩
      have ⟨heP, heNR⟩ := (hblueMem p (hpk p hp) (toEdge q₁)).mpr ⟨q₁, hq₂, rfl⟩
      have heBlue : toEdge q₁ ∈ blueEdges gadgetRed (pk.map toTri).toFinset :=
        mem_blueEdges.mpr ⟨mem_support.mpr ⟨toTri p,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), heP⟩, heNR⟩
      exact disjoint_left.mp hd heT heBlue

/-- Explicit `Finset` form of layer-1 residual `F₁`. -/
def gadgetF1 : Finset (Finset (Sym2 (Fin 32))) := (f1Triples.map toTri).toFinset

theorem gadgetF1_eq :
    residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0) = gadgetF1 := by
  rw [graphTriangles_gadgetGraph, gadgetF1, ← f1_exact]
  ext T
  simp only [mem_residual, gadgetTris, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hd⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    exact (avoidsPackingBlue_iff (fun p hp =>
      List.contains_iff_mem.mp (List.all_eq_true.mp p0_sub_tri p hp))).mpr hd
  · rintro ⟨t, ⟨ht, hav⟩, rfl⟩
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    exact (avoidsPackingBlue_iff (fun p hp =>
      List.contains_iff_mem.mp (List.all_eq_true.mp p0_sub_tri p hp))).mp hav

theorem gadgetP1_card : gadgetP1.card = 3 := by
  rw [gadgetP1, card_toTri_list p1_nodup (fun t ht =>
    List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri t
      (List.contains_iff_mem.mp (List.all_eq_true.mp p1_sub_f1 t ht)))), p1_len]

theorem gadgetP1_packing : IsPacking gadgetF1 gadgetP1 := by
  refine ⟨?_, ?_⟩
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨t, List.contains_iff_mem.mp (List.all_eq_true.mp p1_sub_f1 t ht), rfl⟩)
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT₁)
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT₂)
    have hdisj := List.all_eq_true.mp (List.all_eq_true.mp p1_pair_disj t₁ ht₁) t₂ ht₂
    simp only [Bool.or_eq_true, beq_iff_eq] at hdisj
    rcases hdisj with rfl | hd
    · exact (hne rfl).elim
    · exact triDisjointBool_iff.mp hd

private def clusterOf (T : Finset (Sym2 (Fin 32))) : Fin 3 :=
  if s((3 : Fin 32), (6 : Fin 32)) ∈ T then 1
  else if s((3 : Fin 32), (9 : Fin 32)) ∈ T then 2 else 0

private theorem clusterOf_toTri {t : Fin 32 × Fin 32 × Fin 32} (ht : t ∈ f1Triples) :
    clusterOf (toTri t) = clusterOfTriple t := by
  have htTri : t ∈ triTriples :=
    List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri t ht)
  have hred := toTri_inter_red htTri
  have h36R : s((3 : Fin 32), (6 : Fin 32)) ∈ gadgetRed := mem_gadgetRed_iff.mpr (by decide)
  have h39R : s((3 : Fin 32), (9 : Fin 32)) ∈ gadgetRed := mem_gadgetRed_iff.mpr (by decide)
  have hlt := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triTriples_valid t htTri)).1).1).1).1
  have hiff36 : s((3 : Fin 32), (6 : Fin 32)) ∈ toTri t ↔ (t.1 == 3 && t.2.1 == 6) = true := by
    constructor
    · intro h
      have hm : s((3 : Fin 32), (6 : Fin 32)) ∈ ({s(t.1, t.2.1)} : Finset (Sym2 (Fin 32))) :=
        hred ▸ mem_inter.mpr ⟨h, h36R⟩
      have hpeq : ((3 : Fin 32), (6 : Fin 32)) = (t.1, t.2.1) :=
        toEdge_eq_of_lt (by decide : ((3 : Fin 32), (6 : Fin 32)).1 < ((3 : Fin 32), (6 : Fin 32)).2)
          hlt (mem_singleton.mp hm)
      have h1 : (3 : Fin 32) = t.1 := (Prod.mk.inj hpeq).1
      have h2 : (6 : Fin 32) = t.2.1 := (Prod.mk.inj hpeq).2
      simp [h1.symm, h2.symm]
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← h.1, ← h.2]; simp [toTri]
  have hiff39 : s((3 : Fin 32), (9 : Fin 32)) ∈ toTri t ↔ (t.1 == 3 && t.2.1 == 9) = true := by
    constructor
    · intro h
      have hm : s((3 : Fin 32), (9 : Fin 32)) ∈ ({s(t.1, t.2.1)} : Finset (Sym2 (Fin 32))) :=
        hred ▸ mem_inter.mpr ⟨h, h39R⟩
      have hpeq : ((3 : Fin 32), (9 : Fin 32)) = (t.1, t.2.1) :=
        toEdge_eq_of_lt (by decide : ((3 : Fin 32), (9 : Fin 32)).1 < ((3 : Fin 32), (9 : Fin 32)).2)
          hlt (mem_singleton.mp hm)
      have h1 : (3 : Fin 32) = t.1 := (Prod.mk.inj hpeq).1
      have h2 : (9 : Fin 32) = t.2.1 := (Prod.mk.inj hpeq).2
      simp [h1.symm, h2.symm]
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← h.1, ← h.2]; simp [toTri]
  unfold clusterOf clusterOfTriple
  by_cases h1 : s((3 : Fin 32), (6 : Fin 32)) ∈ toTri t
  · simp [h1, hiff36.mp h1]
  · have h1b : (t.1 == 3 && t.2.1 == 6) = false := by
      cases hc : (t.1 == 3 && t.2.1 == 6)
      · rfl
      · exact (h1 (hiff36.mpr hc)).elim
    by_cases h2 : s((3 : Fin 32), (9 : Fin 32)) ∈ toTri t
    · simp [h1, h1b, h2, hiff39.mp h2]
    · have h2b : (t.1 == 3 && t.2.1 == 9) = false := by
        cases hc : (t.1 == 3 && t.2.1 == 9)
        · rfl
        · exact (h2 (hiff39.mpr hc)).elim
      simp [h1, h1b, h2, h2b]

theorem gadgetP1_maximum :
    IsMaximumPacking (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0)) gadgetP1 := by
  rw [gadgetF1_eq]
  refine ⟨gadgetP1_packing, fun Q hQ => ?_⟩
  have hinj : Set.InjOn clusterOf (Q : Set (Finset (Sym2 (Fin 32)))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    by_contra hne
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hQ.1 hT₁))
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hQ.1 hT₂))
    rw [clusterOf_toTri ht₁, clusterOf_toTri ht₂] at heq
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp f1_same_cluster_not_disj t₁ ht₁) t₂ ht₂
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with hnc | hnd
    · exact hnc heq
    · have hd := triDisjointBool_iff.mpr (hQ.2 hT₁ hT₂ hne)
      rw [hd] at hnd; cases hnd
  have hle : Q.card ≤ 3 := by
    calc
      Q.card = (Q.image clusterOf).card := (card_image_of_injOn hinj).symm
      _ ≤ (univ : Finset (Fin 3)).card := card_le_univ _
      _ = 3 := by decide
  rw [gadgetP1_card]
  exact hle

theorem gadgetP1_private_card :
    (privateRedPages (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
      gadgetRed gadgetP1).card = 0 := by
  rw [gadgetF1_eq]
  have heq : privateRedPages gadgetF1 gadgetRed gadgetP1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTP, hpriv⟩ := mem_privateRedPages.mp hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hTP)
    have htF1 : t ∈ f1Triples :=
      List.contains_iff_mem.mp (List.all_eq_true.mp p1_sub_f1 t ht)
    have htTri : t ∈ triTriples :=
      List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri t htF1)
    have hany := List.all_eq_true.mp p1_not_priv t ht
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hany
    obtain ⟨u, hu, ⟨h1, h2⟩, h3⟩ := hany
    have huTri : u ∈ triTriples :=
      List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri u hu)
    have huMem : toTri u ∈ gadgetF1 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have hredEq : toTri u ∩ gadgetRed = toTri t ∩ gadgetRed := by
      rw [toTri_inter_red huTri, toTri_inter_red htTri, h1, h2]
    have hutEq : u = t := toTri_inj_on_triTriples u huTri t htTri (hpriv (toTri u) huMem hredEq)
    exact h3 (congrArg (fun x => x.2.2) hutEq)
  rw [heq, card_empty]

theorem gadgetF2_eq_gadgetP2 :
    residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
      (blueEdges gadgetRed gadgetP1) = gadgetP2 := by
  rw [gadgetF1_eq, gadgetP2, ← f2_exact]
  ext T
  simp only [mem_residual, gadgetF1, List.mem_toFinset, List.mem_map, List.mem_filter]
  have hp1_sub : ∀ p ∈ p1Triples, p ∈ triTriples := fun p hp =>
    List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri p
      (List.contains_iff_mem.mp (List.all_eq_true.mp p1_sub_f1 p hp)))
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hd⟩
    exact ⟨t, ⟨ht, (avoidsPackingBlue_iff hp1_sub).mpr hd⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hav⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, (avoidsPackingBlue_iff hp1_sub).mp hav⟩

theorem gadgetP2_card : gadgetP2.card = 1 := by
  rw [gadgetP2, card_toTri_list p2_nodup (fun t ht =>
    List.contains_iff_mem.mp (List.all_eq_true.mp f1_sub_tri t
      (List.contains_iff_mem.mp (List.all_eq_true.mp p2_sub_f1 t ht)))), p2_len]

theorem gadgetP2_maximum :
    IsMaximumPacking
      (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
        (blueEdges gadgetRed gadgetP1)) gadgetP2 := by
  rw [gadgetF2_eq_gadgetP2]
  refine ⟨⟨Subset.refl _, ?_⟩, fun Q hQ => card_le_card hQ.1⟩
  intro T₁ hT₁ T₂ hT₂ hne
  exact (hne (card_le_one.mp (by rw [gadgetP2_card]) T₁ hT₁ T₂ hT₂)).elim

theorem gadgetP2_private_card :
    (privateRedPages
      (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
        (blueEdges gadgetRed gadgetP1)) gadgetRed gadgetP2).card = 1 := by
  rw [gadgetF2_eq_gadgetP2]
  have heq : privateRedPages gadgetP2 gadgetRed gadgetP2 = gadgetP2 := by
    ext T
    simp only [mem_privateRedPages, and_iff_left_iff_imp]
    intro hT U hU _
    exact card_le_one.mp (by rw [gadgetP2_card]) U hU T hT
  rw [heq, gadgetP2_card]

/-- **Proposition 11(i) (Existential Statement on `Fin 32`):**
There exists a 32-vertex colored graph `H` with `62` edges in disjoint color classes
(`14` red and `48` blue) and `32` one-red triangles, admitting a three-layer maximum packing sequence `(P₀, P₁, P₂)` with sizes
`(14, 3, 1)`, private red-page counts `(0, 0, 1)`, local cover formulas `(36, 36, 36)`,
and `ν(H) = τ(H) = 14`. -/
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
  refine ⟨gadgetGraph, gadgetRed, gadgetBlue, gadgetP0, gadgetP1, gadgetP2,
    gadgetRed_disjoint_blue, graphEdges_gadgetGraph, gadgetRed_card, gadgetBlue_card,
    gadgetGraph_edge_card, gadgetGraph_triangle_card,
    fun T hT => (gadgetGraph_colored T hT).2,
    gadgetP0_maximum, gadgetP1_maximum, gadgetP2_maximum,
    gadgetP0_card, gadgetP1_card, gadgetP2_card,
    gadgetP0_private_card, gadgetP1_private_card, gadgetP2_private_card,
    ?_, ?_, ?_, nu_gadgetGraph, tau_gadgetGraph⟩
  · rw [gadgetP0_card, gadgetP1_card, gadgetP0_private_card, gadgetP1_private_card]
  · rw [gadgetP0_card, gadgetP1_card, gadgetP2_card, gadgetP1_private_card, gadgetP2_private_card]
  · rw [gadgetP0_card, gadgetP1_card, gadgetP2_card, gadgetP2_private_card]

private theorem vertex_listed : ∀ v : Fin 32,
    (redPairs ++ bluePairs).any (fun p => p.1 == v || p.2 == v) = true := by decide

private theorem hasEdge_of_mem {pairs : List (Fin 32 × Fin 32)} {p : Fin 32 × Fin 32}
    (hp : p ∈ pairs) : hasEdge pairs p.1 p.2 = true :=
  List.any_eq_true.mpr ⟨p, hp, by simp⟩

/-- Every one of the 32 vertices of `gadgetGraph` is an endpoint of an edge. -/
theorem gadgetGraph_no_isolated (v : Fin 32) : ∃ w, gadgetGraph.Adj v w := by
  obtain ⟨p, hp, hv⟩ := List.any_eq_true.mp (vertex_listed v)
  have hadj : gadgetGraph.Adj p.1 p.2 := by
    change hasEdge redPairs p.1 p.2 = true ∨ hasEdge bluePairs p.1 p.2 = true
    rcases List.mem_append.mp hp with h | h
    · exact Or.inl (hasEdge_of_mem h)
    · exact Or.inr (hasEdge_of_mem h)
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with h | h
  · exact ⟨p.2, by rw [← h]; exact hadj⟩
  · exact ⟨p.1, by rw [← h]; exact hadj.symm⟩

/-- **Proposition 11(i) for the named graph.** On `gadgetGraph`, whose edges are the 14 red
edges `gadgetRed` and the 48 blue edges `gadgetBlue`: no vertex is isolated, there are 32
triangles, each with exactly one red edge, the families `gadgetP0`, `gadgetP1`, `gadgetP2` are
maximum packings of the successive residual families, with sizes `(14, 3, 1)` and private
counts `(0, 0, 1)`, and `ν = τ = 14`. -/
theorem gadgetGraph_prop11i :
    (∀ v : Fin 32, ∃ w, gadgetGraph.Adj v w) ∧
    Disjoint gadgetRed gadgetBlue ∧
    graphEdges gadgetGraph = gadgetRed ∪ gadgetBlue ∧
    gadgetRed.card = 14 ∧ gadgetBlue.card = 48 ∧ (graphEdges gadgetGraph).card = 62 ∧
    (graphTriangles gadgetGraph).card = 32 ∧
    (∀ T ∈ graphTriangles gadgetGraph, (T ∩ gadgetRed).card = 1) ∧
    IsMaximumPacking (graphTriangles gadgetGraph) gadgetP0 ∧
    IsMaximumPacking (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
      gadgetP1 ∧
    IsMaximumPacking
      (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
        (blueEdges gadgetRed gadgetP1)) gadgetP2 ∧
    gadgetP0.card = 14 ∧ gadgetP1.card = 3 ∧ gadgetP2.card = 1 ∧
    (privateRedPages (graphTriangles gadgetGraph) gadgetRed gadgetP0).card = 0 ∧
    (privateRedPages (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
      gadgetRed gadgetP1).card = 0 ∧
    (privateRedPages
      (residual (residual (graphTriangles gadgetGraph) (blueEdges gadgetRed gadgetP0))
        (blueEdges gadgetRed gadgetP1)) gadgetRed gadgetP2).card = 1 ∧
    nu gadgetGraph = 14 ∧ tau gadgetGraph = 14 :=
  ⟨gadgetGraph_no_isolated, gadgetRed_disjoint_blue, graphEdges_gadgetGraph, gadgetRed_card,
    gadgetBlue_card, gadgetGraph_edge_card, gadgetGraph_triangle_card,
    fun T hT => (gadgetGraph_colored T hT).2,
    gadgetP0_maximum, gadgetP1_maximum, gadgetP2_maximum,
    gadgetP0_card, gadgetP1_card, gadgetP2_card,
    gadgetP0_private_card, gadgetP1_private_card, gadgetP2_private_card,
    nu_gadgetGraph, tau_gadgetGraph⟩

/-- **The three cover formulas of Proposition 11(i), over the integers.** With layer sizes
`(p, q, r)` and private counts `(u, v, w)` of `gadgetGraph`, the values `3p - 2q + v - u`,
`2p + 3q - 2r + w - v` and `2p + 2q + 3r - w` are all `36`. -/
theorem gadgetGraph_cover_formulas :
    (3 * (gadgetP0.card : ℤ) - 2 * gadgetP1.card
      + (privateRedPages (residual (graphTriangles gadgetGraph)
          (blueEdges gadgetRed gadgetP0)) gadgetRed gadgetP1).card
      - (privateRedPages (graphTriangles gadgetGraph) gadgetRed gadgetP0).card = 36) ∧
    (2 * (gadgetP0.card : ℤ) + 3 * gadgetP1.card - 2 * gadgetP2.card
      + (privateRedPages (residual (residual (graphTriangles gadgetGraph)
          (blueEdges gadgetRed gadgetP0)) (blueEdges gadgetRed gadgetP1)) gadgetRed gadgetP2).card
      - (privateRedPages (residual (graphTriangles gadgetGraph)
          (blueEdges gadgetRed gadgetP0)) gadgetRed gadgetP1).card = 36) ∧
    (2 * (gadgetP0.card : ℤ) + 2 * gadgetP1.card + 3 * gadgetP2.card
      - (privateRedPages (residual (residual (graphTriangles gadgetGraph)
          (blueEdges gadgetRed gadgetP0)) (blueEdges gadgetRed gadgetP1)) gadgetRed gadgetP2).card
      = 36) := by
  rw [gadgetP0_card, gadgetP1_card, gadgetP2_card, gadgetP0_private_card,
    gadgetP1_private_card, gadgetP2_private_card]
  norm_num

end Gadget

end TuzaBound
