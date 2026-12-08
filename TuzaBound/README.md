# `TuzaBound`: Pure-Kernel Lean 4 Proof of `29 τ(G) ≤ 81 ν(G)` (`τ(G) ≤ (81 / 29) ν(G)`) for Tuza's Conjecture

Unconditional pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the universal upper bound

$$29\,\tau(G) \le 81\,\nu(G) \qquad \Bigl(\tau(G) \le \frac{81}{29}\,\nu(G) \approx 2.79310345\,\nu(G)\Bigr)$$

for **every finite simple graph `G : SimpleGraph V`** (Erdős Problem `#167` / Tuza's Conjecture). This strictly improves the Stage-1 helper-coupling bound `250 τ(G) ≤ 699 ν(G)` (`τ(G) ≤ 2.796 ν(G)`) by $\frac{21}{7250}\,\nu(G)$ and Sichen Wang's September 2026 bound $\tau(G) \le \frac{165}{59}\,\nu(G) \approx 2.796610\,\nu(G)$ (`arXiv:2609.13831`) by $\frac{6}{1711}\,\nu(G)$ — using only elementary non-recursive $\mathcal{S}$-transversals `(6a)` and `(6b)`. All intermediate and prior bounds (`tuza_bound_81_29_nat`, `tuza_bound_nat`, `wang_bound_from_699_250`) are proved and exported in `namespace TuzaBound`.

## Credit & License Attribution

- **Sichen Wang (`arXiv:2609.13831`, [`sichen-wang/tuza-lean`](https://github.com/sichen-wang/tuza-lean))**: Foundational modules for packings, transversals, triangle geometry, two- and three-layer books (Lemmas 2.1–2.3), finite Boolean averages, and Haxell's packing setup (`Basic/`, `Books/`, `Colored/`, `Probability/`, `Construction/`) are ported from `sichen-wang/tuza-lean` (`v4.32.0`, proving `59 * tau G ≤ 165 * nu G`) to Lean `v4.35.0` `module` mode under `namespace TuzaBound`, preserving `Copyright (c) 2026 Sichen Wang` and the full MIT license in [`LICENSE`](../LICENSE).
- **Helper-Arborescence Coupling & Stage-1 Bound (`250 τ(G) ≤ 699 ν(G)`)**: Helper-arborescence coupling (`+3/8 h` $\to$ `+1/4 \hat{h} \le +1/4 h`), unmerged `(6a)` + `(6c)` covers, Theorem 4 (`250 * tau G ≤ 699 * nu G`), and Proposition 8 (`(8/3, 2/3)` LP fixed-point recurrence).
- **Opposite-Edge Elimination & Universal `81/29` Bound (`29 τ(G) ≤ 81 ν(G)`)**: All-graph $C^{(5)}$ opposite-edge elimination (`(5'')`: $\tau(G) + 2c \le 3n + \hat{h} + 2h_0$), combined with `(3)`, unrelaxed `(4'')`, `(5)`, `(6a)`, and `(6b)` under weights `(10, 4, 8, 1, 2, 4)` on the rows normalized to unit coefficient on $\tau$ (equivalently integer weights `(10, 1, 8, 1, 2, 4)` on the displayed integer-cleared inequalities where `(4'')` carries $4\tau$) to obtain Theorem 2 (`29 * tau G ≤ 81 * nu G`), Corollary 3 (strict finite-graph slack), Theorems 5–7 (infinite-depth LP optimality and uniqueness), Propositions 9–10 (`k · K_4` and `k · K_5` sharpness families), and Proposition 11 (32-vertex gadget, real-variable LP certificates, and exhaustive two-book partition checks).

## Main Results Formalized

1. **Standard Graph Definitions & Non-Vacuity on $K_4$ (`Basic/Graph.lean`, `Main.lean`)**:
   - `tau G : ℕ` = minimum cardinality of an edge transversal meeting every triangle of `G` (`tau_le_iff`, `graph_cover_iff_adj`, `exists_graph_minimumCover`).
   - `nu G : ℕ` = maximum cardinality of a family of pairwise edge-disjoint triangles of `G` (`le_nu_iff`, `triangleEdges_mem_graphTriangles_iff`).
   - Non-vacuity certified on $K_4 = (\top : \text{SimpleGraph }(\text{Fin } 4))$: `nu_complete4 : nu ⊤ = 1` and `tau_complete4 : tau ⊤ = 2`.

2. **Lemma 1.1 — Helper-Arborescence Coupling (`(4'')` & `(4')`) (`Probability/Arborescence.lean`, `Construction/HelperArborescence.lean`)**:
   - Defines the partial functional helper digraph `helperNext` on `{T // T ∈ c.typeTwo}` (`j → i` iff `(book j).opposite = some (book i).spine`), proving spine injectivity (`spine_injective`) and sink out-degree `0` (`helperNext_eq_none_of_roots`) on `helperRoots` ($\mathcal{B}_{\text{out}}$, size $\hat{h} \le h$).
   - Proves sink/path-length uniqueness (`Arborescence.reachIn_sink_unique`), cycle-free injective ancestor chains (`Arborescence.exists_chain_from_sink`), pairwise disjoint ancestor arborescences (`Arborescence.basin_disjoint`), and exact in-degree sum $\sum_{v \in \mathcal{T}_r} \deg^-(v) + 1 = |\mathcal{T}_r|$ (`Arborescence.sum_childrenOf_card`).
   - Formalizes the all-depth $2^r$ binary-toggle exchange (`HelperArborescence.basin_third_vertex_child`), bounding $|S_v| \le 2 + 2\,\deg^-(v)$ and proving both the **unrelaxed** bound `(4'')` (`Construction.helper_arborescence_random_cover_unrelaxed`: $4\tau(G) + 4c \le 6n + 10a + 6b + \hat{h}$) and `(4')` (`Construction.helper_arborescence_random_cover`: $4\tau(G) + 4c \le 6n + 10a + 6b + h$).

3. **Theorem 1.1 — Complete Opposite-Edge Elimination in $C^{(5)}$ (`(5'')`) (`Construction/OppositeElimination.lean`)**:
   - Partitions the $h$ private pages `privPages` of $Q = \text{r.second}$ into `rootPages` ($\mathcal{B}_{\text{out}}$, size $\hat{h}$) and `privZeroPages` ($I_{\text{priv},0}$, size $h_0$, `helperRoots_add_privZeroPages_card : h_hat + h_0 = h`).
   - Proves 1-for-2 and 2-for-3 lexicographic exchange obstructions (`IsLexMaximumPacking.no_one_to_two`, `IsLexMaximumPacking.no_two_to_three`), showing that zero non-private two-page books $i \in I_{\text{np}}$ can send an uncovered opposite edge $w_i x_i$ into $O' \setminus B(P')$, into any $k \in I_{\text{np}} \setminus \{i\}$ (`step3_nonprivate_obstruction`), or into any $k \in \mathcal{B}_{\text{out}}$ (`step4_bout_obstruction`).
   - Establishes `Construction.exists_opposite_elimination_cover` and `Construction.opposite_elimination_cover` (`(5'')`):
     `transversalNumber (trianglesOn edges) + 2 * r.second.card ≤ 3 * c.initial.card + h_hat + 2 * h_0`.

4. **Elementary & Unmerged Colored Covers (`(6a)`, `(6b)`, `(6c)`) (`Colored/Covers.lean`, `Construction/ColoredCover.lean`)**:
   - Exposes both elementary non-recursive Lemma 2.3 transversals `(6a)` (`unmerged_cover_6a`: $\tau + b + 2d + h \le 3n + 3c + h_1$) and `(6b)` (`unmerged_cover_6b`: $\tau + b + h_1 \le 3n + 2c + 3d$, `elementary_colored_covers`), alongside the recursive bound `(6c)` (`unmerged_cover_6c`, `unmerged_colored_covers`).

5. **Theorem 2 (`29 τ(G) ≤ 81 ν(G)`), Stage-1 Theorem 4 (`250 τ(G) ≤ 699 ν(G)`), & Corollaries (`Basic/Arithmetic.lean`, `Main.lean`, `Strictness.lean`)**:
   - Combines `(3), (4''), (5), (5''), (6a), (6b)` (`Construction.six_covers_81_29`) with weights `(10, 4, 8, 1, 2, 4)` on the $\tau$-normalized rows — equivalently integer weights `(10, 1, 8, 1, 2, 4)` on the integer-cleared inequalities where `(4'')` has $4\tau$ (`six_bounds_arithmetic_29_81`) — retaining residual slack `29 * τ(G) + 2 * h_1 ≤ 81 * ν(G)` (`Construction.bound_81_29_with_slack`) and proving:
     - `tuza_bound_81_29_nat (G : SimpleGraph V) : 29 * tau G ≤ 81 * nu G`
     - `tuza_bound_81_29 (G : SimpleGraph V) : (tau G : ℚ) ≤ (81 / 29 : ℚ) * nu G`
     - `exists_small_triangle_transversal_81_29 (G : SimpleGraph V)`
     - `bound_699_250_from_81_29 (G : SimpleGraph V) : 250 * tau G ≤ 699 * nu G` (plus the direct 5-cover proof `tuza_bound_nat`, `tuza_bound`, `exists_small_triangle_transversal`, and `wang_bound_from_699_250 : 59 * tau G ≤ 165 * nu G`).

6. **Theorem 2(a) — `(8/3, 2/3)` Fixed-Point Recurrence & Infinite-Depth LP Invariance (`FixedPoint.lean`)**:
   - Proves 2-page dominance over 3-page books (`book2_le_book3`), the exact `(8/3, 2/3)` fixed-point recurrence at $\lambda = 1/3$ (`fixed_point_recurrence`), and exact LP attainment on the `(3)+(4')+(5)+Lemma 2.3` infinite-depth hierarchy (`infinite_depth_lp_exact_699_250`).

7. **Exact `81/29` LP Barrier, Primal & Dual Uniqueness, Conditional Graph Upper Bounds, & Infinite Tightness Families (`ExtremalAndDuality.lean`: `51` public theorems, `9` public definitions/structures, and `1` private helper lemma)**:
   - **Exact `81/29` Infinite-Depth LP Barrier & Double Uniqueness**: Extends `FixedPoint.lean` to `IsValidInfiniteHierarchyPoint8129` (combining `(3)`, `(4'')`, `(5)`, `(5'')`, the blue-edge budget at every depth `K : ℕ`, the Old-Packing Hit-Degree Inequality `n - a ≤ 3m - b - 2 h_hat`, and all depth-`r` Lemma 2.3 bounds), proving:
     - `infinite_depth_lp_81_29_upper_with_slack`: `29 * t + 45 * (n - a - m) + 2 * u 1 ≤ 81 * n` and the `(6c)` variant `infinite_depth_lp_81_29_upper_with_d_slack`: `87 * t + 135 * (n - a - m) + 4 * p 1 + 2 * u 1 ≤ 243 * n`;
     - `infinite_depth_lp_81_29_attained` & `infinite_depth_lp_81_29_exact`: exact attainment at `(n, t, a, m, b, h_hat, h0) = (29, 81, 6, 23, 18, 6, 0)` with `p = u = (6, 0, 0, ...)`, plus `primal8129_satisfies_tuza_S` showing even hypothetical `τ(S) ≤ 2 ν(S)` holds with equality at this ray;
     - `infinite_depth_lp_81_29_primal_unique`: **unique primal extreme ray** across all coordinates and all depths `r : ℕ` (`a = 6n/29, m = 23n/29, b = 18n/29, c = h_hat = 6n/29, h0 = 0`, and `p (k+1) = u (k+1) = 0` for all `k : ℕ`);
     - `dual_certificate_81_29_unique`: **unique dual certificate** `(10, 4, 8, 1, 2, 4)/29` on the 6-cover system `(3), (4''), (5), (5''), (6a), (6b)`.
   - **Unrelaxed Full-Slack `81/29` Bounds & Graph-Level Conditional Upper Bounds**:
     - Retains `3a + 3m` unrelaxed (`full_book_cover_unrelaxed`, `opposite_elimination_cover_unrelaxed`, `unmerged_cover_6a_unrelaxed`, `unmerged_cover_6b_unrelaxed`, `unmerged_cover_6c_unrelaxed`) to prove `Construction.bound_81_29_full_slack` (`29 * τ + 45 * (n - (a + m)) + 2 * h_1 ≤ 81 * n`) and `Construction.bound_81_29_with_d_slack` (`87 * τ + 135 * (n - (a + m)) + 4 * d + 2 * h_1 ≤ 243 * n`).
     - Proves conditional graph upper bounds directly on `(c, r)` matching the exact optima of the corresponding LP slices in Proposition 11(ii) (no graph-level sharpness or attainment of these $> 2$ constants is claimed): `h = 0` (`bound_zero_privPages`: `13 * τ + 18 * (n - (a + m)) + (d - h_1) ≤ 36 * n`, i.e. $\frac{36}{13}\nu$), `h_hat = 0` (`bound_zero_helperRoots`: `101 * τ + 156 * (n - (a + m)) + 4 * h_1 ≤ 282 * n`, i.e. $\frac{282}{101}\nu$, strictly beating $\frac{81}{29}$ by $\frac{3}{2929}$ via `bound_282_101_parametrized`!), `a = 0` (`bound_zero_typeOne`: `19 * τ + 45 * (n - m) + 2 * h_1 ≤ 51 * n`), `c = 0` (`bound_zero_second`: `10 * τ ≤ 27 * n`), `b = 0` (`bound_zero_typeTwo`: `7 * τ ≤ 18 * n`), plus 2-way slices `a = 0 ∧ h = 0` (`21/8`), `d = 0 ∧ h = 0` (`11/4`), and `d = 0 ∧ h_hat = 0` (`39/14`).
   - **Disjoint-Copy Additivity & Infinite Extremal Tightness Families (`k · K_4`, `K_5`, `k · K_5`)**:
     - Proves general additivity `nu_disjointCopy : nu (disjointCopy k G) = k * nu G` and `tau_disjointCopy : tau (disjointCopy k G) = k * tau G` for every finite simple graph `G` and every `k : ℕ`.
     - Proves `nu_complete5 : nu K_5 = 2` (by vertex-degree parity of `K_5 \ support P`) and `tau_complete5 : tau K_5 = 4` (via `mantel_five`, Mantel's Cauchy–Schwarz theorem on `Fin 5`), yielding `tuza_tight_complete5 : tau K_5 = 2 * nu K_5`.
     - Derives both full infinite Tuza sharpness families for every `k : ℕ`: `tuza_tight_disjointK4 : tau (disjointK4 k) = 2 * nu (disjointK4 k)` (`nu = k, tau = 2k`) and `tuza_tight_disjointK5 : tau (disjointK5 k) = 2 * nu (disjointK5 k)` (`nu = 2k, tau = 4k`).

## Theorem-to-Lean Mapping

| Mathematical Result (Companion Paper / `arXiv:2609.13831`) | Lean Declaration | Module |
|---|---|---|
| Graph invariants $\nu(G), \tau(G)$ & $K_4$ non-vacuity ($\nu = 1, \tau = 2$) | `nu`, `tau`, `nu_complete4`, `tau_complete4` | `Basic/Graph.lean`, `Main.lean` |
| Inequality `(3)`: $\tau(G) + a \le 3n$ | `Construction.first_cover` | `Main.lean` (`Construction/FirstCover.lean`) |
| **Unrelaxed Helper-Arborescence Coupling (`(4'')`)**: $4\tau(G) + 4c \le 6n + 10a + 6b + \hat{h}$ | `Construction.helper_arborescence_random_cover_unrelaxed` | `Construction/HelperArborescence.lean` |
| **Helper-Arborescence Coupling (`(4')`)**: $4\tau(G) + 4c \le 6n + 10a + 6b + h$ | `Construction.helper_arborescence_random_cover` | `Construction/HelperArborescence.lean` |
| Inequality `(5)`: $\tau(G) + c + d \le 3n$ | `Construction.full_book_cover` | `Construction/BookCover.lean` |
| **Opposite-Edge Elimination (`(5'')`)**: $\tau(G) + 2c \le 3n + \hat{h} + 2h_0$ ($\hat{h} + h_0 = h$) | `Construction.opposite_elimination_cover`, `Construction.exists_opposite_elimination_cover` | `Construction/OppositeElimination.lean` |
| Elementary `(6a)` & `(6b)` and recursive `(6c)` | `Construction.unmerged_cover_6a`, `unmerged_cover_6b`, `unmerged_cover_6c`, `elementary_colored_covers` | `Construction/ColoredCover.lean` |
| **Theorem 2** ($29\,\tau(G) \le 81\,\nu(G)$, $\tau(G) \le \frac{81}{29}\nu(G)$) | `tuza_bound_81_29_nat`, `tuza_bound_81_29`, `exists_small_triangle_transversal_81_29` | `Main.lean` |
| **Corollary 3** (strict finite-graph slack & component strengthening) | `tuza_bound_81_29_strict`, `tuza_bound_81_29_components`, `cor_strict` | `Strictness.lean` |
| **Theorem 4** ($250\,\tau(G) \le 699\,\nu(G)$) & Wang ($59\,\tau \le 165\,\nu$) | `tuza_bound_nat`, `tuza_bound`, `bound_699_250_from_81_29`, `wang_bound_from_699_250` | `Main.lean` |
| **Proposition 8** (`(8/3, 2/3)` LP fixed point & Stage-1 infinite-depth LP barrier) | `book2_le_book3`, `fixed_point_recurrence`, `infinite_depth_lp_exact_699_250` | `FixedPoint.lean` |
| **Theorems 5–7** (exact `81/29` infinite-depth LP barrier, primal & six-row dual uniqueness) | `infinite_depth_lp_81_29_exact`, `infinite_depth_lp_81_29_primal_unique`, `dual_certificate_81_29_unique`, `primal8129_satisfies_tuza_S` | `ExtremalAndDuality.lean` |
| **Unrelaxed Full-Slack `81/29` Graph Bounds** (`45(n-a-m) + 2h_1`, `4d + 2h_1`) | `Construction.bound_81_29_full_slack`, `Construction.bound_81_29_with_d_slack` | `ExtremalAndDuality.lean` |
| **Conditional Graph Upper Bounds** (matching LP slice optima: `h=0: 36/13`, `h_hat=0: 282/101`, `a=0: 51/19`, `c=0: 27/10`, `b=0: 18/7`, 2-way `21/8, 11/4, 39/14`) | `Construction.bound_zero_privPages`, `bound_zero_helperRoots`, `bound_zero_typeOne`, `bound_zero_second`, `bound_zero_typeTwo`, `bound_zero_typeOne_zero_privPages`, `bound_zero_third_zero_privPages`, `bound_zero_third_zero_helperRoots` | `ExtremalAndDuality.lean` |
| **Propositions 9–10** (disjoint-copy additivity & infinite $k \cdot K_4$, $k \cdot K_5$ sharpness families) | `nu_disjointCopy`, `tau_disjointCopy`, `nu_disjointK4`, `tau_disjointK4`, `tuza_tight_disjointK4`, `nu_complete5`, `mantel_five`, `tau_complete5`, `tuza_tight_complete5`, `tuza_tight_disjointK5` | `ExtremalAndDuality.lean` |
| **Proposition 11** ($H_{14,3,1}$ gadget, real-variable finite LP certificates, two-book partition checks) | `prop_gadget_part_i`, `prop_gadget_part_ii`, `prop_gadget_part_iii`, `prop_gadget` | `PropGadget.lean`, `LPCertificates.lean`, `PropGadgetPartII.lean`, `TwoBookPartitions.lean` |

## Trust Boundary & Scope Fence

- **Pure-Kernel Axioms Only (`37` `TuzaBound` source files, `681` explicit `#print axioms` queries and `261` `#check` type checks in `TuzaBound/Verify.lean`)**: The local library and sanity checks are recorded in `TuzaBound/receipt.json` (`"status": "PASS"`, `"allow_native_decide": false`, hashing the 37 `TuzaBound` source files). Every explicitly axiom-queried declaration in `Verify.lean` and all `133` public `TuzaBound/Sanity.lean` theorems (`17` non-vacuity witnesses + `116` definition tests, alongside `9` private helper theorems) use at most the permitted standard axioms `{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent). Separately from `TuzaBound/receipt.json`, `Solution.lean` proves all 25 compared theorems without `sorry` by delegating to `TuzaBound`; by design of the Palomar Comparator interface, `Challenge.lean` contains the 25 target theorem statements with deliberate specification `sorry` placeholders, and Palomar Comparator verification (run externally through the Palomar submission pipeline — no completed Comparator execution report is pinned in this repository) checks that the 25 proofs in `Solution.lean` match `Challenge.lean` and use only permitted axioms. AI systems generated and checked this work. No human mathematician has yet refereed the proof.
- **Accurate Scope of LP Fixed Points**: `FixedPoint.lean` formalizes the exact invariance of the infinite-depth *linear-programming relaxation* prior to adding `(5'')` (`OPT = 699 / 250`), and `ExtremalAndDuality.lean` formalizes the exact infinite-depth LP barrier, unique primal extreme ray, and unique dual certificate at `OPT = 81 / 29` once `(5'')` and `(4'')` are added; no claim is made that any finite simple graph achieves $\tau(G) / \nu(G) = 81 / 29$ or $699 / 250$ (Tuza's Conjecture itself predicts $\tau(G) \le 2\nu(G)$, which `ExtremalAndDuality.lean` certifies is attained unconditionally on the infinite families `disjointK4 k` and `disjointK5 k` for every `k : ℕ`).
