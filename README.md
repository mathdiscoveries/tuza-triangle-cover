# Universal `81 / 29` Bound for Tuza's Triangle-Cover Conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490771.svg)](https://doi.org/10.5281/zenodo.24490771)

Companion paper, verification archive, and prior-work logs:
[https://mathdiscoveries.org/results/tuza-triangle-cover](https://mathdiscoveries.org/results/tuza-triangle-cover).

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving

$$29\,\tau(G) \le 81\,\nu(G) \qquad \left(\tau(G) \le \frac{81}{29}\,\nu(G) \approx 2.793103\,\nu(G)\right)$$

for every finite simple graph $G$, where $\nu(G)$ is the maximum number of
pairwise edge-disjoint triangles in $G$ and $\tau(G)$ is the minimum number of
edges meeting every triangle in $G$, together with strict finite-graph slack
$29\,\tau(G) + q \le 81\,\nu(G)$ across $q$ triangle-bearing connected
components, the companion infinite-depth LP and sharpness-family results of
the manuscript, and its Proposition 11 with the linear programs over the rationals.

The Lean code extends Sichen Wang's MIT-licensed
[`sichen-wang/tuza-lean`](https://github.com/sichen-wang/tuza-lean)
($\frac{165}{59}\nu(G)$, `arXiv:2609.13831`) and formalizes the
helper-arborescence coupling, unmerged colored-family covers, opposite-edge
elimination, constant-coloring strictness, infinite-depth LP duality,
disjoint-copy tightness families and, with the linear programs over the rationals, the $32$-vertex gadget,
rational LP certificates and two-book partition checks (Proposition 11) of the
companion paper,
[An 81/29 Upper Bound for Tuza's Conjecture via Helper Arborescences and Opposite-Edge Elimination](https://mathdiscoveries.org/results/tuza-triangle-cover).

## Coverage

**9 of 10 main results in pure-kernel Lean 4; Proposition 11 certified in exact arithmetic.** The 25 theorems of `comparator.json` compare the 9 in full and Proposition 11 in part: its Lean statements take the linear programs over the rationals, while the paper's polytopes are not restricted to rational points, so it is counted by its exact-arithmetic certificate (`recompute.py` in the verification archive). Conjecture 1 (Tuza's conjecture) is open and not counted. Abstract claims: **8 of 9 in pure-kernel Lean 4 (89%)**. The $K_4$ values are non-vacuity checks, not main results. The library has 35 Lean files, and `TuzaBound/Verify.lean` prints the axioms of 240 declarations.

All proofs use only Lean's three standard axioms (`propext`, `Quot.sound`,
`Classical.choice`), with zero `sorry` and zero `native_decide`.

## Compared Theorems (`Challenge.lean` / `comparator.json`)

- **Theorem 2 (Universal `81 / 29` bound):**
  - `TuzaChallenge.tuza_bound_81_29_nat`: `29 * tau G ≤ 81 * nu G`
  - `TuzaChallenge.tuza_bound_81_29`: `(tau G : ℚ) ≤ (81 / 29 : ℚ) * nu G`
  - `TuzaChallenge.exists_small_triangle_transversal_81_29`: some edge subset `C ⊆ E(G)` hitting every triangle with `29 * |C| ≤ 81 * nu G`
- **Corollary 3 (Strict finite-graph slack and component strengthening):**
  - `TuzaChallenge.tuza_bound_81_29_strict`: `0 < nu G → 29 * tau G + 1 ≤ 81 * nu G`
  - `TuzaChallenge.tuza_bound_81_29_components`: `29 * tau G + (triangleBearingComponents G).card ≤ 81 * nu G`
  - `TuzaChallenge.cor_strict`: combined statement of Corollary 3(a) and 3(b)
- **Theorem 4 (Stage-1 helper-coupling bound `699 / 250`):**
  - `TuzaChallenge.tuza_bound_nat`: `250 * tau G ≤ 699 * nu G`
  - `TuzaChallenge.tuza_bound`: `(tau G : ℚ) ≤ (699 / 250 : ℚ) * nu G`
  - `TuzaChallenge.exists_small_triangle_transversal`: some edge subset `C ⊆ E(G)` hitting every triangle with `250 * |C| ≤ 699 * nu G`
- **Theorem 5 (Exact `81 / 29` infinite-depth LP barrier):**
  - `TuzaChallenge.infinite_depth_lp_81_29_exact`
- **Theorem 6 (Primal extreme-ray uniqueness across all depths):**
  - `TuzaChallenge.infinite_depth_lp_81_29_primal_unique`
- **Theorem 7 (Six-row dual certificate uniqueness `(10, 4, 8, 1, 2, 4) / 29`):**
  - `TuzaChallenge.dual_certificate_81_29_unique`
- **Proposition 8 (Pre-elimination Stage-1 `699 / 250` LP barrier):**
  - `TuzaChallenge.infinite_depth_lp_exact_699_250`
- **Proposition 9 (Infinite `k · K_4` sharpness family):**
  - `TuzaChallenge.nu_disjointK4`, `TuzaChallenge.tau_disjointK4`, `TuzaChallenge.tuza_tight_disjointK4`
- **Proposition 10 (Infinite `k · K_5` sharpness family):**
  - `TuzaChallenge.nu_disjointK5`, `TuzaChallenge.tau_disjointK5`, `TuzaChallenge.tuza_tight_disjointK5`
- **Proposition 11, with its linear programs over the rationals (companion `32`-vertex gadget, rational LP certificates, and two-book partition checks):**
  - `TuzaChallenge.prop_gadget_part_i`: the graph $H_{14,3,1}$, given by its edge lists, has `32` vertices, none isolated, `62` edges (`14` red, `48` blue) and `32` triangles, each with one red edge, with 3-layer maximum packings `(14, 3, 1)`, private counts `(0, 0, 1)`, cover formulas `(36, 36, 36)`, and `ν = τ = 14`
  - `TuzaChallenge.prop_gadget_part_ii`: 5-step ablation ladder (`699/250`, `3687/1319`, `109/39`, `4071/1457`, `81/29`), all 7 one-row deletions, all 8 conditional slices with the multipliers of Table 1 certifying them, 3 neutral coordinates, uniqueness of the seven-row maximizer, and the right sides `165/59` and `141/59` of rows (3) and (5) at Wang's point
  - `TuzaChallenge.prop_gadget_part_iii`: the `115,975` set partitions of ten names (`28` admissible, each with the exchange) and the `21,147` of nine names (`12` admissible, each with the exchange)
  - `TuzaChallenge.prop_gadget`: combined statement of the parts above
- **Non-vacuity checks (`K_4`):**
  - `TuzaChallenge.nu_complete4`: `nu (⊤ : SimpleGraph (Fin 4)) = 1`
  - `TuzaChallenge.tau_complete4`: `tau (⊤ : SimpleGraph (Fin 4)) = 2`

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## License

Apache 2.0 (see `LICENSE`). The files whose header names Sichen Wang are
derived from his MIT-licensed `sichen-wang/tuza-lean`; his MIT notice is
reproduced in `LICENSE` and his copyright lines are kept in each file.

## Build & Verify

```bash
lake build Challenge Solution TuzaBound TuzaBound.Verify
lake env lean TuzaBound/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```
