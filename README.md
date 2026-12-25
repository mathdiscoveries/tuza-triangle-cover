# Universal `81 / 29` Bound for Tuza's Triangle-Cover Conjecture

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24759295.svg)](https://doi.org/10.5281/zenodo.24759295)

Companion paper, verification archive, and prior-work logs:
[https://mathdiscoveries.org/results/tuza-triangle-cover](https://mathdiscoveries.org/results/tuza-triangle-cover).

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving

$$29\,\tau(G) \le 81\,\nu(G) \qquad \left(\tau(G) \le \frac{81}{29}\,\nu(G) \approx 2.793103\,\nu(G)\right)$$

for every finite simple graph $G$, where $\nu(G)$ is the maximum number of
pairwise edge-disjoint triangles in $G$ and $\tau(G)$ is the minimum number of
edges meeting every triangle in $G$, together with strict finite-graph slack
$29\,\tau(G) + q \le 81\,\nu(G)$ across $q$ triangle-bearing connected
components, the companion infinite-depth LP and sharpness-family results of
the manuscript, and Proposition 11 (including its real-variable finite linear programs).

**Newer bounds.** Unrefereed preprints that appeared after this bound claim
smaller ones for the same class, every finite simple graph. Vuong's
[arXiv:2612.12882](https://arxiv.org/abs/2612.12882) (December 8, 2026) proves
$\tau(G)\le\frac{8}{3}\,\nu(G)$; if it is correct, it supersedes the $81/29$ bound
here. Two public Lean 4 packages also state proofs of smaller bounds:
$\frac{651}{235}$ ([Y. Cao](https://github.com/ifncao/tuza-conjecture-bounds)) and
$\frac{153}{55}$ ([Y. Zhao](https://github.com/ZhaoYiwei2005/tuza-153-55-lean)). We read
these statements and have not checked the proofs. The linear-programming optima,
the sharpness families and Proposition 11 do not depend on them.

The Lean code extends Sichen Wang's MIT-licensed
[`sichen-wang/tuza-lean`](https://github.com/sichen-wang/tuza-lean)
($\frac{165}{59}\nu(G)$, `arXiv:2609.13831`) and formalizes the
helper-arborescence coupling, unmerged colored-family covers, opposite-edge
elimination, constant-coloring strictness, infinite-depth LP duality,
disjoint-copy tightness families, and the $32$-vertex gadget,
real-variable LP certificates, and two-book partition checks (Proposition 11) of the
companion paper,
[An 81/29 Upper Bound for Tuza's Conjecture via Helper Arborescences and Opposite-Edge Elimination](https://mathdiscoveries.org/results/tuza-triangle-cover).

## Coverage

**10 of 10 main results and 9 of 9 abstract claims in pure-kernel Lean 4.** The 25 theorems of `comparator.json` specify all 10 main results of the manuscript (Theorem 2, Corollary 3, Theorems 4–7, Propositions 8–11, including Proposition 11(ii)'s finite linear programs over $\mathbb{R}$) together with the $K_4$ non-vacuity checks. Conjecture 1 (Tuza's conjecture) is open and not counted. The $K_4$ values are non-vacuity checks, not main results. The library has 39 Lean files (37 under `TuzaBound` — `TuzaBound.lean` plus 36 submodules including `Verify.lean` and `Sanity.lean` — plus `Challenge.lean` and `Solution.lean`), and `TuzaBound/Verify.lean` issues 681 explicit `#print axioms` queries and 261 `#check` type checks (241 overlapping and 20 type-checked only, covering 701 distinct selected declarations total; the recorded per-declaration axiom guarantee in `Verify.lean` applies to the 681 axiom-queried declarations, while `TuzaBound/receipt.json` separately records all 133 public `TuzaBound/Sanity.lean` theorems; some auxiliary public definitions such as `triangleEdges` and `support` are not individually queried).

All proofs in `Solution.lean` and `TuzaBound` use only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`), with zero `sorry` and zero `native_decide`. By Palomar Challenge/Solution convention, `Challenge.lean` intentionally holds 25 specification `sorry` placeholders for the compared theorem statements.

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
- **Proposition 11 (companion `32`-vertex gadget, real-variable LP certificates, and two-book partition checks):**
  - `TuzaChallenge.prop_gadget_part_i`: the graph $H_{14,3,1}$, given by its edge lists, has `32` vertices, none isolated, `62` edges (`14` red, `48` blue) and `32` triangles, each with one red edge, with 3-layer maximum packings `(14, 3, 1)`, private counts `(0, 0, 1)`, cover formulas `(36, 36, 36)`, and `ν = τ = 14`
  - `TuzaChallenge.prop_gadget_part_ii`: over $\mathbb{R}$, the 5-step ablation ladder (`699/250`, `3687/1319`, `109/39`, `4071/1457`, `81/29`), all 7 one-row deletions, all 8 conditional slices with the multipliers of Table 1 certifying them, 3 neutral coordinates, uniqueness of the seven-row maximizer, and the right sides `165/59` and `141/59` of rows (3) and (5) at Wang's point
  - `TuzaChallenge.prop_gadget_part_iii`: the `115,975` set partitions of ten names (`28` admissible, each with the exchange) and the `21,147` of nine names (`12` admissible, each with the exchange)
  - `TuzaChallenge.prop_gadget`: combined statement of the parts above
- **Non-vacuity checks (`K_4`):**
  - `TuzaChallenge.nu_complete4`: `nu (⊤ : SimpleGraph (Fin 4)) = 1`
  - `TuzaChallenge.tau_complete4`: `tau (⊤ : SimpleGraph (Fin 4)) = 2`

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Nguyen Minh Vuong**, *"A third of the way from 3 to 2: An improved upper bound for Tuza's conjecture"* (`https://arxiv.org/abs/2612.12882`, December 8, 2026) — Later work; read in part (statement, introduction, Sections 7 and 8). Theorem 1 states `3 * tau(G) <= 8 * nu(G)` for every finite simple graph. An unrefereed preprint that builds on the constructions of Haxell and Wang; if correct, it supersedes the `81/29` bound formalized here.
- **Sichen Wang**, *"A bound below 2.8 for Tuza's conjecture"* (`https://arxiv.org/abs/2609.13831`) — Read (per the companion paper). Proves `tau(G) <= (165 / 59) * nu(G)` and releases the MIT-licensed Lean 4 formalization `sichen-wang/tuza-lean`. The bound formalized here extends this architecture by keeping Wang's four-cover setup, book lemma, and Lemma 2.3 covers while adding helper-arborescence coupling and opposite-edge elimination to reach `81/29`.
- **L. Yi**, *"An improved upper bound for Tuza's conjecture via 2-colorable triangle families"* (`https://arxiv.org/abs/2608.23010`) — Read (per the companion paper). Proves `tau(G) <= (63 / 22) * nu(G)` and notes that improving its bound for 2-colorable triangle families, whose constant cannot be below 2, can lower the general constant in its argument to `54/19` at best.
- **Penny E. Haxell**, *"Packing and covering triangles in graphs"* (`https://doi.org/10.1016/S0012-365X(98)00183-6`) — Read in full (Discrete Mathematics 195 (1999), pp. 251–254). Section 1 introduces the old-edge packing construction (maximum packing `B` of size `nu(G)`, maximum type-`(B, 1)` family `B_1`, deleted graph `G'`, and residual packings `B_2` and `B'`) and proves Lemma 1 (`tau(G) <= (3 - gamma) * nu(G)`) and Theorem 5 (`tau(G) <= (66 / 23) * nu(G)`), which the Haxell–Wang packing setup adapts.
- **Zsolt Tuza**, *"Conjecture"* (posed at the 1981 Eger colloquium; published in A. Hajnal, L. Lovász, and V. T. Sós, eds., *Finite and Infinite Sets*, vol. II, Colloq. Math. Soc. János Bolyai 37, North-Holland, 1984, p. 888; `https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=451`) — Read in full (p. 888, per the companion paper). Original statement of Tuza's conjecture `tau(G) <= 2 * nu(G)`.
- **Zsolt Tuza**, *"A conjecture on triangles of graphs"* (Graphs and Combinatorics 6 (1990), 373–380) — Follow-up article on Tuza's conjecture (bibliographic reference only; full text not read).
- **J. D. Baron and J. Kahn**, *"Tuza's conjecture is asymptotically tight for dense graphs"* (`https://doi.org/10.1017/S0963548316000067`) — Read in part (Introduction and Theorem 1.3 per the companion paper; Combinatorics, Probability and Computing 25 (2016), 645–667). Shows that for every `alpha > 0`, arbitrarily large dense graphs satisfy `tau > (1 - o(1)) |E| / 2` and `nu < (1 + alpha) |E| / 4`.

## License

Apache 2.0 (see `LICENSE`). The files whose header names Sichen Wang are
derived from his MIT-licensed `sichen-wang/tuza-lean`; his MIT notice is
reproduced in `LICENSE` and his copyright lines are kept in each file.

## Build & Verify

Under `lakefile.toml`, the default targets are `TuzaBound`, `Challenge`, and `Solution` (so `lake build` alone builds the main library, `Challenge.lean`, and `Solution.lean`, and does not build `TuzaBound.Verify` or `TuzaBound.Sanity`). To build the library together with the separate verification and sanity modules, run:

```bash
lake build Challenge Solution TuzaBound TuzaBound.Verify TuzaBound.Sanity
lake env lean TuzaBound/Verify.lean
lake env lean TuzaBound/Sanity.lean
```

Palomar Comparator verification against `comparator.json` is run externally through the Palomar submission pipeline (or with an external Palomar Comparator installation; `lakefile.toml` does not bundle Comparator).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
