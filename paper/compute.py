#!/usr/bin/env python3
"""Hermetic exact-arithmetic verifier for tuza-triangle-cover.

Pure Python 3 standard library plus `ouropen_emit` (zero floats, zero reads of
any `.tex`, `.pdf`, `paper.toml`, or `claims.toml` file). Independently checks:
  1. K4 instant witness (nu = 1, tau = 2) and K5 (nu = 2, tau = 4).
  2. Exact algebraic combinations for 81/29, 699/250, 282/101, 36/13,
     two seven-row dual certificates, and Wang's equality point.
  3. Exact two-phase rational simplex LP checks: seven-row primal uniqueness
     and six-row dual uniqueness at 81/29, 5 ablations, 7 one-row deletions,
     8 conditional slices with Table 1 multipliers, 3 neutral coordinates,
     and a duality-gap negative control.
  4. Helper-arborescence local savings (37/128 > 7/32 > 1/8) and K3
     constant-coloring strictness.
  5. Companion 32-vertex gadget H_{14,3,1} (62 edges, 32 one-red triangles,
     three maximum packing layers (14, 3, 1), private counts (0, 0, 1),
     three cover formulas = 36, nu = tau = 14).
  6. Exhaustive two-book set-partition enumeration (Bell_10 = 115,975 with
     28 admissible and 0 obstructions; Bell_9 = 21,147 with 12 admissible
     and 0 obstructions).
  7. Stage-1 infinite-depth hierarchy attainment at (250, 699, 51, 199, 159).
  8. Negative-mutation controls confirming altered constraints fail closed.
"""

# Standard Library
from fractions import Fraction as F
from itertools import combinations
from itertools import product

# First Party
from ouropen_emit import Emitter

# Each cover bounds t by dot(row, (n, a, m, b, c, d, h_hat, h0, h1))
COVERS = {
    '3': (F(3), F(-1), F(0), F(0), F(0), F(0), F(0), F(0), F(0)),
    '4dd': (F(3, 2), F(5, 2), F(0), F(3, 2), F(-1), F(0), F(1, 4), F(0), F(0)),
    '5': (F(0), F(3), F(3), F(0), F(-1), F(-1), F(0), F(0), F(0)),
    '5dd': (F(0), F(3), F(3), F(0), F(-2), F(0), F(1), F(2), F(0)),
    '6a': (F(0), F(3), F(3), F(-1), F(3), F(-2), F(-1), F(-1), F(1)),
    '6b': (F(0), F(3), F(3), F(-1), F(2), F(3), F(0), F(0), F(-1)),
    '6c': (F(0), F(3), F(3), F(-1), F(2), F(8, 3), F(0), F(0), F(-2, 3)),
    '4p': (F(3, 2), F(5, 2), F(0), F(3, 2), F(-1), F(0), F(1, 4), F(1, 4), F(0)),
    '3h': (F(0), F(3), F(3), F(0), F(-2), F(0), F(3), F(3), F(0)),
    '2h': (F(0), F(3), F(3), F(0), F(-2), F(0), F(2), F(2), F(0)),
    '4wang': (F(3, 2), F(5, 2), F(0), F(3, 2), F(-1), F(0), F(3, 8), F(0), F(0)),
    '4depth': (
        F(3, 2), F(5, 2), F(0), F(3, 2), F(-7, 8), F(-1, 8), F(1, 8), F(0), F(0),
    ),
}
SIX = ('3', '4dd', '5', '5dd', '6a', '6b')
SEVEN = SIX + ('6c',)
WEIGHTS = (10, 4, 8, 1, 2, 4)
RAY = (29, 6, 23, 18, 6, 0, 6, 0, 0)
WEIGHTS_6C = (10, 4, 8, 1, 2, 0, 4)
WANG = (59, 12, 39, 39, 12)
COORD_NAMES = ('a', 'm', 'b', 'c', 'd', 'h_hat', 'h_0', 'h_1')

# Base polytope P over (a, m, b, c, d, h_hat, h_0, h_1); P+ replaces last row.
BASE_ROWS = (
    ((1, 1, 0, 0, 0, 0, 0, 0), 1),
    ((0, -1, 1, 0, 0, 0, 0, 0), 0),
    ((0, 0, -1, 1, 0, 0, 0, 0), 0),
    ((0, 0, 0, -1, 1, 1, 1, 0), 0),
    ((0, 0, 0, 0, -1, 0, 0, 1), 0),
    ((1, 3, -1, 2, 0, 0, 0, 0), 3),
)
PLUS_ROW = ((1, 3, -1, 2, 2, 0, 0, 0), 3)

# Table 1 conditional slices: (key, zeroed indices, expected bound, multipliers)
TABLE1_SPECS = (
    ('slice_hh', (5,), F(282, 101), (35, 14, 28, 3, 6, 0, 15)),
    ('slice_d_hh', (4, 5), F(39, 14), (5, 2, 4, 0, 0, 3, 0)),
    ('slice_h', (5, 6), F(36, 13), (5, 2, 0, 3, 2, 1, 0)),
    ('slice_d_h', (4, 5, 6), F(11, 4), (5, 2, 0, 2, 0, 3, 0)),
    ('slice_c', (3,), F(27, 10), (5, 2, 0, 0, 3, 0, 0)),
    ('slice_a', (0,), F(51, 19), (0, 4, 8, 1, 2, 4, 0)),
    ('slice_a_h', (0, 5, 6), F(21, 8), (0, 2, 0, 3, 2, 1, 0)),
    ('slice_b', (2,), F(18, 7), (5, 2, 0, 0, 0, 0, 0)),
)

Q_INDEX = (1, 2)
P_INDEX = tuple(range(4, 14))
FORMULAS = ((3, -2, 0, -1, 1, 0), (2, 3, -2, 0, -1, 1), (2, 2, 3, 0, 0, -1))
STAGE1_POINT = (250, 699, 51, 199, 159)
STAGE1_P = (42, 9, 3)
STAGE1_U = (0, 0, 3)


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def frac_tex(q: F) -> str:
    q = F(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f'{q.numerator}/{q.denominator}'


def certify_lp_duality(c_obj, a_mat, b_vec, primal, dual):
    if any(x < 0 for x in primal) or any(y < 0 for y in dual):
        raise ValueError('Negative primal or dual variable')
    if any(dot(row, primal) > F(bound)
           for row, bound in zip(a_mat, b_vec, strict=True)):
        raise ValueError('Primal infeasibility')
    if any(dot(col, dual) < F(c)
           for col, c in zip(zip(*a_mat), c_obj, strict=True)):
        raise ValueError('Dual infeasibility')
    if dot(c_obj, primal) != dot(b_vec, dual):
        raise ValueError('Nonzero duality gap')


def solve_lp_max(c_obj, a_mat, b_vec):
    """Exact two-phase rational simplex maximizing c_obj . x s.t. A x <= b, x >= 0."""
    n = len(c_obj)
    m = len(a_mat)

    def run_pivots(tableau, basis, reduced):
        while (col := next((k for k, v in enumerate(reduced[:-1]) if v < 0),
                           None)) is not None:
            picks = [
                (row[-1] / row[col], basis[i], i)
                for i, row in enumerate(tableau)
                if row[col] > 0
            ]
            if not picks:
                raise ValueError('Unbounded LP')
            _, _, pivot = min(picks)
            basis[pivot] = col
            line = [v / tableau[pivot][col] for v in tableau[pivot]]
            for i, row in enumerate(tableau):
                if i != pivot and row[col]:
                    tableau[i] = [
                        u - row[col] * v for u, v in zip(row, line)
                    ]
            tableau[pivot] = line
            reduced = [u - reduced[col] * v for u, v in zip(reduced, line)]
        return tableau, basis, reduced

    neg_rows = [i for i, b in enumerate(b_vec) if F(b) < 0]
    if not neg_rows:
        basis = list(range(n, n + m))
        tableau = [
            [F(v) for v in row] + [F(i == k) for k in range(m)] + [F(bound)]
            for i, (row, bound) in enumerate(zip(a_mat, b_vec, strict=True))
        ]
        reduced = [F(-v) for v in c_obj] + [F(0)] * (m + 1)
        tableau, basis, reduced = run_pivots(tableau, basis, reduced)
    else:
        n_art = len(neg_rows)
        art_map = {r: n + m + idx for idx, r in enumerate(neg_rows)}
        basis = [art_map[i] if i in art_map else n + i for i in range(m)]
        tableau = []
        for i, (row, bound) in enumerate(zip(a_mat, b_vec, strict=True)):
            if i in art_map:
                rvec = ([F(-v) for v in row] +
                        [F(-1) if i == k else F(0) for k in range(m)])
                avec = [
                    F(1) if art_map[i] == n + m + j else F(0)
                    for j in range(n_art)
                ]
                tableau.append(rvec + avec + [F(-bound)])
            else:
                rvec = ([F(v) for v in row] +
                        [F(1) if i == k else F(0) for k in range(m)])
                avec = [F(0)] * n_art
                tableau.append(rvec + avec + [F(bound)])
        red1 = [F(0)] * (n + m) + [F(1)] * n_art + [F(0)]
        for i in neg_rows:
            red1 = [u - v for u, v in zip(red1, tableau[i])]
        tableau, basis, red1 = run_pivots(tableau, basis, red1)
        if red1[-1] != 0:
            raise ValueError('Infeasible LP')
        for i in range(m):
            if basis[i] >= n + m:
                col = next((k for k in range(n + m) if tableau[i][k] != 0),
                           None)
                if col is not None:
                    basis[i] = col
                    line = [v / tableau[i][col] for v in tableau[i]]
                    for r in range(m):
                        if r != i and tableau[r][col]:
                            tableau[r] = [
                                u - tableau[r][col] * v
                                for u, v in zip(tableau[r], line)
                            ]
                    tableau[i] = line
        tableau = [row[:n + m] + [row[-1]] for row in tableau]
        c_ext = [F(v) for v in c_obj] + [F(0)] * m
        reduced = [F(-v) for v in c_ext] + [F(0)]
        for i, bcol in enumerate(basis):
            if bcol < n + m and c_ext[bcol] != 0:
                reduced = [
                    u + c_ext[bcol] * v for u, v in zip(reduced, tableau[i])
                ]
        tableau, basis, reduced = run_pivots(tableau, basis, reduced)

    primal = [F(0)] * n
    for idx, row in zip(basis, tableau):
        if idx < n:
            primal[idx] = row[-1]
    dual = reduced[n:n + m]
    certify_lp_duality(c_obj, a_mat, b_vec, primal, dual)
    return dot(c_obj, primal), primal, dual


def verify_k4_and_k5(em: Emitter):
    # K4 instant witness matching Section 1 code box verbatim
    E = set(combinations(range(4), 2))
    T = [set(combinations(v, 2)) for v in combinations(range(4), 3)]
    C = {(0, 1), (2, 3)}
    assert all(A & B for A, B in combinations(T, 2))
    assert all(C & A for A in T)
    assert all(any(e not in A for A in T) for e in E)
    print(len(T), 1, len(C))
    em.emit('k4_triangles', len(T), note='Triangles in K4')
    em.emit('k4_nu', 1, note='nu(K4) = 1')
    em.emit('k4_tau', len(C), note='tau(K4) = 2')

    # K5 direct verification
    edges5 = tuple(combinations(range(5), 2))
    tris5 = [frozenset(combinations(t, 2)) for t in combinations(range(5), 3)]
    nu5 = max(
        k for k in range(5)
        if any(sum(map(len, fam)) == len(set().union(*fam))
               for fam in combinations(tris5, k))
    )
    tau5 = min(
        k for k in range(7)
        if any(all(set(cov) & t for t in tris5)
               for cov in combinations(edges5, k))
    )
    assert (len(edges5), len(tris5), nu5, tau5) == (10, 10, 2, 4)
    em.emit('k5_edges', len(edges5), note='Edges of K5')
    em.emit('k5_triangles', len(tris5), note='Triangles of K5')
    em.emit('k5_nu', nu5, note='nu(K5) = 2')
    em.emit('k5_tau', tau5, note='tau(K5) = 4')


def verify_historical_and_combinations(em: Emitter):
    gap_wang_stage1 = F(165, 59) - F(699, 250)
    gap_stage1_main = F(699, 250) - F(81, 29)
    gap_wang_main = F(165, 59) - F(81, 29)
    assert (gap_wang_stage1, gap_stage1_main, gap_wang_main) == (
        F(9, 14750), F(21, 7250), F(6, 1711),
    )
    em.emit('gap_wang_main', gap_wang_main, tex=frac_tex(gap_wang_main),
            note='165/59 - 81/29 = 6/1711')
    em.emit('gap_wang_stage1', gap_wang_stage1, tex=frac_tex(gap_wang_stage1),
            note='165/59 - 699/250 = 9/14750')
    em.emit('gap_stage1_main', gap_stage1_main, tex=frac_tex(gap_stage1_main),
            note='699/250 - 81/29 = 21/7250')

    # Six-row combination for 81/29: 29t + 45*Delta + 2*h1 <= 81n
    mat6 = [[v * w for v in COVERS[nm]]
            for nm, w in zip(SIX, WEIGHTS, strict=True)]
    tot6 = tuple(map(sum, zip(*mat6)))
    assert sum(WEIGHTS) == 29 and tot6 == (36, 45, 45, 0, 0, 0, 0, 0, -2)
    assert [dot(COVERS[nm], RAY) for nm in SIX] == [81] * 6

    # Recursive (6c) combination: 87t + 135*Delta + 4d + 2*h1 <= 243n
    w7 = (30, 12, 24, 3, 6, 12)
    mat7 = [[v * w for v in COVERS[nm]]
            for nm, w in zip(('3', '4dd', '5', '5dd', '6a', '6c'), w7,
                             strict=True)]
    tot7 = tuple(map(sum, zip(*mat7)))
    assert sum(w7) == 87 and tot7 == (108, 135, 135, 0, 0, -4, 0, 0, -2)

    # Stage-1 combination: 500t + 7h + 28h1 <= 1398n
    ws1 = (85, 34, 80, 12, 39)
    mats1 = [[v * w for v in COVERS[nm]]
             for nm, w in zip(('3', '4p', '5', '6a', '6c'), ws1, strict=True)]
    tots1 = tuple(map(sum, zip(*mats1)))
    assert (sum(ws1) == 250 and
            tots1 == (306, 393, 393, 0, 0, 0, F(-7, 2), F(-7, 2), -14))

    # Both seven-row dual certificates for 81/29
    for wts in (WEIGHTS + (0,), WEIGHTS_6C):
        rows = [[F(w, 29) * v for v in COVERS[nm]]
                for nm, w in zip(SEVEN, wts, strict=True)]
        tot = [sum(col) for col in zip(*rows)]
        slack = F(45, 29)
        assert sum(wts) == 29 and tot[0] + slack == F(81, 29)
        assert tot[1] == tot[2] == slack and all(v <= 0 for v in tot[3:])

    # Two parametrized conditional inequalities
    wp1 = (35, 14, 28, 3, 6, 15)
    tp1 = tuple(map(sum, zip(*[
        [v * w for v in COVERS[nm]]
        for nm, w in zip(('3', '4dd', '5', '5dd', '6a', '6c'), wp1,
                         strict=True)
    ])))
    assert sum(wp1) == 101 and tp1 == (126, 156, 156, 0, 0, 0, F(1, 2), 0, -4)
    wp2 = (5, 2, 3, 2, 1)
    tp2 = tuple(map(sum, zip(*[
        [v * w for v in COVERS[nm]]
        for nm, w in zip(('3', '4dd', '5dd', '6a', '6b'), wp2, strict=True)
    ])))
    assert sum(wp2) == 13 and tp2 == (18, 18, 18, 0, 0, -1, F(3, 2), 4, 1)

    # Rows (3) and (5) at Wang's equality point
    wpt = WANG + (0, 0, 0, 0)
    wang_row3 = F(dot(COVERS['3'], wpt), WANG[0])
    wang_row5 = F(dot(COVERS['5'], wpt), WANG[0])
    assert (wang_row3, wang_row5) == (F(165, 59), F(141, 59))
    em.emit('wang_row3', wang_row3, tex=frac_tex(wang_row3),
            note='Row (3) at Wang point = 165/59')
    em.emit('wang_row5', wang_row5, tex=frac_tex(wang_row5),
            note='Row (5) at Wang point = 141/59')

    # Ray evaluation values at n = 29
    n, a, m, b, c, d, hh, h0, h1 = RAY
    big_l = 3 * (a + m) - b
    h_next = 2 * c
    budget0 = a + 3 * m - b
    budget1 = budget0 + h_next
    const_cost = 3 * n + 2 * a
    assert (big_l, h_next, budget0, budget1, 3 * n, n - a,
            3 * m - b - 2 * hh, const_cost) == (69, 12, 57, 69, 87, 23, 39, 99)
    em.emit('ray_L', big_l, note='L = 3(a+m)-b at extremal ray')
    em.emit('ray_H1', h_next, note='H_{k+1} = 2 p_0 at extremal ray')
    em.emit('ray_budget0', budget0, note='Blue budget at K=0 for extremal ray')
    em.emit('ray_budget1', budget1, note='Blue budget at K>=1 for extremal ray')
    em.emit('ray_budget_cap', 3 * n, note='Blue budget cap 3n at n=29')
    em.emit('ray_hit_lhs', n - a, note='Hit-degree LHS n-a at extremal ray')
    em.emit('ray_hit_rhs', 3 * m - b - 2 * hh,
            note='Hit-degree RHS 3m-b-2h_hat at extremal ray')
    em.emit('ray_const_cost', const_cost,
            note='Constant-coloring cost 3n+2a = 99 > 81 at extremal ray')


def verify_lps_and_uniqueness(em: Emitter):
    def build_lp(names, zero=(), deeper_budget=True):
        rows = BASE_ROWS[:-1] + ((PLUS_ROW,) if deeper_budget else BASE_ROWS[-1:])
        a_mat = [list(coeffs) + [0] for coeffs, _ in rows]
        b_vec = [rhs for _, rhs in rows]
        for nm in names:
            const, *coeffs = COVERS[nm]
            a_mat.append([-x for x in coeffs] + [1])
            b_vec.append(const)
        for idx in zero:
            a_mat.append([1 if i == idx else 0 for i in range(9)])
            b_vec.append(0)
        return [0] * 8 + [1], a_mat, b_vec

    # Full 7-row LP optimum & primal uniqueness
    c_obj, a_mat, b_vec = build_lp(SEVEN, deeper_budget=True)
    opt, primal, _ = solve_lp_max(c_obj, a_mat, b_vec)
    assert opt == F(81, 29)
    exp_ray = [F(x, 29) for x in (6, 23, 18, 6, 0, 6, 0, 0, 81)]
    assert primal == exp_ray
    assert 1 - primal[0] <= 3 * primal[1] - primal[2] - 2 * primal[5]
    a_face = a_mat + [[0] * 8 + [-1]]
    b_face = b_vec + [-F(81, 29)]
    for i in range(9):
        hi_v, _, _ = solve_lp_max([1 if j == i else 0 for j in range(9)],
                                  a_face, b_face)
        lo_v, _, _ = solve_lp_max([-1 if j == i else 0 for j in range(9)],
                                  a_face, b_face)
        assert hi_v == exp_ray[i] and -lo_v == exp_ray[i]

    # Exact polynomial check of Theorem 7 five-slack identity:
    # 10*(sum(y) - (29/4)*y4) == 10*A + 31*B + 9*C + D + 4*H over all y in Q^6
    # where A = y3 - 5/2*y4, B = y6a + y6b - 3/2*y4,
    # C = y4 + y5 + 2*y5p - 3*y6a - 2*y6b, D = y5 + 2*y6a - 3*y6b, H = y6a - 2*y5p
    def slack_id_diff(y, b_coef=31):
        y3, y4, y5, y5p, y6a, y6b = y
        a_s = y3 - F(5, 2) * y4
        b_s = y6a + y6b - F(3, 2) * y4
        c_s = y4 + y5 + 2 * y5p - 3 * y6a - 2 * y6b
        d_s = y5 + 2 * y6a - 3 * y6b
        h_s = y6a - 2 * y5p
        lhs = 10 * (sum(y) - F(29, 4) * y4)
        rhs = 10 * a_s + b_coef * b_s + 9 * c_s + d_s + 4 * h_s
        return lhs - rhs

    for idx in range(6):
        basis_vec = tuple(F(1 if j == idx else 0) for j in range(6))
        assert slack_id_diff(basis_vec) == 0
    # Negative control: changing 31B -> 30B violates the identity at e_{6a}
    assert slack_id_diff((F(0), F(0), F(0), F(0), F(1), F(0)), b_coef=30) != 0

    # Signed six-row dual uniqueness over Q^6 (matching Theorem 7)
    d_mat = [
        [1, 1, 1, 1, 1, 1],
        [-1, -1, -1, -1, -1, -1],
        [-1, F(5, 2), 0, 0, 0, 0],
        [0, F(3, 2), 0, 0, -1, -1],
        [0, -1, -1, -2, 3, 2],
        [0, 0, -1, 0, -2, 3],
        [0, 0, 0, 2, -1, 0],
        [3, F(3, 2), 3, 3, 3, 3],
    ]
    d_rhs = [1, -1, 0, 0, 0, 0, 0, F(81, 29)]
    d_mat_signed = [row + [-v for v in row] for row in d_mat]
    exp_dual = [F(w, 29) for w in WEIGHTS]
    for i in range(6):
        c_hi = [1 if j == i else (-1 if j == i + 6 else 0) for j in range(12)]
        c_lo = [-v for v in c_hi]
        hi_d, _, _ = solve_lp_max(c_hi, d_mat_signed, d_rhs)
        lo_d, _, _ = solve_lp_max(c_lo, d_mat_signed, d_rhs)
        assert hi_d == exp_dual[i] and -lo_d == exp_dual[i]

    # 5-step ablation ladder on P+
    ablation_specs = (
        ('ablation_stage1', ('3', '4p', '5', '6a', '6c'), F(699, 250)),
        ('ablation_5_3', ('3', '4p', '5', '3h', '6a', '6c'), F(3687, 1319)),
        ('ablation_5_2', ('3', '4p', '5', '2h', '6a', '6c'), F(109, 39)),
        ('ablation_wang_depth',
         ('3', '4wang', '4depth', '5', '5dd', '6a', '6b', '6c'), F(4071, 1457)),
        ('ablation_six', SIX, F(81, 29)),
    )
    for key, names, exp in ablation_specs:
        val, _, _ = solve_lp_max(*build_lp(names, deeper_budget=True))
        assert val == exp
        em.emit(key, val, tex=frac_tex(val), note=f'Ablation LP optimum {key}')

    # 7 one-row deletions on P
    del_expected = (
        ('del_3', '3', F(3)),
        ('del_4dd', '4dd', F(3)),
        ('del_5', '5', F(37, 13)),
        ('del_5dd', '5dd', F(699, 250)),
        ('del_6a', '6a', F(45, 16)),
        ('del_6b', '6b', F(81, 29)),
        ('del_6c', '6c', F(81, 29)),
    )
    for key, row, exp in del_expected:
        val, _, _ = solve_lp_max(
            *build_lp([r for r in SEVEN if r != row], deeper_budget=False))
        assert val == exp
        em.emit(key, val, tex=frac_tex(val), note=f'One-row deletion {key}')

    # 8 conditional slices + multipliers + 3 neutral coordinates on P
    for key, zero, exp, mult in TABLE1_SPECS:
        val, _, _ = solve_lp_max(
            *build_lp(SEVEN, zero=zero, deeper_budget=False))
        assert val == exp
        rows = [[F(w, sum(mult)) * v for v in COVERS[nm]]
                for nm, w in zip(SEVEN, mult, strict=True)]
        const, *obj = [sum(col) for col in zip(*rows)]
        _, base, rhs = build_lp((), zero=zero, deeper_budget=False)
        top, _, _ = solve_lp_max(obj, [row[:8] for row in base], rhs)
        assert const + top == exp
        em.emit(key, val, tex=frac_tex(val), note=f'Table 1 slice {key}')

    on_p, _, _ = solve_lp_max(*build_lp(SEVEN, deeper_budget=False))
    alone = [
        solve_lp_max(*build_lp(SEVEN, zero=[i], deeper_budget=False))[0]
        for i in range(8)
    ]
    neutral = [COORD_NAMES[i] for i, v in enumerate(alone) if v == on_p]
    assert on_p == F(81, 29) and neutral == ['d', 'h_0', 'h_1']

    # Negative controls: reject duality gap and altered objective cap
    try:
        certify_lp_duality([1], [[1]], [1], [1], [2])
    except ValueError:
        pass
    else:
        raise AssertionError('Nonzero duality gap was not rejected')
    try:
        bad_rhs = list(d_rhs[:-1]) + [F(80, 29)]
        solve_lp_max([1] + [0] * 11, d_mat_signed, bad_rhs)
    except ValueError:
        pass
    else:
        raise AssertionError('Infeasible dual objective 80/29 was not rejected')


def verify_helper_and_strictness(em: Emitter):
    for k in range(3):
        third = 2 + 2 * k
        bits_all = list(product((0, 1), repeat=third + 2))
        hits = sum(b[0] == b[1] and any(x != b[0] for x in b[2:])
                   for b in bits_all)
        assert F(1, 2) - F(hits, len(bits_all)) == F(1, 8 * 4**k)
    degs = (0, 1, 0, 2)
    saving = sum(F(1, 8 * 4**k) for k in degs)
    secant = sum(F(1, 8) - F(3 * k, 32) for k in degs)
    assert (saving, secant) == (F(37, 128), F(7, 32)) and saving > secant > F(1, 8)
    em.emit('basin_saving', saving, tex=frac_tex(saving),
            note='4-book helper basin exact local saving 37/128')
    em.emit('basin_secant', secant, tex=frac_tex(secant),
            note='4-book helper basin secant lower bound 7/32')

    edges = list(combinations(range(3), 2))
    sizes = sorted(
        sum(bits[i] == bits[j] for i, j in edges)
        for bits in product((0, 1), repeat=3)
    )
    assert sizes == [1] * 6 + [3] * 2 and F(sum(sizes), len(sizes)) == F(3, 2)
    improved = [n for n in range(1, 30) if (81 * n - 1) // 29 < (81 * n) // 29]
    assert improved == [29] and (81 * 29 - 1) // 29 == 80


def verify_gadget_h14_3_1(em: Emitter):
    red, blue, pages = set(), set(), []

    def edge(u, v):
        return frozenset((u, v))

    def page(u, v, w):
        return frozenset((edge(u, v), edge(u, w), edge(v, w)))

    def book(u, v, tips):
        red.add(edge(u, v))
        for w in tips:
            blue.update((edge(u, w), edge(v, w)))
        pages.append([page(u, v, w) for w in tips])

    book('a', 'b', ['p', 'q', 'r'])
    for i in Q_INDEX:
        v = f'v{i}'
        book('q', v, [f'x{i}', f'y{i}'])
        blue.add(edge('a', v))
    book('q', 'r', ['s'])
    for i in P_INDEX:
        v = f'v{i}'
        book('p', v, [f'x{i}'])
        blue.add(edge('a', v))

    verts = sorted(set().union(*(red | blue)))
    assert len(verts) == 32 and len(red) == 14 and len(blue) == 48
    assert len(red | blue) == 62
    tris = [page(*vs) for vs in combinations(verts, 3) if page(*vs) <= red | blue]
    assert len(tris) == 32 and all(len(t & red) == 1 for t in tris)

    def max_packing(fam):
        if not fam:
            return 0
        head, *rest = fam
        free = [t for t in rest if not t & head]
        return max(1 + max_packing(free), max_packing(rest))

    assert all(t & red for t in tris)
    packings = [[p[0] for p in pages], [p[1] for p in pages[:3]]]
    counts, priv = [], []
    cur = list(tris)
    for pk in packings:
        assert all(t in cur for t in pk)
        assert len(set().union(*pk)) == 3 * len(pk)
        used = red & set().union(*cur)
        assert len(pk) == len(used) or len(pk) == max_packing(cur)
        counts.append(len(pk))
        priv.append(sum(sum(bool((t & red) & s) for s in cur) == 1 for t in pk))
        rem = set().union(*pk) & blue
        cur = [t for t in cur if not (t & rem)]
    assert max_packing(cur) == len(cur)
    counts.append(len(cur))
    priv.append(len(cur))
    nu, tau = counts[0], len(red)
    assert nu == tau == 14 and counts == [14, 3, 1] and priv == [0, 0, 1]
    formulas = tuple(dot(row, counts + priv) for row in FORMULAS)
    assert formulas == (36, 36, 36)

    em.emit('gadget_verts', len(verts), note='Vertices of H_{14,3,1}')
    em.emit('gadget_edges', len(red | blue), note='Edges of H_{14,3,1}')
    em.emit('gadget_red', len(red), note='Red edges of H_{14,3,1}')
    em.emit('gadget_blue', len(blue), note='Blue edges of H_{14,3,1}')
    em.emit('gadget_tris', len(tris), note='Triangles of H_{14,3,1}')
    em.emit('gadget_formula', formulas[0],
            note='Common value 36 of the three cover formulas on H_{14,3,1}')
    em.emit('gadget_nu', nu, note='nu = tau = 14 on H_{14,3,1}')


def _gen_set_partitions(n):
    cur = [0] * n

    def rec(idx, nxt):
        if idx == n:
            yield tuple(cur)
            return
        for c in range(nxt):
            cur[idx] = c
            yield from rec(idx + 1, nxt)
        cur[idx] = nxt
        yield from rec(idx + 1, nxt + 1)

    yield from rec(0, 0)


def verify_two_book_partitions(em: Emitter):
    def norm_e(u, v):
        return (u, v) if u < v else (v, u)

    b10_tot = np_val = np_surv = 0
    for part in _gen_set_partitions(10):
        b10_tot += 1
        ui, vi, wi, xi, zi, uk, vk, wk, xk, zk = part
        if len({ui, vi, wi, xi, zi}) < 5 or len({uk, vk, wk, xk, zk}) < 5:
            continue
        ei, ek = norm_e(ui, vi), norm_e(uk, vk)
        if ei == ek:
            continue
        bti = {norm_e(ui, wi), norm_e(vi, wi)}
        btk = {norm_e(uk, wk), norm_e(vk, wk)}
        bqi = {norm_e(ui, xi), norm_e(vi, xi)}
        bqk = {norm_e(uk, xk), norm_e(vk, xk)}
        bzi = {norm_e(ui, zi), norm_e(vi, zi)}
        bzk = {norm_e(uk, zk), norm_e(vk, zk)}
        base8 = bti | btk | bqi | bqk
        if len(base8) < 8 or (bzi & (bti | btk)) or (bzk & (bti | btk)):
            continue
        if ei in (base8 | bzi | bzk) or ek in (base8 | bzi | bzk):
            continue
        fi = norm_e(wi, xi)
        if fi not in btk:
            continue
        np_val += 1
        uu = {norm_e(ui, wi), norm_e(ui, xi), fi}
        uv = {norm_e(vi, wi), norm_e(vi, xi), fi}
        zi_t, qk_t, zk_t = {ei} | bzi, {ek} | bqk, {ek} | bzk
        if not any(
            not (ut & zi_t) and not (ut & pt) and not (zi_t & pt)
            for ut in (uu, uv) for pt in (qk_t, zk_t)
        ):
            np_surv += 1

    b9_tot = bo_val = bo_surv = 0
    for part in _gen_set_partitions(9):
        b9_tot += 1
        ui, vi, wi, xi, zi, uk, vk, wk, xk = part
        if len({ui, vi, wi, xi, zi}) < 5 or len({uk, vk, wk, xk}) < 4:
            continue
        ei, ek, fk = norm_e(ui, vi), norm_e(uk, vk), norm_e(wk, xk)
        if len({ei, ek, fk}) < 3:
            continue
        bti = {norm_e(ui, wi), norm_e(vi, wi)}
        btk = {norm_e(uk, wk), norm_e(vk, wk)}
        bqi = {norm_e(ui, xi), norm_e(vi, xi)}
        bqk = {norm_e(uk, xk), norm_e(vk, xk)}
        bzi = {norm_e(ui, zi), norm_e(vi, zi)}
        base8 = bti | btk | bqi | bqk
        if len(base8) < 8 or (bzi & (bti | btk)):
            continue
        if {ei, ek, fk} & (base8 | bzi):
            continue
        fi = norm_e(wi, xi)
        if fi not in btk:
            continue
        bo_val += 1
        uu = {norm_e(ui, wi), norm_e(ui, xi), fi}
        uv = {norm_e(vi, wi), norm_e(vi, xi), fi}
        zi_t, qk_t = {ei} | bzi, {ek} | bqk
        cku = {fk, norm_e(uk, wk), norm_e(uk, xk)}
        ckv = {fk, norm_e(vk, wk), norm_e(vk, xk)}
        if not any(
            not (ut & zi_t) and not (ut & pt) and not (zi_t & pt)
            for ut in (uu, uv) for pt in (qk_t, cku, ckv)
        ):
            bo_surv += 1

    assert (b10_tot, np_val, np_surv) == (115975, 28, 0)
    assert (b9_tot, bo_val, bo_surv) == (21147, 12, 0)
    em.emit('bell_10', b10_tot,
            note='Set partitions of 10 names (Bell_10)')
    em.emit('bell_10_adm', np_val, note='Admissible Case 1 partitions')
    em.emit('bell_9', b9_tot,
            note='Set partitions of 9 names (Bell_9)')
    em.emit('bell_9_adm', bo_val, note='Admissible Case 2 partitions')


def verify_stage1_point(em: Emitter):
    n, t, a, m, b = STAGE1_POINT
    p = STAGE1_P + (0,) * 4
    u = STAGE1_U + (0,) * 4
    assert min(STAGE1_POINT + p + u) >= 0
    assert a + m <= n and b <= m and p[0] <= b
    assert t <= 3 * n - a
    assert t <= F(3, 2) * n + F(5, 2) * a + F(3, 2) * b - p[0] + F(1, 4) * u[0]
    assert t <= 3 * a + 3 * m - p[0] - p[1]
    for r in range(4):
        base = 3 * a + 3 * m - b + sum(2 * p[j] for j in range(r))
        assert p[r + 1] + u[r] <= p[r]
        assert t <= base + 3 * p[r] - u[r]
        assert t <= base + F(8, 3) * p[r] - F(2, 3) * u[r]
        assert t <= base + 3 * p[r] - 2 * p[r + 1] + u[r + 1] - u[r]
        assert t <= base + 3 * p[r] - p[r + 1] - p[r + 2] - u[r]
    assert F(t, n) == F(699, 250)
    em.emit('stage1_a', a, note='input_param:Stage-1 witness coordinate a')
    em.emit('stage1_m', m, note='input_param:Stage-1 witness coordinate m')
    em.emit('stage1_b', b, note='input_param:Stage-1 witness coordinate b')
    em.emit('stage1_p0', p[0], note='input_param:Stage-1 witness p_0')


def main():
    em = Emitter()
    verify_k4_and_k5(em)
    verify_historical_and_combinations(em)
    verify_lps_and_uniqueness(em)
    verify_helper_and_strictness(em)
    verify_gadget_h14_3_1(em)
    verify_two_book_partitions(em)
    verify_stage1_point(em)
    em.save()
    print('ALL CHECKS PASSED.')


if __name__ == '__main__':
    main()
