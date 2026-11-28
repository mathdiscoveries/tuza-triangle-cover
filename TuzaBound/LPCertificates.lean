/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.ExtremalAndDuality

/-!
# Proposition 11(ii): Exact Rational LP Ablation Ladder, One-Row Deletions, Conditional Slices, Face-Width Uniqueness, and Wang's Point

Pure-kernel Lean 4 formalization of every exact rational LP certificate checked in
`recompute.py` (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Five-Step Ablation Ladder**:
   - Stage-1 `(3, 4', 5, 6a, 6c)` -> exact optimum `699 / 250`
   - Adding naive `+3h` row -> exact optimum `3687 / 1319`
   - Adding `+2h` row -> exact optimum `109 / 39`
   - Wang `+3/8` + depth-1 `4depth` + `(5'')` -> exact optimum `4071 / 1457`
   - Full six-row `(3, 4'', 5, 5'', 6a, 6b)` -> exact optimum `81 / 29`
2. **All Seven One-Row Deletions** from the seven-row system `(3, 4'', 5, 5'', 6a, 6b, 6c)`:
   `3, 3, 37/13, 699/250, 45/16, 81/29, 81/29`.
3. **All Eight Conditional Slices + Three Neutral Coordinates**:
   `h_hat = 0` (`282/101`), `d = h_hat = 0` (`39/14`), `h = 0` (`36/13`),
   `d = h = 0` (`11/4`), `c = 0` (`27/10`), `a = 0` (`51/19`),
   `a = h = 0` (`21/8`), `b = 0` (`18/7`), and `d = 0`, `h0 = 0`, `h1 = 0` (`81/29`).
4. **Face-Width Uniqueness** on the optimal primal face of the finite 7-row LP
   (`a, m, b, c, d, h_hat, h0, h1, t = (6, 23, 18, 6, 0, 6, 0, 0, 81)/29`) and on the
   optimal 6-row dual face (`y = (10, 4, 8, 1, 2, 4)/29`, with exact slack identity).
5. **Wang's Point & Historical Gaps**:
   At `(n, a, m, b, c, d, h_hat, h0, h1) = (59, 12, 39, 39, 12, 0, 0, 0, 0)`,
   row `(3)` evaluates to `165` while unrelaxed row `(5)` evaluates to `141`;
   and `165/59 - 699/250 = 9/14750`, `699/250 - 81/29 = 21/7250`, `165/59 - 81/29 = 6/1711`.
-/

@[expose] public section

namespace TuzaBound

namespace LPCertificates

/-- Base normalized (`n = 1`) linear-programming domain from `recompute.py`:
nonnegative variables `(a, m, b, c, d, hh, h0, h1, t)` obeying packing, disjointness,
and blue-edge budget constraints (with optional `+ 2*d` deeper budget). -/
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

/-- Normalized (`n = 1`) cover inequalities matching `COVERS` in `recompute.py`. -/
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

/-- Full seven-row finite LP `(3, 4'', 5, 5'', 6a, 6b, 6c)`. -/
def SevenRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℚ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t ∧
  Row6c a m b c d hh h0 h1 t

/-- Full six-row finite LP `(3, 4'', 5, 5'', 6a, 6b)`. -/
def SixRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℚ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t

/-! ### 1. Five-Step Ablation Ladder -/

/-- Ablation step 1: `(3, 4', 5, 6a, 6c)` has exact optimum `699 / 250`. -/
theorem ablation_699_250 :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
      Row6c a m b c d hh h0 h1 t → t ≤ 699 / 250) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
      Row6c a m b c d hh h0 h1 t ∧ t = 699 / 250) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 h6a h6c => ?_,
    51/250, 199/250, 159/250, 21/125, 9/250, 0, 0, 0, 699/250, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_hh; have := hB.nonneg_h0; have := hB.nonneg_h1
    unfold Row3 Row4p Row5 Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4p; norm_num, by unfold Row5; norm_num,
      by unfold Row6a; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Ablation step 2: `(3, 4', 5, 3h, 6a, 6c)` has exact optimum `3687 / 1319`. -/
theorem ablation_3687_1319 :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row3h a m b c d hh h0 h1 t →
      Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3687 / 1319) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row3h a m b c d hh h0 h1 t ∧
      Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3687 / 1319) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 h3h h6a h6c => ?_,
    270/1319, 1049/1319, 834/1319, 234/1319, 36/1319, 66/1319, 0, 0, 3687/1319, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4p Row5 Row3h Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4p; norm_num, by unfold Row5; norm_num,
      by unfold Row3h; norm_num, by unfold Row6a; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Ablation step 3: `(3, 4', 5, 2h, 6a, 6c)` has exact optimum `109 / 39`. -/
theorem ablation_109_39 :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4p a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row2h a m b c d hh h0 h1 t →
      Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 109 / 39) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase true a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4p a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row2h a m b c d hh h0 h1 t ∧
      Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 109 / 39) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 h2h h6a h6c => ?_,
    8/39, 31/39, 172/273, 50/273, 2/91, 22/273, 0, 0, 109/39, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4p Row5 Row2h Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4p; norm_num, by unfold Row5; norm_num,
      by unfold Row2h; norm_num, by unfold Row6a; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Ablation step 4: `(3, 4wang, 4depth, 5, 5'', 6a, 6b, 6c)` has exact optimum `4071 / 1457`. -/
theorem ablation_4071_1457 :
    (∀ a m b c d hh h0 h1 t,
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
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 4071 / 1457) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4w h4d h5 h5dd h6a _h6b h6c => ?_,
    300/1457, 1157/1457, 912/1457, 6/31, 18/1457, 132/1457, 66/1457, 0, 4071/1457, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4wang Row4depth Row5 Row5dd Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4wang; norm_num, by unfold Row4depth; norm_num,
      by unfold Row5; norm_num, by unfold Row5dd; norm_num, by unfold Row6a; norm_num,
      by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Ablation step 5: full six-row LP `(3, 4'', 5, 5'', 6a, 6b)` has exact optimum `81 / 29`. -/
theorem ablation_81_29 :
    (∀ a m b c d hh h0 h1 t, SixRowLP true a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
    (∃ a m b c d hh h0 h1 t, SixRowLP true a m b c d hh h0 h1 t ∧ t = 81 / 29) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, h5, h5dd, h6a, h6b⟩ => ?_,
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0, 81/29, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row5dd Row6a Row6b at *
    linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num⟩, rfl⟩

/-! ### 2. All Seven One-Row Deletions (`deeperBudget = false`) -/

/-- Deleting row `(3)` raises the optimum to `3`. -/
theorem del_row3_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row4dd a m b c d hh h0 h1 t → Row5 a m b c d hh h0 h1 t →
      Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
      Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row4dd a m b c d hh h0 h1 t ∧ Row5 a m b c d hh h0 h1 t ∧
      Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3) := by
  refine ⟨fun a m b c d hh h0 h1 t hB _ h5 _ _ _ _ => ?_,
    1, 0, 0, 0, 0, 0, 0, 0, 3, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_c; have := hB.nonneg_d
    unfold Row5 at h5; linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row4dd; norm_num, by unfold Row5; norm_num, by unfold Row5dd; norm_num,
      by unfold Row6a; norm_num, by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(4'')` raises the optimum to `3`. -/
theorem del_row4dd_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row5 a m b c d hh h0 h1 t →
      Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
      Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 3) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row5 a m b c d hh h0 h1 t ∧
      Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 3) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 _ _ _ _ _ => ?_,
    0, 1, 0, 0, 0, 0, 0, 0, 3, ?_⟩
  · have := hB.nonneg_a; unfold Row3 at h3; linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row5; norm_num, by unfold Row5dd; norm_num,
      by unfold Row6a; norm_num, by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(5)` raises the optimum to `37 / 13`. -/
theorem del_row5_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
      Row5dd a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
      Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 37 / 13) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
      Row5dd a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 37 / 13) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5dd h6a h6b _ => ?_,
    2/13, 11/13, 11/13, 9/26, 0, 2/13, 5/26, 0, 37/13, ?_⟩
  · have := hB.pack_am; have := hB.pack_bm; have := hB.pack_dhh; have := hB.nonneg_d
    unfold Row3 Row4dd Row5dd Row6a Row6b at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5dd; norm_num,
      by unfold Row6a; norm_num, by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(5'')` raises the optimum to `699 / 250`. -/
theorem del_row5dd_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row6a a m b c d hh h0 h1 t →
      Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 699 / 250) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row6a a m b c d hh h0 h1 t ∧
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 699 / 250) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 h6a _ h6c => ?_,
    51/250, 199/250, 159/250, 21/125, 9/250, 0, 0, 0, 699/250, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_hh; have := hB.nonneg_h0; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row6a; norm_num, by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(6a)` raises the optimum to `45 / 16`. -/
theorem del_row6a_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row5dd a m b c d hh h0 h1 t →
      Row6b a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 45 / 16) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row5dd a m b c d hh h0 h1 t ∧
      Row6b a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 45 / 16) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 _ _ h6c => ?_,
    3/16, 13/16, 5/8, 3/32, 3/32, 0, 0, 0, 45/16, ?_⟩
  · have := hB.pack_am; have := hB.pack_dhh
    have := hB.nonneg_hh; have := hB.nonneg_h0; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6b; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(6b)` keeps the optimum at `81 / 29` (using `(6c)`). -/
theorem del_row6b_opt :
    (∀ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t →
      Row3 a m b c d hh h0 h1 t → Row4dd a m b c d hh h0 h1 t →
      Row5 a m b c d hh h0 h1 t → Row5dd a m b c d hh h0 h1 t →
      Row6a a m b c d hh h0 h1 t → Row6c a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
    (∃ a m b c d hh h0 h1 t,
      FiniteLPBase false a m b c d hh h0 h1 t ∧
      Row3 a m b c d hh h0 h1 t ∧ Row4dd a m b c d hh h0 h1 t ∧
      Row5 a m b c d hh h0 h1 t ∧ Row5dd a m b c d hh h0 h1 t ∧
      Row6a a m b c d hh h0 h1 t ∧ Row6c a m b c d hh h0 h1 t ∧ t = 81 / 29) := by
  refine ⟨fun a m b c d hh h0 h1 t hB h3 h4 h5 h5dd h6a h6c => ?_,
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0, 81/29, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_d; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row5dd Row6a Row6c at *
    linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6c; norm_num, rfl⟩

/-- Deleting row `(6c)` keeps the optimum at `81 / 29` (using `(6b)`). -/
theorem del_row6c_opt :
    (∀ a m b c d hh h0 h1 t, SixRowLP false a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
    (∃ a m b c d hh h0 h1 t, SixRowLP false a m b c d hh h0 h1 t ∧ t = 81 / 29) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, h5, h5dd, h6a, h6b⟩ => ?_,
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0, 81/29, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row5dd Row6a Row6b at *
    linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num⟩, rfl⟩

/-! ### 3. All Eight Conditional Slices + Three Neutral Coordinates -/

private theorem ray_sevenRow (db : Bool) :
    SevenRowLP db (6/29) (23/29) (18/29) (6/29) 0 (6/29) 0 0 (81/29) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by cases db <;> norm_num⟩,
    by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
    by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
    by unfold Row6c; norm_num⟩

theorem slice_hh_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → hh = 0 → t ≤ 282 / 101) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ hh = 0 ∧ t = 282 / 101) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, h5, h5dd, h6a, _, h6c⟩ hhh => ?_,
    21/101, 80/101, 129/202, 75/404, 9/404, 0, 33/404, 0, 282/101, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row5dd Row6a Row6c at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl⟩

theorem slice_d_hh_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → d = 0 → hh = 0 → t ≤ 39 / 14) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ d = 0 ∧ hh = 0 ∧ t = 39 / 14) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, h5, _, _, h6b, _⟩ hd hhh => ?_,
    3/14, 11/14, 9/14, 3/14, 0, 0, 3/14, 0, 39/14, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5 Row6b at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl, rfl⟩

theorem slice_h_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → hh = 0 → h0 = 0 → t ≤ 36 / 13) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ hh = 0 ∧ h0 = 0 ∧ t = 36 / 13) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, _, h5dd, h6a, h6b, _⟩ hhh hh0 => ?_,
    3/13, 10/13, 7/13, 3/26, 1/26, 0, 0, 1/26, 36/13, ?_⟩
  · have := hB.pack_am; have := hB.pack_h1d
    unfold Row3 Row4dd Row5dd Row6a Row6b at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl, rfl⟩

theorem slice_d_h_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → d = 0 → hh = 0 → h0 = 0 → t ≤ 11 / 4) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ d = 0 ∧ hh = 0 ∧ h0 = 0 ∧ t = 11 / 4) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, _, h5dd, _, h6b, _⟩ hd hhh hh0 => ?_,
    1/4, 3/4, 1/2, 1/8, 0, 0, 0, 0, 11/4, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row3 Row4dd Row5dd Row6b at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl, rfl, rfl⟩

theorem slice_c_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → c = 0 → t ≤ 27 / 10) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ c = 0 ∧ t = 27 / 10) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, _, _, h6a, _, _⟩ hc => ?_,
    3/10, 7/10, 3/10, 0, 0, 0, 0, 0, 27/10, ?_⟩
  · have := hB.pack_am; have := hB.pack_dhh; have := hB.pack_h1d
    have := hB.nonneg_d; have := hB.nonneg_hh; have := hB.nonneg_h0; have := hB.nonneg_h1
    unfold Row3 Row4dd Row6a at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl⟩

theorem slice_a_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → a = 0 → t ≤ 51 / 19) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ a = 0 ∧ t = 51 / 19) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, _, h4, h5, h5dd, h6a, h6b, _⟩ ha => ?_,
    0, 1, 18/19, 6/19, 0, 6/19, 0, 0, 51/19, ?_⟩
  · have := hB.pack_am; have := hB.nonneg_h1
    unfold Row4dd Row5 Row5dd Row6a Row6b at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl⟩

theorem slice_a_h_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → a = 0 → hh = 0 → h0 = 0 → t ≤ 21 / 8) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ a = 0 ∧ hh = 0 ∧ h0 = 0 ∧ t = 21 / 8) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, _, h4, _, h5dd, h6a, h6b, _⟩ ha hhh hh0 => ?_,
    0, 1, 7/8, 3/16, 1/16, 0, 0, 1/16, 21/8, ?_⟩
  · have := hB.pack_am; have := hB.pack_h1d
    unfold Row4dd Row5dd Row6a Row6b at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl, rfl, rfl⟩

theorem slice_b_zero :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → b = 0 → t ≤ 18 / 7) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧ b = 0 ∧ t = 18 / 7) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, _, _, _, _, _⟩ hb => ?_,
    3/7, 3/7, 0, 0, 0, 0, 0, 0, 18/7, ?_⟩
  · have := hB.pack_cb; have := hB.pack_dhh; have := hB.nonneg_c
    have := hB.nonneg_d; have := hB.nonneg_hh; have := hB.nonneg_h0
    unfold Row3 Row4dd at *; linarith
  · refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
      by unfold Row3; norm_num, by unfold Row4dd; norm_num, by unfold Row5; norm_num,
      by unfold Row5dd; norm_num, by unfold Row6a; norm_num, by unfold Row6b; norm_num,
      by unfold Row6c; norm_num⟩, rfl, rfl⟩

/-- The three neutral zero-coordinate slices `d = 0`, `h0 = 0`, and `h1 = 0` each retain
optimum `81 / 29` because the unique extremal ray already satisfies `d = h0 = h1 = 0`. -/
theorem neutral_slices_81_29 :
    (∀ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t → t ≤ 81 / 29) ∧
    (∃ a m b c d hh h0 h1 t, SevenRowLP false a m b c d hh h0 h1 t ∧
      d = 0 ∧ h0 = 0 ∧ h1 = 0 ∧ t = 81 / 29) := by
  refine ⟨fun a m b c d hh h0 h1 t ⟨hB, h3, h4, h5, h5dd, h6a, h6b, _⟩ => ?_,
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0, 81/29, ray_sevenRow false, rfl, rfl, rfl, rfl⟩
  have := hB.pack_am; have := hB.nonneg_h1
  unfold Row3 Row4dd Row5 Row5dd Row6a Row6b at *
  linarith

/-! ### 4. Face-Width Uniqueness (Primal & Dual) and Exact Slack Identity -/

/-- Exact face-width uniqueness on the finite 7-row LP: any feasible point with `t ≥ 81/29`
is forced to the unique optimal vertex `(6, 23, 18, 6, 0, 6, 0, 0, 81) / 29` (every coordinate
has width `0` on the optimal face) and satisfies the hit-degree inequality `1 - a ≤ 3m - b - 2*hh`. -/
theorem finite_primal_face_unique {a m b c d hh h0 h1 t : ℚ}
    (h : SevenRowLP true a m b c d hh h0 h1 t) (ht : 81 / 29 ≤ t) :
    a = 6 / 29 ∧ m = 23 / 29 ∧ b = 18 / 29 ∧ c = 6 / 29 ∧
    d = 0 ∧ hh = 6 / 29 ∧ h0 = 0 ∧ h1 = 0 ∧ t = 81 / 29 ∧
    1 - a ≤ 3 * m - b - 2 * hh := by
  obtain ⟨hB, h3, h4, h5, h5dd, h6a, h6b, h6c⟩ := h
  have := hB.pack_am; have := hB.nonneg_d; have := hB.nonneg_h1
  unfold Row3 Row4dd Row5 Row5dd Row6a Row6b Row6c at *
  have ht_eq : t = 81 / 29 := by linarith
  have ham : a + m = 1 := by linarith
  have hd : d = 0 := by linarith
  have hh1 : h1 = 0 := by linarith
  have ha : a = 6 / 29 := by linarith
  have hm : m = 23 / 29 := by linarith
  have hc : c = 6 / 29 := by linarith
  have hb : b = 18 / 29 := by linarith
  have hhh : hh = 6 / 29 := by linarith
  have hh0 : h0 = 0 := by linarith
  refine ⟨ha, hm, hb, hc, hd, hhh, hh0, hh1, ht_eq, ?_⟩
  linarith

/-- Exact algebraic dual-uniqueness identity from Section 4 of the companion paper:
`10 * (1 - (29 / 4) * y4) = 10*A + 31*B + 9*C + D + 4*H` (when `∑ y = 1`). -/
theorem dual_uniqueness_slack_identity {y3 y4 y5 y5p y6a y6b : ℚ}
    (hsum : y3 + y4 + y5 + y5p + y6a + y6b = 1) :
    10 * (1 - (29 / 4 : ℚ) * y4) =
      10 * (y3 - (5 / 2 : ℚ) * y4) +
      31 * (y6a + y6b - (3 / 2 : ℚ) * y4) +
      9 * (y4 + y5 + 2 * y5p - 3 * y6a - 2 * y6b) +
      (y5 + 2 * y6a - 3 * y6b) +
      4 * (y6a - 2 * y5p) := by
  linarith

/-! ### 5. Wang's Point `(12, 39, 39, 12, 0, 0) / 59` and Exact Historical Gaps -/

/-- At Wang's normalized point `(n, a, m, b, c, d) = (59, 12, 39, 39, 12, 0)`,
row `(3)` evaluates to `165` whereas unrelaxed row `(5)` evaluates to `141`,
and the historical bound gaps satisfy the three exact rational identities. -/
theorem wang_point_and_gaps :
    (3 * (59 : ℚ) - 12 = 165) ∧
    (3 * (12 : ℚ) + 3 * 39 - 12 - 0 = 141) ∧
    ((165 / 59 : ℚ) - 699 / 250 = 9 / 14750) ∧
    ((699 / 250 : ℚ) - 81 / 29 = 21 / 7250) ∧
    ((165 / 59 : ℚ) - 81 / 29 = 6 / 1711) := by
  norm_num

end LPCertificates

end TuzaBound
