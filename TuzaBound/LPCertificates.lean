/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic
public import TuzaBound.ExtremalAndDuality

/-!
# Proposition 11(ii): Real LP Ablations, One-Row Deletions, Conditional Slices, Primal Uniqueness, Rational Dual Slack Identity, and Wang's Point

Pure-kernel Lean 4 formalization of the exact rational certificates for the real LPs of Proposition 11(ii)
(zero `sorry`, zero `native_decide`, standard axioms only):

For Proposition 11(ii)'s finite LP variables `(a, m, b, c, d, hh, h0, h1)`, objective value `t`,
and ablation/deletion/slice certificate multipliers, the quantified domain is `ℝ` (with rational
row coefficients, optima, attaining points, and concrete multipliers). By contrast, the compared
six-row dual uniqueness theorem (`dual_certificate_81_29_unique` in `Challenge.lean` /
`ExtremalAndDuality.lean`) and its exact slack identity (`dual_uniqueness_slack_identity`)
quantify over rational multipliers `ℚ`.

1. **Five-Step Ablation Ladder**:
   - Stage-1 `(3, 4', 5, 6a, 6c)` -> exact optimum `699 / 250`
   - Adding naive `+3h` row -> exact optimum `3687 / 1319`
   - Adding `+2h` row -> exact optimum `109 / 39`
   - Companion paper's root-only `(4w)` variant (`Row4wang`, adding `(3/8) * hh` on helper roots
     only rather than Wang's total private-spine count) + depth-1 `(4d)` (`Row4depth`) + `(5'')`
     -> exact optimum `4071 / 1457`
   - Full six-row `(3, 4'', 5, 5'', 6a, 6b)` -> exact optimum `81 / 29`
2. **All Seven One-Row Deletions** from the seven-row system `(3, 4'', 5, 5'', 6a, 6b, 6c)`:
   `3, 3, 37/13, 699/250, 45/16, 81/29, 81/29`.
3. **All Eight Conditional Slices + Three Neutral Coordinates**:
   `h_hat = 0` (`282/101`), `d = h_hat = 0` (`39/14`), `h = 0` (`36/13`),
   `d = h = 0` (`11/4`), `c = 0` (`27/10`), `a = 0` (`51/19`),
   `a = h = 0` (`21/8`), `b = 0` (`18/7`), and `d = 0`, `h0 = 0`, `h1 = 0` (`81/29`).
4. **Face-Width Uniqueness** on the optimal primal face of the finite 7-row LP over `ℝ`
   (`a, m, b, c, d, h_hat, h0, h1, t = (6, 23, 18, 6, 0, 6, 0, 0, 81)/29`) and on the
   optimal 6-row dual face over `ℚ` (`y = (10, 4, 8, 1, 2, 4)/29`, with exact rational
   slack identity `dual_uniqueness_slack_identity`).
5. **Wang's Point & Historical Gaps**:
   At `(n, a, m, b, c, d, h_hat, h0, h1) = (59, 12, 39, 39, 12, 0, 0, 0, 0)`,
   row `(3)` evaluates to `165` while unrelaxed row `(5)` evaluates to `141`;
   and `165/59 - 699/250 = 9/14750`, `699/250 - 81/29 = 21/7250`, `165/59 - 81/29 = 6/1711`.
-/

@[expose] public section

namespace TuzaBound

namespace LPCertificates

/-- Base normalized (`n = 1`) linear-programming domain for Proposition 11(ii):
nonnegative real variables `(a, m, b, c, d, hh, h0, h1, t)` obeying packing, disjointness,
and blue-edge budget constraints (with optional `+ 2*d` deeper budget). -/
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

/-- Normalized (`n = 1`) cover inequalities for Proposition 11(ii). -/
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

/-- Full seven-row finite LP `(3, 4'', 5, 5'', 6a, 6b, 6c)`. -/
def SevenRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℝ) : Prop :=
  FiniteLPBase deeperBudget a m b c d hh h0 h1 t ∧
  Row3 a m b c d hh h0 h1 t ∧
  Row4dd a m b c d hh h0 h1 t ∧
  Row5 a m b c d hh h0 h1 t ∧
  Row5dd a m b c d hh h0 h1 t ∧
  Row6a a m b c d hh h0 h1 t ∧
  Row6b a m b c d hh h0 h1 t ∧
  Row6c a m b c d hh h0 h1 t

/-- Full six-row finite LP `(3, 4'', 5, 5'', 6a, 6b)`. -/
def SixRowLP (deeperBudget : Bool) (a m b c d hh h0 h1 t : ℝ) : Prop :=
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

/-- Ablation step 4: `(3, 4w, 4d, 5, 5'', 6a, 6b, 6c)` (where `Row4wang` encodes the companion
paper's root-only `(4w)` variant with `+(3/8)*hh`, rather than Wang's total private-spine count)
has exact optimum `4071 / 1457`. -/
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

/-- The point `(6, 23, 18, 6, 0, 6, 0, 0)/29` with `t = 81/29` is feasible for the seven rows, on
both domains. -/
theorem ray_sevenRow (db : Bool) :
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
theorem finite_primal_face_unique {a m b c d hh h0 h1 t : ℝ}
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

/-- Exact algebraic dual-uniqueness identity over `ℚ` from Section 4 of the companion paper:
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

/-- At Wang's point scaled to `n = 59`, with `(n, a, m, b, c, d) = (59, 12, 39, 39, 12, 0)`,
row `(3)` evaluates to `165` whereas unrelaxed row `(5)` evaluates to `141`,
and the historical bound gaps satisfy the three exact rational identities. -/
theorem wang_point_and_gaps :
    (3 * (59 : ℚ) - 12 = 165) ∧
    (3 * (12 : ℚ) + 3 * 39 - 12 - 0 = 141) ∧
    ((165 / 59 : ℚ) - 699 / 250 = 9 / 14750) ∧
    ((699 / 250 : ℚ) - 81 / 29 = 21 / 7250) ∧
    ((165 / 59 : ℚ) - 81 / 29 = 6 / 1711) := by
  norm_num

/-- **Rows (3) and (5) at Wang's normalized point** `(a, m, b, c) = (12, 39, 39, 12)/59` with
`d = hh = h0 = h1 = 0`: the point lies in both domains, the right side of row (3) there is
`165/59` and the right side of row (5) is `141/59`. -/
theorem wang_point_rows :
    (∀ db, FiniteLPBase db (12/59) (39/59) (39/59) (12/59) 0 0 0 0 (141/59)) ∧
    (∀ t : ℝ, Row3 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ t ≤ 165 / 59) ∧
    (∀ t : ℝ, Row5 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ t ≤ 141 / 59) := by
  refine ⟨fun db => ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by cases db <;> norm_num⟩, fun t => ?_, fun t => ?_⟩
  · unfold Row3
    constructor <;> intro h <;> linarith
  · unfold Row5
    constructor <;> intro h <;> linarith

/-- At the scale `n = 59` the two row bounds of `wang_point_rows` are `165` and `141`. -/
theorem wang_point_rows_scaled :
    (∀ t : ℝ, Row3 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ 59 * t ≤ 165) ∧
    (∀ t : ℝ, Row5 (12/59) (39/59) (39/59) (12/59) 0 0 0 0 t ↔ 59 * t ≤ 141) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [wang_point_rows.2.1 t]
    constructor <;> intro h <;> linarith
  · rw [wang_point_rows.2.2 t]
    constructor <;> intro h <;> linarith

/-! ### 6. Proposition 11(ii), assembled -/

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

/-- `Feasible` for the six rows is `SixRowLP`. -/
theorem feasible_sixRows_iff {db : Bool} {a m b c d hh h0 h1 t : ℝ} :
    Feasible db sixRows a m b c d hh h0 h1 t ↔ SixRowLP db a m b c d hh h0 h1 t := by
  constructor
  · rintro ⟨hB, hR⟩
    exact ⟨hB, hR Row3 (List.Mem.head _),
      hR Row4dd (List.Mem.tail _ (List.Mem.head _)),
      hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
      hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
      hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
      hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
  · rintro ⟨hB, r0, r1, r2, r3, r4, r5⟩
    exact ⟨hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- `Feasible` for the seven rows is `SevenRowLP`. -/
theorem feasible_sevenRows_iff {db : Bool} {a m b c d hh h0 h1 t : ℝ} :
    Feasible db sevenRows a m b c d hh h0 h1 t ↔ SevenRowLP db a m b c d hh h0 h1 t := by
  constructor
  · rintro ⟨hB, hR⟩
    exact ⟨hB, hR Row3 (List.Mem.head _),
      hR Row4dd (List.Mem.tail _ (List.Mem.head _)),
      hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
      hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
      hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
      hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
      hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
  · rintro ⟨hB, r0, r1, r2, r3, r4, r5, r6⟩
    exact ⟨hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_cons.2
      ⟨r6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

/-- The maximum under these rows with the deeper budget is `699 / 250`. -/
theorem lp_max_ladder_one :
    IsLPMax (Feasible true [Row3, Row4p, Row5, Row6a, Row6c]) (699 / 250) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact ablation_699_250.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4p (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, rfl⟩ := ablation_699_250.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

/-- The maximum under these rows with the deeper budget is `3687 / 1319`. -/
theorem lp_max_ladder_two :
    IsLPMax (Feasible true [Row3, Row4p, Row5, Row3h, Row6a, Row6c]) (3687 / 1319) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact ablation_3687_1319.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4p (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row3h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := ablation_3687_1319.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum under these rows with the deeper budget is `109 / 39`. -/
theorem lp_max_ladder_three :
    IsLPMax (Feasible true [Row3, Row4p, Row5, Row2h, Row6a, Row6c]) (109 / 39) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact ablation_109_39.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4p (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row2h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := ablation_109_39.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum under these rows with the deeper budget is `4071 / 1457`. -/
theorem lp_max_ladder_four :
    IsLPMax (Feasible true [Row3, Row4wang, Row4depth, Row5, Row5dd, Row6a, Row6b, Row6c]) (4071 / 1457) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact ablation_4071_1457.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4wang (List.Mem.tail _ (List.Mem.head _)))
      (hR Row4depth (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, r6, r7, rfl⟩ := ablation_4071_1457.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_cons.2
      ⟨r6, List.forall_mem_cons.2
      ⟨r7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The maximum under the six rows with the deeper budget is `81/29`. -/
theorem lp_max_ladder_five : IsLPMax (Feasible true sixRows) (81 / 29) :=
  ⟨fun a m b c d hh h0 h1 t h =>
      ablation_81_29.1 a m b c d hh h0 h1 t (feasible_sixRows_iff.1 h),
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sixRows_iff.2 (by
      obtain ⟨hB, r3, r4, r5, r5dd, r6a, r6b, _⟩ := ray_sevenRow true
      exact ⟨hB, r3, r4, r5, r5dd, r6a, r6b⟩)⟩

/-- The maximum under the seven rows with the deeper budget is `81/29`, and the point
`(6, 23, 18, 6, 0, 6, 0, 0)/29` is the only point that attains it. -/
theorem lp_max_seven_unique :
    IsLPMax (Feasible true sevenRows) (81 / 29) ∧
    ∀ a m b c d hh h0 h1, Feasible true sevenRows a m b c d hh h0 h1 (81 / 29) ↔
      a = 6 / 29 ∧ m = 23 / 29 ∧ b = 18 / 29 ∧ c = 6 / 29 ∧
      d = 0 ∧ hh = 6 / 29 ∧ h0 = 0 ∧ h1 = 0 := by
  refine ⟨⟨fun a m b c d hh h0 h1 t h => ?_, 6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sevenRows_iff.2 (ray_sevenRow true)⟩, fun a m b c d hh h0 h1 => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨hB, r3, r4, r5, r5dd, r6a, r6b, _⟩ := feasible_sevenRows_iff.1 h
    exact ablation_81_29.1 a m b c d hh h0 h1 t ⟨hB, r3, r4, r5, r5dd, r6a, r6b⟩
  · obtain ⟨ha, hm, hb, hc, hd, hhh, hh0, hh1, _, _⟩ :=
      finite_primal_face_unique (feasible_sevenRows_iff.1 h) le_rfl
    exact ⟨ha, hm, hb, hc, hd, hhh, hh0, hh1⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact feasible_sevenRows_iff.2 (ray_sevenRow true)

/-- The maximum without row `Row3` is `3`. -/
theorem lp_max_drop_row3 :
    IsLPMax (Feasible false [Row4dd, Row5, Row5dd, Row6a, Row6b, Row6c]) (3) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row3_opt.1 a m b c d hh h0 h1 t hB
      (hR Row4dd (List.Mem.head _))
      (hR Row5 (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row3_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row4dd` is `3`. -/
theorem lp_max_drop_row4dd :
    IsLPMax (Feasible false [Row3, Row5, Row5dd, Row6a, Row6b, Row6c]) (3) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row4dd_opt.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row5 (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row4dd_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row5` is `37 / 13`. -/
theorem lp_max_drop_row5 :
    IsLPMax (Feasible false [Row3, Row4dd, Row5dd, Row6a, Row6b, Row6c]) (37 / 13) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row5_opt.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4dd (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row5_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row5dd` is `699 / 250`. -/
theorem lp_max_drop_row5dd :
    IsLPMax (Feasible false [Row3, Row4dd, Row5, Row6a, Row6b, Row6c]) (699 / 250) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row5dd_opt.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4dd (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row5dd_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row6a` is `45 / 16`. -/
theorem lp_max_drop_row6a :
    IsLPMax (Feasible false [Row3, Row4dd, Row5, Row5dd, Row6b, Row6c]) (45 / 16) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row6a_opt.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4dd (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6b (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row6a_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row6b` is `81 / 29`. -/
theorem lp_max_drop_row6b :
    IsLPMax (Feasible false [Row3, Row4dd, Row5, Row5dd, Row6a, Row6c]) (81 / 29) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hB, hR⟩ := h
    exact del_row6b_opt.1 a m b c d hh h0 h1 t hB
      (hR Row3 (List.Mem.head _))
      (hR Row4dd (List.Mem.tail _ (List.Mem.head _)))
      (hR Row5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (hR Row5dd (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (hR Row6a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (hR Row6c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hB, r0, r1, r2, r3, r4, r5, rfl⟩ := del_row6b_opt.2
    exact ⟨a, m, b, c, d, hh, h0, h1, hB, List.forall_mem_cons.2
      ⟨r0, List.forall_mem_cons.2
      ⟨r1, List.forall_mem_cons.2
      ⟨r2, List.forall_mem_cons.2
      ⟨r3, List.forall_mem_cons.2
      ⟨r4, List.forall_mem_cons.2
      ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

/-- The maximum without row `Row6c` is `81/29`. -/
theorem lp_max_drop_row6c : IsLPMax (Feasible false sixRows) (81 / 29) :=
  ⟨fun a m b c d hh h0 h1 t h => del_row6c_opt.1 a m b c d hh h0 h1 t (feasible_sixRows_iff.1 h),
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sixRows_iff.2 (by
      obtain ⟨hB, r3, r4, r5, r5dd, r6a, r6b, _⟩ := ray_sevenRow false
      exact ⟨hB, r3, r4, r5, r5dd, r6a, r6b⟩)⟩

/-- The points of `P` that satisfy the seven rows and the condition `Z`. -/
def SevenOn (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : LPRow :=
  fun a m b c d hh h0 h1 t => Feasible false sevenRows a m b c d hh h0 h1 t ∧ Z a m b c d hh h0 h1

/-- The maximum on `P` under the seven rows with `hh = 0` is `282 / 101`. -/
theorem lp_max_slice_hh_zero :
    IsLPMax (SevenOn (fun _a _m _b _c _d hh _h0 _h1 => hh = 0)) (282 / 101) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    have hz : hh = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    exact slice_hh_zero.1 a m b c d hh h0 h1 t hS hz
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hz, rfl⟩ := slice_hh_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, hz⟩

/-- The maximum on `P` under the seven rows with `d = 0 ∧ hh = 0` is `39 / 14`. -/
theorem lp_max_slice_d_hh_zero :
    IsLPMax (SevenOn (fun _a _m _b _c d hh _h0 _h1 => d = 0 ∧ hh = 0)) (39 / 14) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    obtain ⟨hd, hz⟩ : d = 0 ∧ hh = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    exact slice_d_hh_zero.1 a m b c d hh h0 h1 t hS hd hz
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hd, hz, rfl⟩ := slice_d_hh_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, ⟨hd, hz⟩⟩

/-- The maximum on `P` under the seven rows with `hh + h0 = 0` is `36 / 13`. -/
theorem lp_max_slice_h_zero :
    IsLPMax (SevenOn (fun _a _m _b _c _d hh h0 _h1 => hh + h0 = 0)) (36 / 13) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    have hs : hh + h0 = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    have hz : hh = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    have hz0 : h0 = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    exact slice_h_zero.1 a m b c d hh h0 h1 t hS hz hz0
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hz, hz0, rfl⟩ := slice_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, (show hh + h0 = 0 by rw [hz, hz0, add_zero])⟩

/-- The maximum on `P` under the seven rows with `d = 0 ∧ hh + h0 = 0` is `11 / 4`. -/
theorem lp_max_slice_d_h_zero :
    IsLPMax (SevenOn (fun _a _m _b _c d hh h0 _h1 => d = 0 ∧ hh + h0 = 0)) (11 / 4) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    obtain ⟨hd, hs⟩ : d = 0 ∧ hh + h0 = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    have hz : hh = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    have hz0 : h0 = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    exact slice_d_h_zero.1 a m b c d hh h0 h1 t hS hd hz hz0
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hd, hz, hz0, rfl⟩ := slice_d_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, ⟨hd, (show hh + h0 = 0 by rw [hz, hz0, add_zero])⟩⟩

/-- The maximum on `P` under the seven rows with `c = 0` is `27 / 10`. -/
theorem lp_max_slice_c_zero :
    IsLPMax (SevenOn (fun _a _m _b c _d _hh _h0 _h1 => c = 0)) (27 / 10) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    have hc : c = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    exact slice_c_zero.1 a m b c d hh h0 h1 t hS hc
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hc, rfl⟩ := slice_c_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, hc⟩

/-- The maximum on `P` under the seven rows with `a = 0` is `51 / 19`. -/
theorem lp_max_slice_a_zero :
    IsLPMax (SevenOn (fun a _m _b _c _d _hh _h0 _h1 => a = 0)) (51 / 19) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    have ha : a = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    exact slice_a_zero.1 a m b c d hh h0 h1 t hS ha
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, ha, rfl⟩ := slice_a_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, ha⟩

/-- The maximum on `P` under the seven rows with `a = 0 ∧ hh + h0 = 0` is `21 / 8`. -/
theorem lp_max_slice_a_h_zero :
    IsLPMax (SevenOn (fun a _m _b _c _d hh h0 _h1 => a = 0 ∧ hh + h0 = 0)) (21 / 8) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    obtain ⟨ha, hs⟩ : a = 0 ∧ hh + h0 = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    have hz : hh = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    have hz0 : h0 = 0 := by linarith [hB.nonneg_hh, hB.nonneg_h0]
    exact slice_a_h_zero.1 a m b c d hh h0 h1 t hS ha hz hz0
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, ha, hz, hz0, rfl⟩ := slice_a_h_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, ⟨ha, (show hh + h0 = 0 by rw [hz, hz0, add_zero])⟩⟩

/-- The maximum on `P` under the seven rows with `b = 0` is `18 / 7`. -/
theorem lp_max_slice_b_zero :
    IsLPMax (SevenOn (fun _a _m b _c _d _hh _h0 _h1 => b = 0)) (18 / 7) := by
  refine ⟨fun a m b c d hh h0 h1 t h => ?_, ?_⟩
  · obtain ⟨hF, hZ⟩ := h
    have hb : b = 0 := hZ
    have hS := feasible_sevenRows_iff.1 hF
    have hB := hS.1
    exact slice_b_zero.1 a m b c d hh h0 h1 t hS hb
  · obtain ⟨a, m, b, c, d, hh, h0, h1, t, hS, hb, rfl⟩ := slice_b_zero.2
    exact ⟨a, m, b, c, d, hh, h0, h1, feasible_sevenRows_iff.2 hS, hb⟩

/-- The maximum on `P` under the seven rows with `d = 0` is `81/29`. -/
theorem lp_max_neutral_d :
    IsLPMax (SevenOn (fun _a _m _b _c d _hh _h0 _h1 => d = 0)) (81 / 29) :=
  ⟨fun a m b c d hh h0 h1 t h =>
      neutral_slices_81_29.1 a m b c d hh h0 h1 t (feasible_sevenRows_iff.1 h.1),
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sevenRows_iff.2 (ray_sevenRow false), rfl⟩

/-- The maximum on `P` under the seven rows with `h0 = 0` is `81/29`. -/
theorem lp_max_neutral_h0 :
    IsLPMax (SevenOn (fun _a _m _b _c _d _hh h0 _h1 => h0 = 0)) (81 / 29) :=
  ⟨fun a m b c d hh h0 h1 t h =>
      neutral_slices_81_29.1 a m b c d hh h0 h1 t (feasible_sevenRows_iff.1 h.1),
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sevenRows_iff.2 (ray_sevenRow false), rfl⟩

/-- The maximum on `P` under the seven rows with `h1 = 0` is `81/29`. -/
theorem lp_max_neutral_h1 :
    IsLPMax (SevenOn (fun _a _m _b _c _d _hh _h0 h1 => h1 = 0)) (81 / 29) :=
  ⟨fun a m b c d hh h0 h1 t h =>
      neutral_slices_81_29.1 a m b c d hh h0 h1 t (feasible_sevenRows_iff.1 h.1),
    6/29, 23/29, 18/29, 6/29, 0, 6/29, 0, 0,
    feasible_sevenRows_iff.2 (ray_sevenRow false), rfl⟩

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

/-- A certificate gives the bound: every point of `P` with `Z` that satisfies the seven rows has
`t ≤ v`. -/
theorem Certifies.bound {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    {v w3 w4 w5 w5dd w6a w6b w6c : ℝ} (hC : Certifies Z v w3 w4 w5 w5dd w6a w6b w6c)
    {a m b c d hh h0 h1 t : ℝ} (h : SevenOn Z a m b c d hh h0 h1 t) : t ≤ v := by
  obtain ⟨_, hpos, hcomb⟩ := hC
  obtain ⟨hF, hZ⟩ := h
  obtain ⟨hB, r3, r4, r5, r5dd, r6a, r6b, r6c⟩ := feasible_sevenRows_iff.1 hF
  have hle := hcomb a m b c d hh h0 h1 t t t t t t t t hB hZ r3 r4 r5 r5dd r6a r6b r6c
  refine le_of_mul_le_mul_right ?_ hpos
  linarith

/-- The multipliers `(35, 14, 28, 3, 6, 0, 15)` certify `282 / 101` when `hh = 0`. -/
theorem certifies_slice_hh_zero :
    Certifies (fun _a _m _b _c _d hh _h0 _h1 => hh = 0) (282 / 101) 35 14 28 3 6 0 15 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  have hz : hh = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(5, 2, 4, 0, 0, 3, 0)` certify `39 / 14` when `d = 0 ∧ hh = 0`. -/
theorem certifies_slice_d_hh_zero :
    Certifies (fun _a _m _b _c d hh _h0 _h1 => d = 0 ∧ hh = 0) (39 / 14) 5 2 4 0 0 3 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  obtain ⟨hd, hz⟩ : d = 0 ∧ hh = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(5, 2, 0, 3, 2, 1, 0)` certify `36 / 13` when `hh + h0 = 0`. -/
theorem certifies_slice_h_zero :
    Certifies (fun _a _m _b _c _d hh h0 _h1 => hh + h0 = 0) (36 / 13) 5 2 0 3 2 1 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  have hs : hh + h0 = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(5, 2, 0, 2, 0, 3, 0)` certify `11 / 4` when `d = 0 ∧ hh + h0 = 0`. -/
theorem certifies_slice_d_h_zero :
    Certifies (fun _a _m _b _c d hh h0 _h1 => d = 0 ∧ hh + h0 = 0) (11 / 4) 5 2 0 2 0 3 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  obtain ⟨hd, hs⟩ : d = 0 ∧ hh + h0 = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(5, 2, 0, 0, 3, 0, 0)` certify `27 / 10` when `c = 0`. -/
theorem certifies_slice_c_zero :
    Certifies (fun _a _m _b c _d _hh _h0 _h1 => c = 0) (27 / 10) 5 2 0 0 3 0 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  have hc : c = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(0, 4, 8, 1, 2, 4, 0)` certify `51 / 19` when `a = 0`. -/
theorem certifies_slice_a_zero :
    Certifies (fun a _m _b _c _d _hh _h0 _h1 => a = 0) (51 / 19) 0 4 8 1 2 4 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  have ha : a = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(0, 2, 0, 3, 2, 1, 0)` certify `21 / 8` when `a = 0 ∧ hh + h0 = 0`. -/
theorem certifies_slice_a_h_zero :
    Certifies (fun a _m _b _c _d hh h0 _h1 => a = 0 ∧ hh + h0 = 0) (21 / 8) 0 2 0 3 2 1 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  obtain ⟨ha, hs⟩ : a = 0 ∧ hh + h0 = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- The multipliers `(5, 2, 0, 0, 0, 0, 0)` certify `18 / 7` when `b = 0`. -/
theorem certifies_slice_b_zero :
    Certifies (fun _a _m b _c _d _hh _h0 _h1 => b = 0) (18 / 7) 5 2 0 0 0 0 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB hZ r3 r4 r5 r5dd r6a r6b r6c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  have hb : b = 0 := hZ
  unfold Row3 at r3
  unfold Row4dd at r4
  unfold Row5 at r5
  unfold Row5dd at r5dd
  unfold Row6a at r6a
  unfold Row6b at r6b
  unfold Row6c at r6c
  linarith

/-- **Proposition 11(ii).** With the deeper budget: the five maxima of the ladder, and the maximum
`81/29` under the seven rows, attained only at `(6, 23, 18, 6, 0, 6, 0, 0)/29`. On `P`: the seven
maxima when one of the rows `(3, 4'', 5, 5'', 6a, 6b, 6c)` is dropped, in this order; the eight
conditional maxima of Table 1 and the multipliers that certify them; the maximum `81/29` with
`d = 0`, with `h0 = 0` and with `h1 = 0`. At `(a, m, b, c) = (12, 39, 39, 12)/59` with the other
coordinates zero, rows (3) and (5) have right sides `165/59` and `141/59`. -/
theorem prop11_ii :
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
  ⟨⟨lp_max_ladder_one, lp_max_ladder_two, lp_max_ladder_three, lp_max_ladder_four,
      lp_max_ladder_five⟩,
    lp_max_seven_unique,
    ⟨lp_max_drop_row3, lp_max_drop_row4dd, lp_max_drop_row5,
      lp_max_drop_row5dd, lp_max_drop_row6a, lp_max_drop_row6b, lp_max_drop_row6c⟩,
    ⟨⟨lp_max_slice_hh_zero, certifies_slice_hh_zero⟩,
      ⟨lp_max_slice_d_hh_zero, certifies_slice_d_hh_zero⟩,
      ⟨lp_max_slice_h_zero, certifies_slice_h_zero⟩,
      ⟨lp_max_slice_d_h_zero, certifies_slice_d_h_zero⟩,
      ⟨lp_max_slice_c_zero, certifies_slice_c_zero⟩,
      ⟨lp_max_slice_a_zero, certifies_slice_a_zero⟩,
      ⟨lp_max_slice_a_h_zero, certifies_slice_a_h_zero⟩,
      ⟨lp_max_slice_b_zero, certifies_slice_b_zero⟩⟩,
    ⟨lp_max_neutral_d, lp_max_neutral_h0, lp_max_neutral_h1⟩,
    wang_point_rows.2.1, wang_point_rows.2.2⟩

end LPCertificates

end TuzaBound
