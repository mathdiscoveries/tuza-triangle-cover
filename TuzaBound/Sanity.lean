/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Specification Sanity Tests and Hypothesis-Satisfiability Witnesses for `TuzaBound`

Literal-mode tests against `Challenge.lean` (`namespace TuzaChallenge`):
- kernel-matched `*_nonvacuous` witnesses for all 17 binder-bearing compared theorems;
- affirmative and negative unit tests for every compared definition and structure
  (`55` surface definitions with `needs_tests = true`, plus `SevenRowLP` and `SixRowLP`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace TuzaSanity

open TuzaChallenge Finset
open scoped BigOperators

/-! ## Helper Graph and LP Witnesses -/

private theorem graphTriangles_K3 :
    graphTriangles (⊤ : SimpleGraph (Fin 3)) = {triangleEdges (0 : Fin 3) 1 2} := by
  classical
  ext T
  simp only [graphTriangles, trianglesOn, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨u, v, w, huv, huw, hvw, rfl⟩, -⟩
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      (try exact absurd rfl huv) <;>
      (try exact absurd rfl huw) <;>
      (try exact absurd rfl hvw) <;>
      decide
  · rintro rfl
    refine ⟨⟨0, 1, 2, by decide, by decide, by decide, rfl⟩, ?_⟩
    intro e he
    simp only [triangleEdges, mem_insert, mem_singleton] at he
    simp only [graphEdges, Set.mem_toFinset]
    rcases he with rfl | rfl | rfl <;> decide

private theorem graphTriangles_bot3 :
    graphTriangles (⊥ : SimpleGraph (Fin 3)) = ∅ := by
  classical
  ext T
  simp only [graphTriangles, trianglesOn, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨⟨u, v, w, _, _, _, rfl⟩, hsub⟩
  have hmem : s(u, v) ∈ graphEdges (⊥ : SimpleGraph (Fin 3)) :=
    hsub (by simp [triangleEdges])
  simp [graphEdges] at hmem

def p8129 : ℕ → ℚ
  | 0 => 6
  | _ + 1 => 0

def u8129 : ℕ → ℚ
  | 0 => 6
  | _ + 1 => 0

private theorem bluePrefix_p8129_succ (k : ℕ) : bluePrefix p8129 (k + 1) = 12 := by
  induction k with
  | zero =>
    simp [bluePrefix, p8129]
    norm_num
  | succ k ih =>
    simp only [bluePrefix, Finset.sum_range_succ] at ih ⊢
    rw [ih, p8129]
    norm_num

/-! ## 1. Graph, Triangle, Packing, Cover, `nu`, `tau`, and Component Tests -/

theorem sanity_triangleEdges_pos :
    s((0 : Fin 3), 1) ∈ triangleEdges (0 : Fin 3) 1 2 := by
  simp [triangleEdges]

theorem sanity_triangleEdges_neg :
    s((0 : Fin 4), 3) ∉ triangleEdges (0 : Fin 4) 1 2 := by
  decide

theorem sanity_IsTriangle_pos :
    IsTriangle (triangleEdges (0 : Fin 3) 1 2) :=
  ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩

theorem sanity_IsTriangle_neg :
    ¬ IsTriangle (∅ : Finset (Sym2 (Fin 3))) := by
  rintro ⟨u, v, w, _, _, _, h⟩
  have hmem : s(u, v) ∈ (∅ : Finset (Sym2 (Fin 3))) := h ▸ by simp [triangleEdges]
  simp at hmem

theorem sanity_trianglesOn_pos :
    triangleEdges (0 : Fin 3) 1 2 ∈ trianglesOn (triangleEdges (0 : Fin 3) 1 2) := by
  classical
  simp only [trianglesOn, mem_filter, mem_univ, true_and]
  exact ⟨sanity_IsTriangle_pos, Subset.rfl⟩

theorem sanity_trianglesOn_neg :
    triangleEdges (0 : Fin 3) 1 2 ∉ trianglesOn (∅ : Finset (Sym2 (Fin 3))) := by
  classical
  simp only [trianglesOn, mem_filter, mem_univ, true_and]
  rintro ⟨_, hsub⟩
  have hmem : s((0 : Fin 3), 1) ∈ (∅ : Finset (Sym2 (Fin 3))) :=
    hsub (by simp [triangleEdges])
  simp at hmem

theorem sanity_graphEdges_pos :
    s((0 : Fin 3), 1) ∈ graphEdges (⊤ : SimpleGraph (Fin 3)) := by
  classical
  simp [graphEdges]

theorem sanity_graphEdges_neg :
    s((0 : Fin 3), 1) ∉ graphEdges (⊥ : SimpleGraph (Fin 3)) := by
  classical
  simp [graphEdges]

theorem sanity_graphTriangles_pos :
    triangleEdges (0 : Fin 3) 1 2 ∈ graphTriangles (⊤ : SimpleGraph (Fin 3)) := by
  rw [graphTriangles_K3]
  exact mem_singleton_self _

theorem sanity_graphTriangles_neg :
    triangleEdges (0 : Fin 3) 1 2 ∉ graphTriangles (⊥ : SimpleGraph (Fin 3)) := by
  rw [graphTriangles_bot3]
  simp

theorem sanity_IsPacking_pos :
    IsPacking (graphTriangles (⊤ : SimpleGraph (Fin 3))) {triangleEdges (0 : Fin 3) 1 2} := by
  rw [graphTriangles_K3]
  exact ⟨Subset.rfl, by simp⟩

theorem sanity_IsPacking_neg :
    ¬ IsPacking (∅ : Finset (Finset (Sym2 (Fin 3)))) {triangleEdges (0 : Fin 3) 1 2} := by
  rintro ⟨hsub, -⟩
  have := hsub (mem_singleton_self _)
  simp at this

theorem sanity_IsCover_pos :
    IsCover (graphTriangles (⊤ : SimpleGraph (Fin 3))) {s((0 : Fin 3), 1)} := by
  rw [graphTriangles_K3]
  intro T hT
  rw [mem_singleton.1 hT]
  exact ⟨s(0, 1), by simp [triangleEdges]⟩

theorem sanity_IsCover_neg :
    ¬ IsCover (graphTriangles (⊤ : SimpleGraph (Fin 3))) ∅ := by
  rw [graphTriangles_K3]
  intro h
  obtain ⟨e, he⟩ := h (triangleEdges 0 1 2) (mem_singleton_self _)
  simp at he

theorem sanity_nu_pos : nu (⊤ : SimpleGraph (Fin 3)) = 1 := by
  unfold nu
  rw [graphTriangles_K3]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨1, {triangleEdges (0 : Fin 3) 1 2}, ⟨Subset.rfl, by simp⟩, by simp⟩
    · rintro n ⟨P, ⟨hsub, -⟩, rfl⟩
      exact (card_le_card hsub).trans (by simp)
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro n ⟨P, ⟨hsub, -⟩, rfl⟩
      exact (card_le_card hsub).trans (by simp)
    · exact ⟨{triangleEdges (0 : Fin 3) 1 2}, ⟨Subset.rfl, by simp⟩, by simp⟩

theorem sanity_nu_neg : nu (⊤ : SimpleGraph (Fin 3)) ≠ 0 := by
  rw [sanity_nu_pos]
  decide

theorem sanity_nu_bot : nu (⊥ : SimpleGraph (Fin 3)) = 0 := by
  unfold nu
  rw [graphTriangles_bot3]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, ⟨Subset.rfl, by simp⟩, by simp⟩
    · rintro n ⟨P, ⟨hsub, -⟩, rfl⟩
      have hP : P = ∅ := subset_empty.1 hsub
      simp [hP]
  · exact Nat.zero_le _

theorem sanity_tau_pos : tau (⊤ : SimpleGraph (Fin 3)) = 1 := by
  unfold tau
  rw [graphTriangles_K3]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨{s((0 : Fin 3), 1)}, ?_, by simp⟩
    intro T hT
    rw [mem_singleton.1 hT]
    exact ⟨s(0, 1), by simp [triangleEdges]⟩
  · apply le_csInf
    · refine ⟨1, {s((0 : Fin 3), 1)}, ?_, by simp⟩
      intro T hT
      rw [mem_singleton.1 hT]
      exact ⟨s(0, 1), by simp [triangleEdges]⟩
    · rintro n ⟨C, hC, rfl⟩
      obtain ⟨e, he⟩ := hC (triangleEdges 0 1 2) (mem_singleton_self _)
      exact Finset.card_pos.2 ⟨e, (mem_inter.1 he).2⟩

theorem sanity_tau_neg : tau (⊤ : SimpleGraph (Fin 3)) ≠ 0 := by
  rw [sanity_tau_pos]
  decide

theorem sanity_tau_bot : tau (⊥ : SimpleGraph (Fin 3)) = 0 := by
  unfold tau
  rw [graphTriangles_bot3]
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨∅, fun _ h => absurd h (notMem_empty _), rfl⟩
  · exact Nat.zero_le _

theorem sanity_triangleBearingComponents_pos :
    (⊤ : SimpleGraph (Fin 3)).connectedComponentMk 0 ∈
      triangleBearingComponents (⊤ : SimpleGraph (Fin 3)) := by
  classical
  simp only [triangleBearingComponents, mem_filter, mem_image, mem_univ, true_and]
  exact ⟨⟨0, rfl⟩, 0, 1, 2, by decide, by decide, by decide, rfl⟩

theorem sanity_triangleBearingComponents_neg :
    (⊥ : SimpleGraph (Fin 3)).connectedComponentMk 0 ∉
      triangleBearingComponents (⊥ : SimpleGraph (Fin 3)) := by
  classical
  simp only [triangleBearingComponents, mem_filter]
  rintro ⟨_, u, v, w, huv, _⟩
  exact huv

/-! ## 2. Residual, Colored-Family, and Support Tests -/

theorem sanity_support_pos :
    s((0 : Fin 3), 1) ∈ support ({triangleEdges (0 : Fin 3) 1 2} : Finset (Finset (Sym2 (Fin 3)))) := by
  simp [support, triangleEdges]

theorem sanity_support_neg :
    s((0 : Fin 3), 1) ∉ support (∅ : Finset (Finset (Sym2 (Fin 3)))) := by
  simp [support]

theorem sanity_IsMaximumPacking_pos :
    IsMaximumPacking (graphTriangles (⊤ : SimpleGraph (Fin 3))) {triangleEdges (0 : Fin 3) 1 2} := by
  rw [graphTriangles_K3]
  refine ⟨⟨Subset.rfl, by simp⟩, fun Q hQ => ?_⟩
  exact (card_le_card hQ.1).trans (by simp)

theorem sanity_IsMaximumPacking_neg :
    ¬ IsMaximumPacking (graphTriangles (⊤ : SimpleGraph (Fin 3))) ∅ := by
  rw [graphTriangles_K3]
  rintro ⟨-, hmax⟩
  have h1 := hmax {triangleEdges (0 : Fin 3) 1 2} ⟨Subset.rfl, by simp⟩
  simp at h1

theorem sanity_residual_pos :
    triangleEdges (0 : Fin 3) 1 2 ∈ residual (graphTriangles (⊤ : SimpleGraph (Fin 3))) ∅ := by
  rw [graphTriangles_K3]
  simp [TuzaChallenge.residual]

theorem sanity_residual_neg :
    triangleEdges (0 : Fin 3) 1 2 ∉
      residual (graphTriangles (⊤ : SimpleGraph (Fin 3))) {s((0 : Fin 3), 1)} := by
  rw [graphTriangles_K3]
  simp only [TuzaChallenge.residual, mem_filter, mem_singleton, true_and]
  intro hdisj
  have h1 : s((0 : Fin 3), 1) ∈ triangleEdges (0 : Fin 3) 1 2 := by simp [triangleEdges]
  have h2 : s((0 : Fin 3), 1) ∈ ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) := mem_singleton_self _
  exact Finset.disjoint_left.1 hdisj h1 h2

theorem sanity_blueEdges_pos :
    s((0 : Fin 3), 2) ∈ blueEdges {s((0 : Fin 3), 1)} {triangleEdges (0 : Fin 3) 1 2} := by
  unfold blueEdges support triangleEdges
  decide

theorem sanity_blueEdges_neg :
    s((0 : Fin 3), 1) ∉ blueEdges {s((0 : Fin 3), 1)} {triangleEdges (0 : Fin 3) 1 2} := by
  unfold blueEdges support triangleEdges
  decide

theorem sanity_privateRedPages_pos :
    triangleEdges (0 : Fin 3) 1 2 ∈
      privateRedPages {triangleEdges (0 : Fin 3) 1 2} {s((0 : Fin 3), 1)}
        {triangleEdges (0 : Fin 3) 1 2} := by
  classical
  simp [privateRedPages]

theorem sanity_privateRedPages_neg :
    triangleEdges (0 : Fin 4) 1 2 ∉
      privateRedPages {triangleEdges (0 : Fin 4) 1 2, triangleEdges (0 : Fin 4) 1 3}
        {s((0 : Fin 4), 1)} {triangleEdges (0 : Fin 4) 1 2} := by
  classical
  simp only [privateRedPages, mem_filter, mem_singleton, true_and]
  intro h
  have heq : triangleEdges (0 : Fin 4) 1 3 ∩ {s((0 : Fin 4), 1)} =
      triangleEdges (0 : Fin 4) 1 2 ∩ {s((0 : Fin 4), 1)} := by
    unfold triangleEdges
    decide
  have hmem : triangleEdges (0 : Fin 4) 1 3 ∈
      ({triangleEdges (0 : Fin 4) 1 2, triangleEdges (0 : Fin 4) 1 3} :
        Finset (Finset (Sym2 (Fin 4)))) := by
    simp
  have hcontra := h _ hmem heq
  have hne : triangleEdges (0 : Fin 4) 1 3 ≠ triangleEdges (0 : Fin 4) 1 2 := by
    unfold triangleEdges
    decide
  exact hne hcontra

/-! ## 3. Infinite-Depth Rational LP Hierarchy Tests -/

theorem sanity_bluePrefix_pos : bluePrefix (fun _ => (3 : ℚ)) 2 = 12 := by
  simp [bluePrefix]
  norm_num

theorem sanity_bluePrefix_neg : bluePrefix (fun _ => (3 : ℚ)) 2 ≠ 6 := by
  rw [sanity_bluePrefix_pos]
  norm_num

theorem sanity_IsValidInfiniteHierarchyPoint8129_pos :
    IsValidInfiniteHierarchyPoint8129 29 81 6 23 18 6 0 p8129 u8129 := by
  refine
    { nonneg_n := by norm_num
      nonneg_t := by norm_num
      nonneg_a := by norm_num
      nonneg_m := by norm_num
      nonneg_b := by norm_num
      nonneg_h_hat := by norm_num
      nonneg_h0 := by norm_num
      nonneg_p := fun r => by cases r <;> simp [p8129]
      nonneg_u := fun r => by cases r <;> simp [u8129]
      pack_am := by norm_num
      pack_bm := by norm_num
      pack_p0 := by simp [p8129]; norm_num
      split_u0 := by simp [u8129]
      disj_pu := fun r => by cases r <;> simp [p8129, u8129]
      blue_budget := fun K => by
        cases K with
        | zero => simp [bluePrefix]; norm_num
        | succ k => rw [bluePrefix_p8129_succ]; norm_num
      hit_degree := by norm_num
      bound_3 := by norm_num
      bound_4'' := by simp [p8129]; norm_num
      bound_5 := by simp [p8129]; norm_num
      bound_5'' := by simp [p8129]; norm_num
      triv_r := fun r => by
        cases r with
        | zero => simp [bluePrefix, p8129, u8129]; norm_num
        | succ k => rw [bluePrefix_p8129_succ]; simp [p8129, u8129]; norm_num
      col_r := fun r => by
        cases r with
        | zero => simp [bluePrefix, p8129, u8129]; norm_num
        | succ k => rw [bluePrefix_p8129_succ]; simp [p8129, u8129]; norm_num
      book2_r := fun r => by
        cases r with
        | zero => simp [bluePrefix, p8129, u8129]; norm_num
        | succ k => rw [bluePrefix_p8129_succ]; simp [p8129, u8129]; norm_num
      book3_r := fun r => by
        cases r with
        | zero => simp [bluePrefix, p8129, u8129]; norm_num
        | succ k => rw [bluePrefix_p8129_succ]; simp [p8129, u8129]; norm_num }

theorem sanity_IsValidInfiniteHierarchyPoint8129_neg :
    ¬ IsValidInfiniteHierarchyPoint8129 1 4 0 0 0 0 0 (fun _ => 0) (fun _ => 0) := by
  intro h
  have h3 := h.bound_3
  norm_num at h3

theorem sanity_IsValidInfiniteHierarchyPoint_pos :
    IsValidInfiniteHierarchyPoint 1 1 0 1 0 (fun _ => 0) (fun _ => 0) := by
  refine
    { nonneg_n := by norm_num
      nonneg_t := by norm_num
      nonneg_a := by norm_num
      nonneg_m := by norm_num
      nonneg_b := by norm_num
      nonneg_p := fun _ => by norm_num
      nonneg_u := fun _ => by norm_num
      pack_am := by norm_num
      pack_bm := by norm_num
      pack_p0 := by norm_num
      disj_pu := fun _ => by norm_num
      bound_3 := by norm_num
      bound_4' := by norm_num
      bound_5 := by norm_num
      triv_r := fun _ => by simp [bluePrefix]
      col_r := fun _ => by simp [bluePrefix]
      book2_r := fun _ => by simp [bluePrefix]
      book3_r := fun _ => by simp [bluePrefix] }

theorem sanity_IsValidInfiniteHierarchyPoint_neg :
    ¬ IsValidInfiniteHierarchyPoint 1 4 0 0 0 (fun _ => 0) (fun _ => 0) := by
  intro h
  have h3 := h.bound_3
  norm_num at h3

/-! ## 4. Disjoint-Copy Family Tests -/

theorem sanity_disjointCopy_pos :
    (disjointCopy 2 (⊤ : SimpleGraph (Fin 3))).Adj (0, 0) (0, 1) :=
  ⟨rfl, by decide⟩

theorem sanity_disjointCopy_neg :
    ¬ (disjointCopy 2 (⊤ : SimpleGraph (Fin 3))).Adj (0, 0) (1, 1) := by
  rintro ⟨h, _⟩
  revert h
  decide

theorem sanity_disjointK4_pos :
    (disjointK4 2).Adj (0, 0) (0, 1) :=
  ⟨rfl, by decide⟩

theorem sanity_disjointK4_neg :
    ¬ (disjointK4 2).Adj (0, 0) (1, 1) := by
  rintro ⟨h, _⟩
  revert h
  decide

theorem sanity_disjointK5_pos :
    (disjointK5 2).Adj (0, 0) (0, 1) :=
  ⟨rfl, by decide⟩

theorem sanity_disjointK5_neg :
    ¬ (disjointK5 2).Adj (0, 0) (1, 1) := by
  rintro ⟨h, _⟩
  revert h
  decide

/-! ## 5. Real Finite-LP Domain, Row, Feasibility, Maximum, and Certificate Tests -/

theorem sanity_FiniteLPBase_pos :
    FiniteLPBase true (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  refine
    { nonneg_a := by norm_num
      nonneg_m := by norm_num
      nonneg_b := by norm_num
      nonneg_c := by norm_num
      nonneg_d := by norm_num
      nonneg_hh := by norm_num
      nonneg_h0 := by norm_num
      nonneg_h1 := by norm_num
      nonneg_t := by norm_num
      pack_am := by norm_num
      pack_bm := by norm_num
      pack_cb := by norm_num
      pack_dhh := by norm_num
      pack_h1d := by norm_num
      blue_budget := by norm_num }

theorem sanity_FiniteLPBase_neg :
    ¬ FiniteLPBase true 1 1 0 0 0 0 0 0 0 := by
  intro h
  have ham := h.pack_am
  norm_num at ham

theorem sanity_Row3_pos :
    Row3 (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row3; norm_num

theorem sanity_Row3_neg :
    ¬ Row3 (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row3; norm_num

theorem sanity_Row4dd_pos :
    Row4dd (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row4dd; norm_num

theorem sanity_Row4dd_neg :
    ¬ Row4dd (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row4dd; norm_num

theorem sanity_Row5_pos :
    Row5 (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row5; norm_num

theorem sanity_Row5_neg :
    ¬ Row5 (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row5; norm_num

theorem sanity_Row5dd_pos :
    Row5dd (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row5dd; norm_num

theorem sanity_Row5dd_neg :
    ¬ Row5dd (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row5dd; norm_num

theorem sanity_Row6a_pos :
    Row6a (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row6a; norm_num

theorem sanity_Row6a_neg :
    ¬ Row6a (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row6a; norm_num

theorem sanity_Row6b_pos :
    Row6b (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row6b; norm_num

theorem sanity_Row6b_neg :
    ¬ Row6b (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row6b; norm_num

theorem sanity_Row6c_pos :
    Row6c (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  unfold Row6c; norm_num

theorem sanity_Row6c_neg :
    ¬ Row6c (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  unfold Row6c; norm_num

theorem sanity_Row4p_pos :
    Row4p 0 0 0 0 0 0 4 0 (5 / 2) := by
  unfold Row4p; norm_num

theorem sanity_Row4p_neg :
    ¬ Row4p 0 0 0 0 0 0 4 0 3 := by
  unfold Row4p; norm_num

theorem sanity_Row3h_pos :
    Row3h 0 1 0 0 0 0 0 0 3 := by
  unfold Row3h; norm_num

theorem sanity_Row3h_neg :
    ¬ Row3h 0 1 0 0 0 0 0 0 4 := by
  unfold Row3h; norm_num

theorem sanity_Row2h_pos :
    Row2h 0 1 0 0 0 0 0 0 3 := by
  unfold Row2h; norm_num

theorem sanity_Row2h_neg :
    ¬ Row2h 0 1 0 0 0 0 0 0 4 := by
  unfold Row2h; norm_num

theorem sanity_Row4wang_pos :
    Row4wang 0 0 0 0 0 8 0 0 (9 / 2) := by
  unfold Row4wang; norm_num

theorem sanity_Row4wang_neg :
    ¬ Row4wang 0 0 0 0 0 8 0 0 5 := by
  unfold Row4wang; norm_num

theorem sanity_Row4depth_pos :
    Row4depth 0 0 0 0 0 8 0 0 (5 / 2) := by
  unfold Row4depth; norm_num

theorem sanity_Row4depth_neg :
    ¬ Row4depth 0 0 0 0 0 8 0 0 3 := by
  unfold Row4depth; norm_num

theorem sanity_SevenRowLP_pos :
    SevenRowLP true (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) :=
  ⟨sanity_FiniteLPBase_pos, sanity_Row3_pos, sanity_Row4dd_pos, sanity_Row5_pos,
    sanity_Row5dd_pos, sanity_Row6a_pos, sanity_Row6b_pos, sanity_Row6c_pos⟩

theorem sanity_SevenRowLP_neg :
    ¬ SevenRowLP true (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) :=
  fun h => sanity_Row3_neg h.2.1

theorem sanity_SixRowLP_pos :
    SixRowLP true (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) :=
  ⟨sanity_FiniteLPBase_pos, sanity_Row3_pos, sanity_Row4dd_pos, sanity_Row5_pos,
    sanity_Row5dd_pos, sanity_Row6a_pos, sanity_Row6b_pos⟩

theorem sanity_SixRowLP_neg :
    ¬ SixRowLP true (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) :=
  fun h => sanity_Row3_neg h.2.1

theorem sanity_sixRows_pos : sixRows.length = 6 := rfl

theorem sanity_sixRows_neg : sixRows.length ≠ 7 := by decide

theorem sanity_sevenRows_pos : sevenRows.length = 7 := rfl

theorem sanity_sevenRows_neg : sevenRows.length ≠ 6 := by decide

theorem sanity_Feasible_pos :
    Feasible true sevenRows (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  refine ⟨sanity_FiniteLPBase_pos, ?_⟩
  intro R hR
  simp only [sevenRows, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sanity_Row3_pos
  · exact sanity_Row4dd_pos
  · exact sanity_Row5_pos
  · exact sanity_Row5dd_pos
  · exact sanity_Row6a_pos
  · exact sanity_Row6b_pos
  · exact sanity_Row6c_pos

theorem sanity_Feasible_neg :
    ¬ Feasible true sevenRows (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (82 / 29) := by
  intro h
  exact sanity_Row3_neg (h.2 Row3 (by simp [sevenRows]))

theorem sanity_IsLPMax_pos : IsLPMax (Feasible false [Row3]) 3 := by
  constructor
  · intro a m b c d hh h0 h1 t hF
    have ha := hF.1.nonneg_a
    have h3 : Row3 a m b c d hh h0 h1 t := hF.2 Row3 (by simp)
    unfold Row3 at h3
    linarith
  · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, ?_, ?_⟩
    · refine
        { nonneg_a := by norm_num
          nonneg_m := by norm_num
          nonneg_b := by norm_num
          nonneg_c := by norm_num
          nonneg_d := by norm_num
          nonneg_hh := by norm_num
          nonneg_h0 := by norm_num
          nonneg_h1 := by norm_num
          nonneg_t := by norm_num
          pack_am := by norm_num
          pack_bm := by norm_num
          pack_cb := by norm_num
          pack_dhh := by norm_num
          pack_h1d := by norm_num
          blue_budget := by norm_num }
    · intro R hR
      simp only [List.mem_singleton] at hR
      subst hR
      unfold Row3
      norm_num

theorem sanity_IsLPMax_neg : ¬ IsLPMax (Feasible false [Row3]) 2 := by
  intro h
  have hle := h.1 0 0 0 0 0 0 0 0 3 (by
    refine ⟨?_, ?_⟩
    · exact
        { nonneg_a := by norm_num
          nonneg_m := by norm_num
          nonneg_b := by norm_num
          nonneg_c := by norm_num
          nonneg_d := by norm_num
          nonneg_hh := by norm_num
          nonneg_h0 := by norm_num
          nonneg_h1 := by norm_num
          nonneg_t := by norm_num
          pack_am := by norm_num
          pack_bm := by norm_num
          pack_cb := by norm_num
          pack_dhh := by norm_num
          pack_h1d := by norm_num
          blue_budget := by norm_num }
    · intro R hR
      simp only [List.mem_singleton] at hR
      subst hR
      unfold Row3
      norm_num)
  norm_num at hle

theorem sanity_SevenOn_pos :
    SevenOn (fun _ _ _ _ _ _ _ _ => True)
      (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  refine ⟨⟨?_, sanity_Feasible_pos.2⟩, trivial⟩
  exact
    { nonneg_a := by norm_num
      nonneg_m := by norm_num
      nonneg_b := by norm_num
      nonneg_c := by norm_num
      nonneg_d := by norm_num
      nonneg_hh := by norm_num
      nonneg_h0 := by norm_num
      nonneg_h1 := by norm_num
      nonneg_t := by norm_num
      pack_am := by norm_num
      pack_bm := by norm_num
      pack_cb := by norm_num
      pack_dhh := by norm_num
      pack_h1d := by norm_num
      blue_budget := by norm_num }

theorem sanity_SevenOn_neg :
    ¬ SevenOn (fun a _ _ _ _ _ _ _ => a = 0)
      (6 / 29) (23 / 29) (18 / 29) (6 / 29) 0 (6 / 29) 0 0 (81 / 29) := by
  rintro ⟨_, ha⟩
  norm_num at ha

theorem sanity_Certifies_pos :
    Certifies (fun _ _ _ _ _ _ _ _ => True) 3 1 0 0 0 0 0 0 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, ?_⟩
  intro a m b c d hh h0 h1 t t3 t4 t5 t5dd t6a t6b t6c hB _ h3 _ _ _ _ _ _
  have ha := hB.nonneg_a
  unfold Row3 at h3
  linarith

theorem sanity_Certifies_neg :
    ¬ Certifies (fun _ _ _ _ _ _ _ _ => True) 3 0 0 0 0 0 0 0 := by
  rintro ⟨_, hpos, _⟩
  norm_num at hpos

/-! ## 6. Companion 32-Vertex Gadget `H_{14,3,1}` Tests -/

theorem sanity_redPairs_pos : ((0 : Fin 32), (1 : Fin 32)) ∈ redPairs := by decide

theorem sanity_redPairs_neg : ((0 : Fin 32), (2 : Fin 32)) ∉ redPairs := by decide

theorem sanity_bluePairs_pos : ((0 : Fin 32), (2 : Fin 32)) ∈ bluePairs := by decide

theorem sanity_bluePairs_neg : ((0 : Fin 32), (1 : Fin 32)) ∉ bluePairs := by decide

theorem sanity_gadgetRed_pos : s((0 : Fin 32), 1) ∈ gadgetRed := by decide

theorem sanity_gadgetRed_neg : s((0 : Fin 32), 2) ∉ gadgetRed := by decide

theorem sanity_gadgetBlue_pos : s((0 : Fin 32), 2) ∈ gadgetBlue := by decide

theorem sanity_gadgetBlue_neg : s((0 : Fin 32), 1) ∉ gadgetBlue := by decide

theorem sanity_gadgetGraph_pos : gadgetGraph.Adj 0 1 := by
  unfold gadgetGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, by decide⟩
  exact Finset.mem_coe.2 (Finset.mem_union_left _ sanity_gadgetRed_pos)

theorem sanity_gadgetGraph_neg : ¬ gadgetGraph.Adj 0 5 := by
  unfold gadgetGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  rintro ⟨h, _⟩
  rcases Finset.mem_union.1 (Finset.mem_coe.1 h) with hr | hb
  · exact absurd hr (by decide)
  · exact absurd hb (by decide)

/-! ## 7. Two-Book Set-Partition Model Tests -/

def g10 : Fin 10 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 2 | 6 => 5 | 7 => 3 | 8 => 6 | 9 => 7

def g9 : Fin 9 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 2 | 6 => 5 | 7 => 3 | 8 => 6

theorem sanity_pageEdges_pos :
    s((0 : Fin 3), 2) ∈ pageEdges (0 : Fin 3) 1 2 := by
  simp [pageEdges]

theorem sanity_pageEdges_neg :
    s((0 : Fin 3), 1) ∉ pageEdges (0 : Fin 3) 1 2 := by
  decide

theorem sanity_NonPrivateConfig_pos : NonPrivateConfig g10 := by
  unfold NonPrivateConfig pageEdges
  decide

theorem sanity_NonPrivateConfig_neg :
    ¬ NonPrivateConfig (fun _ : Fin 10 => (0 : Fin 1)) := by
  unfold NonPrivateConfig pageEdges
  decide

theorem sanity_NonPrivateExchange_pos : NonPrivateExchange g10 := by
  unfold NonPrivateExchange triangleEdges
  decide

theorem sanity_NonPrivateExchange_neg :
    ¬ NonPrivateExchange (fun _ : Fin 10 => (0 : Fin 1)) := by
  unfold NonPrivateExchange triangleEdges
  decide

theorem sanity_RootConfig_pos : RootConfig g9 := by
  unfold RootConfig pageEdges
  decide

theorem sanity_RootConfig_neg :
    ¬ RootConfig (fun _ : Fin 9 => (0 : Fin 1)) := by
  unfold RootConfig pageEdges
  decide

theorem sanity_RootExchange_pos : RootExchange g9 := by
  unfold RootExchange triangleEdges
  decide

theorem sanity_RootExchange_neg :
    ¬ RootExchange (fun _ : Fin 9 => (0 : Fin 1)) := by
  unfold RootExchange triangleEdges
  decide

theorem sanity_partitionMap_pos :
    partitionMap (⊥ : Setoid (Fin 3)) 0 = Quotient.mk (⊥ : Setoid (Fin 3)) 0 := rfl

theorem sanity_partitionMap_neg :
    partitionMap (⊥ : Setoid (Fin 3)) 0 ≠ partitionMap (⊥ : Setoid (Fin 3)) 1 := by
  intro h
  have h01 : (0 : Fin 3) = 1 := Quotient.exact h
  exact absurd h01 (by decide)

private theorem pageEdges_map_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (a b c : V) :
    pageEdges (φ a) (φ b) (φ c) = (pageEdges a b c).image (Sym2.map φ) := by
  simp [pageEdges, image_insert, Sym2.map_mk]

private theorem triangleEdges_map_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (a b c : V) :
    triangleEdges (φ a) (φ b) (φ c) = (triangleEdges a b c).image (Sym2.map φ) := by
  simp [triangleEdges, image_insert, Sym2.map_mk]

private theorem nonPrivateConfig_comp_iff_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (hφ : Function.Injective φ) (g : Fin 10 → V) :
    NonPrivateConfig (φ ∘ g) ↔ NonPrivateConfig g := by
  have h5 : ∀ a b c d e : V,
      ({φ a, φ b, φ c, φ d, φ e} : Finset W) = ({a, b, c, d, e} : Finset V).image φ :=
    fun _ _ _ _ _ => by simp [image_insert]
  have hmem : ∀ (a b : V) (S : Finset (Sym2 V)),
      s(φ a, φ b) ∈ S.image (Sym2.map φ) ↔ s(a, b) ∈ S :=
    fun a b S => (Sym2.map.injective hφ).mem_finset_image (s := S) (a := s(a, b))
  have heq : ∀ a b c d : V, s(φ a, φ b) = s(φ c, φ d) ↔ s(a, b) = s(c, d) :=
    fun a b c d => (Sym2.map.injective hφ).eq_iff (a := s(a, b)) (b := s(c, d))
  simp only [NonPrivateConfig, Function.comp_apply, pageEdges_map_sanity φ, h5, ← image_union,
    card_image_of_injective _ hφ, card_image_of_injective _ (Sym2.map.injective hφ),
    disjoint_image (Sym2.map.injective hφ), hmem, heq, ne_eq]

private theorem nonPrivateExchange_comp_iff_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (hφ : Function.Injective φ) (g : Fin 10 → V) :
    NonPrivateExchange (φ ∘ g) ↔ NonPrivateExchange g := by
  simp only [NonPrivateExchange, Function.comp_apply, triangleEdges_map_sanity φ,
    disjoint_image (Sym2.map.injective hφ)]

private theorem rootConfig_comp_iff_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (hφ : Function.Injective φ) (g : Fin 9 → V) :
    RootConfig (φ ∘ g) ↔ RootConfig g := by
  have h4 : ∀ a b c d : V,
      ({φ a, φ b, φ c, φ d} : Finset W) = ({a, b, c, d} : Finset V).image φ :=
    fun _ _ _ _ => by simp [image_insert]
  have h3 : ∀ a b c d e f : V,
      ({s(φ a, φ b), s(φ c, φ d), s(φ e, φ f)} : Finset (Sym2 W)) =
        ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 V)).image (Sym2.map φ) :=
    fun _ _ _ _ _ _ => by simp [image_insert, Sym2.map_mk]
  have hmem : ∀ (a b : V) (S : Finset (Sym2 V)),
      s(φ a, φ b) ∈ S.image (Sym2.map φ) ↔ s(a, b) ∈ S :=
    fun a b S => (Sym2.map.injective hφ).mem_finset_image (s := S) (a := s(a, b))
  simp only [RootConfig, Function.comp_apply, pageEdges_map_sanity φ, h4, h3,
    ← image_insert, ← image_union, card_image_of_injective _ hφ,
    card_image_of_injective _ (Sym2.map.injective hφ),
    disjoint_image (Sym2.map.injective hφ), hmem]

private theorem rootExchange_comp_iff_sanity {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (hφ : Function.Injective φ) (g : Fin 9 → V) :
    RootExchange (φ ∘ g) ↔ RootExchange g := by
  simp only [RootExchange, Function.comp_apply, triangleEdges_map_sanity φ,
    disjoint_image (Sym2.map.injective hφ)]

theorem sanity_PartitionNonPrivateConfig_pos :
    PartitionNonPrivateConfig (Setoid.ker g10) := by
  classical
  have h := nonPrivateConfig_comp_iff_sanity (Setoid.kerLift g10) (Setoid.kerLift_injective g10)
    (partitionMap (Setoid.ker g10))
  have hc : Setoid.kerLift g10 ∘ partitionMap (Setoid.ker g10) = g10 := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionNonPrivateConfig
  convert h.1 sanity_NonPrivateConfig_pos

theorem sanity_PartitionNonPrivateConfig_neg :
    ¬ PartitionNonPrivateConfig (⊤ : Setoid (Fin 10)) := by
  classical
  intro h
  have hcard := h.1
  have hq : ∀ i : Fin 10, partitionMap (⊤ : Setoid (Fin 10)) i =
      partitionMap (⊤ : Setoid (Fin 10)) 0 := fun _ => Quotient.sound trivial
  simp [hq] at hcard

theorem sanity_PartitionNonPrivateExchange_pos :
    PartitionNonPrivateExchange (Setoid.ker g10) := by
  classical
  have h := nonPrivateExchange_comp_iff_sanity (Setoid.kerLift g10) (Setoid.kerLift_injective g10)
    (partitionMap (Setoid.ker g10))
  have hc : Setoid.kerLift g10 ∘ partitionMap (Setoid.ker g10) = g10 := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionNonPrivateExchange
  convert h.1 sanity_NonPrivateExchange_pos

theorem sanity_PartitionNonPrivateExchange_neg :
    ¬ PartitionNonPrivateExchange (⊤ : Setoid (Fin 10)) := by
  classical
  intro h
  have hq : ∀ i : Fin 10, partitionMap (⊤ : Setoid (Fin 10)) i =
      partitionMap (⊤ : Setoid (Fin 10)) 0 := fun _ => Quotient.sound trivial
  have hnd : ¬ Disjoint
      (triangleEdges (partitionMap (⊤ : Setoid (Fin 10)) 0)
        (partitionMap (⊤ : Setoid (Fin 10)) 0) (partitionMap (⊤ : Setoid (Fin 10)) 0))
      (triangleEdges (partitionMap (⊤ : Setoid (Fin 10)) 0)
        (partitionMap (⊤ : Setoid (Fin 10)) 0) (partitionMap (⊤ : Setoid (Fin 10)) 0)) := by
    intro hd
    have hm : s(partitionMap (⊤ : Setoid (Fin 10)) 0, partitionMap (⊤ : Setoid (Fin 10)) 0) ∈
        triangleEdges (partitionMap (⊤ : Setoid (Fin 10)) 0)
          (partitionMap (⊤ : Setoid (Fin 10)) 0) (partitionMap (⊤ : Setoid (Fin 10)) 0) := by
      simp [triangleEdges]
    exact Finset.disjoint_left.1 hd hm hm
  unfold PartitionNonPrivateExchange NonPrivateExchange at h
  simp only [hq] at h
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact hnd h1

theorem sanity_PartitionRootConfig_pos :
    PartitionRootConfig (Setoid.ker g9) := by
  classical
  have h := rootConfig_comp_iff_sanity (Setoid.kerLift g9) (Setoid.kerLift_injective g9)
    (partitionMap (Setoid.ker g9))
  have hc : Setoid.kerLift g9 ∘ partitionMap (Setoid.ker g9) = g9 := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionRootConfig
  convert h.1 sanity_RootConfig_pos

theorem sanity_PartitionRootConfig_neg :
    ¬ PartitionRootConfig (⊤ : Setoid (Fin 9)) := by
  classical
  intro h
  have hcard := h.1
  have hq : ∀ i : Fin 9, partitionMap (⊤ : Setoid (Fin 9)) i =
      partitionMap (⊤ : Setoid (Fin 9)) 0 := fun _ => Quotient.sound trivial
  simp [hq] at hcard

theorem sanity_PartitionRootExchange_pos :
    PartitionRootExchange (Setoid.ker g9) := by
  classical
  have h := rootExchange_comp_iff_sanity (Setoid.kerLift g9) (Setoid.kerLift_injective g9)
    (partitionMap (Setoid.ker g9))
  have hc : Setoid.kerLift g9 ∘ partitionMap (Setoid.ker g9) = g9 := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionRootExchange
  convert h.1 sanity_RootExchange_pos

theorem sanity_PartitionRootExchange_neg :
    ¬ PartitionRootExchange (⊤ : Setoid (Fin 9)) := by
  classical
  intro h
  have hq : ∀ i : Fin 9, partitionMap (⊤ : Setoid (Fin 9)) i =
      partitionMap (⊤ : Setoid (Fin 9)) 0 := fun _ => Quotient.sound trivial
  have hnd : ¬ Disjoint
      (triangleEdges (partitionMap (⊤ : Setoid (Fin 9)) 0)
        (partitionMap (⊤ : Setoid (Fin 9)) 0) (partitionMap (⊤ : Setoid (Fin 9)) 0))
      (triangleEdges (partitionMap (⊤ : Setoid (Fin 9)) 0)
        (partitionMap (⊤ : Setoid (Fin 9)) 0) (partitionMap (⊤ : Setoid (Fin 9)) 0)) := by
    intro hd
    have hm : s(partitionMap (⊤ : Setoid (Fin 9)) 0, partitionMap (⊤ : Setoid (Fin 9)) 0) ∈
        triangleEdges (partitionMap (⊤ : Setoid (Fin 9)) 0)
          (partitionMap (⊤ : Setoid (Fin 9)) 0) (partitionMap (⊤ : Setoid (Fin 9)) 0) := by
      simp [triangleEdges]
    exact Finset.disjoint_left.1 hd hm hm
  unfold PartitionRootExchange RootExchange at h
  simp only [hq] at h
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
    exact hnd h1

/-! ## 8. Kernel-Matched Hypothesis-Satisfiability Witnesses (All 17 Quantified Compared Theorems) -/

theorem tuza_bound_81_29_nat_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem tuza_bound_81_29_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem exists_small_triangle_transversal_81_29_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem tuza_bound_81_29_strict_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : 0 < nu G), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, by rw [sanity_nu_pos]; decide, trivial⟩

theorem tuza_bound_81_29_components_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem cor_strict_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem tuza_bound_nat_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem tuza_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem exists_small_triangle_transversal_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : SimpleGraph V), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊤, trivial⟩

theorem infinite_depth_lp_81_29_primal_unique_nonvacuous :
    ∃ (n t a m b h_hat h0 : ℚ) (p u : ℕ → ℚ)
      (_ : IsValidInfiniteHierarchyPoint8129 n t a m b h_hat h0 p u)
      (_ : t = (81 / 29 : ℚ) * n), True :=
  ⟨29, 81, 6, 23, 18, 6, 0, p8129, u8129, sanity_IsValidInfiniteHierarchyPoint8129_pos,
    by norm_num, trivial⟩

theorem dual_certificate_81_29_unique_nonvacuous :
    ∃ (y3 y4 y5 y5p y6a y6b : ℚ)
      (_ : y3 + y4 + y5 + y5p + y6a + y6b = 1)
      (_ : -y3 + (5 / 2 : ℚ) * y4 ≤ 0)
      (_ : (3 / 2 : ℚ) * y4 - y6a - y6b ≤ 0)
      (_ : -y4 - y5 - 2 * y5p + 3 * y6a + 2 * y6b ≤ 0)
      (_ : -y5 - 2 * y6a + 3 * y6b ≤ 0)
      (_ : 2 * y5p - y6a ≤ 0)
      (_ : 3 * y3 + (3 / 2 : ℚ) * y4 + 3 * y5 + 3 * y5p + 3 * y6a + 3 * y6b ≤ 81 / 29), True :=
  ⟨10 / 29, 4 / 29, 8 / 29, 1 / 29, 2 / 29, 4 / 29,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    trivial⟩

theorem nu_disjointK4_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

theorem tau_disjointK4_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

theorem tuza_tight_disjointK4_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

theorem nu_disjointK5_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

theorem tau_disjointK5_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

theorem tuza_tight_disjointK5_nonvacuous : ∃ _k : ℕ, True := ⟨2, trivial⟩

end TuzaSanity
