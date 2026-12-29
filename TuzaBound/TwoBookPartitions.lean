/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

/-!
# Proposition 11(iii): Exhaustive Two-Book Set-Partition Verification (`Bell_10 = 115,975`, `Bell_9 = 21,147`)

Pure-kernel Lean 4 formalization of the exhaustive set-partition checks of Proposition 11(iii)
(zero `sorry`, zero `native_decide`, standard axioms only):

- Every canonical set partition (restricted-growth string) of `Fin n` is characterized by
  `IsRGS f := ∀ i : Fin n, ∀ k : ℕ, k < (f i).val → ∃ j : Fin n, j < i ∧ (f j).val = k`.
- Via an explicit inductive bijection `RGSFrom n 0 ≃ {f : Fin n → Fin n // IsRGS f}` and
  the Stirling/Bell recurrence `bellCount rem nxt`, we prove without enumerating all partitions:
  - `(univ.filter (IsRGS (n := 10))).card = 115975` (`Bell_10`),
  - `(univ.filter (IsRGS (n := 9))).card = 21147` (`Bell_9`).
- By structural pruning (requiring `|{ui,vi,wi,xi,zi}| = 5` forces `(0, 1, 2, 3, 4)`,
  `fi ∈ btk` forces `wk ∈ {2, 3}` and `uk` or `vk` equal to `5 - wk`, and `|base8| = 8`
  forbids `{0, 1}` for the remaining spine endpoint), every admissible restricted-growth string
  is proved to belong to a tiny explicit candidate list (`28` admissible for `n = 10`, `12`
  admissible for `n = 9`), and every admissible configuration has a valid 2-for-3 exchange
  (`0` obstructions in both cases).
-/

@[expose] public section

namespace TuzaBound

open Finset

namespace TwoBookPartitions

/-- A canonical set partition (restricted-growth string) of `Fin n`:
every color `k < (f i).val` has already appeared at some earlier index `j < i`. -/
def IsRGS {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ, k < (f i).val → ∃ j : Fin n, j < i ∧ (f j).val = k

instance {n : ℕ} : DecidablePred (IsRGS (n := n)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin n, ∀ _ : ℕ, _ → _))

/-- Admissibility predicate for 10-role non-private two-book configurations (Case 1 of
Proposition 11(iii)). -/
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

/-- Admissibility predicate for 9-role root two-book configurations (Case 2 of
Proposition 11(iii)). -/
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

instance : DecidablePred IsAdmissibleNonPrivate10 := fun _ => by
  unfold IsAdmissibleNonPrivate10; infer_instance

instance : DecidablePred HasNonPrivateExchange10 := fun _ => by
  unfold HasNonPrivateExchange10; infer_instance

instance : DecidablePred IsAdmissibleRoot9 := fun _ => by
  unfold IsAdmissibleRoot9; infer_instance

instance : DecidablePred HasRootExchange9 := fun _ => by
  unfold HasRootExchange9; infer_instance

/-! ### Bell-Number Enumeration via Inductive RGS Bijection -/

/-- Exact Stirling/Bell DP recurrence counting restricted-growth suffixes of length `rem`
when `nxt` distinct blocks have already appeared. -/
def bellCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | rem + 1, nxt => nxt * bellCount rem nxt + bellCount rem (nxt + 1)

/-- Inductive type of restricted-growth suffixes of length `rem` starting from `nxt` blocks. -/
inductive RGSFrom : ℕ → ℕ → Type
  | nil (nxt : ℕ) : RGSFrom 0 nxt
  | old {rem nxt : ℕ} (c : Fin nxt) (rest : RGSFrom rem nxt) : RGSFrom (rem + 1) nxt
  | fresh {rem nxt : ℕ} (rest : RGSFrom rem (nxt + 1)) : RGSFrom (rem + 1) nxt
deriving DecidableEq

/-- Decomposition equivalence for `RGSFrom (rem + 1) nxt`. -/
def rgsFromSuccEquiv (rem nxt : ℕ) :
    RGSFrom (rem + 1) nxt ≃ (Fin nxt × RGSFrom rem nxt) ⊕ RGSFrom rem (nxt + 1) where
  toFun
    | .old c rest => Sum.inl (c, rest)
    | .fresh rest => Sum.inr rest
  invFun
    | Sum.inl (c, rest) => .old c rest
    | Sum.inr rest => .fresh rest
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨c, rest⟩ | rest <;> rfl

/-- Zero-length RGS equivalence. -/
def rgsFromZeroEquiv (nxt : ℕ) : RGSFrom 0 nxt ≃ Unit where
  toFun _ := ()
  invFun _ := .nil nxt
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- `Fintype` instance on `RGSFrom rem nxt`, built structurally without enumerating `115975` terms
inside proofs. -/
@[instance_reducible]
def instFintypeRGSFrom : ∀ (rem nxt : ℕ), Fintype (RGSFrom rem nxt)
  | 0, nxt => Fintype.ofEquiv Unit (rgsFromZeroEquiv nxt).symm
  | rem + 1, nxt =>
    letI := instFintypeRGSFrom rem nxt
    letI := instFintypeRGSFrom rem (nxt + 1)
    Fintype.ofEquiv ((Fin nxt × RGSFrom rem nxt) ⊕ RGSFrom rem (nxt + 1))
      (rgsFromSuccEquiv rem nxt).symm

attribute [local instance] instFintypeRGSFrom

theorem card_rgsFrom : ∀ (rem nxt : ℕ), Fintype.card (RGSFrom rem nxt) = bellCount rem nxt
  | 0, nxt => by
    rw [Fintype.card_congr (rgsFromZeroEquiv nxt), Fintype.card_unit]
    rfl
  | rem + 1, nxt => by
    rw [Fintype.card_congr (rgsFromSuccEquiv rem nxt), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, card_rgsFrom rem nxt, card_rgsFrom rem (nxt + 1)]
    rfl

/-- Suffix version of `IsRGS`: every color `k` with `nxt ≤ k < g i` appears at some `j < i`,
and all entries are bounded by `nxt + rem`. -/
def IsRGSSuffix (rem nxt : ℕ) (g : Fin rem → ℕ) : Prop :=
  ∀ i : Fin rem, (∀ k, nxt ≤ k → k < g i → ∃ j : Fin rem, j < i ∧ g j = k) ∧ g i < nxt + rem

theorem isRGSSuffix_zero_iff (n : ℕ) (g : Fin n → ℕ) :
    IsRGSSuffix n 0 g ↔
      (∀ i : Fin n, ∀ k : ℕ, k < g i → ∃ j : Fin n, j < i ∧ g j = k) ∧
      (∀ i : Fin n, g i < n) := by
  simp only [IsRGSSuffix, zero_add, Nat.zero_le, true_implies, forall_and]

private theorem isRGS_lt_of_rgs {n : ℕ} {g : Fin n → ℕ}
    (hg : ∀ i : Fin n, ∀ k : ℕ, k < g i → ∃ j : Fin n, j < i ∧ g j = k) :
    ∀ i : Fin n, g i ≤ i.val := by
  intro i
  induction h : i.val generalizing i with
  | zero =>
    by_contra hgt
    have hpos : 0 < g i := by omega
    obtain ⟨j, hj, _⟩ := hg i 0 hpos
    have : j.val < i.val := hj
    omega
  | succ m _ =>
    by_contra hgt
    have hlt : m + 1 < g i := by omega
    let pre : Finset (Fin n) := univ.filter (fun j : Fin n => j < i)
    have hpre_card : pre.card ≤ m + 1 := by
      have hsub : pre.image Fin.val ⊆ range (m + 1) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have hjlt : j.val < i.val := (mem_filter.mp hj).2
        exact mem_range.mpr (by omega)
      calc
        pre.card = (pre.image Fin.val).card := (card_image_of_injective pre Fin.val_injective).symm
        _ ≤ (range (m + 1)).card := card_le_card hsub
        _ = m + 1 := card_range (m + 1)
    have himg : range (m + 2) ⊆ pre.image g := by
      intro k hk
      have hklt : k < g i := by
        have := mem_range.mp hk; omega
      obtain ⟨j, hj, hgj⟩ := hg i k hklt
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hgj⟩
    have hge : m + 2 ≤ (pre.image g).card := by
      have := card_le_card himg; rwa [card_range] at this
    have hle := card_image_le (f := g) (s := pre)
    omega

/-- Convert an `RGSFrom rem nxt` to a function `Fin rem → ℕ`. -/
def rgsFromToFun : ∀ {rem nxt : ℕ}, RGSFrom rem nxt → (Fin rem → ℕ)
  | 0, _, .nil _ => Fin.elim0
  | _ + 1, _, .old c rest => Fin.cons c.val (rgsFromToFun rest)
  | _ + 1, nxt, .fresh rest => Fin.cons nxt (rgsFromToFun rest)

theorem rgsFromToFun_valid :
    ∀ {rem nxt : ℕ} (r : RGSFrom rem nxt), IsRGSSuffix rem nxt (rgsFromToFun r)
  | 0, _, .nil _ => fun i => Fin.elim0 i
  | rem + 1, nxt, .old c rest => by
    have ih := rgsFromToFun_valid rest
    intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨fun k hk1 hk2 => ?_, ?_⟩
      · simp only [rgsFromToFun, Fin.cons_zero] at hk2
        omega
      · simp only [rgsFromToFun, Fin.cons_zero]; omega
    · intro j
      obtain ⟨h1, h2⟩ := ih j
      refine ⟨fun k hk1 hk2 => ?_, ?_⟩
      · simp only [rgsFromToFun, Fin.cons_succ] at hk2
        obtain ⟨j', hj', hgj'⟩ := h1 k hk1 hk2
        exact ⟨j'.succ, Fin.succ_lt_succ_iff.mpr hj', by simpa [rgsFromToFun] using hgj'⟩
      · simp only [rgsFromToFun, Fin.cons_succ]; omega
  | rem + 1, nxt, .fresh rest => by
    have ih := rgsFromToFun_valid rest
    intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨fun k hk1 hk2 => ?_, ?_⟩
      · simp only [rgsFromToFun, Fin.cons_zero] at hk2; omega
      · simp only [rgsFromToFun, Fin.cons_zero]; omega
    · intro j
      obtain ⟨h1, h2⟩ := ih j
      refine ⟨fun k hk1 hk2 => ?_, ?_⟩
      · simp only [rgsFromToFun, Fin.cons_succ] at hk2
        by_cases hkn : k = nxt
        · subst hkn
          exact ⟨0, Fin.succ_pos j, by simp [rgsFromToFun]⟩
        · have hk_ge : nxt + 1 ≤ k := by omega
          obtain ⟨j', hj', hgj'⟩ := h1 k hk_ge hk2
          exact ⟨j'.succ, Fin.succ_lt_succ_iff.mpr hj', by simpa [rgsFromToFun] using hgj'⟩
      · simp only [rgsFromToFun, Fin.cons_succ]; omega

/-- Convert a valid suffix `g : Fin rem → ℕ` back to `RGSFrom rem nxt`. -/
def funToRGSFrom : ∀ {rem nxt : ℕ} (g : Fin rem → ℕ), IsRGSSuffix rem nxt g → RGSFrom rem nxt
  | 0, nxt, _, _ => .nil nxt
  | rem + 1, nxt, g, hg =>
    if hlt : g 0 < nxt then
      .old ⟨g 0, hlt⟩ (funToRGSFrom (fun j => g j.succ) (by
        intro j
        obtain ⟨h1, h2⟩ := hg j.succ
        dsimp only
        refine ⟨fun k hk1 hk2 => ?_, ?_⟩
        · obtain ⟨j', hj', hgj'⟩ := h1 k hk1 hk2
          refine Fin.cases ?_ ?_ j' hj' hgj'
          · intro _ hg0; omega
          · intro j'' hj'' hgj''
            exact ⟨j'', Fin.succ_lt_succ_iff.mp hj'', hgj''⟩
        · by_contra hge
          have hlt2 : nxt + rem ≤ g j.succ := by omega
          have heq_val : g j.succ = nxt + rem := by omega
          have hneed : ∀ k, nxt ≤ k → k < nxt + rem → ∃ j' : Fin rem, j' < j ∧ g j'.succ = k := by
            intro k hk1 hk2
            obtain ⟨j', hj', hgj'⟩ := h1 k hk1 (by omega)
            refine Fin.cases ?_ ?_ j' hj' hgj'
            · intro _ hg0; omega
            · intro j'' hj'' hgj''
              exact ⟨j'', Fin.succ_lt_succ_iff.mp hj'', hgj''⟩
          let pre : Finset (Fin rem) := univ.filter (fun j' : Fin rem => j' < j)
          have hpre_lt : pre.card < rem := by
            have hsub : pre.image Fin.val ⊆ range j.val := by
              intro x hx
              obtain ⟨j', hj', rfl⟩ := mem_image.mp hx
              exact mem_range.mpr (mem_filter.mp hj').2
            have h1' := (card_image_of_injective pre Fin.val_injective).symm.trans_le
              ((card_le_card hsub).trans_eq (card_range j.val))
            exact lt_of_le_of_lt h1' j.isLt
          have himg : Ico nxt (nxt + rem) ⊆ pre.image (fun j' => g j'.succ) := by
            intro k hk
            obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
            obtain ⟨j', hj', hgj'⟩ := hneed k hk1 hk2
            exact mem_image.mpr ⟨j', mem_filter.mpr ⟨mem_univ j', hj'⟩, hgj'⟩
          have hcard_ge := card_le_card himg
          rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard_ge
          have hle := card_image_le (f := fun j' => g j'.succ) (s := pre)
          omega))
    else
      .fresh (funToRGSFrom (fun j => g j.succ) (by
        have hg0 : g 0 = nxt := by
          by_contra hne
          have hgt : nxt < g 0 := by omega
          obtain ⟨j', hj', _⟩ := (hg 0).1 nxt (le_refl _) hgt
          exact (Fin.not_lt_zero j' hj').elim
        intro j
        obtain ⟨h1, h2⟩ := hg j.succ
        dsimp only
        refine ⟨fun k hk1 hk2 => ?_, by omega⟩
        obtain ⟨j', hj', hgj'⟩ := h1 k (by omega) hk2
        refine Fin.cases ?_ ?_ j' hj' hgj'
        · intro _ hg0'; omega
        · intro j'' hj'' hgj''
          exact ⟨j'', Fin.succ_lt_succ_iff.mp hj'', hgj''⟩))

theorem funToRGSFrom_left_inv :
    ∀ {rem nxt : ℕ} (r : RGSFrom rem nxt),
      funToRGSFrom (rgsFromToFun r) (rgsFromToFun_valid r) = r
  | 0, _, .nil _ => rfl
  | rem + 1, nxt, .old c rest => by
    simp only [rgsFromToFun, funToRGSFrom, Fin.cons_zero, c.isLt, ↓reduceDIte, Fin.eta]
    congr 1
    simpa [Fin.cons_succ] using funToRGSFrom_left_inv rest
  | rem + 1, nxt, .fresh rest => by
    have hnot : ¬ nxt < nxt := Nat.lt_irrefl nxt
    simp only [rgsFromToFun, funToRGSFrom, Fin.cons_zero, hnot, ↓reduceDIte]
    congr 1
    simpa [Fin.cons_succ] using funToRGSFrom_left_inv rest

theorem rgsFromToFun_right_inv :
    ∀ {rem nxt : ℕ} (g : Fin rem → ℕ) (hg : IsRGSSuffix rem nxt g),
      rgsFromToFun (funToRGSFrom g hg) = g
  | 0, _, g, _ => funext (fun i => Fin.elim0 i)
  | rem + 1, nxt, g, hg => by
    funext i
    simp only [funToRGSFrom]
    split_ifs with hlt
    · refine Fin.cases ?_ ?_ i
      · simp [rgsFromToFun]
      · intro j
        simp only [rgsFromToFun, Fin.cons_succ]
        exact congrFun (rgsFromToFun_right_inv (fun j => g j.succ) _) j
    · have hg0 : g 0 = nxt := by
        by_contra hne
        have hgt : nxt < g 0 := by omega
        obtain ⟨j', hj', _⟩ := (hg 0).1 nxt (le_refl _) hgt
        exact (Fin.not_lt_zero j' hj').elim
      refine Fin.cases ?_ ?_ i
      · simp [rgsFromToFun, hg0]
      · intro j
        simp only [rgsFromToFun, Fin.cons_succ]
        exact congrFun (rgsFromToFun_right_inv (fun j => g j.succ) _) j

/-- Exact bijection between `RGSFrom n 0` and `{f : Fin n → Fin n // IsRGS f}`. -/
def rgsEquiv (n : ℕ) : RGSFrom n 0 ≃ {f : Fin n → Fin n // IsRGS f} where
  toFun r :=
    ⟨fun i => ⟨rgsFromToFun r i, by simpa using (rgsFromToFun_valid r i).2⟩,
     fun i k hk => (rgsFromToFun_valid r i).1 k (Nat.zero_le k) hk⟩
  invFun f :=
    funToRGSFrom (fun i => (f.val i).val)
      ((isRGSSuffix_zero_iff n _).mpr ⟨f.property, fun i => (f.val i).isLt⟩)
  left_inv r := by
    dsimp
    convert funToRGSFrom_left_inv r
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrFun (rgsFromToFun_right_inv (fun j => (f.val j).val) _) i

theorem card_filter_isRGS (n : ℕ) :
    (univ.filter (IsRGS (n := n))).card = bellCount n 0 := by
  have h1 : (univ.filter (IsRGS (n := n))).card = Fintype.card {f : Fin n → Fin n // IsRGS f} := by
    rw [Fintype.card_subtype]
  rw [h1, ← Fintype.card_congr (rgsEquiv n), card_rgsFrom]

/-- Exact Bell number `B_10 = 115,975`. -/
theorem bell_10_card : (univ.filter (IsRGS (n := 10))).card = 115975 := by
  rw [card_filter_isRGS]
  rfl

/-- Exact Bell number `B_9 = 21,147`. -/
theorem bell_9_card : (univ.filter (IsRGS (n := 9))).card = 21147 := by
  rw [card_filter_isRGS]
  rfl

/-! ### Structural Pruning Lemmas Shared by Both `n = 10` and `n = 9` -/

private theorem rgs_prefix_five {n : ℕ} (hn : 5 ≤ n) {f : Fin n → Fin n}
    (hrgs : IsRGS f)
    (hdist : ({f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
      f ⟨3, by omega⟩, f ⟨4, by omega⟩} : Finset (Fin n)).card = 5) :
    (f ⟨0, by omega⟩).val = 0 ∧
    (f ⟨1, by omega⟩).val = 1 ∧
    (f ⟨2, by omega⟩).val = 2 ∧
    (f ⟨3, by omega⟩).val = 3 ∧
    (f ⟨4, by omega⟩).val = 4 := by
  have hbound : ∀ i : Fin n, (f i).val ≤ i.val := isRGS_lt_of_rgs hrgs
  have h0 : (f ⟨0, by omega⟩).val = 0 := Nat.eq_zero_of_le_zero (hbound ⟨0, by omega⟩)
  have hle1 : (f ⟨1, by omega⟩).val ≤ 1 := hbound ⟨1, by omega⟩
  have hle2 : (f ⟨2, by omega⟩).val ≤ 2 := hbound ⟨2, by omega⟩
  have hle3 : (f ⟨3, by omega⟩).val ≤ 3 := hbound ⟨3, by omega⟩
  have hle4 : (f ⟨4, by omega⟩).val ≤ 4 := hbound ⟨4, by omega⟩
  let s5 : Finset (Fin n) := {f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩,
    f ⟨3, by omega⟩, f ⟨4, by omega⟩}
  have hs5 : s5.card = 5 := hdist
  have hne : ∀ a b : Fin 5, a ≠ b → f ⟨a.val, by omega⟩ ≠ f ⟨b.val, by omega⟩ := by
    by_contra hex
    push Not at hex
    obtain ⟨a, b, hab, heq⟩ := hex
    have hsub : s5 ⊆ ((univ : Finset (Fin 5)).erase b).image (fun i => f ⟨i.val, by omega⟩) := by
      intro x hx
      simp only [s5, mem_insert, mem_singleton] at hx
      have himg (i : Fin 5) (hxi : x = f ⟨i.val, by omega⟩) :
          x ∈ ((univ : Finset (Fin 5)).erase b).image (fun j => f ⟨j.val, by omega⟩) := by
        by_cases hib : i = b
        · subst hib
          exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, heq.trans hxi.symm⟩
        · exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hib, mem_univ i⟩, hxi.symm⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact himg 0 rfl
      · exact himg 1 rfl
      · exact himg 2 rfl
      · exact himg 3 rfl
      · exact himg 4 rfl
    have hle := (card_le_card hsub).trans card_image_le
    have hc4 : ((univ : Finset (Fin 5)).erase b).card = 4 := by
      rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    omega
  have h1 : (f ⟨1, by omega⟩).val = 1 := by
    have hne01 : (f ⟨1, by omega⟩).val ≠ (f ⟨0, by omega⟩).val :=
      fun h => hne 1 0 (by decide) (Fin.ext h)
    omega
  have h2 : (f ⟨2, by omega⟩).val = 2 := by
    have hne02 : (f ⟨2, by omega⟩).val ≠ (f ⟨0, by omega⟩).val :=
      fun h => hne 2 0 (by decide) (Fin.ext h)
    have hne12 : (f ⟨2, by omega⟩).val ≠ (f ⟨1, by omega⟩).val :=
      fun h => hne 2 1 (by decide) (Fin.ext h)
    omega
  have h3 : (f ⟨3, by omega⟩).val = 3 := by
    have hne03 : (f ⟨3, by omega⟩).val ≠ (f ⟨0, by omega⟩).val :=
      fun h => hne 3 0 (by decide) (Fin.ext h)
    have hne13 : (f ⟨3, by omega⟩).val ≠ (f ⟨1, by omega⟩).val :=
      fun h => hne 3 1 (by decide) (Fin.ext h)
    have hne23 : (f ⟨3, by omega⟩).val ≠ (f ⟨2, by omega⟩).val :=
      fun h => hne 3 2 (by decide) (Fin.ext h)
    omega
  have h4 : (f ⟨4, by omega⟩).val = 4 := by
    have hne04 : (f ⟨4, by omega⟩).val ≠ (f ⟨0, by omega⟩).val :=
      fun h => hne 4 0 (by decide) (Fin.ext h)
    have hne14 : (f ⟨4, by omega⟩).val ≠ (f ⟨1, by omega⟩).val :=
      fun h => hne 4 1 (by decide) (Fin.ext h)
    have hne24 : (f ⟨4, by omega⟩).val ≠ (f ⟨2, by omega⟩).val :=
      fun h => hne 4 2 (by decide) (Fin.ext h)
    have hne34 : (f ⟨4, by omega⟩).val ≠ (f ⟨3, by omega⟩).val :=
      fun h => hne 4 3 (by decide) (Fin.ext h)
    omega
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Helper: if `|A ∪ B ∪ C ∪ D| = 8` where each of `A, B, C, D` has size `≤ 2`, then
`B` is disjoint from `A ∪ C`. -/
private theorem base8_disjoint_btk {α : Type*} [DecidableEq α] {A B C D : Finset α}
    (hA : A.card ≤ 2) (hB : B.card ≤ 2) (hC : C.card ≤ 2) (hD : D.card ≤ 2)
    (h8 : (A ∪ B ∪ C ∪ D).card = 8) :
    Disjoint B (A ∪ C) := by
  have h1 := card_union_le (A ∪ B ∪ C) D
  have h2 := card_union_le (A ∪ B) C
  have h3 := card_union_le A B
  have hAB : (A ∪ B).card = A.card + B.card := by omega
  have hdAB : Disjoint A B := by
    have := card_union_add_card_inter A B
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hABC : (A ∪ B ∪ C).card = (A ∪ B).card + C.card := by omega
  have hdABC : Disjoint (A ∪ B) C := by
    have := card_union_add_card_inter (A ∪ B) C
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact disjoint_union_right.mpr ⟨hdAB.symm, hdABC.mono_left subset_union_right⟩

/-- Shared structural lemma: for any `n ≥ 9`, an RGS `f : Fin n → Fin n` with prefix `(0,1,2,3,4)`,
pairwise distinct `f 5, f 6, f 7`, `s(2, 3) ∈ {s(f 5, f 7), s(f 6, f 7)}`, and
`{s(f 5, f 7), s(f 6, f 7)}` disjoint from `{s(0,2), s(1,2), s(0,3), s(1,3)}` forces
`((f 5).val, (f 6).val, (f 7).val)` into the 8 triples `{(2,4,3), (2,5,3), (3,4,2), (3,5,2),
(4,2,3), (4,3,2), (5,2,3), (5,3,2)}` and forces `(f 8).val ≤ 6`. -/
private theorem forced_567_and_8 {n : ℕ} (hn : 9 ≤ n) {f : Fin n → Fin n}
    (hrgs : IsRGS f)
    (hf0 : (f ⟨0, by omega⟩).val = 0)
    (hf1 : (f ⟨1, by omega⟩).val = 1)
    (hf2 : (f ⟨2, by omega⟩).val = 2)
    (hf3 : (f ⟨3, by omega⟩).val = 3)
    (hf4 : (f ⟨4, by omega⟩).val = 4)
    (h56 : f ⟨5, by omega⟩ ≠ f ⟨6, by omega⟩)
    (h57 : f ⟨5, by omega⟩ ≠ f ⟨7, by omega⟩)
    (h67 : f ⟨6, by omega⟩ ≠ f ⟨7, by omega⟩)
    (hfi : s(f ⟨2, by omega⟩, f ⟨3, by omega⟩) ∈
      ({s(f ⟨5, by omega⟩, f ⟨7, by omega⟩), s(f ⟨6, by omega⟩, f ⟨7, by omega⟩)} : Finset (Sym2 (Fin n))))
    (hdisj : Disjoint
      ({s(f ⟨5, by omega⟩, f ⟨7, by omega⟩), s(f ⟨6, by omega⟩, f ⟨7, by omega⟩)} : Finset (Sym2 (Fin n)))
      ({s(f ⟨0, by omega⟩, f ⟨2, by omega⟩), s(f ⟨1, by omega⟩, f ⟨2, by omega⟩)} ∪
       {s(f ⟨0, by omega⟩, f ⟨3, by omega⟩), s(f ⟨1, by omega⟩, f ⟨3, by omega⟩)})) :
    ((f ⟨5, by omega⟩).val, (f ⟨6, by omega⟩).val, (f ⟨7, by omega⟩).val) ∈
      [(2, 4, 3), (2, 5, 3), (3, 4, 2), (3, 5, 2),
       (4, 2, 3), (4, 3, 2), (5, 2, 3), (5, 3, 2)] ∧
    (f ⟨8, by omega⟩).val ≤ 6 := by
  have hnot01 : ∀ u : Fin n,
      s(u, f ⟨7, by omega⟩) ∈ ({s(f ⟨5, by omega⟩, f ⟨7, by omega⟩), s(f ⟨6, by omega⟩, f ⟨7, by omega⟩)} : Finset (Sym2 (Fin n))) →
      (f ⟨7, by omega⟩ = f ⟨2, by omega⟩ ∨ f ⟨7, by omega⟩ = f ⟨3, by omega⟩) → u.val ≠ 0 ∧ u.val ≠ 1 := by
    intro u hu h7
    constructor
    · intro hu0
      have hueq : u = f ⟨0, by omega⟩ := Fin.ext (hu0.trans hf0.symm)
      rw [hueq] at hu
      rcases h7 with h7 | h7
      · exact disjoint_left.mp hdisj hu (by rw [h7]; simp)
      · exact disjoint_left.mp hdisj hu (by rw [h7]; simp)
    · intro hu1
      have hueq : u = f ⟨1, by omega⟩ := Fin.ext (hu1.trans hf1.symm)
      rw [hueq] at hu
      rcases h7 with h7 | h7
      · exact disjoint_left.mp hdisj hu (by rw [h7]; simp)
      · exact disjoint_left.mp hdisj hu (by rw [h7]; simp)
  have h5_le5 : (f ⟨5, by omega⟩).val ≤ 5 := isRGS_lt_of_rgs hrgs ⟨5, by omega⟩
  have h6_le5_of (h5lt : (f ⟨5, by omega⟩).val ≤ 4) : (f ⟨6, by omega⟩).val ≤ 5 := by
    by_contra hgt
    obtain ⟨j, hj, hgj⟩ := hrgs ⟨6, by omega⟩ 5 (by omega)
    have hjlt : j.val < 6 := hj
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 by omega)
      with h | h | h | h | h | h
    · have hjEq : j = ⟨0, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨1, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨2, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨3, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨4, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨5, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
  have hne56 : (f ⟨5, by omega⟩).val ≠ (f ⟨6, by omega⟩).val := fun h => h56 (Fin.ext h)
  have hne57 : (f ⟨5, by omega⟩).val ≠ (f ⟨7, by omega⟩).val := fun h => h57 (Fin.ext h)
  have hne67 : (f ⟨6, by omega⟩).val ≠ (f ⟨7, by omega⟩).val := fun h => h67 (Fin.ext h)
  have h567 : ((f ⟨5, by omega⟩).val, (f ⟨6, by omega⟩).val, (f ⟨7, by omega⟩).val) ∈
      [(2, 4, 3), (2, 5, 3), (3, 4, 2), (3, 5, 2),
       (4, 2, 3), (4, 3, 2), (5, 2, 3), (5, 3, 2)] := by
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hfi
    rcases hfi with (⟨h25, h37⟩ | ⟨h27, h35⟩) | (⟨h26, h37⟩ | ⟨h27, h36⟩)
    · have hv5 : (f ⟨5, by omega⟩).val = 2 := by rw [← h25, hf2]
      have hv7 : (f ⟨7, by omega⟩).val = 3 := by rw [← h37, hf3]
      have h6le : (f ⟨6, by omega⟩).val ≤ 5 := h6_le5_of (by omega)
      have ⟨h6n0, h6n1⟩ := hnot01 (f ⟨6, by omega⟩) (by simp) (Or.inr h37.symm)
      rcases (show (f ⟨6, by omega⟩).val = 4 ∨ (f ⟨6, by omega⟩).val = 5 by omega) with hv6 | hv6 <;>
        simp [hv5, hv6, hv7]
    · have hv5 : (f ⟨5, by omega⟩).val = 3 := by rw [← h35, hf3]
      have hv7 : (f ⟨7, by omega⟩).val = 2 := by rw [← h27, hf2]
      have h6le : (f ⟨6, by omega⟩).val ≤ 5 := h6_le5_of (by omega)
      have ⟨h6n0, h6n1⟩ := hnot01 (f ⟨6, by omega⟩) (by simp) (Or.inl h27.symm)
      rcases (show (f ⟨6, by omega⟩).val = 4 ∨ (f ⟨6, by omega⟩).val = 5 by omega) with hv6 | hv6 <;>
        simp [hv5, hv6, hv7]
    · have hv6 : (f ⟨6, by omega⟩).val = 2 := by rw [← h26, hf2]
      have hv7 : (f ⟨7, by omega⟩).val = 3 := by rw [← h37, hf3]
      have ⟨h5n0, h5n1⟩ := hnot01 (f ⟨5, by omega⟩) (by simp) (Or.inr h37.symm)
      rcases (show (f ⟨5, by omega⟩).val = 4 ∨ (f ⟨5, by omega⟩).val = 5 by omega) with hv5 | hv5 <;>
        simp [hv5, hv6, hv7]
    · have hv6 : (f ⟨6, by omega⟩).val = 3 := by rw [← h36, hf3]
      have hv7 : (f ⟨7, by omega⟩).val = 2 := by rw [← h27, hf2]
      have ⟨h5n0, h5n1⟩ := hnot01 (f ⟨5, by omega⟩) (by simp) (Or.inl h27.symm)
      rcases (show (f ⟨5, by omega⟩).val = 4 ∨ (f ⟨5, by omega⟩).val = 5 by omega) with hv5 | hv5 <;>
        simp [hv5, hv6, hv7]
  have h567_le5 : (f ⟨5, by omega⟩).val ≤ 5 ∧ (f ⟨6, by omega⟩).val ≤ 5 ∧ (f ⟨7, by omega⟩).val ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h567
    rcases h567 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  have h8_le6 : (f ⟨8, by omega⟩).val ≤ 6 := by
    by_contra hgt
    obtain ⟨j, hj, hgj⟩ := hrgs ⟨8, by omega⟩ 6 (by omega)
    have hjlt : j.val < 8 := hj
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
        j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    · have hjEq : j = ⟨0, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨1, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨2, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨3, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨4, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨5, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨6, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
    · have hjEq : j = ⟨7, by omega⟩ := Fin.ext h; rw [hjEq] at hgj; omega
  exact ⟨h567, h8_le6⟩

/-! ### Exact Enumeration of All 28 Admissible 10-Role Partitions (0 Obstructions) -/

/-- Construct a `Fin 10 → Fin 10` from the 5 tail coordinates `(uk, vk, wk, xk, zk)`
after the forced prefix `(0, 1, 2, 3, 4)`. -/
def mk10 (uk vk wk xk zk : Fin 10) : Fin 10 → Fin 10 :=
  ![0, 1, 2, 3, 4, uk, vk, wk, xk, zk]

/-- The exact 28 admissible 10-role non-private restricted-growth strings. -/
def admissible10Tuples : List (Fin 10 × Fin 10 × Fin 10 × Fin 10 × Fin 10) :=
  [ (2, 4, 3, 5, 6), (2, 5, 3, 4, 6), (2, 5, 3, 6, 4), (2, 5, 3, 6, 7),
    (3, 4, 2, 5, 0), (3, 4, 2, 5, 1), (3, 4, 2, 5, 6),
    (3, 5, 2, 4, 0), (3, 5, 2, 4, 1), (3, 5, 2, 4, 6),
    (3, 5, 2, 6, 0), (3, 5, 2, 6, 1), (3, 5, 2, 6, 4), (3, 5, 2, 6, 7),
    (4, 2, 3, 5, 6),
    (4, 3, 2, 5, 0), (4, 3, 2, 5, 1), (4, 3, 2, 5, 6),
    (5, 2, 3, 4, 6), (5, 2, 3, 6, 4), (5, 2, 3, 6, 7),
    (5, 3, 2, 4, 0), (5, 3, 2, 4, 1), (5, 3, 2, 4, 6),
    (5, 3, 2, 6, 0), (5, 3, 2, 6, 1), (5, 3, 2, 6, 4), (5, 3, 2, 6, 7) ]

private def forcedTriples10 : List (Fin 10 × Fin 10 × Fin 10) :=
  [ (2, 4, 3), (2, 5, 3), (3, 4, 2), (3, 5, 2),
    (4, 2, 3), (4, 3, 2), (5, 2, 3), (5, 3, 2) ]

private def finsBelow7_10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6]
private def finsBelow8_10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem pruned10_complete_dec :
    forcedTriples10.all (fun t =>
      finsBelow7_10.all (fun xk =>
        finsBelow8_10.all (fun zk =>
          let f := mk10 t.1 t.2.1 t.2.2 xk zk
          !(decide (IsRGS f ∧ IsAdmissibleNonPrivate10 f)) ||
            admissible10Tuples.any (fun q => q == (t.1, t.2.1, t.2.2, xk, zk))))) = true := by
  decide

private theorem admissible10Tuples_all_valid :
    admissible10Tuples.all (fun q =>
      let f := mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      decide (IsRGS f ∧ IsAdmissibleNonPrivate10 f ∧ HasNonPrivateExchange10 f)) = true := by
  decide

private theorem admissible10Tuples_nodup : admissible10Tuples.Nodup := by decide
private theorem admissible10Tuples_length : admissible10Tuples.length = 28 := by decide

private theorem mk10_inj :
    Function.Injective (fun q : Fin 10 × Fin 10 × Fin 10 × Fin 10 × Fin 10 =>
      mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  intro q₁ q₂ h
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  have h8 := congrFun h 8
  have h9 := congrFun h 9
  rcases q₁ with ⟨a1, b1, c1, d1, e1⟩
  rcases q₂ with ⟨a2, b2, c2, d2, e2⟩
  simp only [mk10, Matrix.cons_val] at h5 h6 h7 h8 h9
  subst h5; subst h6; subst h7; subst h8; subst h9
  rfl

/-- Every admissible 10-role RGS equals `mk10 q` for some `q ∈ admissible10Tuples`. -/
theorem mem_admissible10_of_rgs {f : Fin 10 → Fin 10}
    (hrgs : IsRGS f) (hadm : IsAdmissibleNonPrivate10 f) :
    ∃ q ∈ admissible10Tuples, f = mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have ⟨hdist1, hdist2, _, hbase8, _, _, _, _, hfi⟩ := hadm
  obtain ⟨h0, h1, h2, h3, h4⟩ := rgs_prefix_five (by omega) hrgs hdist1
  have h567_ne : f 5 ≠ f 6 ∧ f 5 ≠ f 7 ∧ f 6 ≠ f 7 := by
    by_contra hnot
    have hle : ({f 5, f 6, f 7, f 8, f 9} : Finset (Fin 10)).card ≤ 4 := by
      rcases not_and_or.mp hnot with h56 | hrest
      · rw [not_not.mp h56]
        have : ({f 6, f 6, f 7, f 8, f 9} : Finset (Fin 10)) = {f 6, f 7, f 8, f 9} := by
          ext x; simp
        rw [this]
        have h1' := card_insert_le (f 6) ({f 7, f 8, f 9} : Finset (Fin 10))
        have h2' := card_insert_le (f 7) ({f 8, f 9} : Finset (Fin 10))
        have h3' : ({f 8, f 9} : Finset (Fin 10)).card ≤ 2 := card_le_two
        omega
      · rcases not_and_or.mp hrest with h57 | h67
        · rw [not_not.mp h57]
          have : ({f 7, f 6, f 7, f 8, f 9} : Finset (Fin 10)) = {f 6, f 7, f 8, f 9} := by
            ext x; simp
          rw [this]
          have h1' := card_insert_le (f 6) ({f 7, f 8, f 9} : Finset (Fin 10))
          have h2' := card_insert_le (f 7) ({f 8, f 9} : Finset (Fin 10))
          have h3' : ({f 8, f 9} : Finset (Fin 10)).card ≤ 2 := card_le_two
          omega
        · rw [not_not.mp h67]
          have : ({f 5, f 7, f 7, f 8, f 9} : Finset (Fin 10)) = {f 5, f 7, f 8, f 9} := by
            ext x; simp
          rw [this]
          have h1' := card_insert_le (f 5) ({f 7, f 8, f 9} : Finset (Fin 10))
          have h2' := card_insert_le (f 7) ({f 8, f 9} : Finset (Fin 10))
          have h3' : ({f 8, f 9} : Finset (Fin 10)).card ≤ 2 := card_le_two
          omega
    omega
  have hdisj := base8_disjoint_btk card_le_two card_le_two card_le_two card_le_two hbase8
  obtain ⟨h567_nat, h8_le6⟩ := forced_567_and_8 (by omega) hrgs h0 h1 h2 h3 h4
    h567_ne.1 h567_ne.2.1 h567_ne.2.2 hfi hdisj
  change (f 0).val = 0 at h0
  change (f 1).val = 1 at h1
  change (f 2).val = 2 at h2
  change (f 3).val = 3 at h3
  change (f 4).val = 4 at h4
  change ((f 5).val, (f 6).val, (f 7).val) ∈ _ at h567_nat
  change (f 8).val ≤ 6 at h8_le6
  have h567_mem : (f 5, f 6, f 7) ∈ forcedTriples10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h567_nat
    rcases h567_nat with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have ha : f 5 = 2 := Fin.ext a; have hb : f 6 = 4 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 2 := Fin.ext a; have hb : f 6 = 5 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 3 := Fin.ext a; have hb : f 6 = 4 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 3 := Fin.ext a; have hb : f 6 = 5 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 4 := Fin.ext a; have hb : f 6 = 2 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 4 := Fin.ext a; have hb : f 6 = 3 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 5 := Fin.ext a; have hb : f 6 = 2 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
    · have ha : f 5 = 5 := Fin.ext a; have hb : f 6 = 3 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples10, ha, hb, hc]
  have h567_le5 : (f 5).val ≤ 5 ∧ (f 6).val ≤ 5 ∧ (f 7).val ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h567_nat
    rcases h567_nat with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  have h9_le7 : (f 9).val ≤ 7 := by
    by_contra hgt
    obtain ⟨j, hj, hgj⟩ := hrgs 9 7 (by omega)
    have hjlt : j.val < 9 := hj
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨
        j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    · have : j = 0 := Fin.ext h; subst this; omega
    · have : j = 1 := Fin.ext h; subst this; omega
    · have : j = 2 := Fin.ext h; subst this; omega
    · have : j = 3 := Fin.ext h; subst this; omega
    · have : j = 4 := Fin.ext h; subst this; omega
    · have : j = 5 := Fin.ext h; subst this; omega
    · have : j = 6 := Fin.ext h; subst this; omega
    · have : j = 7 := Fin.ext h; subst this; omega
    · have : j = 8 := Fin.ext h; subst this; omega
  have hf8_mem : f 8 ∈ finsBelow7_10 := by
    rcases (show (f 8).val = 0 ∨ (f 8).val = 1 ∨ (f 8).val = 2 ∨ (f 8).val = 3 ∨
        (f 8).val = 4 ∨ (f 8).val = 5 ∨ (f 8).val = 6 by omega)
      with h | h | h | h | h | h | h
    · have : f 8 = 0 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 1 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 2 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 3 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 4 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 5 := Fin.ext h; simp [finsBelow7_10, this]
    · have : f 8 = 6 := Fin.ext h; simp [finsBelow7_10, this]
  have hf9_mem : f 9 ∈ finsBelow8_10 := by
    rcases (show (f 9).val = 0 ∨ (f 9).val = 1 ∨ (f 9).val = 2 ∨ (f 9).val = 3 ∨
        (f 9).val = 4 ∨ (f 9).val = 5 ∨ (f 9).val = 6 ∨ (f 9).val = 7 by omega)
      with h | h | h | h | h | h | h | h
    · have : f 9 = 0 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 1 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 2 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 3 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 4 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 5 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 6 := Fin.ext h; simp [finsBelow8_10, this]
    · have : f 9 = 7 := Fin.ext h; simp [finsBelow8_10, this]
  have hf_eq : f = mk10 (f 5) (f 6) (f 7) (f 8) (f 9) := by
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
    · exact Fin.ext h3
    · exact Fin.ext h4
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hdec := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pruned10_complete_dec
    (f 5, f 6, f 7) h567_mem) (f 8) hf8_mem) (f 9) hf9_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, beq_iff_eq] at hdec
  rcases hdec with hnot | ⟨q, hq, hqeq⟩
  · exact (hnot ⟨hf_eq ▸ hrgs, hf_eq ▸ hadm⟩).elim
  · refine ⟨q, hq, ?_⟩
    rw [hqeq]; exact hf_eq

/-- Exact admissible count for Case 1 (non-private, 10 roles): `28`. -/
theorem nonPrivate10_admissible_card :
    (univ.filter (fun f : Fin 10 → Fin 10 => IsRGS f ∧ IsAdmissibleNonPrivate10 f)).card = 28 := by
  let S : Finset (Fin 10 → Fin 10) :=
    (admissible10Tuples.map (fun q => mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).toFinset
  have hEq : univ.filter (fun f : Fin 10 → Fin 10 => IsRGS f ∧ IsAdmissibleNonPrivate10 f) = S := by
    ext f
    simp only [mem_filter, mem_univ, true_and, S, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hrgs, hadm⟩
      obtain ⟨q, hq, rfl⟩ := mem_admissible10_of_rgs hrgs hadm
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hv := List.all_eq_true.mp admissible10Tuples_all_valid q hq
      have ⟨h1, h2, _⟩ := of_decide_eq_true hv
      exact ⟨h1, h2⟩
  rw [hEq]
  have hnodup : (admissible10Tuples.map
      (fun q => mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)).Nodup :=
    admissible10Tuples_nodup.map mk10_inj
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, admissible10Tuples_length]

/-- Zero obstructions for Case 1 (non-private, 10 roles): every admissible RGS has a valid
2-for-3 exchange. -/
theorem nonPrivate10_no_obstruction :
    ∀ f : Fin 10 → Fin 10, IsRGS f → IsAdmissibleNonPrivate10 f → HasNonPrivateExchange10 f := by
  intro f hrgs hadm
  obtain ⟨q, hq, rfl⟩ := mem_admissible10_of_rgs hrgs hadm
  have hv := List.all_eq_true.mp admissible10Tuples_all_valid q hq
  exact (of_decide_eq_true hv).2.2

/-! ### Exact Enumeration of All 12 Admissible 9-Role Partitions (0 Obstructions) -/

/-- Construct a `Fin 9 → Fin 9` from the 4 tail coordinates `(uk, vk, wk, xk)`
after the forced prefix `(0, 1, 2, 3, 4)`. -/
def mk9 (uk vk wk xk : Fin 9) : Fin 9 → Fin 9 :=
  ![0, 1, 2, 3, 4, uk, vk, wk, xk]

/-- The exact 12 admissible 9-role root restricted-growth strings. -/
def admissible9Tuples : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [ (2, 4, 3, 5), (2, 5, 3, 4), (2, 5, 3, 6),
    (3, 4, 2, 5), (3, 5, 2, 4), (3, 5, 2, 6),
    (4, 2, 3, 5), (4, 3, 2, 5),
    (5, 2, 3, 4), (5, 2, 3, 6), (5, 3, 2, 4), (5, 3, 2, 6) ]

private def forcedTriples9 : List (Fin 9 × Fin 9 × Fin 9) :=
  [ (2, 4, 3), (2, 5, 3), (3, 4, 2), (3, 5, 2),
    (4, 2, 3), (4, 3, 2), (5, 2, 3), (5, 3, 2) ]

private def finsBelow7_9 : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6]

private theorem pruned9_complete_dec :
    forcedTriples9.all (fun t =>
      finsBelow7_9.all (fun xk =>
        let f := mk9 t.1 t.2.1 t.2.2 xk
        !(decide (IsRGS f ∧ IsAdmissibleRoot9 f)) ||
          admissible9Tuples.any (fun q => q == (t.1, t.2.1, t.2.2, xk)))) = true := by
  decide

private theorem admissible9Tuples_all_valid :
    admissible9Tuples.all (fun q =>
      let f := mk9 q.1 q.2.1 q.2.2.1 q.2.2.2
      decide (IsRGS f ∧ IsAdmissibleRoot9 f ∧ HasRootExchange9 f)) = true := by
  decide

private theorem admissible9Tuples_nodup : admissible9Tuples.Nodup := by decide
private theorem admissible9Tuples_length : admissible9Tuples.length = 12 := by decide

private theorem mk9_inj :
    Function.Injective (fun q : Fin 9 × Fin 9 × Fin 9 × Fin 9 =>
      mk9 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro q₁ q₂ h
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  have h8 := congrFun h 8
  rcases q₁ with ⟨a1, b1, c1, d1⟩
  rcases q₂ with ⟨a2, b2, c2, d2⟩
  simp only [mk9, Matrix.cons_val] at h5 h6 h7 h8
  subst h5; subst h6; subst h7; subst h8
  rfl

/-- Every admissible 9-role RGS equals `mk9 q` for some `q ∈ admissible9Tuples`. -/
theorem mem_admissible9_of_rgs {f : Fin 9 → Fin 9}
    (hrgs : IsRGS f) (hadm : IsAdmissibleRoot9 f) :
    ∃ q ∈ admissible9Tuples, f = mk9 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have ⟨hdist1, hdist2, _, hbase8, _, _, hfi⟩ := hadm
  obtain ⟨h0, h1, h2, h3, h4⟩ := rgs_prefix_five (by omega) hrgs hdist1
  have h567_ne : f 5 ≠ f 6 ∧ f 5 ≠ f 7 ∧ f 6 ≠ f 7 := by
    by_contra hnot
    have hle : ({f 5, f 6, f 7, f 8} : Finset (Fin 9)).card ≤ 3 := by
      rcases not_and_or.mp hnot with h56 | hrest
      · rw [not_not.mp h56]
        have : ({f 6, f 6, f 7, f 8} : Finset (Fin 9)) = {f 6, f 7, f 8} := by ext x; simp
        rw [this]
        have h1' := card_insert_le (f 6) ({f 7, f 8} : Finset (Fin 9))
        have h2' : ({f 7, f 8} : Finset (Fin 9)).card ≤ 2 := card_le_two
        omega
      · rcases not_and_or.mp hrest with h57 | h67
        · rw [not_not.mp h57]
          have : ({f 7, f 6, f 7, f 8} : Finset (Fin 9)) = {f 6, f 7, f 8} := by ext x; simp
          rw [this]
          have h1' := card_insert_le (f 6) ({f 7, f 8} : Finset (Fin 9))
          have h2' : ({f 7, f 8} : Finset (Fin 9)).card ≤ 2 := card_le_two
          omega
        · rw [not_not.mp h67]
          have : ({f 5, f 7, f 7, f 8} : Finset (Fin 9)) = {f 5, f 7, f 8} := by ext x; simp
          rw [this]
          have h1' := card_insert_le (f 5) ({f 7, f 8} : Finset (Fin 9))
          have h2' : ({f 7, f 8} : Finset (Fin 9)).card ≤ 2 := card_le_two
          omega
    omega
  have hdisj := base8_disjoint_btk card_le_two card_le_two card_le_two card_le_two hbase8
  obtain ⟨h567_nat, h8_le6⟩ := forced_567_and_8 (by omega) hrgs h0 h1 h2 h3 h4
    h567_ne.1 h567_ne.2.1 h567_ne.2.2 hfi hdisj
  change (f 0).val = 0 at h0
  change (f 1).val = 1 at h1
  change (f 2).val = 2 at h2
  change (f 3).val = 3 at h3
  change (f 4).val = 4 at h4
  change ((f 5).val, (f 6).val, (f 7).val) ∈ _ at h567_nat
  change (f 8).val ≤ 6 at h8_le6
  have h567_mem : (f 5, f 6, f 7) ∈ forcedTriples9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h567_nat
    rcases h567_nat with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have ha : f 5 = 2 := Fin.ext a; have hb : f 6 = 4 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 2 := Fin.ext a; have hb : f 6 = 5 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 3 := Fin.ext a; have hb : f 6 = 4 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 3 := Fin.ext a; have hb : f 6 = 5 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 4 := Fin.ext a; have hb : f 6 = 2 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 4 := Fin.ext a; have hb : f 6 = 3 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 5 := Fin.ext a; have hb : f 6 = 2 := Fin.ext b; have hc : f 7 = 3 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
    · have ha : f 5 = 5 := Fin.ext a; have hb : f 6 = 3 := Fin.ext b; have hc : f 7 = 2 := Fin.ext c
      simp [forcedTriples9, ha, hb, hc]
  have hf8_mem : f 8 ∈ finsBelow7_9 := by
    rcases (show (f 8).val = 0 ∨ (f 8).val = 1 ∨ (f 8).val = 2 ∨ (f 8).val = 3 ∨
        (f 8).val = 4 ∨ (f 8).val = 5 ∨ (f 8).val = 6 by omega)
      with h | h | h | h | h | h | h
    · have : f 8 = 0 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 1 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 2 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 3 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 4 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 5 := Fin.ext h; simp [finsBelow7_9, this]
    · have : f 8 = 6 := Fin.ext h; simp [finsBelow7_9, this]
  have hf_eq : f = mk9 (f 5) (f 6) (f 7) (f 8) := by
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
    · exact Fin.ext h3
    · exact Fin.ext h4
    · rfl
    · rfl
    · rfl
    · rfl
  have hdec := List.all_eq_true.mp (List.all_eq_true.mp pruned9_complete_dec
    (f 5, f 6, f 7) h567_mem) (f 8) hf8_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, beq_iff_eq] at hdec
  rcases hdec with hnot | ⟨q, hq, hqeq⟩
  · exact (hnot ⟨hf_eq ▸ hrgs, hf_eq ▸ hadm⟩).elim
  · refine ⟨q, hq, ?_⟩
    rw [hqeq]; exact hf_eq

/-- Exact admissible count for Case 2 (root, 9 roles): `12`. -/
theorem root9_admissible_card :
    (univ.filter (fun f : Fin 9 → Fin 9 => IsRGS f ∧ IsAdmissibleRoot9 f)).card = 12 := by
  let S : Finset (Fin 9 → Fin 9) :=
    (admissible9Tuples.map (fun q => mk9 q.1 q.2.1 q.2.2.1 q.2.2.2)).toFinset
  have hEq : univ.filter (fun f : Fin 9 → Fin 9 => IsRGS f ∧ IsAdmissibleRoot9 f) = S := by
    ext f
    simp only [mem_filter, mem_univ, true_and, S, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hrgs, hadm⟩
      obtain ⟨q, hq, rfl⟩ := mem_admissible9_of_rgs hrgs hadm
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hv := List.all_eq_true.mp admissible9Tuples_all_valid q hq
      have ⟨h1, h2, _⟩ := of_decide_eq_true hv
      exact ⟨h1, h2⟩
  rw [hEq]
  have hnodup : (admissible9Tuples.map (fun q => mk9 q.1 q.2.1 q.2.2.1 q.2.2.2)).Nodup :=
    admissible9Tuples_nodup.map mk9_inj
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, admissible9Tuples_length]

/-- Zero obstructions for Case 2 (root, 9 roles): every admissible RGS has a valid
2-for-3 exchange. -/
theorem root9_no_obstruction :
    ∀ f : Fin 9 → Fin 9, IsRGS f → IsAdmissibleRoot9 f → HasRootExchange9 f := by
  intro f hrgs hadm
  obtain ⟨q, hq, rfl⟩ := mem_admissible9_of_rgs hrgs hadm
  have hv := List.all_eq_true.mp admissible9Tuples_all_valid q hq
  exact (of_decide_eq_true hv).2.2

/-- **Proposition 11(iii) (Combined Two-Book Partition Theorem):**
Exhaustive verification across all `Bell_10 = 115,975` set partitions of 10 roles
(`28` admissible, `0` obstructions) and all `Bell_9 = 21,147` set partitions of 9 roles
(`12` admissible, `0` obstructions). -/
theorem prop_gadget_part_iii :
    (univ.filter (IsRGS (n := 10))).card = 115975 ∧
    (univ.filter (fun f : Fin 10 → Fin 10 => IsRGS f ∧ IsAdmissibleNonPrivate10 f)).card = 28 ∧
    (∀ f : Fin 10 → Fin 10, IsRGS f → IsAdmissibleNonPrivate10 f → HasNonPrivateExchange10 f) ∧
    (univ.filter (IsRGS (n := 9))).card = 21147 ∧
    (univ.filter (fun f : Fin 9 → Fin 9 => IsRGS f ∧ IsAdmissibleRoot9 f)).card = 12 ∧
    (∀ f : Fin 9 → Fin 9, IsRGS f → IsAdmissibleRoot9 f → HasRootExchange9 f) :=
  ⟨bell_10_card, nonPrivate10_admissible_card, nonPrivate10_no_obstruction,
   bell_9_card, root9_admissible_card, root9_no_obstruction⟩

end TwoBookPartitions

end TuzaBound
