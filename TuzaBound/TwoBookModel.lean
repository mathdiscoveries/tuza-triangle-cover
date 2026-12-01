/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.Basic.Geometry
public import TuzaBound.TwoBookPartitions
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Set partitions of the roles of two books, and a local model of the two-book exchange

`Setoid (Fin n)` is the type of set partitions of `n` roles. This file counts them for
`n = 10` and `n = 9`, counts the partitions that are admissible for two books, and proves that
every admissible configuration of vertices, in any vertex type, has three pairwise
edge-disjoint exchange triangles.

Roles `0, ..., 9` are `(uᵢ, vᵢ, xᵢ, yᵢ, zᵢ, uₖ, vₖ, xₖ, yₖ, zₖ)` in the notation of the paper;
the variables below are named `ui vi wi xi zi uk vk wk xk zk`. With nine roles `zₖ` is absent.
-/

@[expose] public section

namespace TuzaBound

open Finset

namespace TwoBookPartitions

/-! ### Set partitions and restricted-growth strings -/

/-- Restricted-growth strings with the same kernel are equal. -/
theorem IsRGS.eq_of_ker {n : ℕ} {f g : Fin n → Fin n} (hf : IsRGS f) (hg : IsRGS g)
    (h : ∀ i j, f i = f j ↔ g i = g j) : f = g := by
  have key : ∀ m : ℕ, ∀ i : Fin n, i.val = m → f i = g i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases lt_trichotomy (f i).val (g i).val with hlt | heq | hlt
      · obtain ⟨j, hj, hgj⟩ := hg i (f i).val hlt
        have hj' : j.val < m := by have : j.val < i.val := hj; omega
        have hfg : f j = g j := ih j.val hj' j rfl
        have h1 : f j = f i := Fin.ext (by rw [hfg, hgj])
        have h2 : g j = g i := (h j i).1 h1
        rw [← h2, ← hfg, h1]
      · exact Fin.ext heq
      · obtain ⟨j, hj, hfj⟩ := hf i (g i).val hlt
        have hj' : j.val < m := by have : j.val < i.val := hj; omega
        have hfg : f j = g j := ih j.val hj' j rfl
        have h1 : g j = g i := Fin.ext (by rw [← hfg, hfj])
        have h2 : f j = f i := (h j i).2 h1
        rw [← h2, hfg, h1]
  funext i
  exact key i.val i rfl

open Classical in
/-- The least element of the class of `i`. -/
noncomputable def classRep {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) : Fin n :=
  (univ.filter (fun j => r j i)).min' ⟨i, mem_filter.mpr ⟨mem_univ i, r.refl' i⟩⟩

theorem classRep_rel {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) : r (classRep r i) i := by
  classical
  have h := min'_mem (univ.filter (fun j => r j i))
    ⟨i, mem_filter.mpr ⟨mem_univ i, r.refl' i⟩⟩
  exact (mem_filter.mp h).2

theorem classRep_le {n : ℕ} (r : Setoid (Fin n)) {i j : Fin n} (h : r j i) :
    classRep r i ≤ j := by
  classical
  exact min'_le (univ.filter (fun j => r j i)) j (mem_filter.mpr ⟨mem_univ j, h⟩)

theorem classRep_eq_iff {n : ℕ} (r : Setoid (Fin n)) {i j : Fin n} :
    classRep r i = classRep r j ↔ r i j := by
  constructor
  · intro h
    have h1 := r.symm' (classRep_rel r i)
    rw [h] at h1
    exact r.trans' h1 (classRep_rel r j)
  · intro h
    refine le_antisymm ?_ ?_
    · exact classRep_le r (r.trans' (classRep_rel r j) (r.symm' h))
    · exact classRep_le r (r.trans' (classRep_rel r i) h)

theorem classRep_idem {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) :
    classRep r (classRep r i) = classRep r i :=
  (classRep_eq_iff r).2 (classRep_rel r i)

/-- The class representatives below the representative of `i`. -/
noncomputable def repsBelow {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => j < classRep r i ∧ classRep r j = j)

theorem mem_repsBelow {n : ℕ} {r : Setoid (Fin n)} {i j : Fin n} :
    j ∈ repsBelow r i ↔ j < classRep r i ∧ classRep r j = j := by
  simp [repsBelow]

theorem repsBelow_card_lt {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) :
    (repsBelow r i).card < n := by
  have hnot : classRep r i ∉ repsBelow r i := fun h => lt_irrefl _ (mem_repsBelow.1 h).1
  have hlt : (repsBelow r i).card < (univ : Finset (Fin n)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨subset_univ _, fun he => hnot (by rw [he]; exact mem_univ _)⟩)
  rwa [card_univ, Fintype.card_fin] at hlt

theorem repsBelow_card_lt_of_lt {n : ℕ} (r : Setoid (Fin n)) {i j : Fin n}
    (h : classRep r i < classRep r j) : (repsBelow r i).card < (repsBelow r j).card := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩)
  · obtain ⟨h1, h2⟩ := mem_repsBelow.1 hx
    exact mem_repsBelow.2 ⟨h1.trans h, h2⟩
  · have hm : classRep r i ∈ repsBelow r j := mem_repsBelow.2 ⟨h, classRep_idem r i⟩
    rw [← he] at hm
    exact lt_irrefl _ (mem_repsBelow.1 hm).1

/-- The restricted-growth string of a set partition: classes are numbered by first
occurrence. -/
noncomputable def rgsOf {n : ℕ} (r : Setoid (Fin n)) (i : Fin n) : Fin n :=
  ⟨(repsBelow r i).card, repsBelow_card_lt r i⟩

theorem rgsOf_eq_iff {n : ℕ} (r : Setoid (Fin n)) {i j : Fin n} :
    rgsOf r i = rgsOf r j ↔ r i j := by
  rw [← classRep_eq_iff r]
  constructor
  · intro h
    have hc : (repsBelow r i).card = (repsBelow r j).card := congrArg Fin.val h
    rcases lt_trichotomy (classRep r i) (classRep r j) with hlt | heq | hlt
    · have := repsBelow_card_lt_of_lt r hlt
      omega
    · exact heq
    · have := repsBelow_card_lt_of_lt r hlt
      omega
  · intro h
    apply Fin.ext
    change (repsBelow r i).card = (repsBelow r j).card
    unfold repsBelow
    rw [h]

theorem ker_rgsOf {n : ℕ} (r : Setoid (Fin n)) : Setoid.ker (rgsOf r) = r :=
  Setoid.ext fun _ _ => rgsOf_eq_iff r

theorem isRGS_rgsOf {n : ℕ} (r : Setoid (Fin n)) : IsRGS (rgsOf r) := by
  intro i k hk
  have hk' : k < (repsBelow r i).card := hk
  have hlab : ∀ x ∈ repsBelow r i, (repsBelow r x).card < (repsBelow r i).card := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_repsBelow.1 hx
    exact repsBelow_card_lt_of_lt r (by rw [h2]; exact h1)
  have hinj : Set.InjOn (fun x => (repsBelow r x).card)
      (repsBelow r i : Set (Fin n)) := by
    intro x hx y hy hxy
    have hx2 := (mem_repsBelow.1 (mem_coe.1 hx)).2
    have hy2 := (mem_repsBelow.1 (mem_coe.1 hy)).2
    have he : rgsOf r x = rgsOf r y := Fin.ext hxy
    have hr := (classRep_eq_iff r).2 ((rgsOf_eq_iff r).1 he)
    rw [hx2, hy2] at hr
    exact hr
  have himg : (repsBelow r i).image (fun x => (repsBelow r x).card)
      = range (repsBelow r i).card := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (hlab x hx)
    · exact le_of_eq (by rw [card_range, card_image_of_injOn hinj])
  have hmem : k ∈ (repsBelow r i).image (fun x => (repsBelow r x).card) := by
    rw [himg]
    exact mem_range.2 hk'
  obtain ⟨x, hx, hxk⟩ := mem_image.1 hmem
  refine ⟨x, ?_, hxk⟩
  exact lt_of_lt_of_le (mem_repsBelow.1 hx).1 (classRep_le r (r.refl' i))

/-- Restricted-growth strings of length `n` correspond to set partitions of `Fin n`: a string
goes to its kernel. -/
noncomputable def rgsEquivSetoid (n : ℕ) : {f : Fin n → Fin n // IsRGS f} ≃ Setoid (Fin n) where
  toFun f := Setoid.ker f.1
  invFun r := ⟨rgsOf r, isRGS_rgsOf r⟩
  left_inv f := by
    apply Subtype.ext
    change rgsOf (Setoid.ker f.1) = f.1
    refine IsRGS.eq_of_ker (isRGS_rgsOf _) f.2 fun i j => ?_
    exact rgsOf_eq_iff (Setoid.ker f.1)
  right_inv r := ker_rgsOf r

theorem rgsEquivSetoid_apply {n : ℕ} (f : {f : Fin n → Fin n // IsRGS f}) :
    rgsEquivSetoid n f = Setoid.ker f.1 := rfl

/-- Set partitions as families of blocks: `r ↦ r.classes` is a bijection from equivalence
relations onto families `C` with `Setoid.IsPartition C`. -/
noncomputable def setoidEquivPartition (α : Type*) : Setoid α ≃ {C : Set (Set α) // Setoid.IsPartition C} where
  toFun r := ⟨r.classes, Setoid.isPartition_classes r⟩
  invFun C := Setoid.mkClasses C.1 C.2.2
  left_inv r := Setoid.mkClasses_classes r
  right_inv C := Subtype.ext (Setoid.classes_mkClasses C.1 C.2)

/-- The number of set partitions of `Fin n`, as the recurrence `bellCount`. -/
theorem card_setoid_fin (n : ℕ) : Nat.card (Setoid (Fin n)) = bellCount n 0 := by
  rw [← Nat.card_congr (rgsEquivSetoid n), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_isRGS n

/-- **Proposition 11(iii), ten roles.** There are `115975` set partitions of ten roles, both as
equivalence relations and as families of nonempty blocks in which each role lies in exactly
one block. -/
theorem card_setPartitions_ten :
    Nat.card (Setoid (Fin 10)) = 115975 ∧
    Nat.card {C : Set (Set (Fin 10)) // Setoid.IsPartition C} = 115975 := by
  have h : Nat.card (Setoid (Fin 10)) = 115975 := by
    rw [card_setoid_fin]
    rfl
  exact ⟨h, by rw [← Nat.card_congr (setoidEquivPartition (Fin 10)), h]⟩

/-- **Proposition 11(iii), nine roles.** There are `21147` set partitions of nine roles, both as
equivalence relations and as families of nonempty blocks in which each role lies in exactly
one block. -/
theorem card_setPartitions_nine :
    Nat.card (Setoid (Fin 9)) = 21147 ∧
    Nat.card {C : Set (Set (Fin 9)) // Setoid.IsPartition C} = 21147 := by
  have h : Nat.card (Setoid (Fin 9)) = 21147 := by
    rw [card_setoid_fin]
    rfl
  exact ⟨h, by rw [← Nat.card_congr (setoidEquivPartition (Fin 9)), h]⟩

/-! ### Configurations of role vertices in any vertex type -/

/-- The two edges of the page `uvx` other than the spine `uv`. -/
def pageEdges {V : Type*} [DecidableEq V] (u v x : V) : Finset (Sym2 V) :=
  {s(u, x), s(v, x)}

/-- Case 1 admissibility of ten role vertices, which may coincide, in any vertex type. -/
def NonPrivateConfig {V : Type*} [DecidableEq V] (g : Fin 10 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8; let zk := g 9
  let base8 : Finset (Sym2 V) :=
    pageEdges ui vi wi ∪ pageEdges uk vk wk ∪ pageEdges ui vi xi ∪ pageEdges uk vk xk
  ({ui, vi, wi, xi, zi} : Finset V).card = 5 ∧
  ({uk, vk, wk, xk, zk} : Finset V).card = 5 ∧
  s(ui, vi) ≠ s(uk, vk) ∧
  base8.card = 8 ∧
  Disjoint (pageEdges ui vi zi) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  Disjoint (pageEdges uk vk zk) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  s(ui, vi) ∉ base8 ∪ pageEdges ui vi zi ∪ pageEdges uk vk zk ∧
  s(uk, vk) ∉ base8 ∪ pageEdges ui vi zi ∪ pageEdges uk vk zk ∧
  s(wi, xi) ∈ pageEdges uk vk wk

/-- Case 1 exchange: for `t` one of `uᵢ, vᵢ`, the cross triangle of book `i` on `t`, the third page
`Zᵢ`, and one of the second page `Qₖ` and the third page `Zₖ` are pairwise edge-disjoint. -/
def NonPrivateExchange {V : Type*} [DecidableEq V] (g : Fin 10 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let xk := g 8; let zk := g 9
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk zk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk zk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk zk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk zk))

/-- Case 2 admissibility of nine role vertices, which may coincide, in any vertex type. -/
def RootConfig {V : Type*} [DecidableEq V] (g : Fin 9 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8
  let base8 : Finset (Sym2 V) :=
    pageEdges ui vi wi ∪ pageEdges uk vk wk ∪ pageEdges ui vi xi ∪ pageEdges uk vk xk
  ({ui, vi, wi, xi, zi} : Finset V).card = 5 ∧
  ({uk, vk, wk, xk} : Finset V).card = 4 ∧
  ({s(ui, vi), s(uk, vk), s(wk, xk)} : Finset (Sym2 V)).card = 3 ∧
  base8.card = 8 ∧
  Disjoint (pageEdges ui vi zi) (pageEdges ui vi wi ∪ pageEdges uk vk wk) ∧
  Disjoint ({s(ui, vi), s(uk, vk), s(wk, xk)} : Finset (Sym2 V))
    (base8 ∪ pageEdges ui vi zi) ∧
  s(wi, xi) ∈ pageEdges uk vk wk

/-- Case 2 exchange: for `t` one of `uᵢ, vᵢ`, the cross triangle of book `i` on `t`, the third page
`Zᵢ`, and one of the second page `Qₖ` and the two cross triangles of book `k` are pairwise
edge-disjoint. -/
def RootExchange {V : Type*} [DecidableEq V] (g : Fin 9 → V) : Prop :=
  let ui := g 0; let vi := g 1; let wi := g 2; let xi := g 3; let zi := g 4
  let uk := g 5; let vk := g 6; let wk := g 7; let xk := g 8
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges uk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk wk xk)) ∨
  (Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges ui wi xi) (triangleEdges vk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges vk wk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk vk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk vk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges uk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges uk wk xk)) ∨
  (Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi) ∧
    Disjoint (triangleEdges vi wi xi) (triangleEdges vk wk xk) ∧
    Disjoint (triangleEdges ui vi zi) (triangleEdges vk wk xk))

instance {V : Type*} [DecidableEq V] : DecidablePred (NonPrivateConfig (V := V)) := fun _ => by
  unfold NonPrivateConfig; infer_instance

instance {V : Type*} [DecidableEq V] : DecidablePred (NonPrivateExchange (V := V)) := fun _ => by
  unfold NonPrivateExchange; infer_instance

instance {V : Type*} [DecidableEq V] : DecidablePred (RootConfig (V := V)) := fun _ => by
  unfold RootConfig; infer_instance

instance {V : Type*} [DecidableEq V] : DecidablePred (RootExchange (V := V)) := fun _ => by
  unfold RootExchange; infer_instance

/-! ### Invariance under injective relabelling -/

section Relabel

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem pageEdges_map (φ : V → W) (a b c : V) :
    pageEdges (φ a) (φ b) (φ c) = (pageEdges a b c).image (Sym2.map φ) := by
  simp [pageEdges, image_insert, Sym2.map_mk]

private theorem triangleEdges_map (φ : V → W) (a b c : V) :
    triangleEdges (φ a) (φ b) (φ c) = (triangleEdges a b c).image (Sym2.map φ) := by
  simp [triangleEdges, image_insert, Sym2.map_mk]

private theorem triple_map (φ : V → W) (a b c d e f : V) :
    ({s(φ a, φ b), s(φ c, φ d), s(φ e, φ f)} : Finset (Sym2 W))
      = ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 V)).image (Sym2.map φ) := by
  simp [image_insert, Sym2.map_mk]

private theorem four_map (φ : V → W) (a b c d : V) :
    ({φ a, φ b, φ c, φ d} : Finset W) = ({a, b, c, d} : Finset V).image φ := by
  simp [image_insert]

private theorem five_map (φ : V → W) (a b c d e : V) :
    ({φ a, φ b, φ c, φ d, φ e} : Finset W) = ({a, b, c, d, e} : Finset V).image φ := by
  simp [image_insert]

private theorem edge_map_mem {φ : V → W} (hφ : Function.Injective φ) (a b : V) (S : Finset (Sym2 V)) :
    s(φ a, φ b) ∈ S.image (Sym2.map φ) ↔ s(a, b) ∈ S := by
  have h := (Sym2.map.injective hφ).mem_finset_image (s := S) (a := s(a, b))
  exact h

private theorem edge_map_eq {φ : V → W} (hφ : Function.Injective φ) (a b c d : V) :
    s(φ a, φ b) = s(φ c, φ d) ↔ s(a, b) = s(c, d) := by
  have h := (Sym2.map.injective hφ).eq_iff (a := s(a, b)) (b := s(c, d))
  exact h

/-- Case 1 admissibility depends only on which role vertices coincide. -/
theorem nonPrivateConfig_comp_iff (φ : V → W) (hφ : Function.Injective φ) (g : Fin 10 → V) :
    NonPrivateConfig (φ ∘ g) ↔ NonPrivateConfig g := by
  simp only [NonPrivateConfig, Function.comp_apply, pageEdges_map φ, five_map φ, ← image_union,
    card_image_of_injective _ hφ, card_image_of_injective _ (Sym2.map.injective hφ),
    disjoint_image (Sym2.map.injective hφ), edge_map_mem hφ, edge_map_eq hφ, ne_eq]

/-- The Case 1 exchange depends only on which role vertices coincide. -/
theorem nonPrivateExchange_comp_iff (φ : V → W) (hφ : Function.Injective φ) (g : Fin 10 → V) :
    NonPrivateExchange (φ ∘ g) ↔ NonPrivateExchange g := by
  simp only [NonPrivateExchange, Function.comp_apply, triangleEdges_map φ,
    disjoint_image (Sym2.map.injective hφ)]

/-- Case 2 admissibility depends only on which role vertices coincide. -/
theorem rootConfig_comp_iff (φ : V → W) (hφ : Function.Injective φ) (g : Fin 9 → V) :
    RootConfig (φ ∘ g) ↔ RootConfig g := by
  simp only [RootConfig, Function.comp_apply, pageEdges_map φ, five_map φ, four_map φ, triple_map φ,
    ← image_insert, ← image_union, card_image_of_injective _ hφ,
    card_image_of_injective _ (Sym2.map.injective hφ),
    disjoint_image (Sym2.map.injective hφ), edge_map_mem hφ]

/-- The Case 2 exchange depends only on which role vertices coincide. -/
theorem rootExchange_comp_iff (φ : V → W) (hφ : Function.Injective φ) (g : Fin 9 → V) :
    RootExchange (φ ∘ g) ↔ RootExchange g := by
  simp only [RootExchange, Function.comp_apply, triangleEdges_map φ,
    disjoint_image (Sym2.map.injective hφ)]

end Relabel

/-! ### Set partitions as configurations -/

/-- The roles as vertices of the quotient: two roles share a vertex when they share a block. -/
def partitionMap {n : ℕ} (r : Setoid (Fin n)) : Fin n → Quotient r :=
  fun i => Quotient.mk r i

open Classical in
/-- The set partition `r` of ten roles is admissible in Case 1. -/
def PartitionNonPrivateConfig (r : Setoid (Fin 10)) : Prop := NonPrivateConfig (partitionMap r)

open Classical in
/-- The set partition `r` of ten roles has a Case 1 exchange. -/
def PartitionNonPrivateExchange (r : Setoid (Fin 10)) : Prop :=
  NonPrivateExchange (partitionMap r)

open Classical in
/-- The set partition `r` of nine roles is admissible in Case 2. -/
def PartitionRootConfig (r : Setoid (Fin 9)) : Prop := RootConfig (partitionMap r)

open Classical in
/-- The set partition `r` of nine roles has a Case 2 exchange. -/
def PartitionRootExchange (r : Setoid (Fin 9)) : Prop := RootExchange (partitionMap r)

theorem partitionNonPrivateConfig_ker {V : Type*} [DecidableEq V] (g : Fin 10 → V) :
    PartitionNonPrivateConfig (Setoid.ker g) ↔ NonPrivateConfig g := by
  classical
  have h := nonPrivateConfig_comp_iff (Setoid.kerLift g) (Setoid.kerLift_injective g)
    (partitionMap (Setoid.ker g))
  have hc : Setoid.kerLift g ∘ partitionMap (Setoid.ker g) = g := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionNonPrivateConfig
  convert h.symm

theorem partitionNonPrivateExchange_ker {V : Type*} [DecidableEq V] (g : Fin 10 → V) :
    PartitionNonPrivateExchange (Setoid.ker g) ↔ NonPrivateExchange g := by
  classical
  have h := nonPrivateExchange_comp_iff (Setoid.kerLift g) (Setoid.kerLift_injective g)
    (partitionMap (Setoid.ker g))
  have hc : Setoid.kerLift g ∘ partitionMap (Setoid.ker g) = g := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionNonPrivateExchange
  convert h.symm

theorem partitionRootConfig_ker {V : Type*} [DecidableEq V] (g : Fin 9 → V) :
    PartitionRootConfig (Setoid.ker g) ↔ RootConfig g := by
  classical
  have h := rootConfig_comp_iff (Setoid.kerLift g) (Setoid.kerLift_injective g)
    (partitionMap (Setoid.ker g))
  have hc : Setoid.kerLift g ∘ partitionMap (Setoid.ker g) = g := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionRootConfig
  convert h.symm

theorem partitionRootExchange_ker {V : Type*} [DecidableEq V] (g : Fin 9 → V) :
    PartitionRootExchange (Setoid.ker g) ↔ RootExchange g := by
  classical
  have h := rootExchange_comp_iff (Setoid.kerLift g) (Setoid.kerLift_injective g)
    (partitionMap (Setoid.ker g))
  have hc : Setoid.kerLift g ∘ partitionMap (Setoid.ker g) = g := funext fun _ => rfl
  rw [hc] at h
  unfold PartitionRootExchange
  convert h.symm

theorem isAdmissibleNonPrivate10_iff (f : Fin 10 → Fin 10) :
    IsAdmissibleNonPrivate10 f ↔ NonPrivateConfig f := Iff.rfl

theorem isAdmissibleRoot9_iff (f : Fin 9 → Fin 9) :
    IsAdmissibleRoot9 f ↔ RootConfig f := Iff.rfl

private theorem card_filter_subtype {n : ℕ} (p : (Fin n → Fin n) → Prop) [DecidablePred p] :
    Nat.card {f : Fin n → Fin n // p f} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Proposition 11(iii), Case 1 count.** Exactly `28` of the set partitions of ten roles are
admissible. -/
theorem card_nonPrivate_admissible :
    Nat.card {r : Setoid (Fin 10) // PartitionNonPrivateConfig r} = 28 := by
  have e : {x : {f : Fin 10 → Fin 10 // IsRGS f} // IsAdmissibleNonPrivate10 x.1} ≃
      {r : Setoid (Fin 10) // PartitionNonPrivateConfig r} :=
    (rgsEquivSetoid 10).subtypeEquiv fun f =>
      (isAdmissibleNonPrivate10_iff f.1).trans (partitionNonPrivateConfig_ker f.1).symm
  exact (Nat.card_congr e).symm.trans
    ((Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (IsRGS (n := 10)) IsAdmissibleNonPrivate10)).trans
      ((card_filter_subtype (fun f : Fin 10 → Fin 10 => IsRGS f ∧ IsAdmissibleNonPrivate10 f)).trans
        nonPrivate10_admissible_card))

/-- **Proposition 11(iii), Case 2 count.** Exactly `12` of the set partitions of nine roles are
admissible. -/
theorem card_root_admissible :
    Nat.card {r : Setoid (Fin 9) // PartitionRootConfig r} = 12 := by
  have e : {x : {f : Fin 9 → Fin 9 // IsRGS f} // IsAdmissibleRoot9 x.1} ≃
      {r : Setoid (Fin 9) // PartitionRootConfig r} :=
    (rgsEquivSetoid 9).subtypeEquiv fun f =>
      (isAdmissibleRoot9_iff f.1).trans (partitionRootConfig_ker f.1).symm
  exact (Nat.card_congr e).symm.trans
    ((Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (IsRGS (n := 9)) IsAdmissibleRoot9)).trans
      ((card_filter_subtype (fun f : Fin 9 → Fin 9 => IsRGS f ∧ IsAdmissibleRoot9 f)).trans
        root9_admissible_card))

private theorem tuples10_exchange :
    admissible10Tuples.all (fun q =>
      decide (NonPrivateExchange (mk10 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))) = true := by
  decide

private theorem tuples9_exchange :
    admissible9Tuples.all (fun q =>
      decide (RootExchange (mk9 q.1 q.2.1 q.2.2.1 q.2.2.2))) = true := by
  decide

/-- **Proposition 11(iii), Case 1, no obstruction, any vertex type.** Every admissible
configuration of ten role vertices has a Case 1 exchange. -/
theorem nonPrivate_exchange {V : Type*} [DecidableEq V] (g : Fin 10 → V)
    (h : NonPrivateConfig g) : NonPrivateExchange g := by
  obtain ⟨f, hf⟩ := (rgsEquivSetoid 10).surjective (Setoid.ker g)
  rw [rgsEquivSetoid_apply] at hf
  have hadm : NonPrivateConfig f.1 := by
    rw [← partitionNonPrivateConfig_ker, hf, partitionNonPrivateConfig_ker]
    exact h
  obtain ⟨q, hq, hfq⟩ := mem_admissible10_of_rgs f.2 hadm
  have hex : NonPrivateExchange f.1 := by
    rw [hfq]
    exact of_decide_eq_true (List.all_eq_true.mp tuples10_exchange q hq)
  rw [← partitionNonPrivateExchange_ker, ← hf, partitionNonPrivateExchange_ker]
  exact hex

/-- **Proposition 11(iii), Case 1, no obstruction.** Every admissible set partition of ten roles
has a Case 1 exchange. -/
theorem nonPrivate_no_obstruction (r : Setoid (Fin 10)) (h : PartitionNonPrivateConfig r) :
    PartitionNonPrivateExchange r := by
  classical
  unfold PartitionNonPrivateConfig at h
  unfold PartitionNonPrivateExchange
  convert nonPrivate_exchange (partitionMap r) (by convert h)

/-- **Proposition 11(iii), Case 2, no obstruction, any vertex type.** Every admissible
configuration of nine role vertices has a Case 2 exchange. -/
theorem root_exchange {V : Type*} [DecidableEq V] (g : Fin 9 → V)
    (h : RootConfig g) : RootExchange g := by
  obtain ⟨f, hf⟩ := (rgsEquivSetoid 9).surjective (Setoid.ker g)
  rw [rgsEquivSetoid_apply] at hf
  have hadm : RootConfig f.1 := by
    rw [← partitionRootConfig_ker, hf, partitionRootConfig_ker]
    exact h
  obtain ⟨q, hq, hfq⟩ := mem_admissible9_of_rgs f.2 hadm
  have hex : RootExchange f.1 := by
    rw [hfq]
    exact of_decide_eq_true (List.all_eq_true.mp tuples9_exchange q hq)
  rw [← partitionRootExchange_ker, ← hf, partitionRootExchange_ker]
  exact hex

/-- **Proposition 11(iii), Case 2, no obstruction.** Every admissible set partition of nine roles
has a Case 2 exchange. -/
theorem root_no_obstruction (r : Setoid (Fin 9)) (h : PartitionRootConfig r) :
    PartitionRootExchange r := by
  classical
  unfold PartitionRootConfig at h
  unfold PartitionRootExchange
  convert root_exchange (partitionMap r) (by convert h)

/-- **Proposition 11(iii) for set partitions.** Of the `115975` set partitions of ten roles, `28` are
admissible in Case 1 and each of these has a Case 1 exchange; of the `21147` set partitions of nine
roles, `12` are admissible in Case 2 and each of these has a Case 2 exchange. Set partitions are
equivalence relations, and also families of blocks in the two totals. -/
theorem prop11_iii :
    (Nat.card (Setoid (Fin 10)) = 115975 ∧
      Nat.card {C : Set (Set (Fin 10)) // Setoid.IsPartition C} = 115975 ∧
      Nat.card {r : Setoid (Fin 10) // PartitionNonPrivateConfig r} = 28 ∧
      ∀ r : Setoid (Fin 10), PartitionNonPrivateConfig r → PartitionNonPrivateExchange r) ∧
    (Nat.card (Setoid (Fin 9)) = 21147 ∧
      Nat.card {C : Set (Set (Fin 9)) // Setoid.IsPartition C} = 21147 ∧
      Nat.card {r : Setoid (Fin 9) // PartitionRootConfig r} = 12 ∧
      ∀ r : Setoid (Fin 9), PartitionRootConfig r → PartitionRootExchange r) :=
  ⟨⟨card_setPartitions_ten.1, card_setPartitions_ten.2, card_nonPrivate_admissible,
      nonPrivate_no_obstruction⟩,
    ⟨card_setPartitions_nine.1, card_setPartitions_nine.2, card_root_admissible,
      root_no_obstruction⟩⟩

end TwoBookPartitions

end TuzaBound
