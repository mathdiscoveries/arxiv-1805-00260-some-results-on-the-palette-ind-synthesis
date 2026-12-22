/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.TutteFactor
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.Theorem4
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The (3,5) dichotomy and Tutte reduction -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 1: Exact Unrestricted Dichotomy (`C2`) -/

section ExactDichotomy

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

lemma toMultigraph_subDeg_inl (G : BipMultigraph X Y E) (F : Finset E) (x : X) :
    G.toMultigraph.subDeg F (Sum.inl x) = G.subDegL F x := by
  unfold Multigraph.subDeg BipMultigraph.subDegL
  congr 1; ext e; simp [toMultigraph_isIncident_inl]

lemma toMultigraph_subDeg_inr (G : BipMultigraph X Y E) (F : Finset E) (y : Y) :
    G.toMultigraph.subDeg F (Sum.inr y) = G.subDegR F y := by
  unfold Multigraph.subDeg BipMultigraph.subDegR
  congr 1; ext e; simp [toMultigraph_isIncident_inr]

/-- Equivalence of `(iii-a)` (`HasSpanningEvenCover`) and `(iii-b)` (`HasDisjointCycleCoverOfY`). -/
theorem hasSpanningEvenCover_iff_hasDisjointCycleCoverOfY (G : BipMultigraph X Y E) :
    G.HasSpanningEvenCover ↔ G.HasDisjointCycleCoverOfY := by
  constructor
  · rintro ⟨F, hFY, hFX⟩
    have hdeg : ∀ v : X ⊕ Y, G.toMultigraph.subDeg F v = 0 ∨ G.toMultigraph.subDeg F v = 2 := by
      rintro (x | y)
      · rw [toMultigraph_subDeg_inl]; exact hFX x
      · rw [toMultigraph_subDeg_inr]; exact Or.inr (hFY y)
    obtain ⟨k, cs, hdisj, hcov⟩ :=
      hasDisjointCyclesCovering_of_deg_zero_or_two G.toMultigraph F.card F le_rfl hdeg
    let liftC : G.toMultigraph.CycleIn F → G.toMultigraph.CycleIn Finset.univ := fun c => {
      len := c.len
      two_le := c.two_le
      verts := c.verts
      edges := c.edges
      verts_inj := c.verts_inj
      edges_inj := c.edges_inj
      edges_mem := fun _ => Finset.mem_univ _
      inc := c.inc
    }
    refine ⟨k, fun i => liftC (cs i), fun i j hij => hdisj i j hij, fun v hv => ?_⟩
    cases v with
    | inl x => simp at hv
    | inr y =>
      have hy2 : G.toMultigraph.subDeg F (Sum.inr y) = 2 := by
        rw [toMultigraph_subDeg_inr]; exact hFY y
      obtain ⟨i, hi⟩ := hcov (Sum.inr y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩)
      exact ⟨i, hi⟩
  · intro hcyc
    obtain ⟨F, _, hcov, hdeg⟩ :=
      exists_deg_zero_or_two_of_disjoint_cycles G.toMultigraph Finset.univ
        (Finset.univ.image Sum.inr) hcyc
    refine ⟨F, fun y => ?_, fun x => ?_⟩
    · rw [← toMultigraph_subDeg_inr]
      exact hcov (Sum.inr y) (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ y))
    · rw [← toMultigraph_subDeg_inl]
      exact hdeg (Sum.inl x)

/-- Equivalence of `(iii-a)` (`HasSpanningEvenCover`) and `(iii-c)` (`HasSpanningRegularPlus 2`). -/
theorem hasSpanningEvenCover_iff_hasSpanningRegularPlus_two (G : BipMultigraph X Y E) :
    G.HasSpanningEvenCover ↔ G.HasSpanningRegularPlus 2 := by
  constructor
  · rintro ⟨F, hFY, hFX⟩
    refine ⟨F, Finset.univ.filter (fun x : X => G.subDegL F x = 0), hFY, fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hFX x with h | h <;> simp [h]
  · rintro ⟨F, L, hFY, hFX⟩
    refine ⟨F, hFY, fun x => ?_⟩
    have hx := hFX x
    by_cases h : x ∈ L
    · rw [ite_eq_left h] at hx; left; omega
    · rw [ite_eq_right h] at hx; right; omega

set_option maxHeartbeats 800000 in
/-- `(iii-a) → (ii)`: A spanning even cover `F` yields a proper `5`-coloring with `5` palettes. -/
lemma exists_proper_5_col_5_palettes_of_even_cover (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (heven : G.HasSpanningEvenCover) :
    ∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = 5 := by
  rcases heven with ⟨F, hFY, hFX⟩
  have hFX_le2 : ∀ x : X, G.subDegL F x ≤ 2 := fun x => by rcases hFX x with h0 | h2 <;> omega
  have hFY_le2 : ∀ y : Y, G.subDegR F y ≤ 2 := fun y => (hFY y).le
  obtain ⟨φ₁, hφ₁⟩ := konig_subgraph_coloring G F 2 hFX_le2 hFY_le2
  let Fc : Finset E := Finset.univ \ F
  have hdegL_split : ∀ x : X, G.subDegL F x + G.subDegL Fc x = 3 := by
    intro x
    have hsum : G.subDegL F x + G.subDegL Fc x = G.degL x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Fc, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hsum, hG.2.2.1 x]
  have hdegR_split : ∀ y : Y, G.subDegR F y + G.subDegR Fc y = 5 := by
    intro y
    have hsum : G.subDegR F y + G.subDegR Fc y = G.degR y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Fc, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hsum, hG.2.2.2 y]
  have hFcX_le3 : ∀ x : X, G.subDegL Fc x ≤ 3 := fun x => by have := hdegL_split x; omega
  have hFcY_le3 : ∀ y : Y, G.subDegR Fc y ≤ 3 := fun y => by
    have := hdegR_split y; have := hFY y; omega
  obtain ⟨φ₂, hφ₂⟩ := konig_subgraph_coloring G Fc 3 hFcX_le3 hFcY_le3
  let φ : E → Fin 5 := fun e =>
    if h : e ∈ F then ⟨(φ₁ ⟨e, h⟩).1, by have := (φ₁ ⟨e, h⟩).2; omega⟩
    else ⟨2 + (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1, by
      have := (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2; omega⟩
  have hφ : G.IsProperColoring φ := by
    rw [isProperColoring_iff]
    intro e₁ e₂ hne hor
    by_cases h1 : e₁ ∈ F <;> by_cases h2 : e₂ ∈ F
    · simp only [φ, dite_eq_left h1, dite_eq_left h2]
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact hφ₁ ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) hor (Fin.ext hval)
    · simp only [φ, dite_eq_left h1, dite_eq_right h2]
      intro hEq
      have hval := congrArg Fin.val hEq
      have hlt := (φ₁ ⟨e₁, h1⟩).2
      dsimp at hval; omega
    · simp only [φ, dite_eq_right h1, dite_eq_left h2]
      intro hEq
      have hval := congrArg Fin.val hEq
      have hlt := (φ₁ ⟨e₂, h2⟩).2
      dsimp at hval; omega
    · simp only [φ, dite_eq_right h1, dite_eq_right h2]
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact hφ₂ ⟨e₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩
        ⟨e₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
        (fun h => hne (congrArg Subtype.val h)) hor (Fin.ext (by omega))
  let colEq : DecidableEq (Fin 5) := fun a b => propDecidable (a = b)
  let Allowed : Finset (Finset (Fin 5)) :=
    {Finset.univ, {2, 3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}}
  have hsub : G.palettes φ ⊆ Allowed := by
    intro S hS
    rw [palettes_eq_union] at hS
    rcases Finset.mem_union.mp hS with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨x, _, rfl⟩
      have hcard3 : (G.paletteL φ x).card = 3 :=
        (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      rcases hFX x with h0 | h2
      · have hsub234 : G.paletteL φ x ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
          have heL : G.left e = x := (Finset.mem_filter.mp he).2
          have henotF : e ∉ F := by
            intro heF
            have hpos : 0 < G.subDegL F x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, heL⟩⟩
            omega
          simp only [φ, dite_eq_right henotF, Finset.mem_insert, Finset.mem_singleton]
          have hlt := (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotF⟩⟩).2
          have hv : (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotF⟩⟩).1 = 0 ∨
              (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotF⟩⟩).1 = 1 ∨
              (φ₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotF⟩⟩).1 = 2 := by omega
          rcases hv with hv | hv | hv
          · left; ext; simp [hv]
          · right; left; ext; simp [hv]
          · right; right; ext; simp [hv]
        have hEq : G.paletteL φ x = {2, 3, 4} :=
          Finset.eq_of_subset_of_card_le hsub234 (by
            rw [hcard3]
            exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (by simp)) 1))
        rw [hEq]; simp [Allowed]
      · -- d_F(x) = 2, d_{Fc}(x) = 1: two edges in F get {0, 1}, one edge in Fc gets c ∈ {2, 3, 4}
        have hFc1 : G.subDegL Fc x = 1 := by have := hdegL_split x; omega
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold BipMultigraph.subDegL at hFc1; omega :
          0 < (Fc.filter (fun e => G.left e = x)).card)
        rcases Finset.mem_filter.mp he₀ with ⟨he₀Fc, he₀L⟩
        have he₀notF : e₀ ∉ F := (Finset.mem_sdiff.mp he₀Fc).2
        have hsub01c : G.paletteL φ x ⊆ ({0, 1, φ e₀} : Finset (Fin 5)) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
          have heL : G.left e = x := (Finset.mem_filter.mp he).2
          by_cases heF : e ∈ F
          · simp only [φ, dite_eq_left heF, Finset.mem_insert, Finset.mem_singleton]
            have hlt := (φ₁ ⟨e, heF⟩).2
            have hv : (φ₁ ⟨e, heF⟩).1 = 0 ∨ (φ₁ ⟨e, heF⟩).1 = 1 := by omega
            rcases hv with hv | hv
            · left; ext; simp [hv]
            · right; left; ext; simp [hv]
          · have heFc : e ∈ Fc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heF⟩
            have hEqE : e = e₀ :=
              Finset.card_le_one.mp hFc1.le
                _ (Finset.mem_filter.mpr ⟨heFc, heL⟩)
                _ (Finset.mem_filter.mpr ⟨he₀Fc, he₀L⟩)
            subst hEqE; simp
        have hc_ge2 : (φ e₀).1 = 2 ∨ (φ e₀).1 = 3 ∨ (φ e₀).1 = 4 := by
          simp only [φ, dite_eq_right he₀notF]
          have hlt := (φ₂ ⟨e₀, he₀Fc⟩).2
          omega
        have hcard_rhs : ({0, 1, φ e₀} : Finset (Fin 5)).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le _ _) (by
            have := Finset.card_insert_le (1 : Fin 5) {φ e₀}
            simp only [Finset.card_singleton] at this; omega)
        have hEq : G.paletteL φ x = {0, 1, φ e₀} :=
          Finset.eq_of_subset_of_card_le hsub01c (by omega)
        rw [hEq]
        rcases hc_ge2 with h | h | h
        · have : φ e₀ = 2 := Fin.ext h; rw [this]; simp [Allowed]
        · have : φ e₀ = 3 := Fin.ext h; rw [this]; simp [Allowed]
        · have : φ e₀ = 4 := Fin.ext h; rw [this]; simp [Allowed]
    · rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
      have hcard5 : (G.paletteR φ y).card = 5 :=
        (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
      have hEq : G.paletteR φ y = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard5)
      rw [hEq]; simp [Allowed]
  have hle5 : (G.palettes φ).card ≤ 5 := by
    calc (G.palettes φ).card ≤ Allowed.card := Finset.card_le_card hsub
      _ ≤ 5 := by
        have bound {α : Type} [DecidableEq α] (a b c d e : α) :
            ({a, b, c, d, e} : Finset α).card ≤ 5 := by
          have h1 := Finset.card_insert_le a {b,c,d,e}
          have h2 := Finset.card_insert_le b {c,d,e}
          have h3 := Finset.card_insert_le c {d,e}
          have h4 := Finset.card_insert_le d {e}
          rw [Finset.card_singleton] at h4
          omega
        exact bound _ _ _ _ _
  have hge5 : 5 ≤ (G.palettes φ).card :=
    le_trans (paletteIndex_ge_five_of_35 G hG) (paletteIndex_le G hφ)
  exact ⟨φ, hφ, le_antisymm hle5 hge5⟩

/-- Helper: given any proper coloring `φ` and two distinct colors `c₁ ≠ c₂` that both appear at
every `y ∈ Y`, such that every `x ∈ X` either contains both or misses both, taking the union of
color classes `c₁` and `c₂` yields a spanning even cover. -/
lemma paired_color_cover {C : Type*}
    (G : BipMultigraph X Y E) {φ : E → C} (hφ : G.IsProperColoring φ)
    {c₁ c₂ : C} (hne : c₁ ≠ c₂)
    (hY : ∀ y : Y, c₁ ∈ G.paletteR φ y ∧ c₂ ∈ G.paletteR φ y)
    (hX : ∀ x : X, c₁ ∈ G.paletteL φ x ↔ c₂ ∈ G.paletteL φ x) :
    ∃ F : Finset E, (∀ e, e ∈ F ↔ φ e = c₁ ∨ φ e = c₂) ∧
      (∀ y, G.subDegR F y = 2) ∧ (∀ x, G.subDegL F x = 0 ∨ G.subDegL F x = 2) := by
  let F : Finset E := Finset.univ.filter (fun e => φ e = c₁ ∨ φ e = c₂)
  have hcountL : ∀ (x : X) (c : C),
      (Finset.univ.filter (fun e => G.left e = x ∧ φ e = c)).card =
      if c ∈ G.paletteL φ x then 1 else 0 := by
    intro x c
    split_ifs with hc
    · rcases Finset.mem_image.mp hc with ⟨e₀, he₀, rfl⟩
      have he₀L : G.left e₀ = x := (Finset.mem_filter.mp he₀).2
      have hEq : Finset.univ.filter (fun e => G.left e = x ∧ φ e = φ e₀) = {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨heL, hcol⟩
          by_contra hneE
          exact (isProperColoring_iff G φ).mp hφ e e₀ hneE (Or.inl (heL.trans he₀L.symm)) hcol
        · rintro rfl; exact ⟨he₀L, rfl⟩
      rw [hEq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨heL, hcol⟩
      exact hc (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, hcol⟩)
  have hcountR : ∀ (y : Y) (c : C),
      (Finset.univ.filter (fun e => G.right e = y ∧ φ e = c)).card =
      if c ∈ G.paletteR φ y then 1 else 0 := by
    intro y c
    split_ifs with hc
    · rcases Finset.mem_image.mp hc with ⟨e₀, he₀, rfl⟩
      have he₀R : G.right e₀ = y := (Finset.mem_filter.mp he₀).2
      have hEq : Finset.univ.filter (fun e => G.right e = y ∧ φ e = φ e₀) = {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨heR, hcol⟩
          by_contra hneE
          exact (isProperColoring_iff G φ).mp hφ e e₀ hneE (Or.inr (heR.trans he₀R.symm)) hcol
        · rintro rfl; exact ⟨he₀R, rfl⟩
      rw [hEq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨heR, hcol⟩
      exact hc (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, hcol⟩)
  refine ⟨F, fun e => ?_, fun y => ?_, fun x => ?_⟩
  · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  · unfold BipMultigraph.subDegR
    have hsplit : F.filter (fun e => G.right e = y) =
        Finset.univ.filter (fun e => G.right e = y ∧ φ e = c₁) ∪
        Finset.univ.filter (fun e => G.right e = y ∧ φ e = c₂) := by
      ext e; simp only [Finset.mem_filter, F, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun e => G.right e = y ∧ φ e = c₁))
        (Finset.univ.filter (fun e => G.right e = y ∧ φ e = c₂)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcountR y c₁, hcountR y c₂,
        ite_eq_left (hY y).1, ite_eq_left (hY y).2]
  · unfold BipMultigraph.subDegL
    have hsplit : F.filter (fun e => G.left e = x) =
        Finset.univ.filter (fun e => G.left e = x ∧ φ e = c₁) ∪
        Finset.univ.filter (fun e => G.left e = x ∧ φ e = c₂) := by
      ext e; simp only [Finset.mem_filter, F, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun e => G.left e = x ∧ φ e = c₁))
        (Finset.univ.filter (fun e => G.left e = x ∧ φ e = c₂)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcountL x c₁, hcountL x c₂]
    by_cases h1 : c₁ ∈ G.paletteL φ x
    · rw [ite_eq_left h1, ite_eq_left ((hX x).mp h1)]; exact Or.inr rfl
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hX x).mpr h2))]; exact Or.inl rfl

lemma hasSpanningEvenCover_of_two_paired_colors {C : Type*}
    (G : BipMultigraph X Y E) {φ : E → C} (hφ : G.IsProperColoring φ)
    {c₁ c₂ : C} (hne : c₁ ≠ c₂)
    (hY : ∀ y : Y, c₁ ∈ G.paletteR φ y ∧ c₂ ∈ G.paletteR φ y)
    (hX : ∀ x : X, c₁ ∈ G.paletteL φ x ↔ c₂ ∈ G.paletteL φ x) :
    G.HasSpanningEvenCover := by
  obtain ⟨F, _, hR, hL⟩ := paired_color_cover G hφ hne hY hX
  exact ⟨F, hR, hL⟩

/-- Helper: if a proper coloring of a `(3, 5)`-biregular multigraph has a full `X`-palette
`P` (`palMultL G φ P = |Y|`), then `G` admits a spanning even cover. -/
lemma hasSpanningEvenCover_of_full_class {C : Type*}
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) {φ : E → C} (hφ : G.IsProperColoring φ)
    {P : Finset C} (hPPX : P ∈ Finset.univ.image (G.paletteL φ))
    (hfull : palMultL G φ P = Fintype.card Y) :
    G.HasSpanningEvenCover := by
  have hPcard : P.card = 3 := by
    rcases Finset.mem_image.mp hPPX with ⟨x, _, rfl⟩
    exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨c₂, hc₂, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) c₁
  obtain ⟨hdisj, hallY, _⟩ := full_class_properties G (by omega : 1 ≤ 3) hG hφ hPPX hfull
  refine hasSpanningEvenCover_of_two_paired_colors G hφ hne.symm
    (fun y => ⟨hallY c₁ hc₁ y, hallY c₂ hc₂ y⟩) (fun x => ?_)
  have hmem : ∀ c ∈ P, c ∈ G.paletteL φ x ↔ G.paletteL φ x = P := by
    intro c hc; constructor
    · intro hcx
      by_contra hneP
      exact Finset.disjoint_left.mp (hdisj (G.paletteL φ x) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hneP) hc hcx
    · intro hEq; rw [hEq]; exact hc
  rw [hmem c₁ hc₁, hmem c₂ hc₂]

set_option maxHeartbeats 2000000 in
/-- `(i) → (iii-a)` (unrestricted in number of colors): `š(G) = 5` implies `HasSpanningEvenCover`. -/
lemma hasSpanningEvenCover_of_paletteIndex_eq_five (G : BipMultigraph X Y E)
    (hG : G.IsBiregular 3 5) (hpi : G.paletteIndex = 5) :
    G.HasSpanningEvenCover := by
  have hS_ne : { p : ℕ | ∃ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ ∧ (G.palettes φ).card = p }.Nonempty := by
    obtain ⟨φ, hφ⟩ := konig_edge_coloring 5 G (fun x => by rw [hG.2.2.1 x]; omega)
      (fun y => by rw [hG.2.2.2 y])
    exact ⟨(G.palettes φ).card, 5, φ, hφ, rfl⟩
  have hmem : 5 ∈ { p : ℕ | ∃ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ ∧ (G.palettes φ).card = p } := by
    rw [← hpi]; exact Nat.sInf_mem hS_ne
  rcases hmem with ⟨n, φ, hφ, hcard5⟩
  let colEq : DecidableEq (Fin n) := fun a b => propDecidable (a = b)
  let PX : Finset (Finset (Fin n)) := Finset.univ.image (G.paletteL φ)
  let PY : Finset (Finset (Fin n)) := Finset.univ.image (G.paletteR φ)
  have hdisjXY : Disjoint PX PY := by
    rw [Finset.disjoint_left]
    intro S hSX hSY
    rcases Finset.mem_image.mp hSX with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hSY with ⟨y, _, hEq⟩
    have h3 : (G.paletteL φ x).card = 3 := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    have h5 : (G.paletteR φ y).card = 5 := (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    rw [hEq] at h5; omega
  have hsum_card : PX.card + PY.card = 5 := by
    exact (palettes_card_add_of_biregular G hG (by decide) hφ).symm.trans hcard5
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  have hdc : 3 * Fintype.card X = 5 * Fintype.card Y := biregular_card_eq G hG
  have hPY_pos : 1 ≤ PY.card := by
    obtain ⟨y0⟩ := hG.2.1
    exact Finset.card_pos.mpr ⟨G.paletteR φ y0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hPX_ge2 : 2 ≤ PX.card := by
    have h1 : Fintype.card X ≤ PX.card * Fintype.card Y := by
      rw [← sum_palMultL G φ]
      calc ∑ P ∈ PX, palMultL G φ P ≤ ∑ _P ∈ PX, Fintype.card Y :=
            Finset.sum_le_sum (fun P hP => palMultL_le_card_Y G (by omega : 1 ≤ 3) hG hφ hP)
        _ = PX.card * Fintype.card Y := by simp
    nlinarith
  have hcases : (PX.card = 4 ∧ PY.card = 1) ∨ (PX.card = 3 ∧ PY.card = 2) ∨
      (PX.card = 2 ∧ PY.card = 3) := by omega
  rcases hcases with ⟨hPX4, hPY1⟩ | ⟨hPX3, hPY2⟩ | ⟨hPX2, hPY3⟩
  · -- Case (4, 1): single Y-palette R₀ of size 5
    obtain ⟨R₀, hPYeq⟩ := Finset.card_eq_one.mp hPY1
    have hR₀_all : ∀ y : Y, G.paletteR φ y = R₀ := fun y => by
      have : G.paletteR φ y ∈ PY := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hPYeq, Finset.mem_singleton] at this; exact this
    have hR₀_card : R₀.card = 5 := by
      obtain ⟨y0⟩ := hG.2.1
      rw [← hR₀_all y0]; exact (card_paletteR_of_proper G hφ y0).trans (hG.2.2.2 y0)
    have hP_sub : ∀ P ∈ PX, P ⊆ R₀ := by
      intro P hP c hc
      rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
      rw [← hR₀_all (G.right e)]
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hfreq_Y : ∀ c ∈ R₀, ∑ P ∈ PX.filter (fun P => c ∈ P), palMultL G φ P = Fintype.card Y := by
      intro c hc
      rw [← color_freq_eq_sum_palMultL G φ c, color_freq_left_eq_right G hφ c,
          color_freq_eq_sum_palMultR G φ c]
      have hEq : PY.filter (fun R => c ∈ R) = {R₀} := by
        rw [hPYeq]; ext R; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hc⟩
      rw [hEq, Finset.sum_singleton]
      unfold palMultR
      have : Finset.univ.filter (fun y : Y => G.paletteR φ y = R₀) = Finset.univ := by
        ext y; simp [hR₀_all y]
      rw [this, Finset.card_univ]
    have hmiss_sum : ∀ c ∈ R₀, ∑ P ∈ PX.filter (fun P => c ∉ P), palMultL G φ P =
        Fintype.card X - Fintype.card Y := by
      intro c hc
      have hpart := Finset.sum_filter_add_sum_filter_not PX (fun P => c ∈ P) (palMultL G φ)
      rw [sum_palMultL G φ, hfreq_Y c hc] at hpart
      omega
    have hdeg_pos : ∀ c ∈ R₀, 1 ≤ (PX.filter (fun P => c ∉ P)).card := by
      intro c hc
      by_contra hlt
      have h0 : PX.filter (fun P => c ∉ P) = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm := hmiss_sum c hc
      rw [h0, Finset.sum_empty] at hm
      omega
    have hdeg_sum : ∑ c ∈ R₀, (PX.filter (fun P => c ∉ P)).card = 8 := by
      have hswap : ∑ c ∈ R₀, (PX.filter (fun P => c ∉ P)).card =
          ∑ P ∈ PX, (R₀.filter (fun c => c ∉ P)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ P ∈ PX, (R₀.filter (fun c => c ∉ P)).card = 2 := by
        intro P hP
        have hEq : R₀.filter (fun c => c ∉ P) = R₀ \ P := by
          ext c; simp [Finset.mem_filter, Finset.mem_sdiff]
        have hP3 : P.card = 3 := by
          rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
          exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
        rw [hEq, Finset.card_sdiff_of_subset (hP_sub P hP), hR₀_card, hP3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hPX4]; rfl
    have hex_deg1 : ∃ c₁ ∈ R₀, (PX.filter (fun P => c₁ ∉ P)).card = 1 := by
      by_contra hno; push Not at hno
      have hge2 : ∀ c ∈ R₀, 2 ≤ (PX.filter (fun P => c ∉ P)).card := fun c hc => by
        have := hdeg_pos c hc; have := hno c hc; omega
      have hge10 : 10 ≤ ∑ c ∈ R₀, (PX.filter (fun P => c ∉ P)).card := by
        calc 10 = ∑ _c ∈ R₀, 2 := by rw [Finset.sum_const, hR₀_card]; rfl
          _ ≤ _ := Finset.sum_le_sum hge2
      omega
    rcases hex_deg1 with ⟨c₁, hc₁R₀, hdeg1⟩
    obtain ⟨P₀, hP₀eq⟩ := Finset.card_eq_one.mp hdeg1
    have hP₀mem : P₀ ∈ PX ∧ c₁ ∉ P₀ := by
      have : P₀ ∈ PX.filter (fun P => c₁ ∉ P) := by rw [hP₀eq]; simp
      exact Finset.mem_filter.mp this
    have hmP₀ : palMultL G φ P₀ = Fintype.card X - Fintype.card Y := by
      have := hmiss_sum c₁ hc₁R₀
      rwa [hP₀eq, Finset.sum_singleton] at this
    have hP₀3 : P₀.card = 3 := by
      rcases Finset.mem_image.mp hP₀mem.1 with ⟨x, _, rfl⟩
      exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    have hdiff_card : (R₀ \ P₀).card = 2 := by
      rw [Finset.card_sdiff_of_subset (hP_sub P₀ hP₀mem.1), hR₀_card, hP₀3]
    obtain ⟨c₂, hc₂diff, hc₂ne⟩ := Finset.exists_mem_ne (by omega : 1 < (R₀ \ P₀).card) c₁
    rcases Finset.mem_sdiff.mp hc₂diff with ⟨hc₂R₀, hc₂nP₀⟩
    have hP₀in2 : P₀ ∈ PX.filter (fun P => c₂ ∉ P) := Finset.mem_filter.mpr ⟨hP₀mem.1, hc₂nP₀⟩
    have hP₀eq2 : PX.filter (fun P => c₂ ∉ P) = {P₀} := by
      ext P; simp only [Finset.mem_singleton]
      constructor
      · intro hP
        by_contra hneP
        have hsum := hmiss_sum c₂ hc₂R₀
        rw [← Finset.add_sum_erase _ _ hP₀in2, hmP₀] at hsum
        have hpos := palMultL_pos G φ (Finset.mem_filter.mp hP).1
        have hle : palMultL G φ P ≤
            ∑ Q ∈ (PX.filter (fun Q => c₂ ∉ Q)).erase P₀, palMultL G φ Q :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hneP, hP⟩)
        omega
      · rintro rfl; exact hP₀in2
    refine hasSpanningEvenCover_of_two_paired_colors G hφ hc₂ne.symm
      (fun y => by rw [hR₀_all y]; exact ⟨hc₁R₀, hc₂R₀⟩) (fun x => ?_)
    have h1 : c₁ ∉ G.paletteL φ x ↔ G.paletteL φ x = P₀ := by
      have := Finset.ext_iff.mp hP₀eq (G.paletteL φ x)
      simp only [Finset.mem_filter, Finset.mem_singleton] at this
      exact ⟨fun h => this.mp ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩,
        fun h => (this.mpr h).2⟩
    have h2 : c₂ ∉ G.paletteL φ x ↔ G.paletteL φ x = P₀ := by
      have := Finset.ext_iff.mp hP₀eq2 (G.paletteL φ x)
      simp only [Finset.mem_filter, Finset.mem_singleton] at this
      exact ⟨fun h => this.mp ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩,
        fun h => (this.mpr h).2⟩
    tauto
  · -- Case (3, 2): find a common color c* ∈ R₁ ∩ R₂ belonging to a unique X-palette P₀
    obtain ⟨R₁, R₂, hR12, hPYeq⟩ := Finset.card_eq_two.mp hPY2
    have hR₁5 : R₁.card = 5 := by
      have : R₁ ∈ PY := by rw [hPYeq]; simp
      rcases Finset.mem_image.mp this with ⟨y, _, rfl⟩
      exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    have hR₂5 : R₂.card = 5 := by
      have : R₂ ∈ PY := by rw [hPYeq]; simp
      rcases Finset.mem_image.mp this with ⟨y, _, rfl⟩
      exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    let U : Finset (Fin n) := R₁ ∪ R₂
    have hP_subU : ∀ P ∈ PX, P ⊆ U := by
      intro P hP c hc
      rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
      have hy : G.paletteR φ (G.right e) ∈ PY := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hPYeq, Finset.mem_insert, Finset.mem_singleton] at hy
      have hcR : φ e ∈ G.paletteR φ (G.right e) :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rcases hy with h1 | h2
      · exact Finset.mem_union_left _ (h1 ▸ hcR)
      · exact Finset.mem_union_right _ (h2 ▸ hcR)
    have hU_ge1 : ∀ c ∈ U, 1 ≤ (PX.filter (fun P => c ∈ P)).card := by
      intro c hc
      have hcR : ∃ y : Y, c ∈ G.paletteR φ y := by
        rcases Finset.mem_union.mp hc with h1 | h2
        · have : R₁ ∈ PY := by rw [hPYeq]; simp
          rcases Finset.mem_image.mp this with ⟨y, _, rfl⟩; exact ⟨y, h1⟩
        · have : R₂ ∈ PY := by rw [hPYeq]; simp
          rcases Finset.mem_image.mp this with ⟨y, _, rfl⟩; exact ⟨y, h2⟩
      rcases hcR with ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      exact Finset.card_pos.mpr ⟨G.paletteL φ (G.left e), Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
         Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩⟩
    have hU_le2 : ∀ c ∈ U, (PX.filter (fun P => c ∈ P)).card ≤ 2 := by
      intro c _
      by_contra hgt
      have hEq : PX.filter (fun P => c ∈ P) = PX :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hfreq := color_freq_eq_sum_palMultL G φ c
      rw [hEq, sum_palMultL G φ] at hfreq
      have hleY : (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card ≤ Fintype.card Y := by
        rw [color_freq_left_eq_right G hφ c]
        exact Finset.card_le_univ _
      omega
    have hsum_r : ∑ c ∈ U, (PX.filter (fun P => c ∈ P)).card = 9 := by
      have hswap : ∑ c ∈ U, (PX.filter (fun P => c ∈ P)).card =
          ∑ P ∈ PX, (U.filter (fun c => c ∈ P)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ P ∈ PX, (U.filter (fun c => c ∈ P)).card = 3 := by
        intro P hP
        have hEq : U.filter (fun c => c ∈ P) = P := by
          ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hc => ⟨hP_subU P hP hc, hc⟩⟩
        rw [hEq]
        rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
        exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hPX3]; rfl
    have hU_inter : U.card + (R₁ ∩ R₂).card = 10 := by
      have := Finset.card_union_add_card_inter R₁ R₂
      unfold U; omega
    have hex_c : ∃ c ∈ R₁ ∩ R₂, (PX.filter (fun P => c ∈ P)).card = 1 := by
      by_contra hno; push Not at hno
      have hge2 : ∀ c ∈ R₁ ∩ R₂, 2 ≤ (PX.filter (fun P => c ∈ P)).card := fun c hc => by
        have h1 := hU_ge1 c (Finset.mem_union_left _ (Finset.mem_inter.mp hc).1)
        have h2 := hno c hc; omega
      have hsubI : R₁ ∩ R₂ ⊆ U := fun c hc => Finset.mem_union_left _ (Finset.mem_inter.mp hc).1
      have hsplit : ∑ c ∈ U, (PX.filter (fun P => c ∈ P)).card =
          ∑ c ∈ R₁ ∩ R₂, (PX.filter (fun P => c ∈ P)).card +
          ∑ c ∈ U \ (R₁ ∩ R₂), (PX.filter (fun P => c ∈ P)).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubI]
      have hs1 : 2 * (R₁ ∩ R₂).card ≤ ∑ c ∈ R₁ ∩ R₂, (PX.filter (fun P => c ∈ P)).card := by
        calc 2 * (R₁ ∩ R₂).card = ∑ _c ∈ R₁ ∩ R₂, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum hge2
      have hs2 : (U \ (R₁ ∩ R₂)).card ≤ ∑ c ∈ U \ (R₁ ∩ R₂), (PX.filter (fun P => c ∈ P)).card := by
        calc (U \ (R₁ ∩ R₂)).card = ∑ _c ∈ U \ (R₁ ∩ R₂), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun c hc => hU_ge1 c (Finset.mem_sdiff.mp hc).1)
      have hsd := Finset.card_sdiff_of_subset hsubI
      omega
    rcases hex_c with ⟨cstar, hcstar, hdeg1⟩
    obtain ⟨P₀, hP₀eq⟩ := Finset.card_eq_one.mp hdeg1
    have hP₀PX : P₀ ∈ PX := (Finset.mem_filter.mp (by rw [hP₀eq]; simp : P₀ ∈ PX.filter (fun P => cstar ∈ P))).1
    have hfull : palMultL G φ P₀ = Fintype.card Y := by
      have hL := color_freq_eq_sum_palMultL G φ cstar
      rw [hP₀eq, Finset.sum_singleton] at hL
      have hR := color_freq_eq_sum_palMultR G φ cstar
      have hPYfilt : PY.filter (fun R => cstar ∈ R) = PY := by
        rw [hPYeq]; ext R; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases Finset.mem_inter.mp hcstar with ⟨hc1, hc2⟩
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, hc1⟩; exact ⟨Or.inr rfl, hc2⟩]
      rw [hPYfilt, sum_palMultR G φ] at hR
      rw [← hL, color_freq_left_eq_right G hφ cstar, hR]
    exact hasSpanningEvenCover_of_full_class G hG hφ hP₀PX hfull
  · -- Case (2, 3): PX = {P₁, P₂} disjoint, U = P₁ ∪ P₂ has card 6, so one must be full!
    obtain ⟨P₁, P₂, hP12, hPXeq⟩ := Finset.card_eq_two.mp hPX2
    have hP₁PX : P₁ ∈ PX := by rw [hPXeq]; simp
    have hP₂PX : P₂ ∈ PX := by rw [hPXeq]; simp
    have hP₁3 : P₁.card = 3 := by
      rcases Finset.mem_image.mp hP₁PX with ⟨x, _, rfl⟩
      exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    have hP₂3 : P₂.card = 3 := by
      rcases Finset.mem_image.mp hP₂PX with ⟨x, _, rfl⟩
      exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    have hdisj12 : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      have hEq : PX.filter (fun P => c ∈ P) = PX := by
        rw [hPXeq]; ext P; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, hc1⟩; exact ⟨Or.inr rfl, hc2⟩]
      have hfreq := color_freq_eq_sum_palMultL G φ c
      rw [hEq, sum_palMultL G φ] at hfreq
      have hleY : (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card ≤ Fintype.card Y := by
        rw [color_freq_left_eq_right G hφ c]
        exact Finset.card_le_univ _
      omega
    let U := P₁ ∪ P₂
    have hU6 : U.card = 6 := by rw [Finset.card_union_of_disjoint hdisj12, hP₁3, hP₂3]
    have hR_subU : ∀ R ∈ PY, R ⊆ U := by
      intro R hR c hc
      rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
      have hx : G.paletteL φ (G.left e) ∈ PX := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hPXeq, Finset.mem_insert, Finset.mem_singleton] at hx
      have hcL : φ e ∈ G.paletteL φ (G.left e) :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rcases hx with h1 | h2
      · exact Finset.mem_union_left _ (h1 ▸ hcL)
      · exact Finset.mem_union_right _ (h2 ▸ hcL)
    by_cases h1 : palMultL G φ P₁ = Fintype.card Y
    · exact hasSpanningEvenCover_of_full_class G hG hφ hP₁PX h1
    · by_cases h2 : palMultL G φ P₂ = Fintype.card Y
      · exact hasSpanningEvenCover_of_full_class G hG hφ hP₂PX h2
      · exfalso
        have hm1_lt : palMultL G φ P₁ < Fintype.card Y :=
          lt_of_le_of_ne (palMultL_le_card_Y G (by omega : 1 ≤ 3) hG hφ hP₁PX) h1
        have hm2_lt : palMultL G φ P₂ < Fintype.card Y :=
          lt_of_le_of_ne (palMultL_le_card_Y G (by omega : 1 ≤ 3) hG hφ hP₂PX) h2
        -- Every c ∈ U misses some R ∈ PY, giving a surjection PY → U (since U \ R has card 1)!
        have hex_miss : ∀ c ∈ U, ∃ R ∈ PY, c ∉ R := by
          intro c hc
          have hfreq_lt : (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card < Fintype.card Y := by
            rw [color_freq_eq_sum_palMultL G φ c]
            rcases Finset.mem_union.mp hc with hc1 | hc2
            · have hEq : PX.filter (fun P => c ∈ P) = {P₁} := by
                rw [hPXeq]; ext P; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · rfl
                  · exact False.elim (Finset.disjoint_left.mp hdisj12 hc1 h)
                · rintro rfl; exact ⟨Or.inl rfl, hc1⟩
              rw [hEq, Finset.sum_singleton]; exact hm1_lt
            · have hEq : PX.filter (fun P => c ∈ P) = {P₂} := by
                rw [hPXeq]; ext P; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · exact False.elim (Finset.disjoint_left.mp hdisj12 h hc2)
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hc2⟩
              rw [hEq, Finset.sum_singleton]; exact hm2_lt
          by_contra hall; push Not at hall
          have hEq : PY.filter (fun R => c ∈ R) = PY := by
            ext R; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun hR => ⟨hR, hall R hR⟩⟩
          have := color_freq_eq_sum_palMultR G φ c
          rw [hEq, sum_palMultR G φ, ← color_freq_left_eq_right G hφ c] at this
          omega
        -- Each R ∈ PY misses at most 1 element of U (since |U \ R| = 6 - 5 = 1)
        have hU_sub : U ⊆ PY.biUnion (fun R => U \ R) := by
          intro c hc
          obtain ⟨R, hR, hcnR⟩ := hex_miss c hc
          exact Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_sdiff.mpr ⟨hc, hcnR⟩⟩
        have hle3 : U.card ≤ 3 := by
          calc U.card ≤ (PY.biUnion (fun R => U \ R)).card := Finset.card_le_card hU_sub
            _ ≤ ∑ R ∈ PY, (U \ R).card := Finset.card_biUnion_le
            _ = ∑ _R ∈ PY, 1 := Finset.sum_congr rfl (fun R hR => by
                have hR5 : R.card = 5 := by
                  rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
                  exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
                rw [Finset.card_sdiff_of_subset (hR_subU R hR), hU6, hR5])
            _ = 3 := by simp [hPY3]
        omega

/-- **C2 (Theorem 2(1)–(2)):** Exact unrestricted dichotomy, `5`-color sufficiency, and full
equivalence of `(i)`–`(iv)`. -/
theorem theorem_2_exact_dichotomy_aux (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (G.paletteIndex = 5 ∨ G.paletteIndex = 6) ∧
    (∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = G.paletteIndex) ∧
    (G.paletteIndex = 5 ↔
      ∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = 5) ∧
    (G.paletteIndex = 5 ↔ G.HasSpanningEvenCover) ∧
    (G.paletteIndex = 5 ↔ G.HasDisjointCycleCoverOfY) ∧
    (G.paletteIndex = 5 ↔ G.HasSpanningRegularPlus 2) ∧
    (G.paletteIndex = 5 ↔
      ∀ S T : Finset (X ⊕ Y), Disjoint S T →
        G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card) := by
  have hge5 : 5 ≤ G.paletteIndex := paletteIndex_ge_five_of_35 G hG
  have hle6 : G.paletteIndex ≤ 6 := paletteIndex_le_six_of_35 G hG
  have h56 : G.paletteIndex = 5 ∨ G.paletteIndex = 6 := by omega
  have h_i_iff_iiia : G.paletteIndex = 5 ↔ G.HasSpanningEvenCover :=
    ⟨hasSpanningEvenCover_of_paletteIndex_eq_five G hG, fun hev => by
      obtain ⟨φ, hφ, h5⟩ := exists_proper_5_col_5_palettes_of_even_cover G hG hev
      have hle := paletteIndex_le G hφ
      omega⟩
  have h_i_iff_ii : G.paletteIndex = 5 ↔
      ∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = 5 :=
    ⟨fun h5 => exists_proper_5_col_5_palettes_of_even_cover G hG (h_i_iff_iiia.mp h5),
     fun ⟨φ, hφ, h5⟩ => by have := paletteIndex_le G hφ; omega⟩
  have h_i_iff_iiib : G.paletteIndex = 5 ↔ G.HasDisjointCycleCoverOfY :=
    h_i_iff_iiia.trans (hasSpanningEvenCover_iff_hasDisjointCycleCoverOfY G)
  have h_i_iff_iiic : G.paletteIndex = 5 ↔ G.HasSpanningRegularPlus 2 :=
    h_i_iff_iiia.trans (hasSpanningEvenCover_iff_hasSpanningRegularPlus_two G)
  have h_i_iff_iv : G.paletteIndex = 5 ↔
      ∀ S T : Finset (X ⊕ Y), Disjoint S T →
        G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card :=
    h_i_iff_iiic.trans ⟨lovasz_cut_of_two_factor G hG, two_factor_of_lovasz_cut G hG⟩
  have h5col_attains : ∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = G.paletteIndex := by
    rcases h56 with h5 | h6
    · rw [h5]; exact h_i_iff_ii.mp h5
    · obtain ⟨M, B, hMB⟩ := exists_mf_subgraph_35 G hG
      obtain ⟨φz, hφz⟩ := cyclic_interval_5_coloring_of_mf G hG hMB
      have hle := cyclic_interval_5_palettes_le_six G hG hφz
      let φ : E → Fin 5 := fun e => ⟨(φz e).val, ZMod.val_lt (φz e)⟩
      have hinj : Function.Injective (fun c : ZMod 5 => (⟨c.val, ZMod.val_lt c⟩ : Fin 5)) := by
        intro a b hEq
        exact ZMod.val_injective 5 (congrArg Fin.val hEq)
      have hφ : G.IsProperColoring φ := by
        intro e₁ e₂ hne hinc hEq
        exact hφz.1 e₁ e₂ hne hinc (hinj hEq)
      have hcard_eq : (G.palettes φ).card = (G.palettes φz).card :=
        palettes_card_comp_inj G φz hinj
      have hge6 : 6 ≤ (G.palettes φ).card := by
        rw [← h6]; exact paletteIndex_le G hφ
      exact ⟨φ, hφ, by omega⟩
  exact ⟨h56, h5col_attains, h_i_iff_ii, h_i_iff_iiia, h_i_iff_iiib, h_i_iff_iiic, h_i_iff_iv⟩

end ExactDichotomy

/-! ## Section 3: Tutte Gadget Reductions and `4|Y|` Potential Bound (`C4`) -/

section TutteReduction

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- **C4 (Theorem 2(4) Core Reductions):** Vertex count `8(|X| + |Y|)`, perfect-matching
equivalence for `š(G) = 5`, exact `6^(|X| + |Y|)` fiber cardinality, and `Φ(M) ≤ 4|Y|`. -/
theorem theorem_2_tutte_reduction_and_potential_bound_aux
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    Fintype.card (TutteVert X Y E) = 8 * (Fintype.card X + Fintype.card Y) ∧
    (G.paletteIndex = 5 ↔ (perfectMatchings (tutteGraph G)).Nonempty) ∧
    (∀ (F : Finset E) (L : Finset X),
      (∀ y : Y, G.subDegR F y = 2) →
      (∀ x : X, G.subDegL F x + (if x ∈ L then 2 else 0) = 2) →
      ((perfectMatchings (tutteGraph G)).filter (fun f => tutteProject f = (F, L))).card =
        6 ^ (Fintype.card X + Fintype.card Y)) ∧
    (∀ M : Finset E, G.IsAdmissibleMatching35 M → G.potential35 M ≤ 4 * Fintype.card Y) := by
  have hdich := theorem_2_exact_dichotomy_aux G hG
  exact ⟨card_tutteVert G hG,
    hdich.2.2.2.2.2.1.trans (hasSpanningRegularPlus_two_iff_tutte G hG),
    card_tutteProject_fiber G hG,
    fun M _ => potential35_le_four_card_Y G M⟩

end TutteReduction

end PaletteIndexBiregular
