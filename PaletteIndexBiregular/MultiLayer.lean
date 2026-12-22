/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.Theorem4
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Layers of a cyclic interval coloring -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1500000

section MultiLayer

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Cyclic layer color assignment in `ZMod (2 * r + 1)`:
color `0` for `M`, `j + 1` for `(j, false)`, and `2r - j` for `(j, true)`. -/
def layerCol (r : ℕ) (j : Fin r) (b : Bool) : ZMod (2 * r + 1) :=
  if b then ((2 * r - j.1 : ℕ) : ZMod (2 * r + 1)) else ((j.1 + 1 : ℕ) : ZMod (2 * r + 1))

lemma layerCol_val_false (r : ℕ) (j : Fin r) :
    (layerCol r j false).val = j.1 + 1 := by
  simp only [layerCol, Bool.false_eq_true, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by have := j.2; omega)

lemma layerCol_val_true (r : ℕ) (j : Fin r) :
    (layerCol r j true).val = 2 * r - j.1 := by
  simp only [layerCol, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by have := j.2; omega)

lemma layerCol_ne_zero (r : ℕ) (j : Fin r) (b : Bool) : layerCol r j b ≠ 0 := by
  intro hEq
  have hv := congrArg ZMod.val hEq
  rw [ZMod.val_zero] at hv
  cases b
  · rw [layerCol_val_false] at hv; omega
  · rw [layerCol_val_true] at hv; have := j.2; omega

lemma layerCol_inj (r : ℕ) {j₁ j₂ : Fin r} {b₁ b₂ : Bool}
    (h : layerCol r j₁ b₁ = layerCol r j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hv := congrArg ZMod.val h
  cases b₁ <;> cases b₂
  · rw [layerCol_val_false, layerCol_val_false] at hv
    exact ⟨Fin.ext (by omega), rfl⟩
  · rw [layerCol_val_false, layerCol_val_true] at hv
    have := j₁.2; have := j₂.2; omega
  · rw [layerCol_val_true, layerCol_val_false] at hv
    have := j₁.2; have := j₂.2; omega
  · rw [layerCol_val_true, layerCol_val_true] at hv
    have := j₁.2; have := j₂.2
    exact ⟨Fin.ext (by omega), rfl⟩

lemma layerCol_exhaust (r : ℕ) (z : ZMod (2 * r + 1)) :
    z = 0 ∨ ∃ (j : Fin r) (b : Bool), layerCol r j b = z := by
  have hlt : z.val < 2 * r + 1 := ZMod.val_lt z
  by_cases h0 : z.val = 0
  · left; exact ZMod.val_injective _ (by rw [h0, ZMod.val_zero])
  · by_cases hle : z.val ≤ r
    · right; refine ⟨⟨z.val - 1, by omega⟩, false, ?_⟩
      apply ZMod.val_injective; rw [layerCol_val_false]; dsimp; omega
    · right; refine ⟨⟨2 * r - z.val, by omega⟩, true, ?_⟩
      apply ZMod.val_injective; rw [layerCol_val_true]; dsimp; omega

lemma layer_one_val {r : ℕ} (hr : 2 ≤ r) : (1 : ZMod (2*r+1)).val = 1 := by
  simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (show 1 < 2*r+1 by omega))

/-- Helper: complement of a cyclic interval of length `2r - 1` in `ZMod (2r + 1)` is a unique
consecutive pair `{a, a + 1}` (equivalently `S` equals `univ \ {a, a + 1}`). -/
lemma cyclic_interval_complement_pair (r : ℕ) (hr : 2 ≤ r) {S : Finset (ZMod (2 * r + 1))}
    (hcard : S.card = 2 * r - 1) (hint : IsCyclicInterval S) :
    ∃ a : ZMod (2 * r + 1), S = Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) := by
  rcases hint with ⟨s, len, hlen_le, rfl⟩
  have hlen_eq : len = 2 * r - 1 := by
    have hcard_img : ((Finset.range len).image (fun k : ℕ => s + (k : ZMod (2 * r + 1)))).card = len := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range len
      · intro k₁ hk₁ k₂ hk₂ hEq
        have hk1 : k₁ < 2 * r + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk₁) hlen_le
        have hk2 : k₂ < 2 * r + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk₂) hlen_le
        have hEq' : (k₁ : ZMod (2 * r + 1)) = (k₂ : ZMod (2 * r + 1)) := add_left_cancel hEq
        have := congrArg ZMod.val hEq'
        rwa [ZMod.val_natCast_of_lt hk1, ZMod.val_natCast_of_lt hk2] at this
    omega
  subst hlen_eq
  let a : ZMod (2 * r + 1) := s + ((2 * r - 1 : ℕ) : ZMod (2 * r + 1))
  refine ⟨a, ?_⟩
  have hdisj : Disjoint ((Finset.range (2 * r - 1)).image (fun k : ℕ => s + (k : ZMod (2 * r + 1))))
      ({a, a + 1} : Finset (ZMod (2 * r + 1))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨k, hk, rfl⟩
    have hk_lt : k < 2 * r - 1 := Finset.mem_range.mp hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    rcases hz2 with h1 | h2
    · have hEq : (k : ZMod (2 * r + 1)) = ((2 * r - 1 : ℕ) : ZMod (2 * r + 1)) :=
        add_left_cancel h1
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · have ha1 : a + 1 = s + ((2 * r : ℕ) : ZMod (2 * r + 1)) := by
        dsimp only [a]; rw [add_assoc]; congr 1
        have : (2 * r - 1 : ℕ) + 1 = 2 * r := by omega
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, this]
      rw [ha1] at h2
      have hEq : (k : ZMod (2 * r + 1)) = ((2 * r : ℕ) : ZMod (2 * r + 1)) := add_left_cancel h2
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hsub : (Finset.range (2 * r - 1)).image (fun k : ℕ => s + (k : ZMod (2 * r + 1))) ⊆
      Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hz⟩
  have hne : a ≠ a + 1 := by
    intro hEq
    have h01 : (0 : ZMod (2 * r + 1)) = 1 := by
      have := congrArg (fun z => z - a) hEq
      simpa using this
    have hv := congrArg ZMod.val h01
    rw [ZMod.val_zero, layer_one_val hr] at hv; omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_pair hne, hcard]
  omega

/-- Conversely, `univ \ {a, a + 1}` in `ZMod (2r + 1)` is a cyclic interval of length `2r - 1`. -/
lemma isCyclicInterval_compl_pair (r : ℕ) (hr : 2 ≤ r) (a : ZMod (2 * r + 1)) :
    IsCyclicInterval (Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1)))) := by
  refine ⟨a + 2, 2 * r - 1, by omega, ?_⟩
  have hne : a ≠ a + 1 := by
    intro hEq
    have h01 : (0 : ZMod (2 * r + 1)) = 1 := by
      have := congrArg (fun z => z - a) hEq; simpa using this
    have hv := congrArg ZMod.val h01
    rw [ZMod.val_zero, layer_one_val hr] at hv; omega
  have hsub : (Finset.range (2 * r - 1)).image (fun k : ℕ => (a + 2) + (k : ZMod (2 * r + 1))) ⊆
      Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    have hk_lt : k < 2 * r - 1 := Finset.mem_range.mp hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hEq
      have h0 : ((k + 2 : ℕ) : ZMod (2 * r + 1)) = 0 := by
        have := congrArg (fun w => w - a) hEq
        push_cast; linear_combination this
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    · intro hEq
      have h1 : ((k + 2 : ℕ) : ZMod (2 * r + 1)) = 1 := by
        have := congrArg (fun w => w - a) hEq
        push_cast; linear_combination this
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), layer_one_val hr] at hv; omega
  symm
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_pair hne, Finset.card_image_of_injOn]
  · rw [Finset.card_range]; omega
  · intro k₁ hk₁ k₂ hk₂ hEq
    have hk1 : k₁ < 2 * r + 1 := by have := Finset.mem_range.mp hk₁; omega
    have hk2 : k₂ < 2 * r + 1 := by have := Finset.mem_range.mp hk₂; omega
    have hEq' : (k₁ : ZMod (2 * r + 1)) = (k₂ : ZMod (2 * r + 1)) := add_left_cancel hEq
    have hv := congrArg ZMod.val hEq'
    rwa [ZMod.val_natCast_of_lt hk1, ZMod.val_natCast_of_lt hk2] at hv

/-- **Theorem 3(1):** Exact multi-layer characterization of cyclic interval `(2r + 1)`-colorings
for every `(2r - 1, 2r + 1)`-biregular multigraph (`r ≥ 2`). -/
theorem theorem_3_multilayer_iff (r : ℕ) (hr : 2 ≤ r)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    (∃ φ : E → ZMod (2 * r + 1), G.IsCyclicIntervalColoring φ) ↔
      G.HasMultiLayerDecomp r := by
  constructor
  · -- Necessity: decompose color classes of φ into M and H_0, ..., H_{r-1}
    rintro ⟨φ, hφ_prop, hφ_int⟩
    have hallY : ∀ y : Y, G.paletteR φ y = Finset.univ := fun y =>
      Finset.eq_univ_of_card _ (by
        rw [(card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y), ZMod.card])
    have hcountR : ∀ (y : Y) (c : ZMod (2 * r + 1)),
        (Finset.univ.filter (fun e => G.right e = y ∧ φ e = c)).card = 1 := by
      intro y c
      have hc : c ∈ G.paletteR φ y := by rw [hallY y]; exact Finset.mem_univ c
      simp only [BipMultigraph.paletteR, Finset.mem_image] at hc; rcases hc with ⟨e₀, he₀, rfl⟩
      have he₀R := (Finset.mem_filter.mp he₀).2
      have hEq : Finset.univ.filter (fun e => G.right e = y ∧ φ e = φ e₀) = {e₀} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hR, hcol⟩; by_contra hne
          exact (isProperColoring_iff G φ).mp hφ_prop e e₀ hne (Or.inr (hR.trans he₀R.symm)) hcol
        · rintro rfl; exact ⟨he₀R, rfl⟩
      rw [hEq, Finset.card_singleton]
    have hcountL : ∀ (x : X) (c : ZMod (2 * r + 1)),
        (Finset.univ.filter (fun e => G.left e = x ∧ φ e = c)).card =
        if c ∈ G.paletteL φ x then 1 else 0 := by
      intro x c; split_ifs with hc
      · simp only [BipMultigraph.paletteL, Finset.mem_image] at hc; rcases hc with ⟨e₀, he₀, rfl⟩
        have he₀L := (Finset.mem_filter.mp he₀).2
        have hEq : Finset.univ.filter (fun e => G.left e = x ∧ φ e = φ e₀) = {e₀} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hL, hcol⟩; by_contra hne
            exact (isProperColoring_iff G φ).mp hφ_prop e e₀ hne (Or.inl (hL.trans he₀L.symm)) hcol
          · rintro rfl; exact ⟨he₀L, rfl⟩
        rw [hEq, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hL, hcol⟩
        apply hc
        simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨e, hL, hcol⟩
    -- Extract missing consecutive pair {a(x), a(x) + 1} for every x : X
    have hex_a : ∀ x : X, ∃ a : ZMod (2 * r + 1),
        G.paletteL φ x = Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) := fun x => by
      have hcard := (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
      have hint := hφ_int (Sum.inl x)
      rw [toMultigraph_palette_inl] at hint
      exact cyclic_interval_complement_pair r hr hcard hint
    choose ax hax using hex_a
    let layerOfA : ZMod (2 * r + 1) → Fin (r + 1) := fun a =>
      if h0 : a.val = 0 ∨ a.val = 2 * r then ⟨0, by omega⟩
      else if hle : a.val ≤ r then ⟨a.val, by omega⟩
      else ⟨2 * r - a.val, by have := ZMod.val_lt a; omega⟩
    let M : Finset E := Finset.univ.filter (fun e => φ e = 0)
    let H : Fin r → Finset E := fun j =>
      Finset.univ.filter (fun e => φ e = layerCol r j false ∨ φ e = layerCol r j true)
    let W : Fin (r + 1) → Finset X := fun k =>
      Finset.univ.filter (fun x => layerOfA (ax x) = k)
    -- Helper: subDegL (H j) x = (if layerCol r j false ∈ paletteL x then 1 else 0) + (if layerCol r j true ∈ paletteL x then 1 else 0)
    have hdegL_H : ∀ (j : Fin r) (x : X),
        G.subDegL (H j) x =
          (if layerCol r j false ∈ G.paletteL φ x then 1 else 0) +
          (if layerCol r j true ∈ G.paletteL φ x then 1 else 0) := by
      intro j x
      unfold BipMultigraph.subDegL
      have hsplit : (H j).filter (fun e => G.left e = x) =
          Finset.univ.filter (fun e => G.left e = x ∧ φ e = layerCol r j false) ∪
          Finset.univ.filter (fun e => G.left e = x ∧ φ e = layerCol r j true) := by
        ext e; simp only [Finset.mem_filter, H, Finset.mem_univ, true_and, Finset.mem_union]; tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun e => G.left e = x ∧ φ e = layerCol r j false))
          (Finset.univ.filter (fun e => G.left e = x ∧ φ e = layerCol r j true)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have hEq := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2
        exact Bool.false_ne_true (layerCol_inj r hEq).2
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcountL, hcountL]
    refine ⟨M, H, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- IsMatching M
      intro e₁ he₁ e₂ he₂ hne
      have h1 : φ e₁ = 0 := (Finset.mem_filter.mp he₁).2
      have h2 : φ e₂ = 0 := (Finset.mem_filter.mp he₂).2
      exact ⟨fun hL => (isProperColoring_iff G φ).mp hφ_prop e₁ e₂ hne (Or.inl hL) (h1.trans h2.symm),
        fun hR => (isProperColoring_iff G φ).mp hφ_prop e₁ e₂ hne (Or.inr hR) (h1.trans h2.symm)⟩
    · -- SaturatesY M
      intro y
      have hpos : 0 < (Finset.univ.filter (fun e => G.right e = y ∧ φ e = 0)).card := by
        rw [hcountR y 0]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases (Finset.mem_filter.mp he).2 with ⟨hR, hcol⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, hR⟩
    · -- Disjoint M (H j)
      intro j; rw [Finset.disjoint_left]; intro e heM heH
      have h0 := (Finset.mem_filter.mp heM).2
      rcases (Finset.mem_filter.mp heH).2 with h | h <;>
        exact layerCol_ne_zero r j _ (h.symm.trans h0)
    · -- Disjoint (H j₁) (H j₂)
      intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ha | ha <;>
      rcases (Finset.mem_filter.mp h2).2 with hb | hb <;>
        exact hne (layerCol_inj r (ha.symm.trans hb)).1
    · -- Covers all edges
      intro e
      rcases layerCol_exhaust r (φ e) with h0 | ⟨j, b, hb⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · right; refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        cases b <;> [exact Or.inl hb.symm; exact Or.inr hb.symm]
    · -- x ∈ W 0 ↔ ¬ CoversLeft M x
      intro x
      have hcov : G.CoversLeft M x ↔ (0 : ZMod (2 * r + 1)) ∈ G.paletteL φ x := by
        simp only [BipMultigraph.CoversLeft, BipMultigraph.paletteL, M, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨e, h0, hL⟩ => ⟨e, hL, h0⟩, fun ⟨e, hL, h0⟩ => ⟨e, h0, hL⟩⟩
      rw [hcov, hax x]
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_and, not_not, true_implies]
      have hval_lt : (ax x).val < 2 * r + 1 := ZMod.val_lt (ax x)
      have h0iff : ((0 : ZMod (2 * r + 1)) = ax x ∨ (0 : ZMod (2 * r + 1)) = ax x + 1) ↔
          (ax x).val = 0 ∨ (ax x).val = 2 * r := by
        constructor
        · rintro (h1 | h2)
          · left; have := congrArg ZMod.val h1; rw [ZMod.val_zero] at this; exact this.symm
          · right
            have : ax x = ((2 * r : ℕ) : ZMod (2 * r + 1)) := by
              have hsum : ax x + 1 = 0 := h2.symm
              have hcast : ((2 * r : ℕ) : ZMod (2 * r + 1)) + 1 = 0 := by
                have : ((2 * r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 := ZMod.natCast_self _
                rw [Nat.cast_add, Nat.cast_one] at this; exact this
              exact add_right_cancel (hsum.trans hcast.symm)
            rw [this, ZMod.val_natCast_of_lt (by omega)]
        · rintro (h1 | h2)
          · left; exact ZMod.val_injective _ (by rw [ZMod.val_zero, h1])
          · right
            have ha : ax x = ((2 * r : ℕ) : ZMod (2 * r + 1)) :=
              ZMod.val_injective _ (by rw [h2, ZMod.val_natCast_of_lt (by omega)])
            rw [ha]
            have : ((2 * r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 := ZMod.natCast_self _
            rw [Nat.cast_add, Nat.cast_one] at this; exact this.symm
      rw [h0iff]
      dsimp only [layerOfA]
      split_ifs with h0 hle
      · exact iff_of_true rfl h0
      · simp only [h0, iff_false]
        intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
      · simp only [h0, iff_false]
        intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · -- Disjoint (W j₁) (W j₂)
      intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    · -- Covers all x
      intro x; exact ⟨layerOfA (ax x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · -- subDegR (H j) y = 2
      intro j y
      unfold BipMultigraph.subDegR
      have hsplit : (H j).filter (fun e => G.right e = y) =
          Finset.univ.filter (fun e => G.right e = y ∧ φ e = layerCol r j false) ∪
          Finset.univ.filter (fun e => G.right e = y ∧ φ e = layerCol r j true) := by
        ext e; simp only [Finset.mem_filter, H, Finset.mem_univ, true_and, Finset.mem_union]; tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun e => G.right e = y ∧ φ e = layerCol r j false))
          (Finset.univ.filter (fun e => G.right e = y ∧ φ e = layerCol r j true)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact Bool.false_ne_true (layerCol_inj r ((Finset.mem_filter.mp h1).2.2.symm.trans
          (Finset.mem_filter.mp h2).2.2)).2
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcountR, hcountR]
    · -- subDegL (H j) x matches exact layer degree formula!
      intro j x
      rw [hdegL_H j x, hax x]
      have hval_lt : (ax x).val < 2 * r + 1 := ZMod.val_lt (ax x)
      have hj_lt : j.1 < r := j.2
      -- Characterize when layerCol r j b ∈ {ax x, ax x + 1} via a := (ax x).val!
      have hmiss_false : layerCol r j false ∈ ({ax x, ax x + 1} : Finset (ZMod (2 * r + 1))) ↔
          (ax x).val = j.1 + 1 ∨ (ax x).val = j.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | h2)
          · left; have := congrArg ZMod.val h1; rw [layerCol_val_false] at this; exact this.symm
          · right
            have h1 : (ax x + 1).val = j.1 + 1 := by rw [← h2, layerCol_val_false]
            have hsum : (ax x + 1).val = ((ax x).val + 1) % (2 * r + 1) := by
              rw [ZMod.val_add, layer_one_val hr]
            rw [hsum] at h1
            by_cases htop : (ax x).val + 1 < 2 * r + 1
            · rw [Nat.mod_eq_of_lt htop] at h1; omega
            · have : (ax x).val + 1 = 2 * r + 1 := by omega
              rw [this, Nat.mod_self] at h1; omega
        · rintro (h1 | h2)
          · left; apply ZMod.val_injective; rw [layerCol_val_false, h1]
          · right; apply ZMod.val_injective
            rw [layerCol_val_false, ZMod.val_add, layer_one_val hr, h2, Nat.mod_eq_of_lt (by omega)]
      have hmiss_true : layerCol r j true ∈ ({ax x, ax x + 1} : Finset (ZMod (2 * r + 1))) ↔
          (ax x).val = 2 * r - j.1 ∨ (ax x).val = 2 * r - j.1 - 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | h2)
          · left; have := congrArg ZMod.val h1; rw [layerCol_val_true] at this; exact this.symm
          · right
            have h1 : (ax x + 1).val = 2 * r - j.1 := by rw [← h2, layerCol_val_true]
            have hsum : (ax x + 1).val = ((ax x).val + 1) % (2 * r + 1) := by
              rw [ZMod.val_add, layer_one_val hr]
            rw [hsum] at h1
            by_cases htop : (ax x).val + 1 < 2 * r + 1
            · rw [Nat.mod_eq_of_lt htop] at h1; omega
            · have : (ax x).val + 1 = 2 * r + 1 := by omega
              rw [this, Nat.mod_self] at h1; omega
        · rintro (h1 | h2)
          · left; apply ZMod.val_injective; rw [layerCol_val_true, h1]
          · right; apply ZMod.val_injective
            rw [layerCol_val_true, ZMod.val_add, layer_one_val hr, h2,
                Nat.mod_eq_of_lt (by omega)]; omega
      have hmem_f : layerCol r j false ∈ Finset.univ \ ({ax x, ax x + 1} : Finset (ZMod (2 * r + 1))) ↔
          ¬ ((ax x).val = j.1 + 1 ∨ (ax x).val = j.1) := by
        simp [Finset.mem_sdiff, hmiss_false]
      have hmem_t : layerCol r j true ∈ Finset.univ \ ({ax x, ax x + 1} : Finset (ZMod (2 * r + 1))) ↔
          ¬ ((ax x).val = 2 * r - j.1 ∨ (ax x).val = 2 * r - j.1 - 1) := by
        simp [Finset.mem_sdiff, hmiss_true]
      simp only [hmem_f, hmem_t, W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      dsimp only [layerOfA]
      have hj_sum : 2*r - j.val + j.val = 2*r := Nat.sub_add_cancel (by omega)
      have ha_sum : 2*r - (ax x).val + (ax x).val = 2*r := Nat.sub_add_cancel (by omega)
      have hj_succ_sum : 2*r - (j.val+1) + (j.val+1) = 2*r := Nat.sub_add_cancel (by omega)
      split_ifs <;> simp only [Fin.val_mk] at * <;> try omega
      all_goals
        rename_i hlt hf ht he hj
        have hj0 : 0 = j.val := hj.resolve_right id
        rw [← hj0] at hf ht
        rcases he with h | h
        · exact False.elim (hf (Or.inr h))
        · exact False.elim (ht (Or.inl (by simpa using h)))
  · -- Sufficiency: extract path-endpoint involutions pair j on H j, split into EVEN/ODD layers,
    -- 2-color via exists_two_coloring_two_matchings, and assemble cyclic interval (2r + 1)-coloring!
    rintro ⟨M, H, W, hM_match, hM_sat, hMH_disj, hHH_disj, hcovE, hW0, hW_disj, hW_cov, hHY, hHX⟩
    -- Helper: exact characterization of subDegL (H j) x = 1!
    have hD1 : ∀ (j : Fin r) (x : X), G.subDegL (H j) x = 1 ↔
        if j.1 + 1 < r then
          x ∈ W ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∨ x ∈ W ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        else
          x ∈ W ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
      intro j x
      have hx := hHX j x
      by_cases hlt : j.1 + 1 < r
      · rw [if_pos hlt] at hx ⊢
        rw [hx]
        split <;> simp [*]
      · rw [if_neg hlt] at hx ⊢
        rw [hx]
        split_ifs <;> simp [*]
    have hHX_le2 : ∀ (j : Fin r) (x : X), G.subDegL (H j) x ≤ 2 := fun j x => by
      have hx := hHX j x; split_ifs at hx <;> omega
    -- Apply bipartite_deg2_path_matching_and_coloring to each layer H j!
    have hlayer : ∀ j : Fin r, ∃ pair : X → X,
        (∀ x : X, G.subDegL (H j) x = 1 →
          G.subDegL (H j) (pair x) = 1 ∧ pair x ≠ x ∧ pair (pair x) = x) ∧
        ∀ β : X → Bool, (∀ x : X, G.subDegL (H j) x = 1 → β (pair x) ≠ β x) →
          ∃ c : E → Bool,
            (∀ e₁ ∈ H j, ∀ e₂ ∈ H j, e₁ ≠ e₂ →
              (G.left e₁ = G.left e₂ ∨ G.right e₁ = G.right e₂) → c e₁ ≠ c e₂) ∧
            ∀ x : X, G.subDegL (H j) x = 1 → ∀ e ∈ H j, G.left e = x → c e = !(β x) := fun j =>
      bipartite_deg2_path_matching_and_coloring G (H j).card (H j) le_rfl
        (fun y => Or.inr (hHY j y)) (hHX_le2 j)
    choose pair hpair hcol_layer using hlayer
    -- Key parity insight: D₁(H j) for EVEN j are pairwise disjoint, and for ODD j are pairwise disjoint!
    let D1 : Fin r → Finset X := fun j => Finset.univ.filter (fun x => G.subDegL (H j) x = 1)
    have hD1_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → j₁.1 % 2 = j₂.1 % 2 → Disjoint (D1 j₁) (D1 j₂) := by
      intro j₁ j₂ hne hpar
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (hD1 j₁ x).mp (Finset.mem_filter.mp hx1).2
      have h2 := (hD1 j₂ x).mp (Finset.mem_filter.mp hx2).2
      have hmem1 : x ∈ W ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩ ∨
          (∃ h : j₁.1 + 1 < r, x ∈ W ⟨j₁.1 + 1, Nat.succ_lt_succ j₁.2⟩) := by
        split_ifs at h1 with hlt
        · rcases h1 with ha | hb; exact Or.inl ha; exact Or.inr ⟨hlt, hb⟩
        · exact Or.inl h1
      have hmem2 : x ∈ W ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩ ∨
          (∃ h : j₂.1 + 1 < r, x ∈ W ⟨j₂.1 + 1, Nat.succ_lt_succ j₂.2⟩) := by
        split_ifs at h2 with hlt
        · rcases h2 with ha | hb; exact Or.inl ha; exact Or.inr ⟨hlt, hb⟩
        · exact Or.inl h2
      have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      rcases hmem1 with a1 | ⟨_, b1⟩ <;> rcases hmem2 with a2 | ⟨_, b2⟩
      · exact Finset.disjoint_left.mp (hW_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) a1 a2
      · exact Finset.disjoint_left.mp (hW_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) a1 b2
      · exact Finset.disjoint_left.mp (hW_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) b1 a2
      · exact Finset.disjoint_left.mp (hW_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) b1 b2
    let Seven : Finset X := (Finset.univ.filter (fun j : Fin r => j.1 % 2 = 0)).biUnion D1
    let Sodd : Finset X := (Finset.univ.filter (fun j : Fin r => j.1 % 2 = 1)).biUnion D1
    let mEven : X → X := fun x =>
      if h : ∃ j : Fin r, j.1 % 2 = 0 ∧ x ∈ D1 j then pair h.choose x else x
    let mOdd : X → X := fun x =>
      if h : ∃ j : Fin r, j.1 % 2 = 1 ∧ x ∈ D1 j then pair h.choose x else x
    have hmEven_eq : ∀ (j : Fin r) (x : X), j.1 % 2 = 0 → x ∈ D1 j → mEven x = pair j x := by
      intro j x hj hx
      have hex : ∃ j' : Fin r, j'.1 % 2 = 0 ∧ x ∈ D1 j' := ⟨j, hj, hx⟩
      simp only [mEven, dif_pos hex]
      have hEq : hex.choose = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hD1_disj hex.choose j hne (hex.choose_spec.1.trans hj.symm))
          hex.choose_spec.2 hx
      rw [hEq]
    have hmOdd_eq : ∀ (j : Fin r) (x : X), j.1 % 2 = 1 → x ∈ D1 j → mOdd x = pair j x := by
      intro j x hj hx
      have hex : ∃ j' : Fin r, j'.1 % 2 = 1 ∧ x ∈ D1 j' := ⟨j, hj, hx⟩
      simp only [mOdd, dif_pos hex]
      have hEq : hex.choose = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hD1_disj hex.choose j hne (hex.choose_spec.1.trans hj.symm))
          hex.choose_spec.2 hx
      rw [hEq]
    have hmEven_inv : ∀ x ∈ Seven, mEven x ∈ Seven ∧ mEven x ≠ x ∧ mEven (mEven x) = x := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxD⟩
      have hj0 : j.1 % 2 = 0 := (Finset.mem_filter.mp hj).2
      obtain ⟨hp1, hpne, hpinv⟩ := hpair j x (Finset.mem_filter.mp hxD).2
      have hpxD : pair j x ∈ D1 j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
      rw [hmEven_eq j x hj0 hxD, hmEven_eq j (pair j x) hj0 hpxD]
      exact ⟨Finset.mem_biUnion.mpr ⟨j, hj, hpxD⟩, hpne, hpinv⟩
    have hmOdd_inv : ∀ x ∈ Sodd, mOdd x ∈ Sodd ∧ mOdd x ≠ x ∧ mOdd (mOdd x) = x := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxD⟩
      have hj1 : j.1 % 2 = 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨hp1, hpne, hpinv⟩ := hpair j x (Finset.mem_filter.mp hxD).2
      have hpxD : pair j x ∈ D1 j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
      rw [hmOdd_eq j x hj1 hxD, hmOdd_eq j (pair j x) hj1 hpxD]
      exact ⟨Finset.mem_biUnion.mpr ⟨j, hj, hpxD⟩, hpne, hpinv⟩
    obtain ⟨β, hβEven, hβOdd⟩ :=
      exists_two_coloring_two_matchings mEven mOdd (Seven.card + Sodd.card) Seven Sodd le_rfl
        hmEven_inv hmOdd_inv
    have hβ_all : ∀ (j : Fin r) (x : X), G.subDegL (H j) x = 1 → β (pair j x) ≠ β x := by
      intro j x hx1
      have hxD : x ∈ D1 j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      by_cases hpar : j.1 % 2 = 0
      · rw [← hmEven_eq j x hpar hxD]
        exact hβEven x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩, hxD⟩)
      · have hpar1 : j.1 % 2 = 1 := by omega
        rw [← hmOdd_eq j x hpar1 hxD]
        exact hβOdd x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar1⟩, hxD⟩)
    choose cLayer hcLayer_prop hcLayer_miss using fun j => hcol_layer j β (hβ_all j)
    -- Assemble global coloring φ : E → ZMod (2 * r + 1)!
    let φ : E → ZMod (2 * r + 1) := fun e =>
      if e ∈ M then 0
      else if h : ∃ j : Fin r, e ∈ H j then layerCol r h.choose (cLayer h.choose e) else 0
    have hφ_M : ∀ e ∈ M, φ e = 0 := fun e he => by simp [φ, he]
    have hφ_H : ∀ (j : Fin r) (e : E), e ∈ H j → φ e = layerCol r j (cLayer j e) := by
      intro j e he
      have hnotM : e ∉ M := Finset.disjoint_right.mp (hMH_disj j) he
      have hex : ∃ j' : Fin r, e ∈ H j' := ⟨j, he⟩
      simp only [φ, if_neg hnotM, dif_pos hex]
      have hEq : hex.choose = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hHH_disj hex.choose j hne) hex.choose_spec he
      rw [hEq]
    have hφ_prop : G.IsProperColoring φ := by
      rw [isProperColoring_iff]
      intro e₁ e₂ hne hor
      rcases hcovE e₁ with h1M | ⟨j₁, h1H⟩ <;> rcases hcovE e₂ with h2M | ⟨j₂, h2H⟩
      · exfalso; rcases hor with hL | hR
        · exact (hM_match e₁ h1M e₂ h2M hne).1 hL
        · exact (hM_match e₁ h1M e₂ h2M hne).2 hR
      · rw [hφ_M e₁ h1M, hφ_H j₂ e₂ h2H]; exact (layerCol_ne_zero r j₂ _).symm
      · rw [hφ_H j₁ e₁ h1H, hφ_M e₂ h2M]; exact layerCol_ne_zero r j₁ _
      · rw [hφ_H j₁ e₁ h1H, hφ_H j₂ e₂ h2H]
        intro hEq
        obtain ⟨rfl, hcEq⟩ := layerCol_inj r hEq
        exact hcLayer_prop j₁ e₁ h1H e₂ h2H hne hor hcEq
    refine ⟨φ, hφ_prop, ?_⟩
    rintro (x | y)
    · -- Check cyclic-interval palette at x ∈ X!
      rw [toMultigraph_palette_inl]
      -- Helper: c ∈ paletteL φ x ↔ ...
      have h0_mem : (0 : ZMod (2 * r + 1)) ∈ G.paletteL φ x ↔ G.CoversLeft M x := by
        simp only [BipMultigraph.paletteL, BipMultigraph.CoversLeft, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e, heL, h0⟩
          rcases hcovE e with heM | ⟨j, heH⟩
          · exact ⟨e, heM, heL⟩
          · rw [hφ_H j e heH] at h0; exact False.elim (layerCol_ne_zero r j _ h0)
        · rintro ⟨e, heM, heL⟩; exact ⟨e, heL, hφ_M e heM⟩
      have hlayer_miss : ∀ (j : Fin r),
          (G.subDegL (H j) x = 0 →
            layerCol r j false ∉ G.paletteL φ x ∧ layerCol r j true ∉ G.paletteL φ x) ∧
          (G.subDegL (H j) x = 1 →
            layerCol r j (β x) ∉ G.paletteL φ x) := by
        intro j; constructor
        · intro h0; constructor <;> intro hmem <;>
          · simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
            have heL := (Finset.mem_filter.mp he).2
            rcases hcovE e with heM | ⟨j', heH⟩
            · rw [hφ_M e heM] at hcol; exact layerCol_ne_zero r j _ hcol.symm
            · rw [hφ_H j' e heH] at hcol
              obtain ⟨rfl, _⟩ := layerCol_inj r hcol
              have hpos : 0 < G.subDegL (H j') x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, heL⟩⟩
              omega
        · intro h1 hmem
          simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
          have heL := (Finset.mem_filter.mp he).2
          rcases hcovE e with heM | ⟨j', heH⟩
          · rw [hφ_M e heM] at hcol; exact layerCol_ne_zero r j _ hcol.symm
          · rw [hφ_H j' e heH] at hcol
            obtain ⟨rfl, hcEq⟩ := layerCol_inj r hcol
            have hnot := hcLayer_miss j' x h1 e heH heL
            rw [hcEq] at hnot
            cases β x <;> simp at hnot
      -- Any two distinct missing colors c₁, c₂ force paletteL φ x = univ \ {c₁, c₂}!
      have hpal_eq_of_miss : ∀ (a : ZMod (2 * r + 1)),
          a ∉ G.paletteL φ x → a + 1 ∉ G.paletteL φ x →
          IsCyclicInterval (G.paletteL φ x) := by
        intro a ha ha1
        have hsub : G.paletteL φ x ⊆ Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) := by
          intro c hc
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => ha (h ▸ hc), fun h => ha1 (h ▸ hc)⟩
        have hcard3 : (G.paletteL φ x).card = 2 * r - 1 :=
          (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
        have hne : a ≠ a + 1 := by
          intro hEq
          have h01 : (0 : ZMod (2 * r + 1)) = 1 := by
            have := congrArg (fun z => z - a) hEq; simpa using this
          have hv := congrArg ZMod.val h01
          rw [ZMod.val_zero, layer_one_val hr] at hv; omega
        have hEq : G.paletteL φ x = Finset.univ \ ({a, a + 1} : Finset (ZMod (2 * r + 1))) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                Finset.card_pair hne, hcard3]; omega)
        rw [hEq]; exact isCyclicInterval_compl_pair r hr a
      obtain ⟨k, hxk⟩ := hW_cov x
      by_cases hk0 : k.1 = 0
      · have hxW0 : x ∈ W 0 := by rwa [show k = 0 from Fin.ext hk0] at hxk
        have hnot0 : (0 : ZMod (2 * r + 1)) ∉ G.paletteL φ x := by
          rw [h0_mem]; exact (hW0 x).mp hxW0
        have hd0 : G.subDegL (H ⟨0, by omega⟩) x = 1 := by
          rw [hD1 ⟨0, by omega⟩ x]; split_ifs <;> [exact Or.inl hxW0; exact hxW0]
        have hmiss0 := (hlayer_miss ⟨0, by omega⟩).2 hd0
        cases hβx : β x
        · rw [hβx] at hmiss0
          refine hpal_eq_of_miss 0 hnot0 ?_
          simpa [layerCol] using hmiss0
        · rw [hβx] at hmiss0
          refine hpal_eq_of_miss ((2 * r : ℕ) : ZMod (2 * r + 1)) ?_ ?_
          · simpa [layerCol] using hmiss0
          · have : ((2 * r : ℕ) : ZMod (2 * r + 1)) + 1 = 0 := by
              have h := ZMod.natCast_self (2 * r + 1); rw [Nat.cast_add, Nat.cast_one] at h; exact h
            rwa [this]
      · by_cases hkr : k.1 < r
        · let j₁ : Fin r := ⟨k.1 - 1, by omega⟩
          let j₂ : Fin r := ⟨k.1, hkr⟩
          have hd1 : G.subDegL (H j₁) x = 1 := by
            rw [hD1 j₁ x]; rw [if_pos (by dsimp [j₁]; omega)]
            right; exact show x ∈ W ⟨j₁.1 + 1, _⟩ from (show ⟨j₁.1 + 1, _⟩ = k from Fin.ext (by dsimp [j₁]; omega)).symm ▸ hxk
          have hd2 : G.subDegL (H j₂) x = 1 := by
            rw [hD1 j₂ x]
            have hxk' : x ∈ W ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩ := by convert hxk
            split_ifs <;> [exact Or.inl hxk'; exact hxk']
          have hm1 := (hlayer_miss j₁).2 hd1
          have hm2 := (hlayer_miss j₂).2 hd2
          cases hβx : β x
          · rw [hβx] at hm1 hm2
            refine hpal_eq_of_miss (layerCol r j₁ false) hm1 ?_
            have hstep : layerCol r j₁ false + 1 = layerCol r j₂ false := by
              dsimp only [layerCol, j₁, j₂]; simp only [Bool.false_eq_true, ↓reduceIte]
              have : k.1 - 1 + 1 + 1 = k.1 + 1 := by omega
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, this]
            rwa [hstep]
          · rw [hβx] at hm1 hm2
            refine hpal_eq_of_miss (layerCol r j₂ true) hm2 ?_
            have hstep : layerCol r j₂ true + 1 = layerCol r j₁ true := by
              dsimp only [layerCol, j₁, j₂]; simp only [↓reduceIte]
              have : 2 * r - k.1 + 1 = 2 * r - (k.1 - 1) := by omega
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, this]
            rwa [hstep]
        · -- k.1 = r: x ∈ W r -> subDegL (H (r - 1)) x = 0 -> misses {r, r + 1}!
          have hkeq : k = ⟨r, by omega⟩ := Fin.ext (by change k.val = r; omega)
          let jlast : Fin r := ⟨r - 1, by omega⟩
          have hd0 : G.subDegL (H jlast) x = 0 := by
            have hx := hHX jlast x
            have hnotlt : ¬ (jlast.1 + 1 < r) := by dsimp [jlast]; omega
            rw [if_neg hnotlt] at hx
            have hnotprev : x ∉ W ⟨jlast.1, Nat.lt_succ_of_lt jlast.2⟩ := fun hp =>
              Finset.disjoint_left.mp (hW_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp [jlast] at this; omega))
                hp (hkeq ▸ hxk)
            have hcur : x ∈ W ⟨jlast.1 + 1, Nat.succ_lt_succ jlast.2⟩ := by
              have : (⟨jlast.1 + 1, Nat.succ_lt_succ jlast.2⟩ : Fin (r + 1)) = k :=
                Fin.ext (by dsimp [jlast]; have := k.2; omega)
              rwa [this]
            rw [if_neg hnotprev, if_pos hcur] at hx; exact hx
          obtain ⟨hmf, hmt⟩ := (hlayer_miss jlast).1 hd0
          refine hpal_eq_of_miss (layerCol r jlast false) hmf ?_
          have hstep : layerCol r jlast false + 1 = layerCol r jlast true := by
            dsimp only [layerCol, jlast]; simp only [Bool.false_eq_true, ↓reduceIte]
            have : r - 1 + 1 + 1 = 2 * r - (r - 1) := by omega
            rw [← Nat.cast_succ, Nat.succ_eq_add_one, this]
          rwa [hstep]
    · -- Every y ∈ Y has full palette Finset.univ (cyclic interval of length 2r + 1)!
      rw [toMultigraph_palette_inr]
      have hcard : (G.paletteR φ y).card = 2 * r + 1 :=
        (card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y)
      have hEq : G.paletteR φ y = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard, ZMod.card])
      rw [hEq]
      refine ⟨0, 2 * r + 1, le_rfl, ?_⟩
      ext z; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
      exact ⟨z.val, ZMod.val_lt z, by simp⟩

end MultiLayer

end PaletteIndexBiregular
