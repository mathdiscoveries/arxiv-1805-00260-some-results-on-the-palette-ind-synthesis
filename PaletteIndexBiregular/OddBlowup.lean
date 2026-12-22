/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.IntegralRatio
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.Data.ZMod.Basic

/-! # Connected simple blow-ups with five palettes -/

@[expose] public section
namespace PaletteIndexBiregular

open Classical

/-! ## Part 1: Integral Ratio `b = k * a` (`1 ≤ a`, `2 ≤ k`) -/

section Theorem4Integral

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-! ## Part 1b: Explicit Connected Simple `18t`-Vertex `(3t, 6t)` Sharpness Family (`t` Odd) -/

/-- Base `18`-vertex connected simple `(3, 6)`-biregular graph `G₁` from Theorem 4(1). -/
def base36Nbr : Fin 12 → Fin 3 → Fin 6
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 4
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 5
  | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 3
  | ⟨4, _⟩, ⟨0, _⟩ => 0 | ⟨4, _⟩, ⟨1, _⟩ => 2 | ⟨4, _⟩, ⟨2, _⟩ => 4
  | ⟨5, _⟩, ⟨0, _⟩ => 0 | ⟨5, _⟩, ⟨1, _⟩ => 2 | ⟨5, _⟩, ⟨2, _⟩ => 5
  | ⟨6, _⟩, ⟨0, _⟩ => 1 | ⟨6, _⟩, ⟨1, _⟩ => 2 | ⟨6, _⟩, ⟨2, _⟩ => 3
  | ⟨7, _⟩, ⟨0, _⟩ => 1 | ⟨7, _⟩, ⟨1, _⟩ => 2 | ⟨7, _⟩, ⟨2, _⟩ => 4
  | ⟨8, _⟩, ⟨0, _⟩ => 1 | ⟨8, _⟩, ⟨1, _⟩ => 2 | ⟨8, _⟩, ⟨2, _⟩ => 5
  | ⟨9, _⟩, ⟨0, _⟩ => 3 | ⟨9, _⟩, ⟨1, _⟩ => 4 | ⟨9, _⟩, ⟨2, _⟩ => 5
  | ⟨10, _⟩, ⟨0, _⟩ => 3 | ⟨10, _⟩, ⟨1, _⟩ => 4 | ⟨10, _⟩, ⟨2, _⟩ => 5
  | ⟨11, _⟩, ⟨0, _⟩ => 3 | ⟨11, _⟩, ⟨1, _⟩ => 4 | ⟨11, _⟩, ⟨2, _⟩ => 5

/-- Explicit `5`-palette proper `6`-edge-coloring of `G₁`. -/
def base36Col : Fin 12 → Fin 3 → Fin 6
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 5 | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 5
  | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨2, _⟩, ⟨1, _⟩ => 3 | ⟨2, _⟩, ⟨2, _⟩ => 4
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨4, _⟩, ⟨0, _⟩ => 4 | ⟨4, _⟩, ⟨1, _⟩ => 2 | ⟨4, _⟩, ⟨2, _⟩ => 3
  | ⟨5, _⟩, ⟨0, _⟩ => 5 | ⟨5, _⟩, ⟨1, _⟩ => 4 | ⟨5, _⟩, ⟨2, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1 | ⟨6, _⟩, ⟨1, _⟩ => 0 | ⟨6, _⟩, ⟨2, _⟩ => 3
  | ⟨7, _⟩, ⟨0, _⟩ => 2 | ⟨7, _⟩, ⟨1, _⟩ => 3 | ⟨7, _⟩, ⟨2, _⟩ => 4
  | ⟨8, _⟩, ⟨0, _⟩ => 0 | ⟨8, _⟩, ⟨1, _⟩ => 5 | ⟨8, _⟩, ⟨2, _⟩ => 2
  | ⟨9, _⟩, ⟨0, _⟩ => 4 | ⟨9, _⟩, ⟨1, _⟩ => 1 | ⟨9, _⟩, ⟨2, _⟩ => 5
  | ⟨10, _⟩, ⟨0, _⟩ => 1 | ⟨10, _⟩, ⟨1, _⟩ => 0 | ⟨10, _⟩, ⟨2, _⟩ => 3
  | ⟨11, _⟩, ⟨0, _⟩ => 5 | ⟨11, _⟩, ⟨1, _⟩ => 2 | ⟨11, _⟩, ⟨2, _⟩ => 0

lemma base36Nbr_inj : ∀ x : Fin 12, Function.Injective (base36Nbr x) := by
  decide

lemma base36Nbr_degR : ∀ y : Fin 6,
    ((Finset.univ : Finset (Fin 12 × Fin 3)).filter (fun p => base36Nbr p.1 p.2 = y)).card = 6 := by
  decide

lemma base36Col_injL : ∀ x : Fin 12, Function.Injective (base36Col x) := by
  decide

lemma base36Col_injR : ∀ p₁ p₂ : Fin 12 × Fin 3,
    p₁ ≠ p₂ → base36Nbr p₁.1 p₁.2 = base36Nbr p₂.1 p₂.2 →
      base36Col p₁.1 p₁.2 ≠ base36Col p₂.1 p₂.2 := by
  decide

lemma base36Col_four_palettes :
    ((Finset.univ : Finset (Fin 12)).image
      (fun x => (Finset.univ : Finset (Fin 3)).image (base36Col x))).card = 4 := by
  decide

lemma base36Nbr_half_even : ∀ x : Fin 12,
    ((Finset.univ : Finset (Fin 3)).filter (fun r => (base36Nbr x r).1 < 3)).card = 0 ∨
    ((Finset.univ : Finset (Fin 3)).filter (fun r => (base36Nbr x r).1 < 3)).card = 2 := by
  decide

/-- Transport `BipMultigraph` properties along equivalences on `X`, `Y`, `E`. -/
lemma transport_bip_properties {X₁ Y₁ E₁ X₂ Y₂ E₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype E₁] [Fintype X₂] [Fintype Y₂] [Fintype E₂]
    (G : BipMultigraph X₁ Y₁ E₁) (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eE : E₁ ≃ E₂) :
    let G' : BipMultigraph X₂ Y₂ E₂ := ⟨fun e => eX (G.left (eE.symm e)), fun e => eY (G.right (eE.symm e))⟩
    (G.IsSimple ↔ G'.IsSimple) ∧
    (∀ a b, G.IsBiregular a b ↔ G'.IsBiregular a b) ∧
    (G.toMultigraph.IsConnected ↔ G'.toMultigraph.IsConnected) ∧
    G.paletteIndex = G'.paletteIndex := by
  dsimp only
  let G' : BipMultigraph X₂ Y₂ E₂ := ⟨fun e => eX (G.left (eE.symm e)), fun e => eY (G.right (eE.symm e))⟩
  have hmult : ∀ x y, G'.mult (eX x) (eY y) = G.mult x y := fun x y => by
    unfold BipMultigraph.mult
    refine Finset.card_bij (fun e _ => eE.symm e) ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hL, hR⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eX.injective hL, eY.injective hR⟩
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hL, hR⟩
      exact ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G', hL], by simp [G', hR]⟩, by simp⟩
  have hdegL : ∀ x, G'.degL (eX x) = G.degL x := fun x => by
    unfold BipMultigraph.degL BipMultigraph.subDegL
    refine Finset.card_bij (fun e _ => eE.symm e) ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
    · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eX.injective (Finset.mem_filter.mp he).2⟩
    · intro e he; exact ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G', (Finset.mem_filter.mp he).2]⟩, by simp⟩
  have hdegR : ∀ y, G'.degR (eY y) = G.degR y := fun y => by
    unfold BipMultigraph.degR BipMultigraph.subDegR
    refine Finset.card_bij (fun e _ => eE.symm e) ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
    · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eY.injective (Finset.mem_filter.mp he).2⟩
    · intro e he; exact ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G', (Finset.mem_filter.mp he).2]⟩, by simp⟩
  have hcol_iff : ∀ {n : ℕ} (φ : E₁ → Fin n),
      (G.IsProperColoring φ ↔ G'.IsProperColoring (fun e => φ (eE.symm e))) ∧
      (G.palettes φ).card = (G'.palettes (fun e => φ (eE.symm e))).card := by
    intro n φ
    constructor
    · rw [isProperColoring_iff, isProperColoring_iff]
      constructor
      · intro h e₁ e₂ hne hor
        apply h (eE.symm e₁) (eE.symm e₂) (fun h' => hne (eE.symm.injective h'))
        rcases hor with hL | hR
        · exact Or.inl (eX.injective hL)
        · exact Or.inr (eY.injective hR)
      · intro h e₁ e₂ hne hor
        have := h (eE e₁) (eE e₂) (fun h' => hne (eE.injective h'))
          (by rcases hor with hL | hR <;> [exact Or.inl (by simp [G', hL]); exact Or.inr (by simp [G', hR])])
        simpa using this
    · congr 1
      ext S
      simp only [BipMultigraph.palettes, Multigraph.palettes, Finset.mem_image, Finset.mem_univ, true_and]
      have hpalL : ∀ x, G'.paletteL (fun e => φ (eE.symm e)) (eX x) = G.paletteL φ x := fun x => by
        ext c; simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e, heL, rfl⟩; exact ⟨eE.symm e, eX.injective heL, rfl⟩
        · rintro ⟨e, heL, rfl⟩; exact ⟨eE e, by simp [G', heL], by simp⟩
      have hpalR : ∀ y, G'.paletteR (fun e => φ (eE.symm e)) (eY y) = G.paletteR φ y := fun y => by
        ext c; simp only [BipMultigraph.paletteR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e, heR, rfl⟩; exact ⟨eE.symm e, eY.injective heR, rfl⟩
        · rintro ⟨e, heR, rfl⟩; exact ⟨eE e, by simp [G', heR], by simp⟩
      constructor
      · rintro ⟨x | y, rfl⟩
        · exact ⟨Sum.inl (eX x), by rw [toMultigraph_palette_inl, toMultigraph_palette_inl, hpalL]⟩
        · exact ⟨Sum.inr (eY y), by rw [toMultigraph_palette_inr, toMultigraph_palette_inr, hpalR]⟩
      · rintro ⟨x | y, rfl⟩
        · exact ⟨Sum.inl (eX.symm x), by rw [toMultigraph_palette_inl, toMultigraph_palette_inl, ← hpalL, eX.apply_symm_apply]⟩
        · exact ⟨Sum.inr (eY.symm y), by rw [toMultigraph_palette_inr, toMultigraph_palette_inr, ← hpalR, eY.apply_symm_apply]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h x y; rw [← eX.apply_symm_apply x, ← eY.apply_symm_apply y, hmult]; exact h _ _
    · intro h x y; rw [← hmult x y]; exact h _ _
  · intro a b; constructor
    · rintro ⟨⟨x0⟩, ⟨y0⟩, hL, hR⟩
      exact ⟨⟨eX x0⟩, ⟨eY y0⟩, fun x => by rw [← eX.apply_symm_apply x, hdegL]; exact hL _,
        fun y => by rw [← eY.apply_symm_apply y, hdegR]; exact hR _⟩
    · rintro ⟨⟨x0⟩, ⟨y0⟩, hL, hR⟩
      exact ⟨⟨eX.symm x0⟩, ⟨eY.symm y0⟩, fun x => by rw [← hdegL x]; exact hL _,
        fun y => by rw [← hdegR y]; exact hR _⟩
  · let eV : X₁ ⊕ Y₁ ≃ X₂ ⊕ Y₂ := Equiv.sumCongr eX eY
    have hadj : ∀ u v, G.toMultigraph.AdjIn Finset.univ u v ↔ G'.toMultigraph.AdjIn Finset.univ (eV u) (eV v) := by
      intro u v; constructor
      · rintro ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨eE e, Finset.mem_univ _, Or.inl ⟨by simp [G', eV, BipMultigraph.toMultigraph], by simp [G', eV, BipMultigraph.toMultigraph]⟩⟩
        · exact ⟨eE e, Finset.mem_univ _, Or.inr ⟨by simp [G', eV, BipMultigraph.toMultigraph], by simp [G', eV, BipMultigraph.toMultigraph]⟩⟩
      · rintro ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨eE.symm e, Finset.mem_univ _, Or.inl ⟨eV.injective ?_, eV.injective ?_⟩⟩
          · simpa [G', eV, BipMultigraph.toMultigraph] using h1
          · simpa [G', eV, BipMultigraph.toMultigraph] using h2
        · refine ⟨eE.symm e, Finset.mem_univ _, Or.inr ⟨eV.injective ?_, eV.injective ?_⟩⟩
          · simpa [G', eV, BipMultigraph.toMultigraph] using h1
          · simpa [G', eV, BipMultigraph.toMultigraph] using h2
    have hreach : ∀ u v, G.toMultigraph.ReachableIn Finset.univ u v ↔
        G'.toMultigraph.ReachableIn Finset.univ (eV u) (eV v) := by
      intro u v; constructor
      · intro hr; induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mp hstep)
      · intro hr
        have hback : ∀ a b, G'.toMultigraph.ReachableIn Finset.univ a b →
            G.toMultigraph.ReachableIn Finset.univ (eV.symm a) (eV.symm b) := by
          intro a b h'; induction h' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            refine Relation.ReflTransGen.tail ih ((hadj _ _).mpr ?_)
            simpa using hstep
        simpa using hback _ _ hr
    constructor
    · rintro ⟨⟨u0⟩, hconn⟩
      exact ⟨⟨eV u0⟩, fun u v => by
        rw [← eV.apply_symm_apply u, ← eV.apply_symm_apply v]; exact (hreach _ _).mp (hconn _ _)⟩
    · rintro ⟨⟨u0⟩, hconn⟩
      exact ⟨⟨eV.symm u0⟩, fun u v => (hreach u v).mpr (hconn _ _)⟩
  · unfold BipMultigraph.paletteIndex
    congr 1; ext p; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, φ, hφ, hcard⟩
      exact ⟨n, fun e => φ (eE.symm e), (hcol_iff φ).1.mp hφ, (hcol_iff φ).2.symm.trans hcard⟩
    · rintro ⟨n, φ', hφ', hcard'⟩
      let φ : E₁ → Fin n := fun e => φ' (eE e)
      have hEq : (fun e => φ (eE.symm e)) = φ' := funext (fun e => by simp [φ])
      exact ⟨n, φ, (hcol_iff φ).1.mpr (hEq.symm ▸ hφ'), ((hcol_iff φ).2.trans (hEq ▸ hcard'))⟩

set_option maxHeartbeats 1600000 in
theorem theorem_4_sharpness_3t_6t (t : ℕ) (ht : 1 ≤ t) (hodd : Odd t) :
    ∃ G : BipMultigraph (Fin (12 * t)) (Fin (6 * t)) (Fin (36 * t * t)),
      G.IsSimple ∧ G.IsBiregular (3 * t) (6 * t) ∧ G.toMultigraph.IsConnected ∧
      G.paletteIndex = 5 := by
  letI : NeZero t := ⟨by omega⟩
  let eqX : DecidableEq (Fin 12 × Fin t) := fun a b => propDecidable (a = b)
  let eqY : DecidableEq (Fin 6 × Fin t) := fun a b => propDecidable (a = b)
  let Gt : BipMultigraph (Fin 12 × Fin t) (Fin 6 × Fin t) (Fin 12 × Fin 3 × Fin t × Fin t) := {
    left := fun e => (e.1, e.2.2.1)
    right := fun e => (base36Nbr e.1 e.2.1, e.2.2.2)
  }
  have hsimple : Gt.IsSimple := by
    rintro ⟨x, p⟩ ⟨y, q⟩
    unfold BipMultigraph.mult
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases (Finset.mem_filter.mp he₁).2 with ⟨hL1, hR1⟩
    rcases (Finset.mem_filter.mp he₂).2 with ⟨hL2, hR2⟩
    dsimp only [Gt] at hL1 hR1 hL2 hR2
    have hx1 := (Prod.mk.inj hL1).1; have hp1 := (Prod.mk.inj hL1).2
    have hx2 := (Prod.mk.inj hL2).1; have hp2 := (Prod.mk.inj hL2).2
    have hy1 := (Prod.mk.inj hR1).1; have hq1 := (Prod.mk.inj hR1).2
    have hy2 := (Prod.mk.inj hR2).1; have hq2 := (Prod.mk.inj hR2).2
    have hxEq : e₁.1 = e₂.1 := hx1.trans hx2.symm
    have hrEq : e₁.2.1 = e₂.2.1 := base36Nbr_inj e₁.1 (by rw [hxEq] at hy1 ⊢; exact hy1.trans hy2.symm)
    exact Prod.ext hxEq (Prod.ext hrEq (Prod.ext (hp1.trans hp2.symm) (hq1.trans hq2.symm)))
  have hbireg : Gt.IsBiregular (3 * t) (6 * t) := by
    refine ⟨⟨(0, ⟨0, by omega⟩)⟩, ⟨(0, ⟨0, by omega⟩)⟩, ?_, ?_⟩
    · rintro ⟨x, p⟩
      unfold BipMultigraph.degL BipMultigraph.subDegL
      have hcard : Fintype.card (Fin 3 × Fin t) = 3 * t := by simp
      rw [← hcard]
      refine Finset.card_bij (fun e _ => (e.2.1, e.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro e₁ he₁ e₂ he₂ hEq
        have hL1 := (Finset.mem_filter.mp he₁).2; have hL2 := (Finset.mem_filter.mp he₂).2
        dsimp only [Gt] at hL1 hL2
        exact Prod.ext ((Prod.mk.inj hL1).1.trans (Prod.mk.inj hL2).1.symm)
          (Prod.ext (Prod.mk.inj hEq).1 (Prod.ext ((Prod.mk.inj hL1).2.trans (Prod.mk.inj hL2).2.symm)
            (Prod.mk.inj hEq).2))
      · rintro ⟨r, q⟩ _
        exact ⟨(x, r, p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨y, q⟩
      unfold BipMultigraph.degR BipMultigraph.subDegR
      let S := (Finset.univ : Finset (Fin 12 × Fin 3)).filter (fun p => base36Nbr p.1 p.2 = y)
      have hcard : (S ×ˢ (Finset.univ : Finset (Fin t))).card = 6 * t := by
        rw [Finset.card_product, base36Nbr_degR y]; simp
      rw [← hcard]
      refine Finset.card_bij (fun e _ => ((e.1, e.2.1), e.2.2.1)) ?_ ?_ ?_
      · intro e he
        have hR := (Finset.mem_filter.mp he).2; dsimp only [Gt] at hR
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hR).1⟩, Finset.mem_univ _⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have hR1 := (Finset.mem_filter.mp he₁).2; have hR2 := (Finset.mem_filter.mp he₂).2
        dsimp only [Gt] at hR1 hR2
        have h12 := Prod.mk.inj (Prod.mk.inj hEq).1
        exact Prod.ext h12.1 (Prod.ext h12.2 (Prod.ext (Prod.mk.inj hEq).2
          ((Prod.mk.inj hR1).2.trans (Prod.mk.inj hR2).2.symm)))
      · rintro ⟨⟨x, r⟩, p⟩ hmem
        have hnr := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        exact ⟨(x, r, p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hnr rfl⟩, rfl⟩
  have hconn : Gt.toMultigraph.IsConnected := by
    let p0 : Fin t := ⟨0, by omega⟩
    let root : (Fin 12 × Fin t) ⊕ (Fin 6 × Fin t) := Sum.inr (0, p0)
    have hstep : ∀ (x : Fin 12) (r : Fin 3) (p q : Fin t),
        Gt.toMultigraph.AdjIn Finset.univ (Sum.inl (x, p)) (Sum.inr (base36Nbr x r, q)) := fun x r p q =>
      ⟨(x, r, p, q), Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have hstep_symm : ∀ (x : Fin 12) (r : Fin 3) (p q : Fin t),
        Gt.toMultigraph.AdjIn Finset.univ (Sum.inr (base36Nbr x r, q)) (Sum.inl (x, p)) := fun x r p q =>
      ⟨(x, r, p, q), Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
    have hR : ∀ (u v : (Fin 12 × Fin t) ⊕ (Fin 6 × Fin t)),
        Gt.toMultigraph.ReachableIn Finset.univ u v →
        Gt.toMultigraph.ReachableIn Finset.univ v u := by
      intro u v hr; induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => rcases hs with ⟨e, he, hor⟩; exact Relation.ReflTransGen.head ⟨e, he, hor.elim (fun h => Or.inr h) (fun h => Or.inl h)⟩ ih
    have hto_root_Y : ∀ (y : Fin 6) (q : Fin t), Gt.toMultigraph.ReachableIn Finset.univ root (Sum.inr (y, q)) := by
      intro y q
      fin_cases y
      · -- y = 0: root -- (0, p0) -- (0, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 0 0 p0 p0)) (hstep 0 0 p0 q)
      · -- y = 1: root -- (0, p0) -- (1, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 0 0 p0 p0)) (hstep 0 1 p0 q)
      · -- y = 2: root -- (3, p0) -- (2, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 3 0 p0 p0)) (hstep 3 1 p0 q)
      · -- y = 3: root -- (0, p0) -- (3, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 0 0 p0 p0)) (hstep 0 2 p0 q)
      · -- y = 4: root -- (1, p0) -- (4, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 1 0 p0 p0)) (hstep 1 2 p0 q)
      · -- y = 5: root -- (2, p0) -- (5, q)
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (hstep_symm 2 0 p0 p0)) (hstep 2 2 p0 q)
    have hto_root : ∀ u : (Fin 12 × Fin t) ⊕ (Fin 6 × Fin t),
        Gt.toMultigraph.ReachableIn Finset.univ root u := by
      rintro (⟨x, p⟩ | ⟨y, q⟩)
      · exact Relation.ReflTransGen.tail (hto_root_Y (base36Nbr x 0) p0) (hstep_symm x 0 p p0)
      · exact hto_root_Y y q
    exact ⟨⟨root⟩, fun u v => Relation.ReflTransGen.trans (hR _ _ (hto_root u)) (hto_root v)⟩
  -- Upper bound Gt.paletteIndex ≤ 5 via explicit blow-up coloring.
  have hle5 : Gt.paletteIndex ≤ 5 := by
    let φ : (Fin 12 × Fin 3 × Fin t × Fin t) → Fin 6 × Fin t := fun e =>
      (base36Col e.1 e.2.1, e.2.2.1 + e.2.2.2)
    have hφ_prop : Gt.IsProperColoring φ := by
      rw [isProperColoring_iff]; intro e₁ e₂ hne hor hEq
      have hcEq : base36Col e₁.1 e₁.2.1 = base36Col e₂.1 e₂.2.1 := congrArg Prod.fst hEq
      have hsEq : e₁.2.2.1 + e₁.2.2.2 = e₂.2.2.1 + e₂.2.2.2 := congrArg Prod.snd hEq
      rcases hor with hL | hR
      · have hxEq : e₁.1 = e₂.1 := (Prod.mk.inj hL).1
        have hpEq : e₁.2.2.1 = e₂.2.2.1 := (Prod.mk.inj hL).2
        have hrEq : e₁.2.1 = e₂.2.1 := base36Col_injL e₁.1 (by rw [hxEq] at hcEq ⊢; exact hcEq)
        rw [hpEq] at hsEq
        have hqEq := add_left_cancel hsEq
        exact hne (Prod.ext hxEq (Prod.ext hrEq (Prod.ext hpEq hqEq)))
      · have hyEq : base36Nbr e₁.1 e₁.2.1 = base36Nbr e₂.1 e₂.2.1 := (Prod.mk.inj hR).1
        have hqEq : e₁.2.2.2 = e₂.2.2.2 := (Prod.mk.inj hR).2
        have hxrEq : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := by
          by_contra hne'
          exact base36Col_injR (e₁.1, e₁.2.1) (e₂.1, e₂.2.1) hne' hyEq hcEq
        have hxEq := (Prod.mk.inj hxrEq).1
        have hrEq := (Prod.mk.inj hxrEq).2
        rw [hqEq] at hsEq
        have hpEq := add_right_cancel hsEq
        exact hne (Prod.ext hxEq (Prod.ext hrEq (Prod.ext hpEq hqEq)))
    -- Every palette of (x, p) equals ((univ.image (base36Col x)) ×ˢ univ), giving 4 X-palettes + 1 Y-palette.
    have hpalL : ∀ (x : Fin 12) (p : Fin t),
        Gt.paletteL φ (x, p) = ((Finset.univ : Finset (Fin 3)).image (base36Col x)) ×ˢ Finset.univ := by
      intro x p; ext ⟨c, k⟩
      simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_product, and_true]
      constructor
      · rintro ⟨⟨x', r, p', q⟩, hL, hEq⟩
        have hx : x' = x := (Prod.mk.inj hL).1
        have hc : base36Col x' r = c := congrArg Prod.fst hEq
        exact ⟨r, hx ▸ hc⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(x, r, p, k - p), rfl, Prod.ext rfl (show p + (k - p) = k by rw [add_comm, sub_add_cancel])⟩
    have hpalR : ∀ (y : Fin 6) (q : Fin t), Gt.paletteR φ (y, q) = Finset.univ := fun y q =>
      Finset.eq_univ_of_card _ (by
        have h1 := card_paletteR_of_proper Gt hφ_prop (y, q)
        rw [hbireg.2.2.2 (y, q)] at h1; simpa using h1)
    have hcard_pal : (Gt.palettes φ).card ≤ 5 := by
      have hsub : Gt.palettes φ ⊆ insert Finset.univ
          (((Finset.univ : Finset (Fin 12)).image
            (fun x => (Finset.univ : Finset (Fin 3)).image (base36Col x))).image
            (fun S => S ×ˢ (Finset.univ : Finset (Fin t)))) := by
        intro P hP
        rcases Finset.mem_image.mp hP with ⟨⟨x, p⟩ | ⟨y, q⟩, _, rfl⟩
        · rw [toMultigraph_palette_inl, hpalL]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
        · rw [toMultigraph_palette_inr, hpalR]
          exact Finset.mem_insert_self _ _
      refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
      have bound : (((Finset.univ : Finset (Fin 12)).image
          (fun x => (Finset.univ : Finset (Fin 3)).image (base36Col x))).image
          (fun S => S ×ˢ (Finset.univ : Finset (Fin t)))).card ≤ 4 :=
        Finset.card_image_le.trans base36Col_four_palettes.le
      omega
    exact le_trans (paletteIndex_le Gt hφ_prop) hcard_pal
  -- Lower bound Gt.paletteIndex ≥ 5 via parity obstruction to HasRegularKPartition (3*t) 2!
  have hno_reg : ¬ Gt.HasRegularKPartition (3 * t) 2 := by
    rintro ⟨Xpart, _, _, hreg⟩
    let S := Xpart 0
    have hS := hreg 0
    let Y1 : Finset (Fin 6 × Fin t) := Finset.univ.filter (fun v => v.1.1 < 3)
    have hY1_card : Y1.card = 3 * t := by
      have h1 : Y1 = ((Finset.univ : Finset (Fin 6)).filter (fun y => y.1 < 3)) ×ˢ Finset.univ := by
        ext ⟨y, q⟩; simp [Y1]
      rw [h1, Finset.card_product]
      have h3 : ((Finset.univ : Finset (Fin 6)).filter (fun y => y.1 < 3)).card = 3 := by decide
      rw [h3]; simp
    -- Count edges between S and Y1 two ways:
    -- Way 1 (from Y1): ∑ v ∈ Y1, (3 * t) = 9 * t * t (odd for odd t)
    let E1 := Finset.univ.filter (fun e : Fin 12 × Fin 3 × Fin t × Fin t =>
      Gt.left e ∈ S ∧ Gt.right e ∈ Y1)
    have hway1 : E1.card = 9 * t * t := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter E1 Y1 Gt.right
      have hf : E1.filter (fun e => Gt.right e ∈ Y1) = E1 := by ext e; simp [E1]
      rw [hf] at hfib; rw [← hfib]
      have hterm : ∀ v ∈ Y1, (E1.filter (fun e => Gt.right e = v)).card = 3 * t := by
        intro v hv
        rw [← hS v]; congr 1; ext e
        simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hL, _⟩, hR⟩ => ⟨hL, hR⟩, fun ⟨hL, hR⟩ => ⟨⟨hL, hR.symm ▸ hv⟩, hR⟩⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hY1_card]; ring
    -- Way 2 (from S): each (x, p) ∈ S sends 0 or 2*t edges to Y1 (even)
    have hway2 : Even E1.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter E1 S Gt.left
      have hf : E1.filter (fun e => Gt.left e ∈ S) = E1 := by ext e; simp [E1]; exact fun h _ => h
      rw [hf] at hfib; rw [← hfib]
      have sum_even (s : Finset (Fin 12 × Fin t)) (f : Fin 12 × Fin t → ℕ)
          (h : ∀ v ∈ s, Even (f v)) : Even (∑ v ∈ s, f v) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert v s hv ih =>
          rw [Finset.sum_insert hv]
          exact (h v (Finset.mem_insert_self _ _)).add
            (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
      apply sum_even
      rintro ⟨x, p⟩ hx
      have hterm : (E1.filter (fun e => Gt.left e = (x, p))).card =
          ((Finset.univ : Finset (Fin 3)).filter (fun r => (base36Nbr x r).1 < 3)).card * t := by
        have hcard : (((Finset.univ : Finset (Fin 3)).filter (fun r => (base36Nbr x r).1 < 3)) ×ˢ
            (Finset.univ : Finset (Fin t))).card =
            ((Finset.univ : Finset (Fin 3)).filter (fun r => (base36Nbr x r).1 < 3)).card * t := by
          rw [Finset.card_product]; simp
        rw [← hcard]
        refine Finset.card_bij (fun e _ => (e.2.1, e.2.2.2)) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨he1, hL⟩
          have hxEq : e.1 = x := (Prod.mk.inj hL).1
          have hY := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).2.2).2
          dsimp only [Gt] at hY
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxEq ▸ hY⟩, Finset.mem_univ _⟩
        · intro e₁ he₁ e₂ he₂ hEq
          have hL1 := (Finset.mem_filter.mp he₁).2; have hL2 := (Finset.mem_filter.mp he₂).2
          exact Prod.ext ((Prod.mk.inj hL1).1.trans (Prod.mk.inj hL2).1.symm)
            (Prod.ext (Prod.mk.inj hEq).1 (Prod.ext ((Prod.mk.inj hL1).2.trans (Prod.mk.inj hL2).2.symm)
              (Prod.mk.inj hEq).2))
        · rintro ⟨r, q⟩ hrq
          have hr := (Finset.mem_filter.mp (Finset.mem_product.mp hrq).1).2
          refine ⟨(x, r, p, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩, rfl⟩, rfl⟩
      rw [hterm]
      rcases base36Nbr_half_even x with h0 | h2
      · rw [h0, zero_mul]; exact ⟨0, rfl⟩
      · rw [h2]; exact ⟨t, by ring⟩
    rw [hway1] at hway2
    exact (Nat.not_even_iff_odd.mpr (((by decide : Odd (9 : ℕ)).mul hodd).mul hodd)) hway2
  have hge5 : 5 ≤ Gt.paletteIndex := by
    have hb : Gt.IsBiregular (3 * t) (2 * (3 * t)) := by
      have : 2 * (3 * t) = 6 * t := by ring
      rwa [this]
    exact (theorem_4_integral_ratio (3 * t) 2 (by omega) le_rfl Gt hb).2.2 hno_reg
  have hGt5 : Gt.paletteIndex = 5 := by omega
  -- Transport along explicit Fin equivalences!
  let eX : (Fin 12 × Fin t) ≃ Fin (12 * t) := finProdFinEquiv
  let eY : (Fin 6 × Fin t) ≃ Fin (6 * t) := finProdFinEquiv
  let eE : (Fin 12 × Fin 3 × Fin t × Fin t) ≃ Fin (36 * t * t) :=
    Fintype.equivFinOfCardEq (by simp; ring)
  obtain ⟨hS, hB, hC, hP⟩ := transport_bip_properties Gt eX eY eE
  exact ⟨⟨fun e => eX (Gt.left (eE.symm e)), fun e => eY (Gt.right (eE.symm e))⟩,
    hS.mp hsimple, (hB (3 * t) (6 * t)).mp hbireg, hC.mp hconn, hP.symm.trans hGt5⟩

end Theorem4Integral

end PaletteIndexBiregular
