/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.NonIntegral
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 4: Universal Palette-Index Gap and Half-Integral Classification

Proves unconditionally in pure-kernel Lean 4 all parts of Theorem 4 for arbitrary finite
nonempty `(a, b)`-biregular bipartite loopless multigraphs (`1 ≤ a < b`, `k = ⌈b/a⌉ ≥ 2`):
1. Deficit Sharing Principle and full-class regularity extraction;
2. Integral ratio (`b = ka`): `š(G) ≠ k + 2`, `š(G) = k + 1 ↔ HasRegularKPartition a k`,
   otherwise `š(G) ≥ k + 3`, plus the connected simple `18t`-vertex `(3t, 6t)` family (`t` odd);
3. Non-integral ratio (`a ∤ b`): `š(G) ≥ k + 2`, and `š(G) ≥ k + 3` whenever `a ∤ 2b`;
4. Half-integral characterization (`a = 2s, b = (2k - 1)s`): `š(G) = k + 2 ↔ HasHalfIntegralStructure s k`;
5. Realization of both `(H1)` and `(H2)` on `K_{2s, (2k - 1)s}` with `š = k + 2`.
-/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Half-integral characterization and complete bipartite examples -/

section Theorem4NonIntegral

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

set_option maxHeartbeats 2400000 in
/-- Theorem 4(2b): Half-integral exact characterization `š(G) = k + 2 ↔ HasHalfIntegralStructure s k`. -/
theorem theorem_4_half_integral_iff (s k : ℕ) (hs : 1 ≤ s) (hk : 2 ≤ k)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2 * s) ((2 * k - 1) * s)) :
    G.paletteIndex = k + 2 ↔ G.HasHalfIntegralStructure s k := by
  have ha : 1 ≤ 2 * s := by omega
  have hab : 2 * s < (2 * k - 1) * s := by
    have : 2 < 2 * k - 1 := by omega
    nlinarith
  have hndiv : ¬ (2 * s ∣ (2 * k - 1) * s) := by
    rintro ⟨q, hq⟩
    have : 2 * k - 1 = 2 * q := by
      have : (2 * k - 1) * s = (2 * q) * s := by linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) this
    omega
  have hk_eq : ((2 * k - 1) * s + 2 * s - 1) / (2 * s) = k := by
    have h1 : (2 * k - 1) * s + 2 * s - 1 = (2 * s) * k + (s - 1) := by
      cases hk' : k with
      | zero => omega
      | succ m =>
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]
        have : (2 * m + 1) * s + 2 * s = 2 * s * (m + 1) + s := by ring
        omega
    rw [h1, Nat.mul_add_div (by omega : 0 < 2 * s), Nat.div_eq_of_lt (by omega : s - 1 < 2 * s), add_zero]
  have hge : k + 2 ≤ G.paletteIndex := by
    have := (theorem_4_nonintegral_lower_bounds (2 * s) ((2 * k - 1) * s) ha hab hndiv G hG).1
    rwa [hk_eq] at this
  constructor
  · intro hEq
    obtain ⟨n₀, φ₀, hφ₀, hcard₀⟩ := exists_coloring_paletteIndex G
    obtain ⟨_, himp⟩ := theorem_4_nonintegral_core (2 * s) ((2 * k - 1) * s) ha hab hndiv G hG φ₀ hφ₀
    rw [hk_eq, hcard₀] at himp
    obtain ⟨_, s', hs', _, hstruct⟩ := himp hEq
    have hss : s' = s := by omega
    rwa [hss] at hstruct
  · -- Sufficiency: build proper coloring with ≤ k + 2 palettes from (H1) or (H2)!
    rintro ⟨Xpart, hdisj, hreg, hH1 | hH2⟩
    · -- Structure (H1) -> coloring with k X-palettes and 2 Y-palettes (k + 2 total)!
      rcases hH1 with ⟨Xlast, Y₁, Y₂, hXlast_sub, hXlast_reg, hYdisj, hYcov, hXk_deg⟩
      let X' := Finset.univ \ Finset.univ.biUnion Xpart
      let Xk := X' \ Xlast
      -- Combine Xpart (k - 2 parts) and Xlast into k - 1 parts FullPart : Fin (k - 1) → Finset X
      let FullPart : Fin (k - 1) → Finset X := fun i =>
        if h : i.1 < k - 2 then Xpart ⟨i.1, h⟩ else Xlast
      have hFull_reg : ∀ i : Fin (k - 1), G.IsRegularSubPart (2 * s) (FullPart i) := fun i => by
        dsimp only [FullPart]; split_ifs with h; exact hreg _; exact hXlast_reg
      have hFull_disj : ∀ i j : Fin (k - 1), i ≠ j → Disjoint (FullPart i) (FullPart j) := by
        intro i j hij; dsimp only [FullPart]; split_ifs with h1 h2 h3
        · exact hdisj _ _ (fun h => hij (Fin.ext (congrArg (@Fin.val (k - 2)) h)))
        · rw [Finset.disjoint_right]; intro x hxL hxP
          exact (Finset.mem_sdiff.mp (hXlast_sub hxL)).2 (Finset.mem_biUnion.mpr ⟨⟨i.1, h1⟩, Finset.mem_univ _, hxP⟩)
        · rw [Finset.disjoint_left]; intro x hxL hxP
          exact (Finset.mem_sdiff.mp (hXlast_sub hxL)).2 (Finset.mem_biUnion.mpr ⟨⟨j.1, h3⟩, Finset.mem_univ _, hxP⟩)
        · exact False.elim (hij (Fin.ext (by omega)))
      have hXk_disj_Full : ∀ i : Fin (k - 1), Disjoint Xk (FullPart i) := fun i => by
        rw [Finset.disjoint_left]; intro x hxK hxF
        dsimp only [FullPart] at hxF; split_ifs at hxF with h
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxK).1).2 (Finset.mem_biUnion.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, hxF⟩)
        · exact (Finset.mem_sdiff.mp hxK).2 hxF
      have hX_cover : ∀ x : X, x ∈ Xk ∨ ∃ i : Fin (k - 1), x ∈ FullPart i := by
        intro x
        by_cases hbi : x ∈ Finset.univ.biUnion Xpart
        · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hxi⟩
          right; exact ⟨⟨i.1, by omega⟩, by simp [FullPart, i.2, hxi]⟩
        · by_cases hL : x ∈ Xlast
          · right; exact ⟨⟨k - 2, by omega⟩, by simp [FullPart, hL]⟩
          · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbi⟩, hL⟩
      -- Every y ∈ Y receives s edges from Xk!
      have hXk_degR : ∀ y : Y, (Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y)).card = s := by
        intro y
        have htot := hG.2.2.2 y
        -- Partition edges incident with y into Xk and FullPart 0..k-2!
        have hpart : Finset.univ.filter (fun e : E => G.right e = y) =
            Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y) ∪
            (Finset.univ : Finset (Fin (k - 1))).biUnion
              (fun i => Finset.univ.filter (fun e : E => G.left e ∈ FullPart i ∧ G.right e = y)) := by
          ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heR; rcases hX_cover (G.left e) with h | ⟨i, hi⟩
            · exact Or.inl ⟨h, heR⟩
            · exact Or.inr ⟨i, hi, heR⟩
          · rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> exact h
        have hdisj1 : Disjoint (Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y))
            ((Finset.univ : Finset (Fin (k - 1))).biUnion
              (fun i => Finset.univ.filter (fun e : E => G.left e ∈ FullPart i ∧ G.right e = y))) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
          exact Finset.disjoint_left.mp (hXk_disj_Full i) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp hi).2.1
        have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 1))))
            (fun i => Finset.univ.filter (fun e : E => G.left e ∈ FullPart i ∧ G.right e = y)) := by
          intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
          exact Finset.disjoint_left.mp (hFull_disj i j hij) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
        have hcard : G.degR y = (Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y)).card +
            ∑ i : Fin (k - 1), (Finset.univ.filter (fun e : E => G.left e ∈ FullPart i ∧ G.right e = y)).card := by
          unfold BipMultigraph.degR BipMultigraph.subDegR
          rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
        have hsum : ∑ i : Fin (k - 1),
            (Finset.univ.filter (fun e : E => G.left e ∈ FullPart i ∧ G.right e = y)).card = (k - 1) * (2 * s) := by
          rw [Finset.sum_congr rfl (fun i _ => hFull_reg i y)]; simp
        rw [htot, hsum] at hcard
        have : (2 * k - 1) * s = s + (k - 1) * (2 * s) := by
          cases hk' : k with
          | zero => omega
          | succ m => simp [Nat.add_mul, Nat.mul_add]; ring
        omega
      -- Color each FullPart i with (2s) colors, E(Xk, Y₁) with s colors, E(Xk, Y₂) with s colors!
      choose φF hφF_prop hφF_L hφF_R using fun i : Fin (k - 1) => konig_regular_subpart G hG (hFull_reg i)
      let E1 := Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e ∈ Y₁)
      let E2 := Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e ∈ Y₂)
      obtain ⟨φ1, hφ1⟩ := konig_subgraph_coloring G E1 s
        (fun x => by
          by_cases hx : x ∈ Xk
          · have hEq : G.subDegL E1 x = (Finset.univ.filter (fun e : E => G.left e = x ∧ G.right e ∈ Y₁)).card := by
              unfold BipMultigraph.subDegL; congr 1; ext e
              simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, hR⟩, hL⟩ => ⟨hL, hR⟩, fun ⟨hL, hR⟩ => ⟨⟨hL.symm ▸ hx, hR⟩, hL⟩⟩
            rw [hEq, (hXk_deg x hx).1]
          · have h0 : G.subDegL E1 x = 0 := by
              unfold BipMultigraph.subDegL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hL; exact hx (hL ▸ (Finset.mem_filter.mp he).2.1)
            omega)
        (fun y => by
          have hle : G.subDegR E1 y ≤ (Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y)).card :=
            Finset.card_le_card (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he1, heR⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he1).2.1, heR⟩)
          rw [hXk_degR y] at hle; exact hle)
      obtain ⟨φ2, hφ2⟩ := konig_subgraph_coloring G E2 s
        (fun x => by
          by_cases hx : x ∈ Xk
          · have hEq : G.subDegL E2 x = (Finset.univ.filter (fun e : E => G.left e = x ∧ G.right e ∈ Y₂)).card := by
              unfold BipMultigraph.subDegL; congr 1; ext e
              simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, hR⟩, hL⟩ => ⟨hL, hR⟩, fun ⟨hL, hR⟩ => ⟨⟨hL.symm ▸ hx, hR⟩, hL⟩⟩
            rw [hEq, (hXk_deg x hx).2]
          · have h0 : G.subDegL E2 x = 0 := by
              unfold BipMultigraph.subDegL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hL; exact hx (hL ▸ (Finset.mem_filter.mp he).2.1)
            omega)
        (fun y => by
          have hle : G.subDegR E2 y ≤ (Finset.univ.filter (fun e : E => G.left e ∈ Xk ∧ G.right e = y)).card :=
            Finset.card_le_card (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he2, heR⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he2).2.1, heR⟩)
          rw [hXk_degR y] at hle; exact hle)
      -- Combine into a single proper coloring with color type `(Fin (k - 1) × Fin (2 * s)) ⊕ (Bool × Fin s)`!
      let Col := (Fin (k - 1) × Fin (2 * s)) ⊕ (Bool × Fin s)
      let colEq : DecidableEq Col := fun a b => propDecidable (a = b)
      let φ : E → Col := fun e =>
        if hK : G.left e ∈ Xk then
          if hY1 : G.right e ∈ Y₁ then
            Sum.inr (false, φ1 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hY1⟩⟩)
          else
            Sum.inr (true, φ2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, (hYcov (G.right e)).resolve_left hY1⟩⟩)
        else
          let hex := (hX_cover (G.left e)).resolve_left hK
          Sum.inl (hex.choose, φF hex.choose ⟨e, hex.choose_spec⟩)
      have hφ_prop : G.IsProperColoring φ := by
        rw [isProperColoring_iff]; intro e₁ e₂ hne hor hEq
        by_cases h1K : G.left e₁ ∈ Xk <;> by_cases h2K : G.left e₂ ∈ Xk
        · simp only [φ, dite_eq_left h1K, dite_eq_left h2K] at hEq
          by_cases h1Y : G.right e₁ ∈ Y₁ <;> by_cases h2Y : G.right e₂ ∈ Y₁
          · simp only [dite_eq_left h1Y, dite_eq_left h2Y] at hEq
            exact hφ1 ⟨e₁, _⟩ ⟨e₂, _⟩ (fun h => hne (congrArg Subtype.val h)) hor
              (Prod.mk.inj (Sum.inr.inj hEq)).2
          · simp only [dite_eq_left h1Y, dite_eq_right h2Y] at hEq
            cases (Prod.mk.inj (Sum.inr.inj hEq)).1
          · simp only [dite_eq_right h1Y, dite_eq_left h2Y] at hEq
            cases (Prod.mk.inj (Sum.inr.inj hEq)).1
          · simp only [dite_eq_right h1Y, dite_eq_right h2Y] at hEq
            exact hφ2 ⟨e₁, _⟩ ⟨e₂, _⟩ (fun h => hne (congrArg Subtype.val h)) hor
              (Prod.mk.inj (Sum.inr.inj hEq)).2
        · simp only [φ, dite_eq_left h1K, dite_eq_right h2K] at hEq
          split_ifs at hEq
        · simp only [φ, dite_eq_right h1K, dite_eq_left h2K] at hEq
          split_ifs at hEq
        · simp only [φ, dite_eq_right h1K, dite_eq_right h2K] at hEq
          have hiEq := (Prod.mk.inj (Sum.inl.inj hEq)).1
          have hvEq := (Prod.mk.inj (Sum.inl.inj hEq)).2
          have aux (i j : Fin (k - 1)) (h : i = j)
              (p : G.left e₁ ∈ FullPart i) (q : G.left e₂ ∈ FullPart j) :
              φF i ⟨e₁, p⟩ ≠ φF j ⟨e₂, q⟩ := by
            subst j
            exact hφF_prop i ⟨e₁, p⟩ ⟨e₂, q⟩ (fun h => hne (congrArg Subtype.val h)) hor
          exact aux _ _ hiEq _ _ hvEq
      -- Count palettes: at most (k - 1) full X-palettes + 1 Xk-palette + 2 Y-palettes = k + 2!
      have hpal_le : (G.palettes φ).card ≤ k + 2 := by
        let Pfull : Fin (k - 1) → Finset Col := fun i =>
          (Finset.univ : Finset (Fin (2 * s))).image (fun c => Sum.inl (i, c))
        let Pxk : Finset Col := (Finset.univ : Finset (Bool × Fin s)).image Sum.inr
        let Py : Bool → Finset Col := fun b =>
          (Finset.univ : Finset (Fin (k - 1) × Fin (2 * s))).image Sum.inl ∪
          (Finset.univ : Finset (Fin s)).image (fun c => Sum.inr (b, c))
        let Cand : Finset (Finset Col) :=
          insert Pxk (insert (Py false) (insert (Py true) ((Finset.univ : Finset (Fin (k - 1))).image Pfull)))
        have hsub : G.palettes φ ⊆ Cand := by
          intro P hP
          rcases Finset.mem_image.mp hP with ⟨x | y, _, rfl⟩
          · rw [toMultigraph_palette_inl]
            have hcard : (G.paletteL φ x).card = 2 * s :=
              (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
            by_cases hxK : x ∈ Xk
            · have hEq : G.paletteL φ x = Pxk := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heL := (Finset.mem_filter.mp he).2
                dsimp only [φ]; rw [dite_eq_left (heL.symm ▸ hxK)]
                split_ifs <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
                (by rw [hcard]; dsimp [Pxk]; rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp)
              rw [hEq]; exact Finset.mem_insert_self _ _
            · let hex := (hX_cover x).resolve_left hxK
              have hEq : G.paletteL φ x = Pfull hex.choose := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heL := (Finset.mem_filter.mp he).2
                dsimp only [φ]; rw [dite_eq_right (heL.symm ▸ hxK)]
                have hi : ((hX_cover (G.left e)).resolve_left (heL.symm ▸ hxK)).choose = hex.choose := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hFull_disj _ _ hne)
                    ((hX_cover (G.left e)).resolve_left (heL.symm ▸ hxK)).choose_spec
                    (heL.symm ▸ hex.choose_spec)
                exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _,
                  congrArg Sum.inl (Prod.ext hi.symm rfl)⟩)
                (by rw [hcard]; dsimp [Pfull]
                    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)]
                    simp)
              rw [hEq]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          · rw [toMultigraph_palette_inr]
            have hcard : (G.paletteR φ y).card = (2 * k - 1) * s :=
              (card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y)
            have hPy_card : ∀ b : Bool, (Py b).card = (2 * k - 1) * s := fun b => by
              dsimp only [Py]
              rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h1 h2 => by
                    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h1
                    obtain ⟨d, _, h⟩ := Finset.mem_image.mp h2
                    cases h)),
                  Finset.card_image_of_injective _ Sum.inl_injective,
                  Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
              simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
              cases hk' : k with
              | zero => omega
              | succ m => simp [Nat.add_mul, Nat.mul_add]; ring
            by_cases hy1 : y ∈ Y₁
            · have hEq : G.paletteR φ y = Py false := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heR := (Finset.mem_filter.mp he).2
                dsimp only [φ]; split_ifs with hK hY
                · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                · exact False.elim (hY (heR.symm ▸ hy1))
                · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                (by rw [hcard, hPy_card false])
              rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · have hEq : G.paletteR φ y = Py true := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heR := (Finset.mem_filter.mp he).2
                dsimp only [φ]; split_ifs with hK hY
                · exact False.elim (hy1 (heR ▸ hY))
                · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                (by rw [hcard, hPy_card true])
              rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hCand_card : Cand.card ≤ k + 2 := by
          have h1 := Finset.card_insert_le Pxk (insert (Py false) (insert (Py true) ((Finset.univ : Finset (Fin (k - 1))).image Pfull)))
          have h2 := Finset.card_insert_le (Py false) (insert (Py true) ((Finset.univ : Finset (Fin (k - 1))).image Pfull))
          have h3 := Finset.card_insert_le (Py true) ((Finset.univ : Finset (Fin (k - 1))).image Pfull)
          have h4 : ((Finset.univ : Finset (Fin (k - 1))).image Pfull).card ≤ k - 1 := by
            calc _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
              _ = k - 1 := by simp
          unfold Cand; omega
        exact le_trans (Finset.card_le_card hsub) hCand_card
      have hle := le_trans (paletteIndex_le G hφ_prop) hpal_le
      omega
    · -- Structure (H2) -> coloring with k + 1 X-palettes and 1 Y-palette (k + 2 total)!
      rcases hH2 with ⟨A, E_omit, hAdisj, hAcov, hEdisj, hEcov, hEavoid, hEdegL, hEdegR⟩
      let X' := Finset.univ \ Finset.univ.biUnion Xpart
      choose φF hφF_prop _ _ using fun i : Fin (k - 2) => konig_regular_subpart G hG (hreg i)
      choose φE hφE_prop using fun m : Fin 3 => konig_subgraph_coloring G (E_omit m) s
        (fun x => by
          by_cases hx : x ∈ X'
          · by_cases hxm : x ∈ A m
            · have h0 : G.subDegL (E_omit m) x = 0 := by
                unfold BipMultigraph.subDegL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hL; exact hEavoid m e he (hL.symm ▸ hxm)
              omega
            · rw [hEdegL m x hx hxm]
          · have h0 : G.subDegL (E_omit m) x = 0 := by
              unfold BipMultigraph.subDegL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hL; exact hx ((hEcov e).mpr ⟨m, he⟩ |> fun h => hL ▸ h)
            omega)
        (fun y => (hEdegR m y).le)
      let Col := (Fin (k - 2) × Fin (2 * s)) ⊕ (Fin 3 × Fin s)
      let colEq : DecidableEq Col := fun a b => propDecidable (a = b)
      let φ : E → Col := fun e =>
        if hX' : G.left e ∈ X' then
          let hex := (hEcov e).mp hX'
          Sum.inr (hex.choose, φE hex.choose ⟨e, hex.choose_spec⟩)
        else
          have hbi : ∃ i : Fin (k - 2), G.left e ∈ Xpart i := by
            have := Finset.mem_sdiff.not.mp hX'
            simp only [Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at this
            exact this
          Sum.inl (hbi.choose, φF hbi.choose ⟨e, hbi.choose_spec⟩)
      have hφ_prop : G.IsProperColoring φ := by
        rw [isProperColoring_iff]; intro e₁ e₂ hne hor hEq
        by_cases h1 : G.left e₁ ∈ X' <;> by_cases h2 : G.left e₂ ∈ X'
        · simp only [φ, dite_eq_left h1, dite_eq_left h2] at hEq
          have hmEq := (Prod.mk.inj (Sum.inr.inj hEq)).1
          have hvEq := (Prod.mk.inj (Sum.inr.inj hEq)).2
          have aux (i j : Fin (3)) (h : i = j)
              (p : e₁ ∈ E_omit i) (q : e₂ ∈ E_omit j) :
              φE i ⟨e₁, p⟩ ≠ φE j ⟨e₂, q⟩ := by
            subst j
            exact hφE_prop i ⟨e₁, p⟩ ⟨e₂, q⟩ (fun h => hne (congrArg Subtype.val h)) hor
          exact aux _ _ hmEq _ _ hvEq
        · simp [φ, dite_eq_left h1, dite_eq_right h2] at hEq
        · simp [φ, dite_eq_right h1, dite_eq_left h2] at hEq
        · simp only [φ, dite_eq_right h1, dite_eq_right h2] at hEq
          have hiEq := (Prod.mk.inj (Sum.inl.inj hEq)).1
          have hvEq := (Prod.mk.inj (Sum.inl.inj hEq)).2
          have aux (i j : Fin (k - 2)) (h : i = j)
              (p : G.left e₁ ∈ Xpart i) (q : G.left e₂ ∈ Xpart j) :
              φF i ⟨e₁, p⟩ ≠ φF j ⟨e₂, q⟩ := by
            subst j
            exact hφF_prop i ⟨e₁, p⟩ ⟨e₂, q⟩ (fun h => hne (congrArg Subtype.val h)) hor
          exact aux _ _ hiEq _ _ hvEq
      have hpal_le : (G.palettes φ).card ≤ k + 2 := by
        let Pfull : Fin (k - 2) → Finset Col := fun i =>
          (Finset.univ : Finset (Fin (2 * s))).image (fun c => Sum.inl (i, c))
        let Pa : Fin 3 → Finset Col := fun i =>
          ((Finset.univ : Finset (Fin 3)).erase i ×ˢ (Finset.univ : Finset (Fin s))).image Sum.inr
        let Cand : Finset (Finset Col) :=
          insert Finset.univ (((Finset.univ : Finset (Fin (k - 2))).image Pfull) ∪
            ((Finset.univ : Finset (Fin 3)).image Pa))
        have hsub : G.palettes φ ⊆ Cand := by
          intro P hP
          rcases Finset.mem_image.mp hP with ⟨x | y, _, rfl⟩
          · rw [toMultigraph_palette_inl]
            have hcard : (G.paletteL φ x).card = 2 * s :=
              (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
            by_cases hx' : x ∈ X'
            · obtain ⟨i, hi⟩ := (hAcov x).mp hx'
              have hEq : G.paletteL φ x = Pa i := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heL := (Finset.mem_filter.mp he).2
                dsimp only [φ]; rw [dite_eq_left (heL.symm ▸ hx')]
                have hne : ((hEcov e).mp (heL.symm ▸ hx')).choose ≠ i := fun hEqm =>
                  hEavoid i e (hEqm ▸ ((hEcov e).mp (heL.symm ▸ hx')).choose_spec) (heL.symm ▸ hi)
                exact Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
                  Finset.mem_univ _⟩, rfl⟩)
                (by rw [hcard]; dsimp [Pa]; rw [Finset.card_image_of_injective _ Sum.inr_injective,
                    Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i)]
                    simp)
              rw [hEq]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            · have hbi : ∃ i : Fin (k - 2), x ∈ Xpart i := by
                have := Finset.mem_sdiff.not.mp hx'
                simp only [Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at this
                exact this
              have hEq : G.paletteL φ x = Pfull hbi.choose := Finset.eq_of_subset_of_card_le (by
                intro c hc; rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
                have heL := (Finset.mem_filter.mp he).2
                dsimp only [φ]; rw [dite_eq_right (heL.symm ▸ hx')]
                generalize_proofs he1
                have hi : he1.choose = hbi.choose := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj _ _ hne) he1.choose_spec (heL.symm ▸ hbi.choose_spec)
                exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _,
                  congrArg Sum.inl (Prod.ext hi.symm rfl)⟩)
                (by rw [hcard]; dsimp [Pfull]
                    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)]
                    simp)
              rw [hEq]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · rw [toMultigraph_palette_inr]
            have hcard : (G.paletteR φ y).card = (2 * k - 1) * s :=
              (card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y)
            have hCol_card : Fintype.card Col = (2 * k - 1) * s := by
              simp only [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
              cases hk' : k with
              | zero => omega
              | succ m =>
                cases hm' : m with
                | zero => omega
                | succ r =>
                  have : r + 1 + 1 - 2 = r := by omega
                  have : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
                  rw [‹r + 1 + 1 - 2 = r›, ‹2 * (r + 1 + 1) - 1 = 2 * r + 3›]; ring
            have hEq : G.paletteR φ y = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard, hCol_card])
            rw [hEq]; exact Finset.mem_insert_self _ _
        have hCand_card : Cand.card ≤ k + 2 := by
          have h1 := Finset.card_insert_le (Finset.univ : Finset Col)
            (((Finset.univ : Finset (Fin (k - 2))).image Pfull) ∪ ((Finset.univ : Finset (Fin 3)).image Pa))
          have h2 := Finset.card_union_le ((Finset.univ : Finset (Fin (k - 2))).image Pfull)
            ((Finset.univ : Finset (Fin 3)).image Pa)
          have h3 : ((Finset.univ : Finset (Fin (k - 2))).image Pfull).card ≤ k - 2 :=
            le_trans Finset.card_image_le (by simp)
          have h4 : ((Finset.univ : Finset (Fin 3)).image Pa).card ≤ 3 :=
            le_trans Finset.card_image_le (by simp)
          unfold Cand; omega
        exact le_trans (Finset.card_le_card hsub) hCand_card
      have hle := le_trans (paletteIndex_le G hφ_prop) hpal_le
      omega

set_option maxHeartbeats 3200000 in
/-- Theorem 4(2c): `K_{2s, (2k - 1)s}` realizes both `(H1)` and `(H2)` and has `š = k + 2`. -/
theorem theorem_4_complete_bipartite_half_integral (s k : ℕ) (hs : 1 ≤ s) (hk : 2 ≤ k) :
    let K := completeBipartite ((2 * k - 1) * s) (2 * s)
    (∃ Xpart : Fin (k - 2) → Finset (Fin ((2 * k - 1) * s)),
      (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
      (∀ i, K.IsRegularSubPart (2 * s) (Xpart i)) ∧
      K.HasStructureH1 s (Finset.univ \ (Finset.univ.biUnion Xpart))) ∧
    (∃ Xpart : Fin (k - 2) → Finset (Fin ((2 * k - 1) * s)),
      (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
      (∀ i, K.IsRegularSubPart (2 * s) (Xpart i)) ∧
      K.HasStructureH2 s (Finset.univ \ (Finset.univ.biUnion Xpart))) ∧
    K.paletteIndex = k + 2 := by
  dsimp only
  set K := completeBipartite ((2 * k - 1) * s) (2 * s)
  have hKbireg : K.IsBiregular (2 * s) ((2 * k - 1) * s) := by
    refine ⟨⟨⟨0, Nat.mul_pos (by omega) hs⟩⟩, ⟨⟨0, by omega⟩⟩, ?_, ?_⟩
    · intro x
      unfold BipMultigraph.degL BipMultigraph.subDegL
      have hEq : (Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.1 = x)) =
          (Finset.univ : Finset (Fin (2 * s))).image (fun y => (x, y)) := by
        ext ⟨x', y⟩; simp [eq_comm]
      refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
      · apply Finset.filter_congr_decidable
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; simp
    · intro y
      unfold BipMultigraph.degR BipMultigraph.subDegR
      have hEq : (Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.2 = y)) =
          (Finset.univ : Finset (Fin ((2 * k - 1) * s))).image (fun x => (x, y)) := by
        ext ⟨x, y'⟩; simp [eq_comm]
      refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
      · apply Finset.filter_congr_decidable
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; simp
  -- Shared first k - 2 blocks of size 2s: Xpart i = {x | 2*s*i ≤ x < 2*s*(i+1)}
  let Xpart : Fin (k - 2) → Finset (Fin ((2 * k - 1) * s)) := fun i =>
    Finset.univ.filter (fun x => 2 * s * i.1 ≤ x.1 ∧ x.1 < 2 * s * (i.1 + 1))
  have hXpart_disj : ∀ i j : Fin (k - 2), i ≠ j → Disjoint (Xpart i) (Xpart j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro x h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨a1, b1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨a2, b2⟩
    have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne this with hlt | hgt
    · have : 2 * s * (i.1 + 1) ≤ 2 * s * j.1 := Nat.mul_le_mul_left (2 * s) hlt
      omega
    · have : 2 * s * (j.1 + 1) ≤ 2 * s * i.1 := Nat.mul_le_mul_left (2 * s) hgt
      omega
  have hXpart_reg : ∀ i : Fin (k - 2), K.IsRegularSubPart (2 * s) (Xpart i) := by
    intro i y
    have hEq : Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.1 ∈ Xpart i ∧ e.2 = y) =
        (Xpart i).image (fun x => (x, y)) := by
      ext ⟨x, y'⟩; simp [eq_comm]
    refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
    · apply Finset.filter_congr_decidable
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hbound : 2 * s * (i.1 + 1) ≤ (2 * k - 1) * s := by
      have hi : i.1 + 1 ≤ k - 2 := i.2
      have : 2 * (i.1 + 1) ≤ 2 * k - 1 := by omega
      calc 2 * s * (i.1 + 1) = (2 * (i.1 + 1)) * s := by ring
        _ ≤ (2 * k - 1) * s := Nat.mul_le_mul_right s this
    refine Eq.trans ?_ (Fintype.card_fin (2 * s))
    refine Finset.card_bij (fun x hx => ⟨x.1 - 2 * s * i.1, by
      have := (Finset.mem_filter.mp hx).2; rw [Nat.mul_succ] at this; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq'
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      have hv := congrArg Fin.val hEq'; dsimp at hv; exact Fin.ext (by omega)
    · intro r _
      rw [Nat.mul_succ] at hbound
      refine ⟨⟨2 * s * i.1 + r.1, by have := r.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by rw [Nat.mul_succ]; exact Nat.add_lt_add_left r.2 _⟩, ?_⟩
      ext; simp
  let base := 2 * s * (k - 2)
  have hbase_rem : base + 3 * s = (2 * k - 1) * s := by
    dsimp only [base]
    cases hk' : k with
    | zero => omega
    | succ m =>
      cases hm' : m with
      | zero => omega
      | succ r =>
        have : r + 1 + 1 - 2 = r := by omega
        have : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
        rw [‹r + 1 + 1 - 2 = r›, ‹2 * (r + 1 + 1) - 1 = 2 * r + 3›]; ring
  let X' := Finset.univ \ Finset.univ.biUnion Xpart
  have hX'_iff : ∀ x : Fin ((2 * k - 1) * s), x ∈ X' ↔ base ≤ x.1 := by
    intro x
    simp only [X', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Xpart,
      Finset.mem_filter, not_exists]
    constructor
    · intro hnot
      by_contra hlt; push Not at hlt
      let q := x.1 / (2 * s)
      have hq_lt : q < k - 2 := by
        have hpos : 0 < 2 * s := by omega
        have : 2 * s * q ≤ x.1 := Nat.mul_div_le x.1 (2 * s)
        dsimp only [base] at hlt
        by_contra hge; push Not at hge
        have : 2 * s * (k - 2) ≤ 2 * s * q := Nat.mul_le_mul_left (2 * s) hge
        omega
      apply hnot ⟨q, hq_lt⟩
      exact ⟨Nat.mul_div_le x.1 (2 * s), by
        have := Nat.lt_mul_div_succ x.1 (by omega : 0 < 2 * s)
        simpa [Nat.mul_succ] using this⟩
    · intro hge i ⟨_, hlt⟩
      have hi : i.1 + 1 ≤ k - 2 := i.2
      have : 2 * s * (i.1 + 1) ≤ base := Nat.mul_le_mul_left (2 * s) hi
      omega
  let Y₁ : Finset (Fin (2 * s)) := Finset.univ.filter (fun y => y.1 < s)
  let Y₂ : Finset (Fin (2 * s)) := Finset.univ.filter (fun y => s ≤ y.1)
  have hY1_card : Y₁.card = s := by
    refine Eq.trans ?_ (Fintype.card_fin s)
    refine Finset.card_bij (fun y hy => ⟨y.1, (Finset.mem_filter.mp hy).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val s) h))
      (fun r _ => ⟨⟨r.1, by have := r.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
  have hY2_card : Y₂.card = s := by
    refine Eq.trans ?_ (Fintype.card_fin s)
    refine Finset.card_bij (fun y hy => ⟨y.1 - s, by have := y.2; have := (Finset.mem_filter.mp hy).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ h => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun r _ => ⟨⟨s + r.1, by have := r.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩, by ext; simp⟩)
  -- Proof of (H1)
  have hH1 : K.HasStructureH1 s X' := by
    let Xlast : Finset (Fin ((2 * k - 1) * s)) := Finset.univ.filter (fun x => base ≤ x.1 ∧ x.1 < base + 2 * s)
    refine ⟨Xlast, Y₁, Y₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact (hX'_iff x).mpr (Finset.mem_filter.mp hx).2.1
    · intro y
      have hEq : Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.1 ∈ Xlast ∧ e.2 = y) =
          Xlast.image (fun x => (x, y)) := by ext ⟨x, y'⟩; simp [eq_comm]
      refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
      · apply Finset.filter_congr_decidable
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      refine Eq.trans ?_ (Fintype.card_fin (2 * s))
      refine Finset.card_bij (fun x hx => ⟨x.1 - base, by have := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun r _ => ⟨⟨base + r.1, by have := r.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.add_lt_add_left r.2 _⟩, by ext; simp⟩)
    · rw [Finset.disjoint_left]; intro y h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    · intro y; by_cases hy : y.1 < s
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    · intro x _
      constructor
      · have hEq : Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.1 = x ∧ e.2 ∈ Y₁) =
            Y₁.image (fun y => (x, y)) := by ext ⟨x', y⟩; simp [eq_comm, and_comm]
        refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
        · apply Finset.filter_congr_decidable
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hY1_card]
      · have hEq : Finset.univ.filter (fun e : Fin ((2 * k - 1) * s) × Fin (2 * s) => e.1 = x ∧ e.2 ∈ Y₂) =
            Y₂.image (fun y => (x, y)) := by ext ⟨x', y⟩; simp [eq_comm, and_comm]
        refine Eq.trans (congrArg Finset.card (Eq.trans ?_ hEq)) ?_
        · apply Finset.filter_congr_decidable
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hY2_card]
  -- Proof of (H2)
  have hH2 : K.HasStructureH2 s X' := by
    let A : Fin 3 → Finset (Fin ((2 * k - 1) * s)) := fun i =>
      Finset.univ.filter (fun x => base + s * i.1 ≤ x.1 ∧ x.1 < base + s * (i.1 + 1))
    have hA_card : ∀ i : Fin 3, (A i).card = s := fun i => by
      refine Eq.trans ?_ (Fintype.card_fin s)
      refine Finset.card_bij (fun x hx => ⟨x.1 - (base + s * i.1), by
        have := (Finset.mem_filter.mp hx).2; rw [Nat.mul_succ] at this; omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun r _ => ⟨⟨base + s * i.1 + r.1, by have := r.2; have := i.2; nlinarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_lt_add_left r.2 _⟩, by ext; simp⟩)
    -- E_omit 2 = (A 0 × Y₁) ∪ (A 1 × Y₂), E_omit 0 = (A 1 × Y₁) ∪ (A 2 × Y₂), E_omit 1 = (A 2 × Y₁) ∪ (A 0 × Y₂)!
    let E_omit : Fin 3 → Finset (Fin ((2 * k - 1) * s) × Fin (2 * s)) := fun
      | 0 => A 1 ×ˢ Y₁ ∪ A 2 ×ˢ Y₂
      | 1 => A 2 ×ˢ Y₁ ∪ A 0 ×ˢ Y₂
      | 2 => A 0 ×ˢ Y₁ ∪ A 1 ×ˢ Y₂
    have hAdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (A i) (A j) := by
      intro i j hij; rw [Finset.disjoint_left]; intro x h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    have hAcov : ∀ x : Fin ((2 * k - 1) * s), x ∈ X' ↔ ∃ i : Fin 3, x ∈ A i := by
      intro x; rw [hX'_iff x]; constructor
      · intro hge
        have hxlt := x.2
        by_cases h0 : x.1 < base + s
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
        · by_cases h1 : x.1 < base + 2 * s
          · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
          · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
      · rintro ⟨i, hi⟩; have := (Finset.mem_filter.mp hi).2.1; omega
    have hYdisj : Disjoint Y₁ Y₂ := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    refine ⟨A, E_omit, hAdisj, hAcov, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      fin_cases i <;> fin_cases j <;> try exact hij rfl
      all_goals
        simp only [E_omit, Finset.mem_union, Finset.mem_product] at h1 h2
        rcases h1 with ⟨ha1, hy1⟩ | ⟨ha1, hy1⟩ <;> rcases h2 with ⟨ha2, hy2⟩ | ⟨ha2, hy2⟩
        all_goals first
          | exact Finset.disjoint_left.mp hYdisj hy1 hy2
          | exact Finset.disjoint_right.mp hYdisj hy1 hy2
          | exact Finset.disjoint_left.mp (hAdisj _ _ (by decide)) ha1 ha2
    · rintro ⟨x, y⟩
      change x ∈ X' ↔ ∃ m : Fin 3, (x, y) ∈ E_omit m
      rw [hAcov x]; constructor
      · rintro ⟨i, hi⟩
        by_cases hy : y.1 < s
        · have hy1 : y ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          fin_cases i
          · exact ⟨2, Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, hy1⟩)⟩
          · exact ⟨0, Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, hy1⟩)⟩
          · exact ⟨1, Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, hy1⟩)⟩
        · have hy2 : y ∈ Y₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          fin_cases i
          · exact ⟨1, Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hi, hy2⟩)⟩
          · exact ⟨2, Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hi, hy2⟩)⟩
          · exact ⟨0, Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hi, hy2⟩)⟩
      · rintro ⟨m, hm⟩
        fin_cases m <;> simp only [E_omit, Finset.mem_union, Finset.mem_product] at hm <;>
          rcases hm with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨2, h⟩
        · exact ⟨0, h⟩
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    · intro m ⟨x, y⟩ hm hxAm
      fin_cases m <;> simp only [E_omit, Finset.mem_union, Finset.mem_product] at hm <;>
        rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact Finset.disjoint_left.mp (hAdisj _ _ (by decide)) h hxAm
    · intro m x hxX' hxnAm
      obtain ⟨i, hi⟩ := (hAcov x).mp hxX'
      have hne : i ≠ m := fun h => hxnAm (h ▸ hi)
      unfold BipMultigraph.subDegL
      have aux (a b : Fin 3) (hab : a ≠ b) (hx : x ∈ A a ∨ x ∈ A b) :
          ((A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.left e = x)).card = s := by
        rcases hx with ha | hb
        · have hb := Finset.disjoint_left.mp (hAdisj a b hab) ha
          have hEq : (A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.left e = x) =
              Y₁.image (fun y => (x, y)) := by
            ext ⟨u,v⟩
            by_cases hu : u = x
            · subst u; simp [K, completeBipartite, ha, hb]
            · simp [K, completeBipartite, hu, Ne.symm hu]
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hY1_card]
        · have ha := Finset.disjoint_right.mp (hAdisj a b hab) hb
          have hEq : (A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.left e = x) =
              Y₂.image (fun y => (x, y)) := by
            ext ⟨u,v⟩
            by_cases hu : u = x
            · subst u; simp [K, completeBipartite, ha, hb]
            · simp [K, completeBipartite, hu, Ne.symm hu]
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hY2_card]
      fin_cases m <;> fin_cases i <;> try exact False.elim (hne rfl)
      all_goals
        dsimp only [E_omit]
        refine Eq.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)) (aux _ _ (by decide) ?_)
        first | exact Or.inl hi | exact Or.inr hi
    · intro m y
      unfold BipMultigraph.subDegR
      have aux (a b : Fin 3) :
          ((A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.right e = y)).card = s := by
        by_cases hy : y.1 < s
        · have hy1 : y ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          have hyn2 := Finset.disjoint_left.mp hYdisj hy1
          have hEq : (A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.right e = y) =
              (A a).image (fun x => (x, y)) := by
            ext ⟨u,v⟩
            by_cases hv : v = y
            · subst v; simp [K, completeBipartite, hy1, hyn2]
            · simp [K, completeBipartite, hv, Ne.symm hv]
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hA_card]
        · have hy2 : y ∈ Y₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hyn1 := Finset.disjoint_right.mp hYdisj hy2
          have hEq : (A a ×ˢ Y₁ ∪ A b ×ˢ Y₂).filter (fun e => K.right e = y) =
              (A b).image (fun x => (x, y)) := by
            ext ⟨u,v⟩
            by_cases hv : v = y
            · subst v; simp [K, completeBipartite, hy2, hyn1]
            · simp [K, completeBipartite, hv, Ne.symm hv]
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hA_card]
      fin_cases m <;> dsimp only [E_omit] <;>
        exact Eq.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)) (aux _ _)
  refine ⟨⟨Xpart, hXpart_disj, hXpart_reg, hH1⟩, ⟨Xpart, hXpart_disj, hXpart_reg, hH2⟩, ?_⟩
  refine (theorem_4_half_integral_iff s k hs hk K hKbireg).mpr ⟨Xpart, hXpart_disj, hXpart_reg, Or.inl ?_⟩
  convert hH1 using 1
  ext x
  simp only [X', Finset.mem_sdiff, Finset.mem_biUnion]

end Theorem4NonIntegral

end PaletteIndexBiregular
