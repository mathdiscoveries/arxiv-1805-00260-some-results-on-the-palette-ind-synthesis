/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.LayerPotential

/-! # Existence of the first layer -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1500000

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- The matching cut bound supplies the first layer via Hoffman. -/
theorem exists_first_layer_34 (r : ℕ) (hr : r = 3 ∨ r = 4)
    (G : BipMultigraph X Y E) (hsimp : G.IsSimple) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    ∃ M H₁ : Finset E,
      G.IsMatching M ∧ G.SaturatesY M ∧ Disjoint M H₁ ∧
      (∀ y : Y, G.subDegR H₁ y = 2) ∧
      (∀ x : X, ¬ G.CoversLeft M x → G.subDegL H₁ x = 1) ∧
      (∀ x : X, G.CoversLeft M x → G.subDegL H₁ x = 1 ∨ G.subDegL H₁ x = 2) := by
  obtain ⟨M,hM_match,hM_sat,hClaim31⟩ := exists_layer_matching r hr G hsimp hG
  have hdegM := (isMatching_iff_subDeg G M).mp ⟨hM_match,hM_sat⟩
  let U : Finset X := Finset.univ.filter (fun x => ¬ G.CoversLeft M x)
  -- Step 3: Extract H₁ ⊆ G \ M via Hoffman's bipartite (l, u)-subgraph theorem!
  let E0 := { e : E // e ∉ M }
  let G0 : BipMultigraph X Y E0 := ⟨fun e => G.left e.1, fun e => G.right e.1⟩
  have hG0_degL : ∀ x : X, G0.degL x = if G.CoversLeft M x then 2 * r - 2 else 2 * r - 1 := by
    intro x
    have hcard : G0.degL x = G.subDegL (Finset.univ \ M) x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩, (Finset.mem_filter.mp he).2⟩
      · intro e he; rcases Finset.mem_filter.mp he with ⟨hsd, hL⟩
        exact ⟨⟨e, (Finset.mem_sdiff.mp hsd).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, rfl⟩
    have hsplit : G.subDegL M x + G.subDegL (Finset.univ \ M) x = G.degL x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hcard]
    rw [hG.2.2.1 x] at hsplit
    by_cases hc : G.CoversLeft M x
    · rw [if_pos hc]; have h1 := (coversLeft_iff_subDegL_eq_one G hdegM.1 x).mp hc; omega
    · rw [if_neg hc]
      have h0 : G.subDegL M x = 0 := by
        have hle := hdegM.1 x
        have hne1 : G.subDegL M x ≠ 1 := fun h => hc ((coversLeft_iff_subDegL_eq_one G hdegM.1 x).mpr h)
        omega
      omega
  have hG0_degR : ∀ y : Y, G0.degR y = 2 * r := by
    intro y
    have hcard : G0.degR y = G.subDegR (Finset.univ \ M) y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩, (Finset.mem_filter.mp he).2⟩
      · intro e he; rcases Finset.mem_filter.mp he with ⟨hsd, hR⟩
        exact ⟨⟨e, (Finset.mem_sdiff.mp hsd).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩
    have hsplit : G.subDegR M y + G.subDegR (Finset.univ \ M) y = G.degR y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hcard]
    rw [hG.2.2.2 y, hdegM.2 y] at hsplit; omega
  let lX : X → ℕ := fun _ => 1
  let uX : X → ℕ := fun x => if G.CoversLeft M x then 2 else 1
  let lY : Y → ℕ := fun _ => 2
  let uY : Y → ℕ := fun _ => 2
  obtain ⟨F0, hF0X, hF0Y⟩ := hoffman_bipartite_subgraph G0 lX uX lY uY
    (fun x => by dsimp [lX, uX]; split_ifs <;> omega) (fun _ => le_rfl)
    (by
      -- Cut 1: |AX| ≤ 2|AY| + e_{G0}(AX, Y \ AY)
      intro AX AY
      have htot : (2 * r - 2) * AX.card ≤
          ∑ y : Y, (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card := by
        have h1 : ∑ y : Y, (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card =
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX)) (Finset.univ : Finset Y) G0.right
          simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at this
          rw [← this]; apply Finset.sum_congr rfl; intro y _; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX)).card = ∑ x ∈ AX, G0.degL x := by
          unfold BipMultigraph.degL BipMultigraph.subDegL
          symm; simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ AX G0.left
        rw [h1, h2]
        calc (2 * r - 2) * AX.card = ∑ _x ∈ AX, (2 * r - 2) := by simp [mul_comm]
          _ ≤ ∑ x ∈ AX, G0.degL x := Finset.sum_le_sum (fun x _ => by rw [hG0_degL x]; split_ifs <;> omega)
      have hsplit_e : ∑ y : Y, (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card =
          (∑ y ∈ AY, (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card) +
          (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e ∉ AY)).card := by
        rw [← Finset.sum_sdiff (Finset.subset_univ AY)]
        have h2 : ∑ y ∈ Finset.univ \ AY,
              (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card =
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e ∉ AY)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX)) (Finset.univ \ AY) G0.right
          refine Eq.trans ?_ (this.trans ?_)
          · apply Finset.sum_congr rfl; intro y _; congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          · congr 1; ext e; simp [Finset.mem_sdiff]
        omega
      have hAY_le : ∑ y ∈ AY, (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e = y)).card ≤
          2 * r * AY.card := by
        calc _ ≤ ∑ y ∈ AY, G0.degR y := Finset.sum_le_sum (fun y _ =>
              Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩))
          _ = 2 * r * AY.card := by simp [hG0_degR, mul_comm]
      simp only [lX, uY, Finset.sum_const, smul_eq_mul, mul_one]
      rcases hr with rfl | rfl <;> omega)
    (by
      -- Cut 2: 2|SY| ≤ ∑ x ∈ BX, uX x + e_{G0}(X \ BX, SY) using Claim 3.1!
      intro BX SY
      let T : Finset X := U.filter (fun x =>
        0 < (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card)
      have hTU : T ⊆ U := Finset.filter_subset _ _
      have hC31 := hClaim31 T hTU
      -- Every edge of G0 between U and SY has its left endpoint in T, and no edge of M touches U!
      have hG0_U : ∀ y ∈ SY, (Finset.univ.filter (fun e : E0 => G0.left e ∈ U ∧ G0.right e = y)).card =
          ∑ x ∈ T, G.mult x y := by
        intro y hySY
        have h1 := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ.filter (fun e : E0 => G0.right e = y)) T G0.left
        have hsubT : (Finset.univ.filter (fun e : E0 => G0.right e = y)).filter (fun e => G0.left e ∈ T) =
            Finset.univ.filter (fun e : E0 => G0.left e ∈ U ∧ G0.right e = y) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
          constructor
          · rintro ⟨hR, hU, _⟩; exact ⟨hU, hR⟩
          · rintro ⟨hU, hR⟩
            exact ⟨hR, hU, Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hR.symm ▸ hySY⟩⟩⟩
        rw [hsubT] at h1; rw [← h1]
        apply Finset.sum_congr rfl; intro x hxT
        have hxU : ¬ G.CoversLeft M x := (Finset.mem_filter.mp (hTU hxT)).2
        unfold BipMultigraph.mult
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he; rcases Finset.mem_filter.mp he with ⟨heR, heL⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL, (Finset.mem_filter.mp heR).2⟩
        · intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨heL, heR⟩
          have henotM : e ∉ M := fun h => hxU ⟨e, h, heL⟩
          exact ⟨⟨e, henotM⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, heL⟩, rfl⟩
      -- Count edges of G0 into SY: 2r|SY| = e_{G0}(U, SY) + e_{G0}(X \ U, SY)
      have htot_SY : 2 * r * SY.card =
          (∑ y ∈ SY, ∑ x ∈ T, G.mult x y) +
          (Finset.univ.filter (fun e : E0 => G.CoversLeft M (G0.left e) ∧ G0.right e ∈ SY)).card := by
        have h1 : 2 * r * SY.card = (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset E0) SY G0.right
          have hdeg : ∑ y ∈ SY, (Finset.univ.filter (fun e : E0 => G0.right e = y)).card = 2 * r * SY.card := by
            trans ∑ y ∈ SY, G0.degR y
            · rfl
            · simp [hG0_degR, mul_comm]
          omega
        have hsplit : (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)).card =
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ U ∧ G0.right e ∈ SY)).card +
            (Finset.univ.filter (fun e : E0 => G.CoversLeft M (G0.left e) ∧ G0.right e ∈ SY)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, U]; tauto
          · rw [Finset.disjoint_left]; intro e ha hb
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2.1).2 (Finset.mem_filter.mp hb).2.1
        have hU_sum : (Finset.univ.filter (fun e : E0 => G0.left e ∈ U ∧ G0.right e ∈ SY)).card =
            ∑ y ∈ SY, ∑ x ∈ T, G.mult x y := by
          have := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E0 => G0.left e ∈ U)) SY G0.right
          have hEq : (Finset.univ.filter (fun e : E0 => G0.left e ∈ U)).filter (fun e => G0.right e ∈ SY) =
              Finset.univ.filter (fun e : E0 => G0.left e ∈ U ∧ G0.right e ∈ SY) := by
            ext e; simp [Finset.mem_filter]
          rw [hEq] at this; rw [← this]
          apply Finset.sum_congr rfl; intro y hySY
          rw [← hG0_U y hySY]; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      -- Lower bound the RHS (∑ x ∈ BX, uX x) + e_{G0}(X \ BX, SY) by splitting X into U and X \ U!
      have hRHS_ge : T.card + ∑ x ∈ Finset.univ.filter (G.CoversLeft M),
            min 2 (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤
          (∑ x ∈ BX, uX x) + (Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY)).card := by
        have hE_sum : (Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY)).card =
            ∑ x ∈ Finset.univ \ BX,
              (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)) (Finset.univ \ BX) G0.left
          have hEq : (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)).filter (fun e => G0.left e ∈ Finset.univ \ BX) =
              Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; tauto
          rw [hEq] at this; rw [← this]
          apply Finset.sum_congr rfl; intro x _; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hE_sum]
        have hall_min : ∑ x : X, min (uX x) (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤
            (∑ x ∈ BX, uX x) + ∑ x ∈ Finset.univ \ BX,
              (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
          rw [← Finset.sum_sdiff (Finset.subset_univ BX), add_comm]
          exact Nat.add_le_add
            (Finset.sum_le_sum (fun x _ => min_le_left _ _))
            (Finset.sum_le_sum (fun x _ => min_le_right _ _))
        have hsplitX : ∑ x : X, min (uX x) (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card =
            T.card + ∑ x ∈ Finset.univ.filter (G.CoversLeft M),
              min 2 (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ¬ G.CoversLeft M x)]
          have h1 : ∑ x ∈ U, min (uX x) (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card = T.card := by
            trans ∑ x ∈ U, if 0 < (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card then 1 else 0
            · apply Finset.sum_congr rfl; intro x hxU
              have hnc : ¬ G.CoversLeft M x := (Finset.mem_filter.mp hxU).2
              simp only [uX, if_neg hnc]; split_ifs <;> omega
            · rw [← Finset.card_filter]
          have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ ¬ G.CoversLeft M x),
                min (uX x) (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card =
              ∑ x ∈ Finset.univ.filter (G.CoversLeft M),
                min 2 (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
            have hEqF : Finset.univ.filter (fun x => ¬ ¬ G.CoversLeft M x) = Finset.univ.filter (G.CoversLeft M) := by
              ext x; simp
            rw [hEqF]; apply Finset.sum_congr rfl; intro x hx
            simp only [uX, if_pos (Finset.mem_filter.mp hx).2]
          exact congrArg₂ (· + ·) h1 h2
        omega
      -- Scale by (r - 1): for x ∈ V(M), d_{G0}(x) = 2(r - 1), so (r - 1) * min 2 d ≥ d!
      have hscale : (Finset.univ.filter (fun e : E0 => G.CoversLeft M (G0.left e) ∧ G0.right e ∈ SY)).card ≤
          (r - 1) * ∑ x ∈ Finset.univ.filter (G.CoversLeft M),
            min 2 (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
        have hfib : (Finset.univ.filter (fun e : E0 => G.CoversLeft M (G0.left e) ∧ G0.right e ∈ SY)).card =
            ∑ x ∈ Finset.univ.filter (G.CoversLeft M),
              (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
          have := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)) (Finset.univ.filter (G.CoversLeft M)) G0.left
          have hEq : (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)).filter
                (fun e => G0.left e ∈ Finset.univ.filter (G.CoversLeft M)) =
              Finset.univ.filter (fun e : E0 => G.CoversLeft M (G0.left e) ∧ G0.right e ∈ SY) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [hEq] at this; rw [← this]
          apply Finset.sum_congr rfl; intro x _; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hfib, Finset.mul_sum]
        apply Finset.sum_le_sum; intro x hx
        have hle : (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤ 2 * r - 2 := by
          have h1 : (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤ G0.degL x :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
          rw [hG0_degL x, if_pos (Finset.mem_filter.mp hx).2] at h1; exact h1
        rcases hr with rfl | rfl <;> omega
      -- Combine with Claim 3.1: ∑ y ∈ SY, dT y ≤ 2|SY| + ∑ y : Y, (dT y - 2) ≤ 2|SY| + (r - 1)|T|!
      have hSY_le : ∑ y ∈ SY, ∑ x ∈ T, G.mult x y ≤ 2 * SY.card + (r - 1) * T.card := by
        have h1 : ∑ y ∈ SY, ∑ x ∈ T, G.mult x y ≤ ∑ y ∈ SY, (2 + ((∑ x ∈ T, G.mult x y) - 2)) :=
          Finset.sum_le_sum (fun y _ => by omega)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at h1
        have h2 : ∑ y ∈ SY, ((∑ x ∈ T, G.mult x y) - 2) ≤ ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ SY)
        omega
      simp only [lY, Finset.sum_const, smul_eq_mul, mul_comm SY.card 2]
      rcases hr with rfl | rfl <;> omega)
  -- Lift F0 ⊆ E0 to H₁ ⊆ E!
  let H₁ : Finset E := F0.image Subtype.val
  have hH1_disj : Disjoint M H₁ := by
    rw [Finset.disjoint_right]; intro e heH1
    rcases Finset.mem_image.mp heH1 with ⟨e', _, rfl⟩; exact e'.2
  have hH1_degL : ∀ x : X, G.subDegL H₁ x = G0.subDegL F0 x := fun x => by
    unfold BipMultigraph.subDegL
    symm; refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heF0, hL⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heF0, hL⟩
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heH1, hL⟩
      rcases Finset.mem_image.mp heH1 with ⟨e', he'F0, rfl⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he'F0, hL⟩, rfl⟩
  have hH1_degR : ∀ y : Y, G.subDegR H₁ y = G0.subDegR F0 y := fun y => by
    unfold BipMultigraph.subDegR
    symm; refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heF0, hR⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heF0, hR⟩
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heH1, hR⟩
      rcases Finset.mem_image.mp heH1 with ⟨e', he'F0, rfl⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he'F0, hR⟩, rfl⟩
  have hH1_Y : ∀ y : Y, G.subDegR H₁ y = 2 := fun y => by
    rw [hH1_degR y]; have := hF0Y y; dsimp [lY, uY] at this; omega
  have hH1_U : ∀ x : X, ¬ G.CoversLeft M x → G.subDegL H₁ x = 1 := fun x hx => by
    rw [hH1_degL x]; have := hF0X x; simp only [lX, uX, if_neg hx] at this; omega
  have hH1_VM : ∀ x : X, G.CoversLeft M x → G.subDegL H₁ x = 1 ∨ G.subDegL H₁ x = 2 := fun x hx => by
    rw [hH1_degL x]; have := hF0X x; simp only [lX, uX, if_pos hx] at this; omega
  exact ⟨M, H₁, hM_match, hM_sat, hH1_disj, hH1_Y, hH1_U, hH1_VM⟩

end PaletteIndexBiregular
