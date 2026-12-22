/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.SixWeights
public import PaletteIndexBiregular.Theorem4
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Classification of missing pairs and cyclic optimality -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 1: Corollary 2.1 (`C5`) -/

section Corollary21

set_option maxHeartbeats 2800000

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- **C5 (Corollary 2.1):** Exact `5`-color missing-pair support classification and cyclic optimality. -/
theorem corollary_2_1_support_classification_and_cyclic_optimality_aux
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (∀ φ : E → Fin 5, G.IsProperColoring φ → (G.palettes φ).card ≤ 6 →
      3 ∣ Fintype.card Y ∧
      ((G.palettes φ).card = 5 ∨ (G.palettes φ).card = 6) ∧
      ((G.palettes φ).card = 5 →
        ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
          G.missingPairCount φ (σ i) (σ j) =
            if @isK2Edge 2 1 i j then 2 * (Fintype.card Y / 3)
            else if @isOddCycleEdge 2 1 i j then Fintype.card Y / 3
            else 0) ∧
      ((G.palettes φ).card = 6 →
        ∃ σ : Equiv.Perm (Fin 5),
          (∀ i j : Fin 5, i ≠ j →
            G.missingPairCount φ (σ i) (σ j) =
              if @isOddCycleEdge 2 0 i j then Fintype.card Y / 3 else 0) ∧
          G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod 5)))) ∧
    (∀ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ →
      (G.palettes φ).card = 6 ∧
      ∀ a : ZMod 5,
        (Finset.univ.filter (fun x : X => a ∉ G.paletteL φ x ∧ a + 1 ∉ G.paletteL φ x)).card =
          Fintype.card Y / 3) ∧
    (∀ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ →
      ((G.palettes φ).card = G.paletteIndex ↔ ¬ G.HasDisjointCycleCoverOfY)) := by
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  -- Part 1
  have hPart1 : ∀ φ : E → Fin 5, G.IsProperColoring φ → (G.palettes φ).card ≤ 6 →
      3 ∣ Fintype.card Y ∧
      ((G.palettes φ).card = 5 ∨ (G.palettes φ).card = 6) ∧
      ((G.palettes φ).card = 5 →
        ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
          G.missingPairCount φ (σ i) (σ j) =
            if @isK2Edge 2 1 i j then 2 * (Fintype.card Y / 3)
            else if @isOddCycleEdge 2 1 i j then Fintype.card Y / 3
            else 0) ∧
      ((G.palettes φ).card = 6 →
        ∃ σ : Equiv.Perm (Fin 5),
          (∀ i j : Fin 5, i ≠ j →
            G.missingPairCount φ (σ i) (σ j) =
              if @isOddCycleEdge 2 0 i j then Fintype.card Y / 3 else 0) ∧
          G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod 5))) := by
    intro φ hφ hle6
    obtain ⟨h3dvd, hallY, hmiss2, _, hsum_pair⟩ := palette5_basic G hG φ hφ
    obtain ⟨hpal_eq, hdeg_sum⟩ := palette5_support_edges G hG φ hφ
    have hq_pos : 0 < Fintype.card Y / 3 := by
      have := Nat.mul_div_cancel' h3dvd; omega
    let q := Fintype.card Y / 3
    have hge5 : 5 ≤ (G.palettes φ).card :=
      le_trans (paletteIndex_ge_five_of_35 G hG) (paletteIndex_le G hφ)
    have h56 : (G.palettes φ).card = 5 ∨ (G.palettes φ).card = 6 := by omega
    let w : Fin 5 → Fin 5 → ℕ := fun c d => G.missingPairCount φ c d
    have hw_symm : ∀ c d, w c d = w d c := fun c d => by
      unfold w BipMultigraph.missingPairCount; congr 1; ext x; simp only [Finset.mem_filter]; tauto
    refine ⟨h3dvd, h56, ?_, ?_⟩
    · intro h5
      exact four_pair_weights w q hq_pos hw_symm hsum_pair
        (hdeg_sum.trans (by omega))
    · intro h6
      obtain ⟨σ,hweights⟩ := five_pair_weights w q hq_pos hw_symm hsum_pair
        (hdeg_sum.trans (by omega))
      dsimp only [w] at hweights
      refine ⟨σ, hweights, ?_⟩
      -- Cyclic interval 5-coloring under ψ e := ((σ.symm (φ e)).1 : ZMod 5)
      let ψ : E → ZMod 5 := fun e => ((σ.symm (φ e)).1 : ZMod 5)
      have hψ_inj : Function.Injective (fun c : Fin 5 => ((σ.symm c).1 : ZMod 5)) := by
        intro c₁ c₂ hEq
        have h1 : (σ.symm c₁).1 = (σ.symm c₂).1 := by
          have := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt (σ.symm c₁).2, ZMod.val_natCast_of_lt (σ.symm c₂).2] at this
        exact σ.symm.injective (Fin.ext h1)
      refine ⟨isProperColoring_comp_inj G hφ hψ_inj, ?_⟩
      rintro (x | y)
      · rw [toMultigraph_palette_inl]
        have hgt1 : 1 < (Finset.univ \ G.paletteL φ x).card := by rw [hmiss2 x]; omega
        obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ G.paletteL φ x).card)
        obtain ⟨c₂, hc₂, hc21⟩ := Finset.exists_mem_ne hgt1 c₁
        let i₁ := σ.symm c₁
        let i₂ := σ.symm c₂
        have hi12 : i₁ ≠ i₂ := fun h => hc21 (by rw [← σ.apply_symm_apply c₁, ← σ.apply_symm_apply c₂]; exact congrArg σ h.symm)
        have hpos : 0 < G.missingPairCount φ (σ i₁) (σ i₂) := by
          rw [σ.apply_symm_apply, σ.apply_symm_apply]
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp hc₁).2, (Finset.mem_sdiff.mp hc₂).2⟩⟩
        have hO : @isOddCycleEdge 2 0 i₁ i₂ := by
          by_contra hnot
          have := hweights i₁ i₂ hi12; rw [if_neg hnot] at this; omega
        have hmiss_eq : Finset.univ \ G.paletteL φ x = {σ i₁, σ i₂} :=
          (Finset.eq_of_subset_of_card_le (by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · rwa [σ.apply_symm_apply]
            · rw [Finset.mem_singleton.mp hz', σ.apply_symm_apply]; exact hc₂)
            (by rw [Finset.card_pair (fun h => hi12 (σ.injective h)), hmiss2 x])).symm
        have hpal_ψ : G.paletteL ψ x =
            Finset.univ \ ({(i₁.1 : ZMod 5), (i₂.1 : ZMod 5)} : Finset (ZMod 5)) := by
          ext z; simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          let c : Fin 5 := σ ⟨z.val, ZMod.val_lt z⟩
          have hz_eq : ((σ.symm c).1 : ZMod 5) = z := by simp [c]
          constructor
          · rintro ⟨e, heL, rfl⟩
            have hmem : φ e ∈ G.paletteL φ x :=
              by
                simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact ⟨e, heL, rfl⟩
            rintro (h1 | h2)
            · have hEq : φ e = σ i₁ := hψ_inj (by simpa [ψ] using h1)
              have : σ i₁ ∈ Finset.univ \ G.paletteL φ x := by rw [hmiss_eq]; simp
              exact (Finset.mem_sdiff.mp this).2 (hEq ▸ hmem)
            · have hEq : φ e = σ i₂ := hψ_inj (by simpa [ψ] using h2)
              have : σ i₂ ∈ Finset.univ \ G.paletteL φ x := by rw [hmiss_eq]; simp
              exact (Finset.mem_sdiff.mp this).2 (hEq ▸ hmem)
          · intro hnot
            have hc_in : c ∈ G.paletteL φ x := by
              by_contra hcn
              have hmem : c ∈ ({σ i₁, σ i₂} : Finset (Fin 5)) := by
                rw [← hmiss_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcn⟩
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hnot (Or.inl (by rw [← hz_eq, h1, σ.symm_apply_apply]))
              · exact hnot (Or.inr (by rw [← hz_eq, Finset.mem_singleton.mp h2, σ.symm_apply_apply]))
            simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hc_in
            obtain ⟨e, he, hcol⟩ := hc_in
            exact ⟨e, he, by simpa [ψ, hcol] using hz_eq⟩
        rw [hpal_ψ]
        have hinter : ∀ i j : Fin 5, @isOddCycleEdge 2 0 i j →
            ∃ a : ZMod 5, Finset.univ \ ({(i.1 : ZMod 5), (j.1 : ZMod 5)} : Finset (ZMod 5)) =
              (Finset.range 3).image (fun k : ℕ => a + (k : ZMod 5)) := by
          unfold isOddCycleEdge
          decide
        obtain ⟨a,ha⟩ := hinter i₁ i₂ hO
        exact ⟨a,3,by omega,ha⟩
      · rw [toMultigraph_palette_inr]
        have hcard5 : (G.paletteR ψ y).card = 5 :=
          (card_paletteR_of_proper G (isProperColoring_comp_inj G hφ hψ_inj) y).trans (hG.2.2.2 y)
        have hEq : G.paletteR ψ y = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard5)
        rw [hEq]; exact isCyclicInterval_zmod5_univ
  -- Part 2: every cyclic interval 5-coloring has exact 6 palettes and uniform |Y|/3 arc counts!
  have hPart2 : ∀ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ →
      (G.palettes φ).card = 6 ∧
      ∀ a : ZMod 5,
        (Finset.univ.filter (fun x : X => a ∉ G.paletteL φ x ∧ a + 1 ∉ G.paletteL φ x)).card =
          Fintype.card Y / 3 := by
    intro φ hφ
    have hle6 : (G.palettes φ).card ≤ 6 := cyclic_interval_5_palettes_le_six G hG hφ
    let f : ZMod 5 → Fin 5 := fun c => ⟨c.val, ZMod.val_lt c⟩
    have hf_inj : Function.Injective f := fun a b h => ZMod.val_injective 5 (congrArg Fin.val h)
    let φ' : E → Fin 5 := f ∘ φ
    have hφ' : G.IsProperColoring φ' := isProperColoring_comp_inj G hφ.1 hf_inj
    have hcard_eq : (G.palettes φ').card = (G.palettes φ).card :=
      palettes_card_comp_inj G φ hf_inj
    obtain ⟨h3dvd, h56, hK2K3, _⟩ := hPart1 φ' hφ' (by omega)
    have hq_pos : 0 < Fintype.card Y / 3 := by
      have := Nat.mul_div_cancel' h3dvd; omega
    -- Every missing pair of φ' is cyclically adjacent in ZMod 5!
    have hmiss_adj : ∀ c₁ c₂ : Fin 5, c₁ ≠ c₂ → 0 < G.missingPairCount φ' c₁ c₂ →
        (c₁.1 + 1) % 5 = c₂.1 ∨ (c₂.1 + 1) % 5 = c₁.1 := by
      intro c₁ c₂ hne hpos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      have hcx := hφ.2 (Sum.inl x)
      rw [toMultigraph_palette_inl] at hcx
      rcases hcx with ⟨a, len, hlen_le, hpal⟩
      have hcard3 : (G.paletteL φ x).card = 3 :=
        (card_paletteL_of_proper G hφ.1 x).trans (hG.2.2.1 x)
      have hlen3 : len = 3 := by
        have hcard_img : ((Finset.range len).image (fun k : ℕ => a + (k : ZMod 5))).card = len := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range len
          · intro k₁ hk₁ k₂ hk₂ hEq
            have hk1 : k₁ < 5 := lt_of_lt_of_le (Finset.mem_range.mp hk₁) hlen_le
            have hk2 : k₂ < 5 := lt_of_lt_of_le (Finset.mem_range.mp hk₂) hlen_le
            have hEq' : (k₁ : ZMod 5) = (k₂ : ZMod 5) := add_left_cancel hEq
            have := congrArg ZMod.val hEq'
            rwa [ZMod.val_natCast_of_lt hk1, ZMod.val_natCast_of_lt hk2] at this
        rw [hpal] at hcard3; omega
      subst hlen3
      have hnot_mem : ∀ c : Fin 5, c ∉ G.paletteL φ' x → (c.1 : ZMod 5) ∉ G.paletteL φ x := by
        intro c hc hmem
        apply hc
        simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem ⊢
        obtain ⟨e, he, hcol⟩ := hmem
        exact ⟨e, he, Fin.ext (by change (φ e).val = c.1; rw [hcol, ZMod.val_natCast_of_lt c.2])⟩
      have hn1 := hnot_mem c₁ h1
      have hn2 := hnot_mem c₂ h2
      rw [hpal] at hn1 hn2
      have test : ∀ (b : ZMod 5) (c d : Fin 5), c ≠ d →
          (c.1 : ZMod 5) ∉ (Finset.range 3).image (fun k : ℕ => b + (k : ZMod 5)) →
          (d.1 : ZMod 5) ∉ (Finset.range 3).image (fun k : ℕ => b + (k : ZMod 5)) →
          (c.1 + 1) % 5 = d.1 ∨ (d.1 + 1) % 5 = c.1 := by decide
      exact test a c₁ c₂ hne hn1 hn2
    -- Rule out card = 5 (since K₃ on {σ 2, σ 3, σ 4} cannot embed into triangle-free C₅!)
    have hcard6 : (G.palettes φ).card = 6 := by
      rcases h56 with h5 | h6
      · exfalso
        obtain ⟨σ, hσ⟩ := hK2K3 h5
        have h23 : 0 < G.missingPairCount φ' (σ 2) (σ 3) := by
          rw [hσ 2 3 (by decide)]; have hK : ¬ @isK2Edge 2 1 2 3 := by simp [isK2Edge, Nat.lt_one_iff]
          have hO : @isOddCycleEdge 2 1 2 3 := by unfold isOddCycleEdge; decide
          rw [if_neg hK, if_pos hO]; exact hq_pos
        have h24 : 0 < G.missingPairCount φ' (σ 2) (σ 4) := by
          rw [hσ 2 4 (by decide)]; have hK : ¬ @isK2Edge 2 1 2 4 := by simp [isK2Edge, Nat.lt_one_iff]
          have hO : @isOddCycleEdge 2 1 2 4 := by unfold isOddCycleEdge; decide
          rw [if_neg hK, if_pos hO]; exact hq_pos
        have h34 : 0 < G.missingPairCount φ' (σ 3) (σ 4) := by
          rw [hσ 3 4 (by decide)]; have hK : ¬ @isK2Edge 2 1 3 4 := by simp [isK2Edge, Nat.lt_one_iff]
          have hO : @isOddCycleEdge 2 1 3 4 := by unfold isOddCycleEdge; decide
          rw [if_neg hK, if_pos hO]; exact hq_pos
        have a23 := hmiss_adj (σ 2) (σ 3) (σ.injective.ne (by decide)) h23
        have a24 := hmiss_adj (σ 2) (σ 4) (σ.injective.ne (by decide)) h24
        have a34 := hmiss_adj (σ 3) (σ 4) (σ.injective.ne (by decide)) h34
        have triangleFree : ∀ i j k : Fin 5,
            ((i.1+1)%5 = j.1 ∨ (j.1+1)%5 = i.1) →
            ((i.1+1)%5 = k.1 ∨ (k.1+1)%5 = i.1) →
            ((j.1+1)%5 = k.1 ∨ (k.1+1)%5 = j.1) → False := by decide
        exact triangleFree _ _ _ a23 a24 a34
      · omega
    -- Compute arc count directly via the 5 linear equations cnt a + cnt (a + 1) = 2 * (|Y| / 3)!
    refine ⟨hcard6, ?_⟩
    let cnt : ZMod 5 → ℕ := fun a =>
      (Finset.univ.filter (fun x : X => a ∉ G.paletteL φ x ∧ a + 1 ∉ G.paletteL φ x)).card
    have hcnt_eq : ∀ i : Fin 5, cnt (i.1 : ZMod 5) =
        G.missingPairCount φ' i ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      unfold cnt BipMultigraph.missingPairCount
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : ∀ (c : Fin 5), (c.1 : ZMod 5) ∈ G.paletteL φ x ↔ c ∈ G.paletteL φ' x := by
        intro c; simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, φ', Function.comp, f]
        constructor
        · rintro ⟨e, heL, hcol⟩
          exact ⟨e, heL, Fin.ext (by change (φ e).val = c.1; rw [hcol, ZMod.val_natCast_of_lt c.2])⟩
        · rintro ⟨e, heL, hcol⟩
          refine ⟨e, heL, ?_⟩
          have hv : (φ e).val = c.1 := congrArg Fin.val hcol
          rw [← hv, ZMod.natCast_zmod_val]
      have hsucc : ((i.1 : ZMod 5) + 1) = (((⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5).1 : ℕ) : ZMod 5) := by
        change (i.1 : ZMod 5) + 1 = (((i.1 + 1) % 5 : ℕ) : ZMod 5)
        exact (by decide : ∀ j : Fin 5, (j.1 : ZMod 5) + 1 = (((j.1 + 1) % 5 : ℕ) : ZMod 5)) i
      rw [hsucc, hiff i, hiff ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩]
    obtain ⟨_, _, _, _, hsum_pair⟩ := palette5_basic G hG φ' hφ'
    have hzero_nonadj : ∀ i j : Fin 5, i ≠ j →
        (i.1 + 1) % 5 ≠ j.1 → (j.1 + 1) % 5 ≠ i.1 → G.missingPairCount φ' i j = 0 := by
      intro i j hij h1 h2
      by_contra hpos
      rcases hmiss_adj i j hij (by omega) with ha | hb <;> contradiction
    have hlin : ∀ i : Fin 5,
        cnt (i.1 : ZMod 5) + cnt (((i.1 + 4) % 5 : ℕ) : ZMod 5) = 2 * (Fintype.card Y / 3) := by
      intro i
      have hs := hsum_pair i
      let i_next : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let i_prev : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      have hne1 : i_next ≠ i := by intro h; have he := congrArg Fin.val h; dsimp [i_next, i_prev] at he; omega
      have hne2 : i_prev ≠ i := by intro h; have he := congrArg Fin.val h; dsimp [i_next, i_prev] at he; omega
      have hne12 : i_prev ≠ i_next := by intro h; have he := congrArg Fin.val h; dsimp [i_next, i_prev] at he; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ i_next⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ i_prev⟩⟩)] at hs
      have hrest0 : ∑ j ∈ ((Finset.univ.erase i).erase i_next).erase i_prev,
          G.missingPairCount φ' i j = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjp : j ≠ i_prev := Finset.ne_of_mem_erase hj
        have hjn : j ≠ i_next := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
        apply hzero_nonadj i j hji.symm
        · exact fun h => hjn (Fin.ext h.symm)
        · intro h
          apply hjp
          apply Fin.ext
          dsimp [i_prev]
          omega
      have hprev_eq : G.missingPairCount φ' i i_prev = cnt (i_prev.1 : ZMod 5) := by
        rw [hcnt_eq i_prev]
        have hEq : (⟨(i_prev.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
          apply Fin.ext; dsimp [i_prev]; omega
        rw [hEq]
        unfold BipMultigraph.missingPairCount; congr 1; ext x; simp only [Finset.mem_filter]; tauto
      rw [hrest0, add_zero, hprev_eq] at hs
      rw [hcnt_eq i]
      exact hs
    have e0 := hlin 0; have e1 := hlin 1; have e2 := hlin 2; have e3 := hlin 3; have e4 := hlin 4
    change cnt 0 + cnt 4 = 2 * (Fintype.card Y / 3) at e0
    change cnt 1 + cnt 0 = 2 * (Fintype.card Y / 3) at e1
    change cnt 2 + cnt 1 = 2 * (Fintype.card Y / 3) at e2
    change cnt 3 + cnt 2 = 2 * (Fintype.card Y / 3) at e3
    change cnt 4 + cnt 3 = 2 * (Fintype.card Y / 3) at e4
    intro a
    have all5 : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    change cnt a = Fintype.card Y / 3
    rcases all5 a with rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨hPart1, hPart2, fun φ hφ => ?_⟩
  have h6 := (hPart2 φ hφ).1
  have hdich := theorem_2_exact_dichotomy_aux G hG
  rw [h6]
  have h56 := hdich.1
  have hiff := hdich.2.2.2.2.1
  constructor
  · intro hEq hcyc
    have h5 := hiff.mpr hcyc; omega
  · intro hno
    rcases h56 with h5 | h6'
    · exact False.elim (hno (hiff.mp h5))
    · exact h6'.symm

end Corollary21

end PaletteIndexBiregular
