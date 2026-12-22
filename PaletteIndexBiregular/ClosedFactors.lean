/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FactorSupport

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

lemma factor_max_lt (r : ℕ) (hr : 2 ≤ r)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    G.maxEvenHalfFactor r ≤ r - 1 := by
  obtain ⟨_,hYq,hXq,hq_pos⟩ := factor_sizes r hr G hG
  let q := Fintype.card Y / (2*r-1)
  let h := G.maxEvenHalfFactor r
  have hno_2r : ¬ G.HasSpanningRegularPlus (2 * r) := by
    rintro ⟨F, L, hFY, hFX⟩
    have hF_le : ∀ x : X, G.subDegL F x ≤ 2 * r - 1 := fun x => by
      have : G.subDegL F x ≤ G.degL x := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
      rw [hG.2.2.1 x] at this; exact this
    have hallL : ∀ x : X, G.subDegL F x = 2 * r - 2 := fun x => by
      have hx := hFX x; have hle := hF_le x; split_ifs at hx <;> omega
    have hsumL := sum_subDegL G F
    have hsumR := sum_subDegR G F
    have h1 : (2 * r - 2) * Fintype.card X = F.card := by
      rw [← hsumL]; simp [hallL, mul_comm]
    have h2 : (2 * r) * Fintype.card Y = F.card := by
      rw [← hsumR]; simp [hFY, mul_comm]
    -- (2r - 2) * (2r + 1) * q = 2r * (2r - 1) * q -> (4r² - 2r - 2)q = (4r² - 2r)q -> 2q = 0, impossible!
    have : (2 * r - 2) * ((2 * r + 1) * q) = (2 * r) * ((2 * r - 1) * q) := by rw [← hXq, ← hYq, h1, h2]
    have hmul : (2 * r - 2) * (2 * r + 1) = (2 * r) * (2 * r - 1) :=
      Nat.eq_of_mul_eq_mul_right hq_pos (by rw [mul_assoc, mul_assoc]; exact this)
    let n := 2 * r - 2
    rw [show 2*r-1 = n+1 by omega, show 2*r+1 = n+3 by omega,
        show 2*r-2 = n by rfl, show 2*r = n+2 by omega] at hmul
    nlinarith
  have h_le_r1 : h ≤ r - 1 := by
    unfold h BipMultigraph.maxEvenHalfFactor
    apply Finset.sup_le
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsr, hreg⟩
    have hslt := Finset.mem_range.mp hsr
    by_cases hsr' : s = r
    · subst hsr'; exact False.elim (hno_2r hreg)
    · change s ≤ r - 1; omega
  exact h_le_r1

lemma factor_closed (r : ℕ) (hr : 2 ≤ r)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1))
    (φ : E → Fin (2*r+1)) (hφ : G.IsProperColoring φ) :
    ∀ (S : Finset (Fin (2*r+1))) (s : ℕ), S.card = 2*s →
      (∀ c ∈ S, ∀ d, (c ≠ d ∧ 0 < G.missingPairCount φ c d) → d ∈ S) →
      s ≤ G.maxEvenHalfFactor r := by
  let h := G.maxEvenHalfFactor r
  obtain ⟨_,hallY,hmiss2,_,_⟩ := factor_pairs r hr G hG φ hφ
  have hle_h : ∀ s : ℕ, s ≤ r → G.HasSpanningRegularPlus (2 * s) → s ≤ h := fun s hsr hreg =>
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hreg⟩)
  intro S s hSc hclosed
  have hsr : s ≤ r := by
    have hle : S.card ≤ 2 * r + 1 := by simpa using Finset.card_le_univ S
    omega
  apply hle_h s hsr
  let F_S : Finset E := Finset.univ.filter (fun e => φ e ∈ S)
  let L_S : Finset X := Finset.univ.filter (fun x => Finset.univ \ G.paletteL φ x ⊆ S)
  refine ⟨F_S, L_S, ?_, ?_⟩
  · intro y
    unfold BipMultigraph.subDegR
    have hEq : (F_S.filter (fun e => G.right e = y)).card = S.card := by
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      · intro e₁ h1 e₂ h2 hcol; by_contra hne
        exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne
          (Or.inr ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)) hcol
      · intro c hc; have hcR : c ∈ G.paletteR φ y := by rw [hallY y]; exact Finset.mem_univ c
        simp only [BipMultigraph.paletteR, Finset.mem_image] at hcR
        rcases hcR with ⟨e, he, hcol⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm ▸ hc⟩,
          (Finset.mem_filter.mp he).2⟩, hcol⟩
    rw [hEq, hSc]
  · intro x
    -- Because S is closed under adj, the missing pair {c₁, c₂} of x is either BOTH in S (x ∈ L_S) or NEITHER in S (x ∉ L_S)!
    have hF_card : G.subDegL F_S x = (S ∩ G.paletteL φ x).card := by
      unfold BipMultigraph.subDegL
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heFS, heL⟩
        refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heFS).2, ?_⟩
        simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, heL, rfl⟩
      · intro e₁ h1 e₂ h2 hcol; by_contra hne
        exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne
          (Or.inl ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)) hcol
      · intro c hc; rcases Finset.mem_inter.mp hc with ⟨hcS, hcL⟩
        simp only [BipMultigraph.paletteL, Finset.mem_image] at hcL
        rcases hcL with ⟨e, he, hcol⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm ▸ hcS⟩,
          (Finset.mem_filter.mp he).2⟩, hcol⟩
    have hpart : (S ∩ G.paletteL φ x).card + (S \ G.paletteL φ x).card = S.card :=
      Finset.card_inter_add_card_sdiff S (G.paletteL φ x)
    rw [hF_card]
    by_cases hxL : x ∈ L_S
    · rw [if_pos hxL]
      have hsub : Finset.univ \ G.paletteL φ x ⊆ S := (Finset.mem_filter.mp hxL).2
      have hdiff_eq : S \ G.paletteL φ x = Finset.univ \ G.paletteL φ x := by
        ext c; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩
      rw [hdiff_eq, hmiss2 x] at hpart; omega
    · rw [if_neg hxL, add_zero]
      have hnot_sub : ¬ (Finset.univ \ G.paletteL φ x ⊆ S) := fun h => hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hdiff0 : S \ G.paletteL φ x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
        rcases Finset.mem_sdiff.mp hc with ⟨hcS, hcnP⟩
        apply hnot_sub; intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨_, hdnP⟩
        by_cases hcd : c = d
        · exact hcd ▸ hcS
        · exact hclosed c hcS d ⟨hcd, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnP, hdnP⟩⟩⟩
      rw [hdiff0, Finset.card_empty] at hpart; omega

end PaletteIndexBiregular
