/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.ClosedFactors
public import PaletteIndexBiregular.IsolatedPairs

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- The support bound, with the isolated pairs and remaining cycle at equality. -/
lemma factor_shape (r : ℕ) (hr : 2 ≤ r)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2*r-1) (2*r+1))
    (φ : E → Fin (2*r+1)) (hφ : G.IsProperColoring φ) :
    let h := G.maxEvenHalfFactor r
    let adj := fun c d => c ≠ d ∧ 0 < G.missingPairCount φ c d
    let degL := fun c => (Finset.univ.filter (adj c)).card
    let Iso := Finset.univ.filter (fun c => degL c = 1)
    let Rem := Finset.univ \ Iso
    2*r+2-h ≤ (G.palettes φ).card ∧ r+3 ≤ (G.palettes φ).card ∧
    ((G.palettes φ).card = 2*r+2-h →
      (∃ f : Fin (2*h) → Fin (2*r+1), Function.Injective f ∧ (∀ i, f i ∈ Iso) ∧
        ∀ m : Fin h, adj (f ⟨2*m.val,by omega⟩) (f ⟨2*m.val+1,by omega⟩)) ∧
      Rem.card = 2*r+1-2*h ∧ (∀ c ∈ Rem, degL c = 2) ∧
      (∀ c ∈ Rem, ∀ d, adj c d → d ∈ Rem) ∧
      (∀ c ∈ Rem, ∀ d ∈ Rem, Relation.ReflTransGen adj c d)) := by
  dsimp only
  let h := G.maxEvenHalfFactor r
  let q := Fintype.card Y / (2*r-1)
  have h_le_r1 : h ≤ r - 1 := factor_max_lt r hr G hG
  have hq_pos : 0 < q := (factor_sizes r hr G hG).2.2.2
  have hclosed_le_h := factor_closed r hr G hG φ hφ
  let w : Fin (2 * r + 1) → Fin (2 * r + 1) → ℕ := fun c d => G.missingPairCount φ c d
  have hw_symm : ∀ c d, w c d = w d c := fun c d => by
    unfold w BipMultigraph.missingPairCount; congr 1; ext x; simp only [Finset.mem_filter, and_comm]
  let adj : Fin (2 * r + 1) → Fin (2 * r + 1) → Prop := fun c d => c ≠ d ∧ 0 < w c d
  let degL : Fin (2 * r + 1) → ℕ := fun c => (Finset.univ.filter (fun d => adj c d)).card
  let PX : Finset (Finset (Fin (2 * r + 1))) := Finset.univ.image (G.paletteL φ)
  have hsum_pair : ∀ c, ∑ d ∈ Finset.univ.erase c, w c d = 2*q :=
    (factor_pairs r hr G hG φ hφ).2.2.2.2
  obtain ⟨hg, hi⟩ := isolated_weight w q hq_pos hw_symm hsum_pair
  have hdeg_pos : ∀ c, 1 ≤ degL c := hg
  obtain ⟨hp,hs⟩ := factor_support_edges r hr G hG φ hφ
  have hpal_eq : (G.palettes φ).card = PX.card + 1 := hp
  have hdeg_sum : ∑ c, degL c = 2 * PX.card := hs
  have hadj_symm : ∀ c d, adj c d → adj d c := fun c d ⟨hne, hpos⟩ =>
    ⟨hne.symm, by rw [hw_symm]; exact hpos⟩
  let Iso : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun c => degL c = 1)
  have hIso_closed : ∀ c ∈ Iso, ∀ d, adj c d → d ∈ Iso := fun c hc d hadj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hi c d (Finset.mem_filter.mp hc).2 hadj).2.1⟩
  obtain ⟨t,ht_card,hlist⟩ := enumerate_pairs adj hadj_symm (fun _ _ ha => ha.1)
    Iso (fun c hc => by
      have hd : degL c = 1 := (Finset.mem_filter.mp hc).2
      refine Eq.trans ?_ hd
      apply congrArg Finset.card
      ext d; simp only [Finset.mem_filter]) hIso_closed
  have ht_le_h : t ≤ h := hclosed_le_h Iso t ht_card hIso_closed
  have hdeg_split : ∑ c : Fin (2 * r + 1), degL c =
      (∑ c ∈ Iso, degL c) + ∑ c ∈ Finset.univ \ Iso, degL c := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Iso), add_comm]
  have hIso_sum : ∑ c ∈ Iso, degL c = 2 * t := by
    trans ∑ _c ∈ Iso, 1
    · exact Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
    · simp [ht_card]
  have hNonIso_ge2 : ∀ c ∈ Finset.univ \ Iso, 2 ≤ degL c := fun c hc => by
    have h1 := hdeg_pos c
    have hne1 : degL c ≠ 1 := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega
  have hNonIso_card : (Finset.univ \ Iso).card = 2 * r + 1 - 2 * t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hNonIso_sum : 2 * (2 * r + 1 - 2 * t) ≤ ∑ c ∈ Finset.univ \ Iso, degL c := by
    calc 2 * (2 * r + 1 - 2 * t) = ∑ _c ∈ Finset.univ \ Iso, 2 := by simp [hNonIso_card, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hNonIso_ge2
  have hlb1 : 2 * r + 2 - h ≤ (G.palettes φ).card := by omega
  have hlb2 : r + 3 ≤ (G.palettes φ).card := by omega
  refine ⟨hlb1, hlb2, fun hEq_pal => ?_⟩
  have ht_eq_h : t = h := by omega
  have hNonIso_eq2 : ∀ c ∈ Finset.univ \ Iso, degL c = 2 := by
    intro c hc; by_contra hne
    have hgt : 2 < degL c := lt_of_le_of_ne (hNonIso_ge2 c hc) (Ne.symm hne)
    have hlt_sum : 2 * (2 * r + 1 - 2 * t) < ∑ u ∈ Finset.univ \ Iso, degL u := by
      calc 2 * (2 * r + 1 - 2 * t) = ∑ _u ∈ Finset.univ \ Iso, 2 := by simp [hNonIso_card, mul_comm]
        _ < _ := Finset.sum_lt_sum hNonIso_ge2 ⟨c, hc, hgt⟩
    omega
  let Rem := Finset.univ \ Iso
  have hRem_closed : ∀ c ∈ Rem, ∀ d, adj c d → d ∈ Rem := fun c hc d hadj =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hdI =>
      (Finset.mem_sdiff.mp hc).2 (hIso_closed d hdI c (hadj_symm c d hadj))⟩
  let compOf : Fin (2 * r + 1) → Finset (Fin (2 * r + 1)) := fun c =>
    Finset.univ.filter (fun d => Relation.ReflTransGen adj c d)
  have hcomp_closed : ∀ c, ∀ u ∈ compOf c, ∀ v, adj u v → v ∈ compOf c := fun c u hu v huv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 huv⟩
  have hcomp_sub_Rem : ∀ c ∈ Rem, compOf c ⊆ Rem := by
    intro c hc u hu
    have hr := (Finset.mem_filter.mp hu).2
    clear hu
    induction hr with
    | refl => exact hc
    | tail _ hstep ih => exact hRem_closed _ ih _ hstep
  have hRem_connected : ∀ c₁ ∈ Rem, ∀ c₂ ∈ Rem, Relation.ReflTransGen adj c₁ c₂ := by
    intro c₁ hc1 c₂ hc2
    -- Every component C ⊆ Rem MUST have odd cardinality (else Iso ∪ C has size 2h + 2m > 2h)!
    have hcomp_odd : ∀ c ∈ Rem, Odd (compOf c).card := by
      intro c hc; rw [← Nat.not_even_iff_odd]; rintro ⟨m, hm⟩
      have hdisj : Disjoint Iso (compOf c) :=
        Disjoint.mono_right (hcomp_sub_Rem c hc) Finset.disjoint_sdiff
      have hm_pos : 1 ≤ m := by
        have hpos : 0 < (compOf c).card := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
        omega
      have hle := hclosed_le_h (Iso ∪ compOf c) (h + m) (by
        rw [Finset.card_union_of_disjoint hdisj, ht_card, ht_eq_h]; omega) (fun u hu v huv => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact Finset.mem_union_left _ (hIso_closed u h1 v huv)
        · exact Finset.mem_union_right _ (hcomp_closed c u h2 v huv))
      omega
    -- If c₂ ∉ compOf c₁, then compOf c₁ and compOf c₂ are disjoint odd components -> Iso ∪ C₁ ∪ C₂ is even of size > 2h!
    by_contra hnot
    have hdisj12 : Disjoint (compOf c₁) (compOf c₂) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hr2 : Relation.ReflTransGen adj u c₂ := by
        have hr := (Finset.mem_filter.mp hu2).2
        clear hu1 hu2
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.head (hadj_symm _ _ hstep) ih
      exact hnot ((Finset.mem_filter.mp hu1).2.trans hr2)
    rcases hcomp_odd c₁ hc1 with ⟨m₁, hm1⟩
    rcases hcomp_odd c₂ hc2 with ⟨m₂, hm2⟩
    have hdisjI : Disjoint Iso (compOf c₁ ∪ compOf c₂) :=
      Disjoint.mono_right (Finset.union_subset (hcomp_sub_Rem c₁ hc1) (hcomp_sub_Rem c₂ hc2)) Finset.disjoint_sdiff
    have hle := hclosed_le_h (Iso ∪ (compOf c₁ ∪ compOf c₂)) (h + m₁ + m₂ + 1) (by
      rw [Finset.card_union_of_disjoint hdisjI, Finset.card_union_of_disjoint hdisj12,
          ht_card, ht_eq_h, hm1, hm2]; omega) (fun u hu v huv => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Finset.mem_union_left _ (hIso_closed u h1 v huv)
      · rcases Finset.mem_union.mp h2 with ha | hb
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hcomp_closed c₁ u ha v huv))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hcomp_closed c₂ u hb v huv)))
    omega
  rw [ht_eq_h] at hlist hNonIso_card
  exact ⟨hlist,hNonIso_card,hNonIso_eq2,hRem_closed,hRem_connected⟩

end PaletteIndexBiregular
