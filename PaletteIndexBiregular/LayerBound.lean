/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.DoubledDegrees
public import PaletteIndexBiregular.MultiLayer

/-! # Palette count from the first layer and a two-factor decomposition -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 2500000

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- **Theorem 3(2):** Unconditional first-layer existence `(M, H₁)` and `š(G) ≤ 3r` for every
finite nonempty simple `(2r - 1, 2r + 1)`-biregular graph with `r ∈ {3, 4}`. -/
theorem theorem_3_first_layer_and_3r_bound (r : ℕ) (hr : r = 3 ∨ r = 4)
    (G : BipMultigraph X Y E) (hsimp : G.IsSimple) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    (∃ M H₁ : Finset E,
      G.IsMatching M ∧ G.SaturatesY M ∧ Disjoint M H₁ ∧
      (∀ y : Y, G.subDegR H₁ y = 2) ∧
      (∀ x : X, ¬ G.CoversLeft M x → G.subDegL H₁ x = 1) ∧
      (∀ x : X, G.CoversLeft M x → G.subDegL H₁ x = 1 ∨ G.subDegL H₁ x = 2)) ∧
    G.paletteIndex ≤ 3 * r := by
  have hex := exists_first_layer_34 r hr G hsimp hG
  refine ⟨hex, ?_⟩
  obtain ⟨M,H₁,hM_match,hM_sat,hH1_disj,hH1_Y,hH1_U,hH1_VM⟩ := hex
  have hdegM := (isMatching_iff_subDeg G M).mp ⟨hM_match,hM_sat⟩
  -- Step 4: Construct a (2r + 1)-coloring with ≤ 3r palettes via Petersen's 2-factor theorem on G₁⋆!
  let G1E : Finset E := (Finset.univ \ M) \ H₁
  let W1 : Finset X := Finset.univ.filter (fun x => G.CoversLeft M x ∧ G.subDegL H₁ x = 1)
  let R1 : Finset X := Finset.univ.filter (fun x => G.CoversLeft M x ∧ G.subDegL H₁ x = 2)
  have hG1_degL : ∀ x : X, G.subDegL G1E x =
      if x ∈ R1 then 2 * r - 4 else if x ∈ W1 then 2 * r - 3 else 2 * r - 2 := by
    intro x
    have hsum : G.subDegL M x + G.subDegL H₁ x + G.subDegL G1E x = G.degL x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      have h1 : (M.filter (fun e => G.left e = x)).card + (H₁.filter (fun e => G.left e = x)).card =
          ((M ∪ H₁).filter (fun e => G.left e = x)).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH1_disj)]
      have h2 : ((M ∪ H₁).filter (fun e => G.left e = x)).card + (G1E.filter (fun e => G.left e = x)).card =
          (Finset.univ.filter (fun e => G.left e = x)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, G1E, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        · rw [Finset.disjoint_left]; intro e ha hb
          rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with h | h <;>
            simp [G1E, Finset.mem_sdiff] at hb <;> tauto
      omega
    rw [hG.2.2.1 x] at hsum
    by_cases hcov : G.CoversLeft M x
    · have hm1 := (coversLeft_iff_subDegL_eq_one G hdegM.1 x).mp hcov
      rcases hH1_VM x hcov with hd1 | hd2
      · have hW : x ∈ W1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hd1⟩
        have hR : x ∉ R1 := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
        rw [if_neg hR, if_pos hW]; rcases hr with rfl | rfl <;> omega
      · have hR : x ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hd2⟩
        rw [if_pos hR]; rcases hr with rfl | rfl <;> omega
    · have hm0 : G.subDegL M x = 0 := by
        have hle := hdegM.1 x
        have hne1 : G.subDegL M x ≠ 1 := fun h => hcov ((coversLeft_iff_subDegL_eq_one G hdegM.1 x).mpr h)
        omega
      have hd1 := hH1_U x hcov
      have hR : x ∉ R1 := fun h => hcov (Finset.mem_filter.mp h).2.1
      have hW : x ∉ W1 := fun h => hcov (Finset.mem_filter.mp h).2.1
      rw [if_neg hR, if_neg hW]; rcases hr with rfl | rfl <;> omega
  have hG1_degR : ∀ y : Y, G.subDegR G1E y = 2 * r - 2 := by
    intro y
    have hsum : G.subDegR M y + G.subDegR H₁ y + G.subDegR G1E y = G.degR y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      have h1 : (M.filter (fun e => G.right e = y)).card + (H₁.filter (fun e => G.right e = y)).card =
          ((M ∪ H₁).filter (fun e => G.right e = y)).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH1_disj)]
      have h2 : ((M ∪ H₁).filter (fun e => G.right e = y)).card + (G1E.filter (fun e => G.right e = y)).card =
          (Finset.univ.filter (fun e => G.right e = y)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, G1E, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        · rw [Finset.disjoint_left]; intro e ha hb
          rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with h | h <;>
            simp [G1E, Finset.mem_sdiff] at hb <;> tauto
      omega
    rw [hG.2.2.2 y, hdegM.2 y, hH1_Y y] at hsum; omega
  -- Doubled looped (2r - 2)-regular multigraph G₁⋆ on (X ⊕ Y) × Bool
  let VStar := (X ⊕ Y) × Bool
  let EStar := ({ e : E // e ∈ G1E } × Bool) ⊕ { x : X // x ∈ W1 } ⊕ ({ x : X // x ∈ R1 } × Bool)
  let GStar := doubled G G1E W1 R1
  have hWR (x : X) : ¬ (x ∈ R1 ∧ x ∈ W1) := fun ⟨hR,hW⟩ => by
    have := (Finset.mem_filter.mp hR).2.2
    have := (Finset.mem_filter.mp hW).2.2
    omega
  have hStar_reg : ∀ v : VStar, GStar.subDeg Finset.univ v = 2 * (r - 1) := by
    rintro ⟨x | y,b⟩
    · rw [doubled_left]
      have hfilter : (G1E.filter (fun e => ∃ _ : e ∈ G1E, True)) = G1E := by ext; simp
      simp only [Finset.mem_univ, hfilter, hG1_degL, ↓reduceIte]
      by_cases hR : x ∈ R1
      · have hn : x ∉ W1 := fun hw => hWR x ⟨hR,hw⟩
        simp only [hR,hn,↓reduceIte,↓reduceDIte] <;> omega
      · by_cases hW : x ∈ W1 <;> simp only [hR,hW,↓reduceIte,↓reduceDIte] <;> omega
    · rw [doubled_right]
      have hfilter : (G1E.filter (fun e => ∃ _ : e ∈ G1E, True)) = G1E := by ext; simp
      simp only [Finset.mem_univ, hfilter, hG1_degR]
      omega
  obtain ⟨colStar, hcolStar⟩ := petersen_two_factor_decomp GStar (r - 1) hStar_reg
  let Fp : Fin (r - 1) → Finset E := fun j =>
    G1E.filter (fun e => ∃ h : e ∈ G1E, colStar (Sum.inl (⟨e, h⟩, false)) = j)
  -- Check degrees of each Fp j at every y ∈ Y and x ∈ X!
  have hFp_sub : ∀ j, Fp j ⊆ G1E := fun j => Finset.filter_subset _ _
  have hFp_degR : ∀ (j : Fin (r - 1)) (y : Y), G.subDegR (Fp j) y = 2 := by
    intro j y
    have h := hcolStar j (Sum.inr y, false)
    rw [doubled_right] at h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hFp_degL : ∀ (j : Fin (r - 1)) (x : X), G.subDegL (Fp j) x =
      if hR : x ∈ R1 then (if colStar (Sum.inr (Sum.inr (⟨x, hR⟩, false))) = j then 0 else 2)
      else if hW : x ∈ W1 then (if colStar (Sum.inr (Sum.inl ⟨x, hW⟩)) = j then 1 else 2)
      else 2 := by
    intro j x
    have h2 := hcolStar j (Sum.inl x, false)
    rw [doubled_left] at h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    unfold Fp
    by_cases hR : x ∈ R1
    · have hn : x ∉ W1 := fun hw => hWR x ⟨hR,hw⟩
      simp only [dif_pos hR,dif_neg hn] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    · by_cases hW : x ∈ W1
      · simp only [dif_neg hR,dif_pos hW] at h2 ⊢
        split_ifs at h2 ⊢ <;> omega
      · simp only [dif_neg hR,dif_neg hW] at h2 ⊢
        omega
  -- Coordinate H₁ and Fp 0, ..., Fp (r-2) using bipartite_deg2_path_matching_and_coloring + exists_two_coloring_two_matchings!
  have hH1_le2 : ∀ x : X, G.subDegL H₁ x ≤ 2 := fun x => by
    by_cases hc : G.CoversLeft M x
    · rcases hH1_VM x hc with h | h <;> omega
    · have := hH1_U x hc; omega
  obtain ⟨pairH, hpairH, hcolH⟩ :=
    bipartite_deg2_path_matching_and_coloring G H₁.card H₁ le_rfl (fun y => Or.inr (hH1_Y y)) hH1_le2
  have hFp_le2 : ∀ (j : Fin (r - 1)) (x : X), G.subDegL (Fp j) x ≤ 2 := fun j x => by
    rw [hFp_degL j x]; split_ifs <;> omega
  have hFp_layer : ∀ j : Fin (r - 1), ∃ pair : X → X,
      (∀ x : X, G.subDegL (Fp j) x = 1 →
        G.subDegL (Fp j) (pair x) = 1 ∧ pair x ≠ x ∧ pair (pair x) = x) ∧
      ∀ β : X → Bool, (∀ x : X, G.subDegL (Fp j) x = 1 → β (pair x) ≠ β x) →
        ∃ c : E → Bool,
          (∀ e₁ ∈ Fp j, ∀ e₂ ∈ Fp j, e₁ ≠ e₂ →
            (G.left e₁ = G.left e₂ ∨ G.right e₁ = G.right e₂) → c e₁ ≠ c e₂) ∧
          ∀ x : X, G.subDegL (Fp j) x = 1 → ∀ e ∈ Fp j, G.left e = x → c e = !(β x) := fun j =>
    bipartite_deg2_path_matching_and_coloring G (Fp j).card (Fp j) le_rfl (fun y => Or.inr (hFp_degR j y)) (hFp_le2 j)
  choose pairF hpairF hcolF using hFp_layer
  -- D₁(H₁) = U ∪ W1, and D₁(Fp j) = {x ∈ W1 | colStar (dummy x) = j}, partitioning W1!
  let SH : Finset X := Finset.univ.filter (fun x => G.subDegL H₁ x = 1)
  let mF : X → X := fun x =>
    if hW : x ∈ W1 then pairF (colStar (Sum.inr (Sum.inl ⟨x, hW⟩))) x else x
  have hFp_deg1_iff : ∀ (j : Fin (r - 1)) (x : X),
      G.subDegL (Fp j) x = 1 ↔ ∃ hW : x ∈ W1, colStar (Sum.inr (Sum.inl ⟨x, hW⟩)) = j := by
    intro j x
    rw [hFp_degL j x]
    by_cases hR : x ∈ R1
    · simp only [dif_pos hR]
      have hnotW : x ∉ W1 := fun hW => by
        have := (Finset.mem_filter.mp hR).2.2; have := (Finset.mem_filter.mp hW).2.2; omega
      constructor
      · intro h; split_ifs at h <;> omega
      · rintro ⟨hW, _⟩; exact False.elim (hnotW hW)
    · by_cases hW : x ∈ W1
      · simp only [dif_neg hR, dif_pos hW]
        constructor
        · intro h; split_ifs at h with hc; exact ⟨hW, hc⟩; omega
        · rintro ⟨_, hc⟩; rw [if_pos hc]
      · simp only [dif_neg hR, dif_neg hW]
        exact ⟨fun h => False.elim (by omega), fun ⟨h, _⟩ => False.elim (hW h)⟩
  have hmF_inv : ∀ x ∈ W1, mF x ∈ W1 ∧ mF x ≠ x ∧ mF (mF x) = x := by
    intro x hxW
    let j := colStar (Sum.inr (Sum.inl ⟨x, hxW⟩))
    have h1 : G.subDegL (Fp j) x = 1 := (hFp_deg1_iff j x).mpr ⟨hxW, rfl⟩
    obtain ⟨hp1, hpne, hpinv⟩ := hpairF j x h1
    rcases (hFp_deg1_iff j (pairF j x)).mp hp1 with ⟨hpxW, hpxj⟩
    simp only [mF, dif_pos hxW, dif_pos hpxW]
    refine ⟨hpxW, hpne, ?_⟩
    change mF (pairF j x) = x
    simp only [mF, dif_pos hpxW]
    rw [hpxj]; exact hpinv
  obtain ⟨β, hβH, hβF⟩ := exists_two_coloring_two_matchings pairH mF (SH.card + W1.card) SH W1 le_rfl
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hpairH x (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2, h3⟩)
    hmF_inv
  obtain ⟨cH, hcH_prop, hcH_miss⟩ := hcolH β (fun x hx => hβH x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  have hβF' : ∀ (j : Fin (r - 1)) (x : X), G.subDegL (Fp j) x = 1 → β (pairF j x) ≠ β x := by
    intro j x hx1
    rcases (hFp_deg1_iff j x).mp hx1 with ⟨hW, hj⟩
    have := hβF x hW
    simp only [mF, dif_pos hW, hj] at this; exact this
  choose cF hcF_prop hcF_miss using fun j => hcolF j β (hβF' j)
  -- Build proper (2r + 1)-coloring φ : E → Fin (2 * r + 1) using 0 for M, {1, 2} for H₁, {3 + 2j, 4 + 2j} for Fp j!
  let colH : Bool → Fin (2 * r + 1) := fun b =>
    ⟨if b then 2 else 1, by split <;> omega⟩
  let colF : Fin (r - 1) → Bool → Fin (2 * r + 1) := fun j b =>
    ⟨3 + 2 * j.1 + if b then 1 else 0, by have := j.2; split <;> omega⟩
  have H_inj : Function.Injective colH := by
    intro b c h
    have hv := congrArg Fin.val h
    cases b <;> cases c <;> simp [colH] at hv ⊢
  have F_inj {i j : Fin (r-1)} {b c : Bool} (h : colF i b = colF j c) :
      i = j ∧ b = c := by
    have hv := congrArg Fin.val h
    cases b <;> cases c <;> simp [colF, Fin.ext_iff] at hv ⊢ <;> omega
  let φ : E → Fin (2 * r + 1) := fun e =>
    if e ∈ M then ⟨0, by omega⟩
    else if e ∈ H₁ then colH (cH e)
    else if h : e ∈ G1E then colF (colStar (Sum.inl (⟨e, h⟩, false))) (cF (colStar (Sum.inl (⟨e, h⟩, false))) e)
    else ⟨0, by omega⟩
  have hpartE : ∀ e : E, e ∈ M ∨ e ∈ H₁ ∨ e ∈ G1E := fun e => by
    by_cases h1 : e ∈ M; · exact Or.inl h1
    · by_cases h2 : e ∈ H₁; · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩))
  have hφ_prop : G.IsProperColoring φ := by
    rw [isProperColoring_iff]; intro e₁ e₂ hne hor
    by_cases h1M : e₁ ∈ M <;> by_cases h2M : e₂ ∈ M
    · exfalso; rcases hor with hL | hR
      · exact (hM_match e₁ h1M e₂ h2M hne).1 hL
      · exact (hM_match e₁ h1M e₂ h2M hne).2 hR
    · simp only [φ, if_pos h1M, if_neg h2M]
      by_cases h2H : e₂ ∈ H₁
      · rw [if_pos h2H]; intro hEq; have hv := congrArg Fin.val hEq; dsimp [colH] at hv; split_ifs at hv <;> omega
      · have h2G : e₂ ∈ G1E := by rcases hpartE e₂ with h | h | h <;> tauto
        rw [if_neg h2H, dif_pos h2G]; intro hEq; have hv := congrArg Fin.val hEq; dsimp [colF] at hv; omega
    · simp only [φ, if_neg h1M, if_pos h2M]
      by_cases h1H : e₁ ∈ H₁
      · rw [if_pos h1H]; intro hEq; have hv := congrArg Fin.val hEq; dsimp [colH] at hv; split_ifs at hv <;> omega
      · have h1G : e₁ ∈ G1E := by rcases hpartE e₁ with h | h | h <;> tauto
        rw [if_neg h1H, dif_pos h1G]; intro hEq; have hv := congrArg Fin.val hEq; dsimp [colF] at hv; omega
    · by_cases h1H : e₁ ∈ H₁ <;> by_cases h2H : e₂ ∈ H₁
      · simp only [φ, if_neg h1M, if_neg h2M, if_pos h1H, if_pos h2H]
        exact fun heq => hcH_prop e₁ h1H e₂ h2H hne hor (H_inj heq)
      · have h2G : e₂ ∈ G1E := by rcases hpartE e₂ with h | h | h <;> tauto
        simp only [φ, if_neg h1M, if_neg h2M, if_pos h1H, if_neg h2H, dif_pos h2G]
        intro hEq; have hv := congrArg Fin.val hEq; dsimp [colH, colF] at hv; split_ifs at hv <;> omega
      · have h1G : e₁ ∈ G1E := by rcases hpartE e₁ with h | h | h <;> tauto
        simp only [φ, if_neg h1M, if_neg h2M, if_neg h1H, if_pos h2H, dif_pos h1G]
        intro hEq; have hv := congrArg Fin.val hEq; dsimp [colH, colF] at hv; split_ifs at hv <;> omega
      · have h1G : e₁ ∈ G1E := by rcases hpartE e₁ with h | h | h <;> tauto
        have h2G : e₂ ∈ G1E := by rcases hpartE e₂ with h | h | h <;> tauto
        simp only [φ, if_neg h1M, if_neg h2M, if_neg h1H, if_neg h2H, dif_pos h1G, dif_pos h2G]
        intro hEq
        let j₁ := colStar (Sum.inl (⟨e₁, h1G⟩, false))
        let j₂ := colStar (Sum.inl (⟨e₂, h2G⟩, false))
        have hjEq : j₁ = j₂ := (F_inj hEq).1
        have hcEq : cF j₁ e₁ = cF j₁ e₂ := (F_inj hEq).2.trans (by rw [hjEq])
        have h1Fp : e₁ ∈ Fp j₁ := Finset.mem_filter.mpr ⟨h1G, h1G, rfl⟩
        have h2Fp : e₂ ∈ Fp j₁ := Finset.mem_filter.mpr ⟨h2G, h2G, hjEq.symm⟩
        exact hcF_prop j₁ e₁ h1Fp e₂ h2Fp hne hor hcEq
  -- Count palettes of φ: at most 1 + 2 + (r - 1) + 2*(r - 1) = 3 * r!
  let Allowed : Finset (Finset (Fin (2 * r + 1))) :=
    {Finset.univ} ∪
    {Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}} ∪
    ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colF j false, colF j true})) ∪
    ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH false, colF j false})) ∪
    ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH true, colF j true}))
  have hAllowed_card : Allowed.card ≤ 3 * r := by
    have h1 := Finset.card_union_le
      ({Finset.univ} ∪ {Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}} ∪
        ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colF j false, colF j true})) ∪
        ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH false, colF j false})))
      ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH true, colF j true}))
    have h2 := Finset.card_union_le
      ({Finset.univ} ∪ {Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}} ∪
        ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colF j false, colF j true})))
      ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH false, colF j false}))
    have h3 := Finset.card_union_le
      ({Finset.univ} ∪ {Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}})
      ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colF j false, colF j true}))
    have h4 := Finset.card_union_le ({Finset.univ} : Finset (Finset (Fin (2 * r + 1))))
      {Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}}
    have hi1 : ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colF j false, colF j true})).card ≤ r - 1 :=
      le_trans Finset.card_image_le (by simp)
    have hi2 : ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH false, colF j false})).card ≤ r - 1 :=
      le_trans Finset.card_image_le (by simp)
    have hi3 : ((Finset.univ : Finset (Fin (r - 1))).image (fun j => Finset.univ \ {colH true, colF j true})).card ≤ r - 1 :=
      le_trans Finset.card_image_le (by simp)
    have hp2 : ({Finset.univ \ {⟨0, by omega⟩, colH false}, Finset.univ \ {⟨0, by omega⟩, colH true}} :
        Finset (Finset (Fin (2 * r + 1)))).card ≤ 2 := Finset.card_le_two
    have hs1 : ({Finset.univ} : Finset (Finset (Fin (2 * r + 1)))).card = 1 := Finset.card_singleton _
    unfold Allowed; omega
  have hsub_A : G.palettes φ ⊆ Allowed := by
    intro S hS; rw [palettes_eq_union] at hS
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with hL | hR
    · obtain ⟨x, rfl⟩ := hL
      have hcardX : (G.paletteL φ x).card = 2 * r - 1 :=
        (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
      have hmiss_eq : ∀ c₁ c₂ : Fin (2 * r + 1), c₁ ≠ c₂ →
          c₁ ∉ G.paletteL φ x → c₂ ∉ G.paletteL φ x → G.paletteL φ x = Finset.univ \ {c₁, c₂} := by
        intro c₁ c₂ hne h1 h2
        refine Finset.eq_of_subset_of_card_le (fun c hc => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h1 (h ▸ hc), fun h => h2 (h ▸ hc)⟩⟩) ?_
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hne, hcardX]; omega
      have hmiss_H : G.subDegL H₁ x = 1 → colH (β x) ∉ G.paletteL φ x := fun h1 hmem => by
        simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
        have heL := (Finset.mem_filter.mp he).2
        by_cases heM : e ∈ M
        · simp only [φ, if_pos heM] at hcol; have hv := congrArg Fin.val hcol; dsimp [colH] at hv; split_ifs at hv <;> omega
        · by_cases heH : e ∈ H₁
          · simp only [φ, if_neg heM, if_pos heH] at hcol
            have hnot := hcH_miss x h1 e heH heL
            have hcEq := H_inj hcol
            rw [hcEq] at hnot; cases β x <;> simp at hnot
          · have heG : e ∈ G1E := by rcases hpartE e with h | h | h <;> tauto
            simp only [φ, if_neg heM, if_neg heH, dif_pos heG] at hcol
            have hv := congrArg Fin.val hcol; dsimp [colH, colF] at hv; split_ifs at hv <;> omega
      have hmiss_F1 : ∀ j, G.subDegL (Fp j) x = 1 → colF j (β x) ∉ G.paletteL φ x := fun j h1 hmem => by
        simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
        have heL := (Finset.mem_filter.mp he).2
        by_cases heM : e ∈ M
        · simp only [φ, if_pos heM] at hcol; have hv := congrArg Fin.val hcol; dsimp [colF] at hv; omega
        · by_cases heH : e ∈ H₁
          · simp only [φ, if_neg heM, if_pos heH] at hcol; have hv := congrArg Fin.val hcol
            dsimp [colH, colF] at hv; split_ifs at hv <;> omega
          · have heG : e ∈ G1E := by rcases hpartE e with h | h | h <;> tauto
            simp only [φ, if_neg heM, if_neg heH, dif_pos heG] at hcol
            have hv := congrArg Fin.val hcol; dsimp [colF] at hv
            have hjEq : colStar (Sum.inl (⟨e, heG⟩, false)) = j := Fin.ext (by split_ifs at hv <;> omega)
            have heFp : e ∈ Fp j := Finset.mem_filter.mpr ⟨heG, heG, hjEq⟩
            have hnot := hcF_miss j x h1 e heFp heL
            have hcEq : cF j e = β x := by
              rw [hjEq] at hcol
              exact (F_inj hcol).2
            rw [hcEq] at hnot; cases β x <;> simp at hnot
      have hmiss_F0 : ∀ j, G.subDegL (Fp j) x = 0 →
          colF j false ∉ G.paletteL φ x ∧ colF j true ∉ G.paletteL φ x := fun j h0 => by
        constructor <;> intro hmem <;>
        · simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
          have heL := (Finset.mem_filter.mp he).2
          by_cases heM : e ∈ M
          · simp only [φ, if_pos heM] at hcol; have hv := congrArg Fin.val hcol; dsimp [colF] at hv; omega
          · by_cases heH : e ∈ H₁
            · simp only [φ, if_neg heM, if_pos heH] at hcol; have hv := congrArg Fin.val hcol
              dsimp [colH, colF] at hv; split_ifs at hv <;> omega
            · have heG : e ∈ G1E := by rcases hpartE e with h | h | h <;> tauto
              simp only [φ, if_neg heM, if_neg heH, dif_pos heG] at hcol
              have hv := congrArg Fin.val hcol; dsimp [colF] at hv
              have hjEq : colStar (Sum.inl (⟨e, heG⟩, false)) = j := Fin.ext (by split_ifs at hv <;> omega)
              have hpos : 0 < G.subDegL (Fp j) x :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heG, heG, hjEq⟩, heL⟩⟩
              omega
      by_cases hcov : G.CoversLeft M x
      · rcases hH1_VM x hcov with hd1 | hd2
        · have hW : x ∈ W1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hd1⟩
          let j := colStar (Sum.inr (Sum.inl ⟨x, hW⟩))
          have h1F : G.subDegL (Fp j) x = 1 := (hFp_deg1_iff j x).mpr ⟨hW, rfl⟩
          have hne : colH (β x) ≠ colF j (β x) := fun h => by
            have hv := congrArg Fin.val h; dsimp [colH, colF] at hv; split_ifs at hv <;> omega
          rw [hmiss_eq _ _ hne (hmiss_H hd1) (hmiss_F1 j h1F)]
          cases β x
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · have hR : x ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, hd2⟩
          let j := colStar (Sum.inr (Sum.inr (⟨x, hR⟩, false)))
          have h0F : G.subDegL (Fp j) x = 0 := by rw [hFp_degL j x, dif_pos hR, if_pos rfl]
          have hne : colF j false ≠ colF j true := fun h => by
            have hv := congrArg Fin.val h; dsimp [colF] at hv; omega
          rw [hmiss_eq _ _ hne (hmiss_F0 j h0F).1 (hmiss_F0 j h0F).2]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      · have h0not : (⟨0, by omega⟩ : Fin (2 * r + 1)) ∉ G.paletteL φ x := fun hmem => by
          simp only [BipMultigraph.paletteL, Finset.mem_image] at hmem; rcases hmem with ⟨e, he, hcol⟩
          have heL := (Finset.mem_filter.mp he).2
          by_cases heM : e ∈ M
          · exact hcov ⟨e, heM, heL⟩
          · by_cases heH : e ∈ H₁
            · simp only [φ, if_neg heM, if_pos heH] at hcol; have hv := congrArg Fin.val hcol; dsimp [colH] at hv; split_ifs at hv <;> omega
            · have heG : e ∈ G1E := by rcases hpartE e with h | h | h <;> tauto
              simp only [φ, if_neg heM, if_neg heH, dif_pos heG] at hcol; have hv := congrArg Fin.val hcol; dsimp [colF] at hv; omega
        have hne : (⟨0, by omega⟩ : Fin (2 * r + 1)) ≠ colH (β x) := fun h => by
          have hv := congrArg Fin.val h; dsimp [colH] at hv; split_ifs at hv <;> omega
        rw [hmiss_eq _ _ hne h0not (hmiss_H (hH1_U x hcov))]
        cases β x <;> simp [Allowed]
    · obtain ⟨y, rfl⟩ := hR
      have hcardY : (G.paletteR φ y).card = 2 * r + 1 :=
        (card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y)
      have hEq : G.paletteR φ y = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcardY)
      rw [hEq]; simp [Allowed]
  calc G.paletteIndex ≤ (G.palettes φ).card := paletteIndex_le G hφ_prop
    _ ≤ Allowed.card := Finset.card_le_card hsub_A
    _ ≤ 3 * r := hAllowed_card

end PaletteIndexBiregular
