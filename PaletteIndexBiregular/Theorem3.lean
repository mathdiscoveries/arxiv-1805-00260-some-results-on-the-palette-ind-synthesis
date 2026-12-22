/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.LayerBound
public import PaletteIndexBiregular.Unrestricted
public import PaletteIndexBiregular.Example32
public import PaletteIndexBiregular.Dichotomy

@[expose] public section

namespace PaletteIndexBiregular

open Classical

private lemma table_filter {α : Type*} {p : α → Prop} {d : DecidablePred p}
    {s : Finset α} {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter _ _ _ _ _

/-- **Theorem 3(3c):** Explicit `32`-vertex connected simple `(7, 9)`-biregular graph attaining
`6` palettes with `13` colors (`š(G) = 6 < 7`). -/
theorem exists_g32_seven_nine_six_palettes :
    ∃ G : BipMultigraph (Fin 18) (Fin 14) (Fin 126),
      G.IsSimple ∧ G.IsBiregular 7 9 ∧ G.toMultigraph.IsConnected ∧
      (∃ φ : Fin 126 → Fin 13, G.IsProperColoring φ ∧ (G.palettes φ).card = 6) ∧
      G.paletteIndex = 6 := by
  have hbireg : g32.IsBiregular 7 9 := by
    refine ⟨⟨0⟩, ⟨0⟩, fun x => ?_, fun y => ?_⟩
    · refine Eq.trans ?_ (g32_degL x)
      unfold BipMultigraph.degL BipMultigraph.subDegL
      apply congrArg Finset.card
      exact Finset.filter_congr_decidable Finset.univ (fun e : Fin 126 => (g32Data e).1 = x) _
    · refine Eq.trans ?_ (g32_degR y)
      unfold BipMultigraph.degR BipMultigraph.subDegR
      apply congrArg Finset.card
      exact Finset.filter_congr_decidable Finset.univ (fun e : Fin 126 => (g32Data e).2.1 = y) _
  have hsimp : g32.IsSimple := by
    intro x y; unfold BipMultigraph.mult
    rw [Finset.card_le_one]; intro e₁ he₁ e₂ he₂
    simp only [table_filter] at he₁ he₂
    obtain ⟨_,hL1,hR1⟩ := he₁
    obtain ⟨_,hL2,hR2⟩ := he₂
    have hinj : Set.InjOn (fun e : Fin 126 => (g32Data e).2.1)
        (Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)) :=
      Finset.injOn_of_card_image_eq (by rw [g32_simple_L x, g32_degL x])
    exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL2⟩) (hR1.trans hR2.symm)
  have hprop : g32.IsProperColoring g32Col := by
    rw [isProperColoring_iff]; intro e₁ e₂ hne hor hcol
    rcases hor with hL | hR
    · have hinj : Set.InjOn (fun e : Fin 126 => (g32Data e).2.2) (Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = g32.left e₁)) :=
        Finset.injOn_of_card_image_eq (by rw [g32_col_L, g32_degL])
      exact hne (hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL.symm⟩) hcol)
    · have hinj : Set.InjOn (fun e : Fin 126 => (g32Data e).2.2) (Finset.univ.filter (fun e : Fin 126 => (g32Data e).2.1 = g32.right e₁)) :=
        Finset.injOn_of_card_image_eq (by rw [g32_col_R, g32_degR])
      exact hne (hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.symm⟩) hcol)
  have hpal6 : (g32.palettes g32Col).card = 6 := by
    rw [palettes_eq_union]
    refine Eq.trans ?_ g32_palettes_card
    apply congrArg Finset.card
    ext S
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
      · left; refine ⟨x,?_⟩; ext; simp only [BipMultigraph.paletteL,Finset.mem_image,table_filter] <;> rfl
      · right; refine ⟨y,?_⟩; ext; simp only [BipMultigraph.paletteR,Finset.mem_image,table_filter] <;> rfl
    · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
      · left; refine ⟨x,?_⟩; ext; simp only [BipMultigraph.paletteL,Finset.mem_image,table_filter] <;> rfl
      · right; refine ⟨y,?_⟩; ext; simp only [BipMultigraph.paletteR,Finset.mem_image,table_filter] <;> rfl
  have hpi6 : g32.paletteIndex = 6 :=
    le_antisymm (hpal6 ▸ paletteIndex_le g32 hprop)
      (paletteIndex_ge_six_of_57_or_79 7 (Or.inr rfl) g32 hbireg)
  exact ⟨g32, hsimp, hbireg, g32_connected, ⟨g32Col, hprop, hpal6⟩, hpi6⟩

/-- Splitting a spanning `2h`-regular subgraph of `G⁺` (`h ≥ 1`) into a spanning `2`-regular
subgraph (`2`-factor) via Petersen's `2`-factor decomposition. -/
theorem hasSpanningRegularPlus_two_of_even {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) {h : ℕ} (hh : 1 ≤ h)
    (hreg : G.HasSpanningRegularPlus (2 * h)) :
    G.HasSpanningRegularPlus 2 := by
  rcases hreg with ⟨F, L, hRY, hLX⟩
  let E' := { e : E // e ∈ F } ⊕ { x : X // x ∈ L }
  let H : LoopedMultigraph (X ⊕ Y) E' := {
    end1 := fun a => match a with
      | Sum.inl e => Sum.inl (G.left e.1)
      | Sum.inr x => Sum.inl x.1
    end2 := fun a => match a with
      | Sum.inl e => Sum.inr (G.right e.1)
      | Sum.inr x => Sum.inl x.1
  }
  have hdegR : ∀ (S : Finset E') (y : Y),
      H.subDeg S (Sum.inr y) =
        G.subDegR (F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)) y := by
    intro S y
    unfold LoopedMultigraph.subDeg BipMultigraph.subDegR
    have h1 : (S.filter (fun a => H.end1 a = Sum.inr y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; cases a <;> simp [H]
    have h2 : (S.filter (fun a => H.end2 a = Sum.inr y)).card =
        ((F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)).filter
          (fun e => G.right e = y)).card := by
      symm
      refine Finset.card_bij
        (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩)
        ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heFS, hry⟩
        rcases Finset.mem_filter.mp heFS with ⟨heF, ⟨_, hinS⟩⟩
        exact Finset.mem_filter.mpr ⟨hinS, by simp [H, hry]⟩
      · intro e₁ _ e₂ _ hEq
        have := Sum.inl.inj hEq
        exact congrArg Subtype.val this
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haS, ha2⟩
        cases a with
        | inl e =>
          simp only [H, Sum.inr.injEq] at ha2
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨e.2, ⟨e.2, haS⟩⟩, ha2⟩, rfl⟩
        | inr x => simp [H] at ha2
    calc _ = (S.filter (fun a => H.end1 a = Sum.inr y)).card +
             (S.filter (fun a => H.end2 a = Sum.inr y)).card := by
          congr 1 <;> (apply congrArg Finset.card; exact Finset.filter_congr_decidable _ _ _)
      _ = ((F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)).filter
            (fun e => G.right e = y)).card := by
          rw [h1, zero_add, h2]
      _ = _ := by
          apply congrArg Finset.card; exact Finset.filter_congr_decidable _ _ _
  have hdegL : ∀ (S : Finset E') (x : X),
      H.subDeg S (Sum.inl x) =
        G.subDegL (F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)) x +
        (if x ∈ L.filter (fun x' => ∃ hx : x' ∈ L, Sum.inr ⟨x', hx⟩ ∈ S) then 2 else 0) := by
    intro S x
    unfold LoopedMultigraph.subDeg BipMultigraph.subDegL
    let LS := L.filter (fun x' => ∃ hx : x' ∈ L, Sum.inr ⟨x', hx⟩ ∈ S)
    have h2 : (S.filter (fun a => H.end2 a = Sum.inl x)).card = if x ∈ LS then 1 else 0 := by
      by_cases hx : x ∈ LS
      · simp only [hx, ↓reduceIte]
        rcases Finset.mem_filter.mp hx with ⟨hxL, ⟨_, hinS⟩⟩
        have hEq : S.filter (fun a => H.end2 a = Sum.inl x) = {Sum.inr ⟨x, hxL⟩} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, ha2⟩
            cases a with
            | inl e => simp [H] at ha2
            | inr x' =>
              simp only [H, Sum.inl.injEq] at ha2
              exact congrArg Sum.inr (Subtype.ext ha2)
          · rintro rfl; exact ⟨hinS, rfl⟩
        rw [hEq, Finset.card_singleton]
      · simp only [hx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a haS ha2
        cases a with
        | inl e => simp [H] at ha2
        | inr x' =>
          simp only [H, Sum.inl.injEq] at ha2
          subst ha2
          exact hx (Finset.mem_filter.mpr ⟨x'.2, ⟨x'.2, haS⟩⟩)
    have h1_split : (S.filter (fun a => H.end1 a = Sum.inl x)).card =
        (S.filter (fun a => H.end1 a = Sum.inl x ∧ a.isLeft = true)).card +
        (S.filter (fun a => H.end1 a = Sum.inl x ∧ a.isLeft = false)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
        cases a <;> simp
      · rw [Finset.disjoint_left]; intro a ha1 ha2
        have h1 := (Finset.mem_filter.mp ha1).2.2
        have h2' := (Finset.mem_filter.mp ha2).2.2
        rw [h1] at h2'; exact Bool.noConfusion h2'
    have h1_right : S.filter (fun a => H.end1 a = Sum.inl x ∧ a.isLeft = false) =
        S.filter (fun a => H.end2 a = Sum.inl x) := by
      ext a; simp only [Finset.mem_filter]; cases a <;> simp [H]
    have h1_left : (S.filter (fun a => H.end1 a = Sum.inl x ∧ a.isLeft = true)).card =
        ((F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)).filter
          (fun e => G.left e = x)).card := by
      symm
      refine Finset.card_bij
        (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1⟩)
        ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heFS, hlx⟩
        rcases Finset.mem_filter.mp heFS with ⟨heF, ⟨_, hinS⟩⟩
        exact Finset.mem_filter.mpr ⟨hinS, by simp [H, hlx]⟩
      · intro e₁ _ e₂ _ hEq
        exact congrArg Subtype.val (Sum.inl.inj hEq)
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haS, ha1, haleft⟩
        cases a with
        | inl e =>
          simp only [H, Sum.inl.injEq] at ha1
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨e.2, ⟨e.2, haS⟩⟩, ha1⟩, rfl⟩
        | inr x' => simp at haleft
    calc _ = (S.filter (fun a => H.end1 a = Sum.inl x)).card +
             (S.filter (fun a => H.end2 a = Sum.inl x)).card := by
          congr 1 <;> (apply congrArg Finset.card; exact Finset.filter_congr_decidable _ _ _)
      _ = ((F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S)).filter
            (fun e => G.left e = x)).card + (if x ∈ LS then 2 else 0) := by
          rw [h1_split, h1_left, h1_right, h2]
          split_ifs <;> omega
      _ = _ := by
          congr 1
  have hHreg : ∀ v : X ⊕ Y, H.subDeg Finset.univ v = 2 * h := by
    rintro (x | y)
    · rw [hdegL Finset.univ x]
      have hFu : F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ (Finset.univ : Finset E')) = F := by
        ext e; simp
      have hLu : L.filter (fun x' => ∃ hx : x' ∈ L, Sum.inr ⟨x', hx⟩ ∈ (Finset.univ : Finset E')) = L := by
        ext x'; simp
      rw [hFu, hLu]; exact hLX x
    · rw [hdegR Finset.univ y]
      have hFu : F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ (Finset.univ : Finset E')) = F := by
        ext e; simp
      rw [hFu]; exact hRY y
  obtain ⟨col, hcol⟩ := petersen_two_factor_decomp H h hHreg
  let j0 : Fin h := ⟨0, hh⟩
  let S0 : Finset E' := Finset.univ.filter (fun a => col a = j0)
  refine ⟨F.filter (fun e => ∃ he : e ∈ F, Sum.inl ⟨e, he⟩ ∈ S0),
    L.filter (fun x' => ∃ hx : x' ∈ L, Sum.inr ⟨x', hx⟩ ∈ S0), ?_, ?_⟩
  · intro y; rw [← hdegR S0 y]; exact hcol j0 (Sum.inr y)
  · intro x; rw [← hdegL S0 x]; exact hcol j0 (Sum.inl x)

/-- For `r ≥ 1`, `maxEvenHalfFactor G r = 0` holds iff `G` has no pairwise vertex-disjoint cycle
cover of `Y`. -/
theorem maxEvenHalfFactor_eq_zero_iff {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) {r : ℕ} (hr : 1 ≤ r) :
    G.maxEvenHalfFactor r = 0 ↔ ¬ G.HasDisjointCycleCoverOfY := by
  have hcov_iff : G.HasDisjointCycleCoverOfY ↔ G.HasSpanningRegularPlus 2 :=
    (hasSpanningEvenCover_iff_hasDisjointCycleCoverOfY G).symm.trans
      (hasSpanningEvenCover_iff_hasSpanningRegularPlus_two G)
  rw [hcov_iff]
  constructor
  · intro h0 h2
    have hmem : 1 ∈ (Finset.range (r + 1)).filter (fun h => G.HasSpanningRegularPlus (2 * h)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h2⟩
    have hle : 1 ≤ G.maxEvenHalfFactor r :=
      Finset.le_sup (f := id) hmem
    omega
  · intro hno
    apply Nat.eq_zero_of_le_zero
    unfold BipMultigraph.maxEvenHalfFactor
    apply Finset.sup_le
    intro h hh
    have hreg := (Finset.mem_filter.mp hh).2
    by_cases hz : h = 0
    · simp [hz]
    · exact False.elim (hno (hasSpanningRegularPlus_two_of_even G (by omega) hreg))

/-- **C8 (Theorem 3(3)):** Combined statement matching `Challenge.lean`. -/
theorem theorem_3_factor_lower_bound_and_r4_separation_aux :
    (∀ (r : ℕ), 2 ≤ r →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular (2 * r - 1) (2 * r + 1) →
        let h := G.maxEvenHalfFactor r
        h ≤ r - 1 ∧
        (h = 0 ↔ ¬ G.HasDisjointCycleCoverOfY) ∧
        ∀ φ : E → Fin (2 * r + 1), G.IsProperColoring φ →
          2 * r + 2 - h ≤ (G.palettes φ).card ∧
          r + 3 ≤ (G.palettes φ).card ∧
          ((G.palettes φ).card = 2 * r + 2 - h →
            (2 * r - 1) ∣ Fintype.card Y ∧
            ∃ σ : Equiv.Perm (Fin (2 * r + 1)),
              (∀ i j : Fin (2 * r + 1), i ≠ j →
                G.missingPairCount φ (σ i) (σ j) =
                  if @isK2Edge r h i j then 2 * (Fintype.card Y / (2 * r - 1))
                  else if @isOddCycleEdge r h i j then Fintype.card Y / (2 * r - 1)
                  else 0) ∧
              (h = 0 →
                G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod (2 * r + 1)))))) ∧
    (∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
      (G : BipMultigraph X Y E),
      (G.IsBiregular 3 5 → 5 ≤ G.paletteIndex) ∧
      (G.IsBiregular 5 7 → 6 ≤ G.paletteIndex) ∧
      (G.IsBiregular 7 9 → 6 ≤ G.paletteIndex)) ∧
    (∃ G : BipMultigraph (Fin 18) (Fin 14) (Fin 126),
      G.IsSimple ∧ G.IsBiregular 7 9 ∧ G.toMultigraph.IsConnected ∧
      (∃ φ : Fin 126 → Fin 13, G.IsProperColoring φ ∧ (G.palettes φ).card = 6) ∧
      G.paletteIndex = 6) :=
  ⟨fun r hr _ _ _ _ _ _ G hG =>
    let ⟨h1, h2⟩ := theorem_3_factor_lower_bound r hr G hG
    ⟨h1, maxEvenHalfFactor_eq_zero_iff G (by omega), h2⟩,
   fun G => ⟨paletteIndex_ge_five_of_35 G,
     paletteIndex_ge_six_of_57_or_79 5 (Or.inl rfl) G,
     paletteIndex_ge_six_of_57_or_79 7 (Or.inr rfl) G⟩,
   exists_g32_seven_nine_six_palettes⟩

end PaletteIndexBiregular
