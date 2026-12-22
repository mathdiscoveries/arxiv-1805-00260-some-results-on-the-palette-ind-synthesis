/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.DeficitEngine
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Palette index for integral degree ratios -/
@[expose] public section
namespace PaletteIndexBiregular
open Classical
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

set_option maxHeartbeats 1600000 in
/-- At ratio k the minimum is k + 1 exactly for graphs admitting a
regular k-partition. Otherwise at least k + 3 palettes are needed. -/
theorem theorem_4_integral_ratio (a k : ℕ) (ha : 1 ≤ a) (hk : 2 ≤ k)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular a (k * a)) :
    G.paletteIndex ≠ k + 2 ∧
    (G.paletteIndex = k + 1 ↔ G.HasRegularKPartition a k) ∧
    (¬ G.HasRegularKPartition a k → k + 3 ≤ G.paletteIndex) := by
  have hab : a < k * a := by nlinarith
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  -- Helper: any proper coloring has pX ≥ k and pY ≥ 1; analyze pX + pY ≤ k + 2.
  have hlower : ∀ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ →
      k + 1 ≤ (G.palettes φ).card ∧
      ((G.palettes φ).card = k + 1 → G.HasRegularKPartition a k) ∧
      (G.palettes φ).card ≠ k + 2 := by
    intro n φ hφ
    let colorEq : DecidableEq (Fin n) := fun a b => propDecidable (a = b)
    let PX := Finset.univ.image (G.paletteL φ)
    let PY := Finset.univ.image (G.paletteR φ)
    have hcard_sum : (G.palettes φ).card = PX.card + PY.card :=
      palettes_card_add_of_biregular G hG hab hφ
    have hPY_pos : 1 ≤ PY.card := by
      obtain ⟨y₀⟩ := hG.2.1
      exact Finset.card_pos.mpr ⟨G.paletteR φ y₀, Finset.mem_image_of_mem _ (Finset.mem_univ y₀)⟩
    have ⟨hble, hdef⟩ := sum_deficit_identity G ha hG hφ
    change k * a ≤ a * PX.card at hble
    change a * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + k * a * Fintype.card Y =
      a * PX.card * Fintype.card Y at hdef
    have hPX_ge : k ≤ PX.card := by
      have : k * a ≤ a * PX.card := hble
      nlinarith
    have hge_k1 : k + 1 ≤ (G.palettes φ).card := by omega
    refine ⟨hge_k1, ?_, ?_⟩
    · -- pX + pY = k + 1 => pX = k, pY = 1, all k classes are full.
      intro hEq
      have hPXk : PX.card = k := by omega
      have hdef0 : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 := by
        rw [hPXk] at hdef
        have : a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 := by nlinarith
        exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
      have hall_full : ∀ P ∈ PX, palMultL G φ P = Fintype.card Y := by
        intro P hP
        have h0 : Fintype.card Y - palMultL G φ P = 0 :=
          (Finset.sum_eq_zero_iff.mp hdef0) P hP
        have hle := palMultL_le_card_Y G ha hG hφ hP
        omega
      let ePX : Fin k ≃ { P : Finset (Fin n) // P ∈ PX } :=
        (Fintype.equivFinOfCardEq (by simp [hPXk])).symm
      refine ⟨fun i => Finset.univ.filter (fun x : X => G.paletteL φ x = (ePX i).1), ?_, ?_, ?_⟩
      · intro i j hij
        rw [Finset.disjoint_left]; intro x hx1 hx2
        apply hij
        exact ePX.injective (Subtype.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
      · intro x
        let Pmem : { P : Finset (Fin n) // P ∈ PX } :=
          ⟨G.paletteL φ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        refine ⟨ePX.symm Pmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp [Pmem]
      · intro i
        exact (full_class_properties G ha hG hφ (ePX i).2 (hall_full _ (ePX i).2)).2.2
    · -- pX + pY ≠ k + 2.
      intro hEq
      by_cases hPXk : PX.card = k
      · -- (pX, pY) = (k, 2): all k classes full, so every color appears in all of Y -> pY = 1, contradiction.
        have hPY2 : PY.card = 2 := by omega
        have hdef0 : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 := by
          rw [hPXk] at hdef
          have : a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 := by nlinarith
          exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
        have hall_full : ∀ P ∈ PX, palMultL G φ P = Fintype.card Y := fun P hP => by
          have h0 := (Finset.sum_eq_zero_iff.mp hdef0) P hP
          have hle := palMultL_le_card_Y G ha hG hφ hP; omega
        -- Every color appearing on ANY edge appears in some X-palette P ∈ PX, hence in EVERY Y-palette.
        have hall_same : ∀ y₁ y₂ : Y, G.paletteR φ y₁ = G.paletteR φ y₂ := by
          intro y₁ y₂; ext c
          have hmem : ∀ y : Y, c ∈ G.paletteR φ y → ∃ P ∈ PX, c ∈ P := by
            intro y hcy
            rcases Finset.mem_image.mp hcy with ⟨e, _, rfl⟩
            exact ⟨G.paletteL φ (G.left e), Finset.mem_image_of_mem _ (Finset.mem_univ _),
              Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
          constructor
          · intro h1; rcases hmem y₁ h1 with ⟨P, hP, hcP⟩
            exact (full_class_properties G ha hG hφ hP (hall_full P hP)).2.1 c hcP y₂
          · intro h2; rcases hmem y₂ h2 with ⟨P, hP, hcP⟩
            exact (full_class_properties G ha hG hφ hP (hall_full P hP)).2.1 c hcP y₁
        have hPYle1 : PY.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro R₁ h1 R₂ h2
          rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y₂, _, rfl⟩
          exact hall_same y₁ y₂
        omega
      · -- (pX, pY) = (k + 1, 1): ∑ δ = n, every color has freq n, so deficient classes have ≥ 2
        -- elements sharing all colors -> exactly 2 deficient classes P₁, P₂ with P₁ = P₂.
        have hPXk1 : PX.card = k + 1 := by omega
        have hPY1 : PY.card = 1 := by omega
        have hdef_n : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = Fintype.card Y := by
          rw [hPXk1] at hdef
          have : a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = a * Fintype.card Y := by nlinarith
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) this
        -- Since PY.card = 1, every color appearing in any X-palette has total X-frequency = |Y|.
        have hfreq_n : ∀ P ∈ PX, ∀ c ∈ P,
            ∑ Q ∈ PX.filter (fun Q => c ∈ Q), palMultL G φ Q = Fintype.card Y := by
          intro P hP c hcP
          rw [← color_freq_eq_sum_palMultL G φ c, color_freq_left_eq_right G hφ c]
          rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hcP with ⟨e, _, rfl⟩
          have hcy0 : φ e ∈ G.paletteR φ (G.right e) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hallY : ∀ y : Y, φ e ∈ G.paletteR φ y := by
            intro y
            have hEqR : G.paletteR φ y = G.paletteR φ (G.right e) :=
              Finset.card_le_one.mp hPY1.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            rwa [hEqR]
          simp [hallY]
        let Def := PX.filter (fun P => palMultL G φ P < Fintype.card Y)
        have hDef_sum : ∑ P ∈ Def, (Fintype.card Y - palMultL G φ P) = Fintype.card Y := by
          refine Eq.trans ?_ hdef_n
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro P hP hnotDef
          have hge : Fintype.card Y ≤ palMultL G φ P := by
            by_contra hlt; push Not at hlt
            exact hnotDef (Finset.mem_filter.mpr ⟨hP, hlt⟩)
          omega
        -- Def is nonempty (since sum = |Y| > 0)
        have hDef_ne : Def.Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
          rw [hE, Finset.sum_empty] at hDef_sum; omega
        obtain ⟨P₁, hP₁Def⟩ := hDef_ne
        have hP₁PX : P₁ ∈ PX := (Finset.mem_filter.mp hP₁Def).1
        have hP₁card : P₁.card = a := by
          rcases Finset.mem_image.mp hP₁PX with ⟨x, _, rfl⟩
          exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
        obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
        -- Color c₀ must belong to some other Q ∈ PX (since palMultL P₁ < |Y| = ∑_{c₀ ∈ Q} palMultL Q)
        let Sc0 := PX.filter (fun Q => c₀ ∈ Q)
        have hP₁Sc0 : P₁ ∈ Sc0 := Finset.mem_filter.mpr ⟨hP₁PX, hc₀⟩
        have hSc0_gt1 : 1 < Sc0.card := by
          by_contra hle1
          have hEqS : Sc0 = {P₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hP₁Sc0, fun Q hQ =>
            Finset.card_le_one.mp (by omega) _ hQ _ hP₁Sc0⟩
          have hf := hfreq_n P₁ hP₁PX c₀ hc₀
          rw [show PX.filter (fun Q => c₀ ∈ Q) = {P₁} from hEqS, Finset.sum_singleton] at hf
          have := (Finset.mem_filter.mp hP₁Def).2; omega
        -- By Deficit Sharing, (Sc0.card - 1) * |Y| ≤ ∑_{Q ∈ Sc0} δ(Q) ≤ ∑_{Q ∈ PX} δ(Q) = |Y|, so Sc0.card = 2.
        have hds := deficit_sharing G ha hG hφ (S := Sc0) (c := c₀)
          (Finset.filter_subset _ _) (fun Q hQ => (Finset.mem_filter.mp hQ).2)
        have hle_tot : ∑ Q ∈ Sc0, (Fintype.card Y - palMultL G φ Q) ≤ Fintype.card Y := by
          exact le_trans (Finset.sum_le_sum_of_subset (show Sc0 ⊆ PX from Finset.filter_subset _ _)) hdef_n.le
        have hSc0_eq2 : Sc0.card = 2 := by
          have : (Sc0.card - 1) * Fintype.card Y ≤ 1 * Fintype.card Y := by omega
          have := Nat.le_of_mul_le_mul_right this hYpos; omega
        obtain ⟨P₂, hP₂Sc0, hP₂ne⟩ := Finset.exists_mem_ne hSc0_gt1 P₁
        have hSc0_pair : Sc0 = {P₁, P₂} :=
          Finset.eq_of_subset_of_card_le (by
            intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exact hP₁Sc0
            · rw [Finset.mem_singleton.mp hQ']; exact hP₂Sc0)
            (by rw [Finset.card_pair hP₂ne.symm, hSc0_eq2]) |>.symm
        have hP₂PX : P₂ ∈ PX := (Finset.mem_filter.mp hP₂Sc0).1
        -- Since m(P₁) + m(P₂) = |Y|, δ(P₁) + δ(P₂) = |Y|, so Def = {P₁, P₂}.
        have hm12 : palMultL G φ P₁ + palMultL G φ P₂ = Fintype.card Y := by
          have hf := hfreq_n P₁ hP₁PX c₀ hc₀
          rw [show PX.filter (fun Q => c₀ ∈ Q) = {P₁, P₂} from hSc0_pair, Finset.sum_pair hP₂ne.symm] at hf
          exact hf
        have hP₂Def : P₂ ∈ Def := Finset.mem_filter.mpr ⟨hP₂PX, by have := palMultL_pos G φ hP₁PX; omega⟩
        have hDef_pair : Def = {P₁, P₂} := by
          ext Q; constructor
          · intro hQDef
            by_contra hnot
            have hsub3 : ({P₁, P₂, Q} : Finset (Finset (Fin n))) ⊆ Def := by
              intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
              rcases hR with rfl | rfl | rfl <;> assumption
            have hsum3 := Finset.sum_le_sum_of_subset (f := fun R => Fintype.card Y - palMultL G φ R) hsub3
            have hQ1 : Q ≠ P₁ := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
            have hQ2 : Q ≠ P₂ := fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
            have h12not : P₁ ∉ ({P₂, Q} : Finset (Finset (Fin n))) := by simp [hP₂ne.symm, hQ1.symm]
            rw [Finset.sum_insert h12not, Finset.sum_pair hQ2.symm, hDef_sum] at hsum3
            have hQlt := (Finset.mem_filter.mp hQDef).2
            have hle1 := palMultL_le_card_Y G ha hG hφ hP₁PX
            have hle2 := palMultL_le_card_Y G ha hG hφ hP₂PX
            omega
          · intro hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exact hP₁Def
            · rw [Finset.mem_singleton.mp hQ']; exact hP₂Def
        -- Now Every color c ∈ P₁ must also belong to P₂ (since no full class shares a color with P₁,
        -- and P₂ is the only other deficient class!), forcing P₁ = P₂.
        have hP₁subP₂ : P₁ ⊆ P₂ := by
          intro c hc
          have hf := hfreq_n P₁ hP₁PX c hc
          have hP₁lt := (Finset.mem_filter.mp hP₁Def).2
          have hexQ : ∃ Q ∈ PX.filter (fun Q => c ∈ Q), Q ≠ P₁ := by
            by_contra hno; push Not at hno
            have hEq1 : PX.filter (fun Q => c ∈ Q) = {P₁} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hP₁PX, hc⟩, hno⟩
            rw [hEq1, Finset.sum_singleton] at hf; omega
          rcases hexQ with ⟨Q, hQ, hQne⟩
          have hQPX : Q ∈ PX := (Finset.mem_filter.mp hQ).1
          have hcQ : c ∈ Q := (Finset.mem_filter.mp hQ).2
          have hQDef : Q ∈ Def := by
            refine Finset.mem_filter.mpr ⟨hQPX, ?_⟩
            by_contra hnot; push Not at hnot
            have hfull := le_antisymm (palMultL_le_card_Y G ha hG hφ hQPX) hnot
            exact Finset.disjoint_left.mp
              ((full_class_properties G ha hG hφ hQPX hfull).1 P₁ hP₁PX hQne.symm) hcQ hc
          rw [hDef_pair] at hQDef
          rcases Finset.mem_insert.mp hQDef with rfl | hQ'
          · exact False.elim (hQne rfl)
          · rwa [Finset.mem_singleton.mp hQ'] at hcQ
        have hP₂card : P₂.card = a := by
          rcases Finset.mem_image.mp hP₂PX with ⟨x, _, rfl⟩
          exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
        exact hP₂ne (Finset.eq_of_subset_of_card_le hP₁subP₂ (by omega)).symm
  -- Assemble all 3 claims of Theorem 4(1).
  obtain ⟨n₀, φ₀, hφ₀, hcard₀⟩ := exists_coloring_paletteIndex G
  obtain ⟨hge₀, himp₀, hne₀⟩ := hlower n₀ φ₀ hφ₀
  rw [hcard₀] at hge₀ himp₀ hne₀
  refine ⟨hne₀, ⟨himp₀, ?_⟩, fun hno => ?_⟩
  · -- Sufficiency: HasRegularKPartition a k → paletteIndex = k + 1
    rintro ⟨Xpart, hdisj, hcov, hreg⟩
    choose φp hφp_prop hφp_L hφp_R using fun i : Fin k => konig_regular_subpart G hG (hreg i)
    -- Unique part index idx x for each x : X
    choose idx hidx using hcov
    have hidx_unique : ∀ x i, x ∈ Xpart i → i = idx x := fun x i hi => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i (idx x) hne) hi (hidx x)
    let φ : E → Fin k × Fin a := fun e =>
      (idx (G.left e), φp (idx (G.left e)) ⟨e, hidx (G.left e)⟩)
    have color_part (i : Fin k) (e : E) (he : G.left e ∈ Xpart i) :
        φ e = (i, φp i ⟨e, he⟩) := by
      have hi := hidx_unique _ _ he
      subst i
      rfl
    have hφ_prop : G.IsProperColoring φ := by
      rw [isProperColoring_iff]; intro e₁ e₂ hne hor hEq
      have hidxEq : idx (G.left e₁) = idx (G.left e₂) := congrArg Prod.fst hEq
      have hp : G.left e₁ ∈ Xpart (idx (G.left e₂)) := hidxEq ▸ hidx (G.left e₁)
      rw [color_part _ _ hp, color_part _ _ (hidx (G.left e₂))] at hEq
      exact hφp_prop _ ⟨e₁, hp⟩ ⟨e₂, hidx (G.left e₂)⟩
        (fun h => hne (congrArg Subtype.val h)) hor (Prod.mk.inj hEq).2
    let pairEq : DecidableEq (Fin k × Fin a) := fun a b => propDecidable (a = b)
    have hpal_card : (G.palettes φ).card ≤ k + 1 := by
      have hsub : G.palettes φ ⊆
          insert Finset.univ ((Finset.univ : Finset (Fin k)).image
            (fun i => (Finset.univ : Finset (Fin a)).image (fun c => (i, c)))) := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨v, _, rfl⟩
        rcases v with x | y
        · rw [toMultigraph_palette_inl]
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨idx x, Finset.mem_univ _, ?_⟩
          ext ⟨i, c⟩
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, exists_eq_right,
            BipMultigraph.paletteL, Finset.mem_filter]
          constructor
          · rintro rfl
            obtain ⟨e, heL, hec⟩ := hφp_L (idx x) x (hidx x) c
            refine ⟨e.1, heL, ?_⟩
            rw [color_part _ _ e.2, hec]
          · rintro ⟨e, heL, hEq⟩
            have := congrArg Prod.fst hEq; dsimp [φ] at this; rw [heL] at this; exact this
        · rw [toMultigraph_palette_inr]
          apply Finset.mem_insert.mpr; left
          ext ⟨i, c⟩
          simp only [Finset.mem_univ, iff_true, BipMultigraph.paletteR, Finset.mem_image,
            Finset.mem_filter, true_and]
          obtain ⟨e, heR, hec⟩ := hφp_R i y c
          refine ⟨e.1, heR, ?_⟩
          rw [color_part _ _ e.2, hec]
      calc (G.palettes φ).card
          ≤ (insert Finset.univ ((Finset.univ : Finset (Fin k)).image
              (fun i => (Finset.univ : Finset (Fin a)).image (fun c => (i, c))))).card :=
              Finset.card_le_card hsub
        _ ≤ 1 + ((Finset.univ : Finset (Fin k)).image
              (fun i => (Finset.univ : Finset (Fin a)).image (fun c => (i, c)))).card := by
              rw [add_comm]
              exact Finset.card_insert_le _ _
        _ ≤ 1 + (Finset.univ : Finset (Fin k)).card := Nat.add_le_add_left Finset.card_image_le 1
        _ = k + 1 := by simp; omega
    have hle := le_trans (paletteIndex_le G hφ_prop) hpal_card
    omega
  · -- ¬ HasRegularKPartition → k + 3 ≤ paletteIndex
    have hne1 : G.paletteIndex ≠ k + 1 := fun h => hno (himp₀ h)
    omega

end PaletteIndexBiregular
