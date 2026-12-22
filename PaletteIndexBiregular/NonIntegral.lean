/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.OddBlowup
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Prime.Basic

/-! # Necessary conditions at nonintegral degree ratios -/
@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Part 1: Integral Ratio `b = k * a` (`1 ≤ a`, `2 ≤ k`) -/

/-! ## Part 2: Non-Integral Ratio (`a ∤ b`) and Half-Integral Characterization -/

section Theorem4NonIntegral

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

set_option maxHeartbeats 1600000 in
/-- Core analysis of any proper coloring of an `(a, b)`-biregular multigraph with `a ∤ b`
and `k = (b + a - 1) / a`: proves `pX + pY ≥ k + 2`, and if `pX + pY = k + 2`, proves
`2 * b = (2 * k - 1) * a` (so `a ∣ 2 * b`, i.e., `a = 2s, b = (2k - 1)s`) and extracts
either `(H1)` or `(H2)` on the residual subgraph! -/
lemma theorem_4_nonintegral_core (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hndiv : ¬ (a ∣ b))
    (G : BipMultigraph X Y E) (hG : G.IsBiregular a b)
    {C : Type*} (φ : E → C) (hφ : G.IsProperColoring φ) :
    let k := (b + a - 1) / a
    k + 2 ≤ (G.palettes φ).card ∧
    ((G.palettes φ).card = k + 2 →
      2 * b = (2 * k - 1) * a ∧
      ∃ s : ℕ, a = 2 * s ∧ b = (2 * k - 1) * s ∧ G.HasHalfIntegralStructure s k) := by
  dsimp only
  set k := (b + a - 1) / a
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  -- Exact arithmetic bounds for ceiling k = (b + a - 1) / a when a ∤ b:
  -- `(k - 1) * a < b < k * a`, and `2 ≤ k`!
  have hk_bounds : 2 ≤ k ∧ (k - 1) * a < b ∧ b < k * a := by
    have hrem_pos : 0 < b % a := Nat.pos_of_ne_zero (fun h => hndiv (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : b % a < a := Nat.mod_lt b (by omega)
    have hdiv_eq : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hk_eq : k = b / a + 1 := by
      dsimp only [k]
      have : b + a - 1 = a * (b / a + 1) + (b % a - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt (by omega : b % a - 1 < a), add_zero]
    have hba_ge1 : 1 ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hab.le)
    refine ⟨by omega, ?_, ?_⟩
    · rw [hk_eq]; simp only [Nat.add_sub_cancel]; nlinarith
    · rw [hk_eq]; nlinarith
  let PX := Finset.univ.image (G.paletteL φ)
  let PY := Finset.univ.image (G.paletteR φ)
  have hcard_sum : (G.palettes φ).card = PX.card + PY.card :=
    palettes_card_add_of_biregular G hG hab hφ
  have hPY_pos : 1 ≤ PY.card := by
    obtain ⟨y₀⟩ := hG.2.1
    exact Finset.card_pos.mpr ⟨G.paletteR φ y₀, Finset.mem_image_of_mem _ (Finset.mem_univ y₀)⟩
  have ⟨hble, hdef⟩ := sum_deficit_identity G ha hG hφ
  have hka_lt : k * a < b + a := by
    have h := hk_bounds.2.1
    rw [Nat.sub_mul, one_mul] at h
    omega
  have hPX_ge : k ≤ PX.card := by
    by_contra hlt
    have hle : PX.card ≤ k - 1 := by omega
    have : a * PX.card ≤ (k - 1) * a := by nlinarith
    exact (Nat.not_le.mpr hk_bounds.2.1) (hble.trans this)
  -- Helper: when PX.card = k, total deficit < |Y|, so NO two X-palettes can share a color!
  have hPXk_disj : PX.card = k →
      (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) < Fintype.card Y ∧
      ∀ P ∈ PX, ∀ Q ∈ PX, P ≠ Q → Disjoint P Q := by
    intro hPXk
    have hlt : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) < Fintype.card Y := by
      rw [hPXk] at hdef
      have : a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) < a * Fintype.card Y := by
        have hmul := Nat.mul_lt_mul_of_pos_right hka_lt hYpos
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨hlt, fun P hP Q hQ hne => ?_⟩
    rw [Finset.disjoint_left]; intro c hcP hcQ
    have hds := deficit_sharing G ha hG hφ (S := {P, Q}) (by
      intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact hP
      · rw [Finset.mem_singleton.mp hR']; exact hQ)
      (fun R hR => by rcases Finset.mem_insert.mp hR with rfl | hR'
                      · exact hcP
                      · rw [Finset.mem_singleton.mp hR']; exact hcQ)
    rw [Finset.card_pair hne] at hds
    have hle := Finset.sum_le_sum_of_subset (f := fun R => Fintype.card Y - palMultL G φ R)
      (show ({P, Q} : Finset (Finset C)) ⊆ PX from by
        intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
        · exact hP
        · rw [Finset.mem_singleton.mp hR']; exact hQ)
    omega
  -- Rule out pX + pY = k + 1 (i.e. pX = k, pY = 1)!
  have hge_k2 : k + 2 ≤ (G.palettes φ).card := by
    by_contra hlt
    have hPXk : PX.card = k := by omega
    have hPY1 : PY.card = 1 := by omega
    obtain ⟨_, hdisj⟩ := hPXk_disj hPXk
    -- Every color in every P ∈ PX appears only in P on X, and in all Y (since pY = 1), so m(P) = |Y|!
    have hall_full : ∀ P ∈ PX, palMultL G φ P = Fintype.card Y := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
      have hPcard : (G.paletteL φ x).card = a := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G.paletteL φ x).card)
      have huniq : PX.filter (fun Q => c ∈ Q) = {G.paletteL φ x} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hP, hc⟩, fun Q hQ => by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj _ hP Q (Finset.mem_filter.mp hQ).1 (Ne.symm hne)) hc (Finset.mem_filter.mp hQ).2⟩
      have h1 := color_freq_eq_sum_palMultL G φ c
      rw [huniq, Finset.sum_singleton, color_freq_left_eq_right G hφ c] at h1
      rcases Finset.mem_image.mp hc with ⟨e, _, rfl⟩
      have hallY : ∀ y : Y, φ e ∈ G.paletteR φ y := fun y => by
        have hEqR : G.paletteR φ y = G.paletteR φ (G.right e) :=
          Finset.card_le_one.mp hPY1.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hEqR]
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      simp [hallY] at h1
      exact h1.symm
    have hdef0 : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 :=
      Finset.sum_eq_zero (fun P hP => by rw [hall_full P hP, Nat.sub_self])
    rw [hdef0, mul_zero, zero_add, hPXk] at hdef
    have : b = a * k := Nat.eq_of_mul_eq_mul_right hYpos hdef
    exact hndiv ⟨k, this⟩
  refine ⟨hge_k2, ?_⟩
  -- Analyze equality pX + pY = k + 2: either (k, 2) -> (H1) or (k + 1, 1) -> (H2)!
  intro hEq
  by_cases hPXk : PX.card = k
  · -- SUBCASE (k, 2) -> Structure (H1)!
    have hPY2 : PY.card = 2 := by omega
    obtain ⟨hdef_lt, hdisj⟩ := hPXk_disj hPXk
    obtain ⟨R₁, R₂, hRne, hPY_pair⟩ := Finset.card_eq_two.mp hPY2
    have hR₁mem : R₁ ∈ PY := hPY_pair.symm ▸ Finset.mem_insert_self _ _
    have hR₂mem : R₂ ∈ PY := hPY_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hR₁card : R₁.card = b := by
      rcases Finset.mem_image.mp hR₁mem with ⟨y, _, rfl⟩
      exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    have hR₂card : R₂.card = b := by
      rcases Finset.mem_image.mp hR₂mem with ⟨y, _, rfl⟩
      exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    have hex_c1 : ∃ c₁ ∈ R₁, c₁ ∉ R₂ := by
      by_contra hsub; push Not at hsub
      exact hRne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hex_c2 : ∃ c₂ ∈ R₂, c₂ ∉ R₁ := by
      by_contra hsub; push Not at hsub
      exact hRne.symm (Finset.eq_of_subset_of_card_le hsub (by omega))
    rcases hex_c1 with ⟨c₁, hc₁1, hc₁n2⟩
    rcases hex_c2 with ⟨c₂, hc₂2, hc₂n1⟩
    -- Every color appearing on Y belongs to a unique P ∈ PX, and its frequency equals m(P) = sum of palMultR!
    have hcol_owner : ∀ c : C, (∃ R ∈ PY, c ∈ R) → ∃ P ∈ PX, c ∈ P ∧
        palMultL G φ P = (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card := by
      rintro c ⟨R, hR, hcR⟩
      rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp hcR with ⟨e, _, rfl⟩
      let P := G.paletteL φ (G.left e)
      have hPPX : P ∈ PX := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hcP : φ e ∈ P := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      have huniq : PX.filter (fun Q => φ e ∈ Q) = {P} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hPPX, hcP⟩, fun Q hQ => by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj P hPPX Q (Finset.mem_filter.mp hQ).1 (Ne.symm hne)) hcP (Finset.mem_filter.mp hQ).2⟩
      refine ⟨P, hPPX, hcP, ?_⟩
      rw [← color_freq_left_eq_right G hφ (φ e), color_freq_eq_sum_palMultL G φ (φ e), huniq, Finset.sum_singleton]
    have hfreq_R1 : (Finset.univ.filter (fun y : Y => c₁ ∈ G.paletteR φ y)).card = palMultR G φ R₁ := by
      rw [color_freq_eq_sum_palMultR G φ c₁]
      have hf : PY.filter (fun R => c₁ ∈ R) = {R₁} := by
        rw [hPY_pair]; ext R; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hc⟩; rfl; exact False.elim (hc₁n2 hc)
        · rintro rfl; exact ⟨Or.inl rfl, hc₁1⟩
      rw [hf, Finset.sum_singleton]
    have hfreq_R2 : (Finset.univ.filter (fun y : Y => c₂ ∈ G.paletteR φ y)).card = palMultR G φ R₂ := by
      rw [color_freq_eq_sum_palMultR G φ c₂]
      have hf : PY.filter (fun R => c₂ ∈ R) = {R₂} := by
        rw [hPY_pair]; ext R; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hc⟩; exact False.elim (hc₂n1 hc); rfl
        · rintro rfl; exact ⟨Or.inr rfl, hc₂2⟩
      rw [hf, Finset.sum_singleton]
    have hy12_sum : palMultR G φ R₁ + palMultR G φ R₂ = Fintype.card Y := by
      have h := sum_palMultR G φ
      rw [show Finset.univ.image (G.paletteR φ) = {R₁, R₂} from hPY_pair, Finset.sum_pair hRne] at h
      exact h
    obtain ⟨P₁, hP₁PX, _, hmP₁⟩ := hcol_owner c₁ ⟨R₁, hR₁mem, hc₁1⟩
    obtain ⟨P₂, hP₂PX, _, hmP₂⟩ := hcol_owner c₂ ⟨R₂, hR₂mem, hc₂2⟩
    rw [hfreq_R1] at hmP₁
    rw [hfreq_R2] at hmP₂
    -- Must have P₁ = P₂ (else δ(P₁) + δ(P₂) = |Y| > total deficit!)
    have hP12_eq : P₁ = P₂ := by
      by_contra hne
      have hle : (Fintype.card Y - palMultL G φ P₁) + (Fintype.card Y - palMultL G φ P₂) ≤
          ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) := by
        rw [← Finset.sum_pair (f := fun R => Fintype.card Y - palMultL G φ R) hne]
        exact Finset.sum_le_sum_of_subset (by
          intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
          · exact hP₁PX
          · rw [Finset.mem_singleton.mp hR']; exact hP₂PX)
      omega
    subst hP12_eq
    have hy1_eq_y2 : palMultR G φ R₁ = palMultR G φ R₂ := hmP₁.symm.trans hmP₂
    have h2mP1 : 2 * palMultL G φ P₁ = Fintype.card Y := by omega
    -- Every other Q ∈ PX \ {P₁} MUST be full (else δ(Q) = |Y|/2, giving δ(Q) + δ(P₁) = |Y| > total deficit!)
    have hother_full : ∀ Q ∈ PX, Q ≠ P₁ → palMultL G φ Q = Fintype.card Y := by
      intro Q hQPX hQne
      by_contra hnf
      have hQlt : palMultL G φ Q < Fintype.card Y := lt_of_le_of_ne (palMultL_le_card_Y G ha hG hφ hQPX) hnf
      -- Every color of Q has frequency m(Q) ∈ {y₁, y₂, |Y|} and < |Y|, hence m(Q) = y₁ = m(P₁)!
      rcases Finset.mem_image.mp hQPX with ⟨x, _, rfl⟩
      have hQcard : (G.paletteL φ x).card = a := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G.paletteL φ x).card)
      have hfreq : palMultL G φ (G.paletteL φ x) =
          (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card := by
        rw [← color_freq_left_eq_right G hφ c, color_freq_eq_sum_palMultL G φ c]
        have huniq : PX.filter (fun R => c ∈ R) = {G.paletteL φ x} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hQPX, hc⟩, fun R hR => by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj _ hQPX R (Finset.mem_filter.mp hR).1 (Ne.symm hne)) hc (Finset.mem_filter.mp hR).2⟩
        rw [huniq, Finset.sum_singleton]
      rw [color_freq_eq_sum_palMultR G φ c] at hfreq
      have hsub : PY.filter (fun R => c ∈ R) ⊆ {R₁, R₂} := by rw [← hPY_pair]; exact Finset.filter_subset _ _
      have hmQ_eq : palMultL G φ (G.paletteL φ x) = palMultL G φ P₁ := by
        by_cases h1 : c ∈ R₁ <;> by_cases h2 : c ∈ R₂
        · have hEq : PY.filter (fun R => c ∈ R) = {R₁, R₂} := by
            rw [hPY_pair]; apply Finset.filter_eq_self.mpr; intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR; rcases hR with rfl | rfl <;> assumption
          rw [hEq, Finset.sum_pair hRne] at hfreq; omega
        · have hEq : PY.filter (fun R => c ∈ R) = {R₁} := by
            rw [hPY_pair]; ext R; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hc'⟩; rfl; exact False.elim (h2 hc'); rintro rfl; exact ⟨Or.inl rfl, h1⟩
          rw [hEq, Finset.sum_singleton] at hfreq; omega
        · have hEq : PY.filter (fun R => c ∈ R) = {R₂} := by
            rw [hPY_pair]; ext R; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; rintro ⟨rfl | rfl, hc'⟩; exact False.elim (h1 hc'); rfl; rintro rfl; exact ⟨Or.inr rfl, h2⟩
          rw [hEq, Finset.sum_singleton] at hfreq; omega
        · have hEq : PY.filter (fun R => c ∈ R) = ∅ := by
            rw [hPY_pair, Finset.filter_eq_empty_iff]; intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
            · exact h1
            · rw [Finset.mem_singleton.mp hR']; exact h2
          rw [hEq, Finset.sum_empty] at hfreq
          have hpos := palMultL_pos G φ hQPX; omega
      have hle : (Fintype.card Y - palMultL G φ (G.paletteL φ x)) + (Fintype.card Y - palMultL G φ P₁) ≤
          ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) := by
        rw [← Finset.sum_pair (f := fun R => Fintype.card Y - palMultL G φ R) hQne]
        exact Finset.sum_le_sum_of_subset (by
          intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
          · exact hQPX
          · rw [Finset.mem_singleton.mp hR']; exact hP₁PX)
      omega
    -- Therefore total deficit = δ(P₁) = |Y| / 2, forcing 2 * b = (2 * k - 1) * a!
    have htot_def : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = Fintype.card Y - palMultL G φ P₁ := by
      rw [Finset.sum_eq_single P₁]
      · intro Q hQPX hQne; rw [hother_full Q hQPX hQne, Nat.sub_self]
      · intro h; exact False.elim (h hP₁PX)
    have h2b : 2 * b = (2 * k - 1) * a := by
      rw [hPXk, htot_def] at hdef
      have h1 : 2 * (a * (Fintype.card Y - palMultL G φ P₁) + b * Fintype.card Y) =
          2 * (a * k * Fintype.card Y) := congrArg (2 * ·) hdef
      have h2 : 2 * (Fintype.card Y - palMultL G φ P₁) = Fintype.card Y := by omega
      have h3 : (a + 2 * b) * Fintype.card Y = (2 * k * a) * Fintype.card Y := by
        calc (a + 2 * b) * Fintype.card Y
            = a * (2 * (Fintype.card Y - palMultL G φ P₁)) + 2 * (b * Fintype.card Y) := by rw [h2]; ring
          _ = 2 * (a * (Fintype.card Y - palMultL G φ P₁) + b * Fintype.card Y) := by ring
          _ = 2 * (a * k * Fintype.card Y) := h1
          _ = (2 * k * a) * Fintype.card Y := by ring
      have h4 := Nat.eq_of_mul_eq_mul_right hYpos h3
      have hk1 : 1 ≤ 2 * k := by omega
      rw [Nat.sub_mul, one_mul]; omega
    -- Extract s = a / 2: since (2k - 1) is odd and divides 2b = (2k - 1)a, 2 | a!
    have ha_even : 2 ∣ a := by
      have : 2 ∣ (2 * k - 1) * a := ⟨b, h2b.symm⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp this with hodd2 | h2a
      · exfalso; rcases hodd2 with ⟨m, hm⟩; omega
      · exact h2a
    rcases ha_even with ⟨s, has⟩
    have hbs : b = (2 * k - 1) * s := by
      have : 2 * b = 2 * ((2 * k - 1) * s) := by rw [h2b, has]; ring
      omega
    refine ⟨h2b, s, has, hbs, ?_⟩
    -- Build HasHalfIntegralStructure s k with (H1)!
    -- PX \ {P₁} has k - 1 full classes; pick k - 2 of them as Xpart, and the last as Xlast!
    let Fulls := PX.erase P₁
    have hFulls_card : Fulls.card = k - 1 := by
      exact (Finset.card_erase_of_mem hP₁PX).trans (by rw [hPXk])
    let eFull : Fin (k - 1) ≃ { P : Finset C // P ∈ Fulls } :=
      (Fintype.equivFinOfCardEq (by simp [hFulls_card])).symm
    let Xpart : Fin (k - 2) → Finset X := fun i =>
      Finset.univ.filter (fun x : X => G.paletteL φ x = (eFull ⟨i.1, by omega⟩).1)
    let Xlast : Finset X :=
      Finset.univ.filter (fun x : X => G.paletteL φ x = (eFull ⟨k - 2, by omega⟩).1)
    let Y₁ : Finset Y := Finset.univ.filter (fun y : Y => G.paletteR φ y = R₁)
    let Y₂ : Finset Y := Finset.univ.filter (fun y : Y => G.paletteR φ y = R₂)
    refine ⟨Xpart, ?_, ?_, Or.inl ⟨Xlast, Y₁, Y₂, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i j hij
      rw [Finset.disjoint_left]; intro x hx1 hx2; apply hij
      have hEq : (eFull ⟨i.1, by omega⟩) = (eFull ⟨j.1, by omega⟩) :=
        Subtype.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hv := congrArg Fin.val (eFull.injective hEq)
      exact Fin.ext hv
    · intro i
      have hmem := (eFull ⟨i.1, by omega⟩).2
      have hPXm := Finset.mem_of_mem_erase hmem
      have hne := Finset.ne_of_mem_erase hmem
      rw [← has]
      exact (full_class_properties G ha hG hφ hPXm (hother_full _ hPXm hne)).2.2
    · -- Xlast ⊆ univ \ biUnion Xpart
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hxi⟩
      have hEq := eFull.injective (Subtype.ext ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hxi).2))
      have := congrArg Fin.val hEq; dsimp at this; omega
    · have hmem := (eFull ⟨k - 2, by omega⟩).2
      have hPXm := Finset.mem_of_mem_erase hmem
      have hne := Finset.ne_of_mem_erase hmem
      rw [← has]
      exact (full_class_properties G ha hG hφ hPXm (hother_full _ hPXm hne)).2.2
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      exact hRne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    · intro y
      have hy : G.paletteR φ y ∈ ({R₁, R₂} : Finset (Finset C)) := by
        rw [← hPY_pair]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
      rcases Finset.mem_insert.mp hy with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h2⟩)
    · -- Every x ∈ X' \ Xlast has paletteL φ x = P₁, and sends s edges to Y₁ and s edges to Y₂!
      intro x hx
      have hx_pal : G.paletteL φ x = P₁ := by
        by_contra hne
        have hmemF : G.paletteL φ x ∈ Fulls :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        let idx := eFull.symm ⟨G.paletteL φ x, hmemF⟩
        have hEq : (eFull idx).1 = G.paletteL φ x := congrArg Subtype.val (eFull.apply_symm_apply _)
        by_cases hlt : idx.1 < k - 2
        · apply (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
          exact Finset.mem_biUnion.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩⟩
        · have hlast : idx = ⟨k - 2, by omega⟩ := Fin.ext (by change idx.val = k - 2; omega)
          apply (Finset.mem_sdiff.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlast ▸ hEq).symm⟩
      -- Every full class Q ∈ Fulls has all its a colors in R₁ ∩ R₂, and P₁ is disjoint from all Q ∈ Fulls!
      have hFull_in_R12 : ∀ Q ∈ Fulls, Q ⊆ R₁ ∩ R₂ := fun Q hQ => by
        have hQPX := Finset.mem_of_mem_erase hQ
        have hQne := Finset.ne_of_mem_erase hQ
        have hallY := (full_class_properties G ha hG hφ hQPX (hother_full Q hQPX hQne)).2.1
        intro c hcQ
        rcases Finset.mem_image.mp hR₁mem with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hR₂mem with ⟨y₂, _, rfl⟩
        exact Finset.mem_inter.mpr ⟨hallY c hcQ y₁, hallY c hcQ y₂⟩
      -- Every color of P₁ appears in EXACTLY ONE of R₁, R₂ (since freq = |Y|/2 < |Y|)!
      have hP₁_in_symm : ∀ c ∈ P₁, (c ∈ R₁ ∧ c ∉ R₂) ∨ (c ∉ R₁ ∧ c ∈ R₂) := by
        intro c hcP₁
        have hf : palMultL G φ P₁ = (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card := by
          rw [← color_freq_left_eq_right G hφ c, color_freq_eq_sum_palMultL G φ c]
          have huniq : PX.filter (fun Q => c ∈ Q) = {P₁} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hP₁PX, hcP₁⟩, fun Q hQ => by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj P₁ hP₁PX Q (Finset.mem_filter.mp hQ).1 (Ne.symm hne)) hcP₁ (Finset.mem_filter.mp hQ).2⟩
          rw [huniq, Finset.sum_singleton]
        rw [color_freq_eq_sum_palMultR G φ c] at hf
        by_cases h1 : c ∈ R₁ <;> by_cases h2 : c ∈ R₂
        · have hEq : PY.filter (fun R => c ∈ R) = {R₁, R₂} := by rw [hPY_pair]; apply Finset.filter_eq_self.mpr; intro R hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR; rcases hR with rfl | rfl <;> assumption
          rw [hEq, Finset.sum_pair hRne] at hf; omega
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · have hEq : PY.filter (fun R => c ∈ R) = ∅ := by
            rw [hPY_pair, Finset.filter_eq_empty_iff]; intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
            · exact h1
            · rw [Finset.mem_singleton.mp hR']; exact h2
          rw [hEq, Finset.sum_empty] at hf; have := palMultL_pos G φ hP₁PX; omega
      -- And every color of R₁ lies in some P ∈ PX, so R₁ = (Fulls.biUnion id) ∪ (P₁ ∩ R₁) (disjoint)!
      have hR_split : ∀ R ∈ PY, R = Fulls.biUnion id ∪ (P₁ ∩ R) := by
        intro R hR; ext c; simp only [Finset.mem_union, Finset.mem_biUnion, id, Finset.mem_inter]
        constructor
        · intro hcR
          rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
          rcases Finset.mem_image.mp hcR with ⟨e, _, rfl⟩
          have hQ : G.paletteL φ (G.left e) ∈ PX := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hcQ : φ e ∈ G.paletteL φ (G.left e) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          by_cases hEq : G.paletteL φ (G.left e) = P₁
          · right; exact ⟨hEq ▸ hcQ, hcR⟩
          · left; exact ⟨G.paletteL φ (G.left e), Finset.mem_erase.mpr ⟨hEq, hQ⟩, hcQ⟩
        · rintro (⟨Q, hQ, hcQ⟩ | ⟨_, hcR⟩)
          · have h12 := hFull_in_R12 Q hQ hcQ
            rw [hPY_pair] at hR; rcases Finset.mem_insert.mp hR with rfl | hR'
            · exact (Finset.mem_inter.mp h12).1
            · rw [Finset.mem_singleton.mp hR']; exact (Finset.mem_inter.mp h12).2
          · exact hcR
      have hFull_bi_card : (Fulls.biUnion id).card = (k - 1) * a := by
        rw [Finset.card_biUnion]
        · have hc : ∀ Q ∈ Fulls, Q.card = a := fun Q hQ => by
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hQ) with ⟨x', _, rfl⟩
            exact (card_paletteL_of_proper G hφ x').trans (hG.2.2.1 x')
          simp only [id]; rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hFulls_card]
        · intro Q₁ h1 Q₂ h2 hne
          exact hdisj Q₁ (Finset.mem_of_mem_erase h1) Q₂ (Finset.mem_of_mem_erase h2) hne
      have hFull_disj_P1 : Disjoint (Fulls.biUnion id) P₁ := by
        rw [Finset.disjoint_left]; intro c hF hc1
        rcases Finset.mem_biUnion.mp hF with ⟨Q, hQ, hcQ⟩
        exact Finset.disjoint_left.mp (hdisj Q (Finset.mem_of_mem_erase hQ) P₁ hP₁PX (Finset.ne_of_mem_erase hQ)) hcQ hc1
      have hP1R1_card : (P₁ ∩ R₁).card = s := by
        have h1 := hR_split R₁ hR₁mem
        have hd : Disjoint (Fulls.biUnion id) (P₁ ∩ R₁) := Disjoint.mono_right Finset.inter_subset_left hFull_disj_P1
        have hcard : R₁.card = (Fulls.biUnion id).card + (P₁ ∩ R₁).card := (congrArg Finset.card h1).trans (Finset.card_union_of_disjoint hd)
        rw [hR₁card, hFull_bi_card, has, hbs] at hcard
        have : (2 * k - 1) * s = (k - 1) * (2 * s) + s := by
          cases hk' : k with
          | zero => omega
          | succ m => simp [Nat.add_mul, Nat.mul_add]; ring
        omega
      have hP1R2_card : (P₁ ∩ R₂).card = s := by
        have h1 := hR_split R₂ hR₂mem
        have hd : Disjoint (Fulls.biUnion id) (P₁ ∩ R₂) := Disjoint.mono_right Finset.inter_subset_left hFull_disj_P1
        have hcard : R₂.card = (Fulls.biUnion id).card + (P₁ ∩ R₂).card := (congrArg Finset.card h1).trans (Finset.card_union_of_disjoint hd)
        rw [hR₂card, hFull_bi_card, has, hbs] at hcard
        have : (2 * k - 1) * s = (k - 1) * (2 * s) + s := by
          cases hk' : k with
          | zero => omega
          | succ m => simp [Nat.add_mul, Nat.mul_add]; ring
        omega
      -- Biject edges from x to Y₁ with P₁ ∩ R₁, and edges from x to Y₂ with P₁ ∩ R₂!
      constructor
      · rw [← hP1R1_card]
        refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨heL, heY1⟩
          have hc1 : φ e ∈ P₁ := by
            rw [← hx_pal]; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, rfl⟩
          have hc2 : φ e ∈ R₁ := by
            rw [← (Finset.mem_filter.mp heY1).2]
            exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          exact Finset.mem_inter.mpr ⟨hc1, hc2⟩
        · intro e₁ he₁ e₂ he₂ hEq
          by_contra hne
          exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne
            (Or.inl ((Finset.mem_filter.mp he₁).2.1.trans (Finset.mem_filter.mp he₂).2.1.symm)) hEq
        · intro c hc
          rcases Finset.mem_inter.mp hc with ⟨hcP₁, hcR₁⟩
          rw [← hx_pal] at hcP₁
          rcases Finset.mem_image.mp hcP₁ with ⟨e, he, hφe⟩
          have heL := (Finset.mem_filter.mp he).2
          have hyR1 : G.right e ∈ Y₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hy : G.paletteR φ (G.right e) ∈ ({R₁, R₂} : Finset (Finset C)) := by
              rw [← hPY_pair]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_insert.mp hy with h1 | h2
            · exact h1
            · exfalso
              have h2' := Finset.mem_singleton.mp h2
              have hcR2 : c ∈ R₂ := by
                rw [← h2', ← hφe]
                exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              rcases hP₁_in_symm c (hx_pal ▸ hcP₁) with ⟨_, hnr2⟩ | ⟨hnr1, _⟩
              · exact hnr2 hcR2
              · exact hnr1 hcR₁
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL, hyR1⟩, hφe⟩
      · rw [← hP1R2_card]
        refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨heL, heY2⟩
          have hc1 : φ e ∈ P₁ := by
            rw [← hx_pal]; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, rfl⟩
          have hc2 : φ e ∈ R₂ := by
            rw [← (Finset.mem_filter.mp heY2).2]
            exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          exact Finset.mem_inter.mpr ⟨hc1, hc2⟩
        · intro e₁ he₁ e₂ he₂ hEq
          by_contra hne
          exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne
            (Or.inl ((Finset.mem_filter.mp he₁).2.1.trans (Finset.mem_filter.mp he₂).2.1.symm)) hEq
        · intro c hc
          rcases Finset.mem_inter.mp hc with ⟨hcP₁, hcR₂⟩
          rw [← hx_pal] at hcP₁
          rcases Finset.mem_image.mp hcP₁ with ⟨e, he, hφe⟩
          have heL := (Finset.mem_filter.mp he).2
          have hyR2 : G.right e ∈ Y₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hy : G.paletteR φ (G.right e) ∈ ({R₁, R₂} : Finset (Finset C)) := by
              rw [← hPY_pair]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_insert.mp hy with h1 | h2
            · exfalso
              have hcR1 : c ∈ R₁ := by
                rw [← h1, ← hφe]
                exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              rcases hP₁_in_symm c (hx_pal ▸ hcP₁) with ⟨_, hnr2⟩ | ⟨hnr1, _⟩
              · exact hnr2 hcR₂
              · exact hnr1 hcR1
            · exact Finset.mem_singleton.mp h2
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL, hyR2⟩, hφe⟩
  · -- SUBCASE (k + 1, 1) -> Structure (H2)!
    have hPXk1 : PX.card = k + 1 := by omega
    have hPY1 : PY.card = 1 := by omega
    -- Total deficit ∑ δ = (1 + θ) n < 2 n!
    have hdef_lt2n : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) < 2 * Fintype.card Y := by
      rw [hPXk1] at hdef
      have : a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) < a * (2 * Fintype.card Y) := by
        have hmul := Nat.mul_lt_mul_of_pos_right hka_lt hYpos
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    -- Every color appearing in any P ∈ PX has total X-frequency = |Y| (since pY = 1)!
    have hfreq_n : ∀ P ∈ PX, ∀ c ∈ P,
        ∑ Q ∈ PX.filter (fun Q => c ∈ Q), palMultL G φ Q = Fintype.card Y := by
      intro P hP c hcP
      rw [← color_freq_eq_sum_palMultL G φ c, color_freq_left_eq_right G hφ c]
      rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hcP with ⟨e, _, rfl⟩
      have hallY : ∀ y : Y, φ e ∈ G.paletteR φ y := fun y => by
        have hEqR : G.paletteR φ y = G.paletteR φ (G.right e) :=
          Finset.card_le_one.mp hPY1.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hEqR]
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      simp [hallY]
    -- No color belongs to ≥ 3 X-palettes (else Deficit Sharing gives 2n ≤ ∑ δ < 2n)!
    let Def := PX.filter (fun P => palMultL G φ P < Fintype.card Y)
    have hDef_sum : ∑ P ∈ Def, (Fintype.card Y - palMultL G φ P) =
        ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro P hP hnotDef
      have hge : Fintype.card Y ≤ palMultL G φ P := by
        by_contra hlt; push Not at hlt; exact hnotDef (Finset.mem_filter.mpr ⟨hP, hlt⟩)
      omega
    have hpair_of_col : ∀ P ∈ Def, ∀ c ∈ P,
        ∃ Q ∈ Def, Q ≠ P ∧ PX.filter (fun R => c ∈ R) = {P, Q} ∧
          palMultL G φ P + palMultL G φ Q = Fintype.card Y := by
      intro P hPDef c hcP
      have hPPX := (Finset.mem_filter.mp hPDef).1
      have hPlt := (Finset.mem_filter.mp hPDef).2
      let Sc := PX.filter (fun R => c ∈ R)
      have hPSc : P ∈ Sc := Finset.mem_filter.mpr ⟨hPPX, hcP⟩
      have hgt1 : 1 < Sc.card := by
        by_contra hle1
        have hEq1 : Sc = {P} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hPSc, fun Q hQ =>
          Finset.card_le_one.mp (by omega) _ hQ _ hPSc⟩
        have hf := hfreq_n P hPPX c hcP
        rw [show PX.filter (fun R => c ∈ R) = {P} from hEq1, Finset.sum_singleton] at hf; omega
      have hds := deficit_sharing G ha hG hφ (S := Sc) (c := c) (Finset.filter_subset _ _) (fun R hR => (Finset.mem_filter.mp hR).2)
      have hle_tot := Finset.sum_le_sum_of_subset (f := fun R => Fintype.card Y - palMultL G φ R)
        (Finset.filter_subset (fun R => c ∈ R) PX)
      have hSc2 : Sc.card = 2 := by
        have : (Sc.card - 1) * Fintype.card Y < 2 * Fintype.card Y := lt_of_le_of_lt (hds.trans hle_tot) hdef_lt2n
        have := Nat.lt_of_mul_lt_mul_right this; omega
      obtain ⟨Q, hQSc, hQne⟩ := Finset.exists_mem_ne hgt1 P
      have hEq2 : Sc = {P, Q} :=
        Finset.eq_of_subset_of_card_le (by
          intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
          · exact hPSc
          · rw [Finset.mem_singleton.mp hR']; exact hQSc)
          (by rw [Finset.card_pair hQne.symm, hSc2]) |>.symm
      have hf := hfreq_n P hPPX c hcP
      rw [show PX.filter (fun R => c ∈ R) = {P, Q} from hEq2, Finset.sum_pair hQne.symm] at hf
      have hQPX := (Finset.mem_filter.mp hQSc).1
      have hQDef : Q ∈ Def := Finset.mem_filter.mpr ⟨hQPX, by have := palMultL_pos G φ hPPX; omega⟩
      exact ⟨Q, hQDef, hQne, hEq2, hf⟩
    -- Every P ∈ Def has ≥ 2 distinct neighbors in Def (since if only 1 neighbor Q, P ⊆ Q -> P = Q!)
    have hdeg_ge2 : ∀ P ∈ Def, ∃ Q₁ ∈ Def, ∃ Q₂ ∈ Def, Q₁ ≠ P ∧ Q₂ ≠ P ∧ Q₁ ≠ Q₂ ∧
        (P ∩ Q₁).Nonempty ∧ (P ∩ Q₂).Nonempty ∧
        palMultL G φ P + palMultL G φ Q₁ = Fintype.card Y ∧
        palMultL G φ P + palMultL G φ Q₂ = Fintype.card Y := by
      intro P hPDef
      have hPPX := (Finset.mem_filter.mp hPDef).1
      have hPcard : P.card = a := by
        rcases Finset.mem_image.mp hPPX with ⟨x, _, rfl⟩
        exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨Q₁, hQ₁Def, hQ₁ne, hSc1, hm1⟩ := hpair_of_col P hPDef c₁ hc₁
      have hc₁Q1 : c₁ ∈ Q₁ := by
        have h : Q₁ ∈ PX.filter (fun R => c₁ ∈ R) := by rw [hSc1]; simp
        exact (Finset.mem_filter.mp h).2
      have hQ₁card : Q₁.card = a := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hQ₁Def).1 with ⟨x, _, rfl⟩
        exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      have hex_c2 : ∃ c₂ ∈ P, c₂ ∉ Q₁ := by
        by_contra hsub; push Not at hsub
        exact hQ₁ne.symm (Finset.eq_of_subset_of_card_le hsub (by omega))
      rcases hex_c2 with ⟨c₂, hc₂, hc₂nQ1⟩
      obtain ⟨Q₂, hQ₂Def, hQ₂ne, hSc2, hm2⟩ := hpair_of_col P hPDef c₂ hc₂
      have hc₂Q2 : c₂ ∈ Q₂ := by
        have h : Q₂ ∈ PX.filter (fun R => c₂ ∈ R) := by rw [hSc2]; simp
        exact (Finset.mem_filter.mp h).2
      have hQ12ne : Q₁ ≠ Q₂ := fun h => hc₂nQ1 (h ▸ hc₂Q2)
      exact ⟨Q₁, hQ₁Def, Q₂, hQ₂Def, hQ₁ne, hQ₂ne, hQ12ne, ⟨c₁, Finset.mem_inter.mpr ⟨hc₁, hc₁Q1⟩⟩,
        ⟨c₂, Finset.mem_inter.mpr ⟨hc₂, hc₂Q2⟩⟩, hm1, hm2⟩
    -- Def is nonempty (since ∑ δ > n > 0!)
    have hDef_ne : Def.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
      have h0 : ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) = 0 := by rw [← hDef_sum, hE, Finset.sum_empty]
      rw [h0, mul_zero, zero_add, hPXk1] at hdef
      have : b = a * (k + 1) := Nat.eq_of_mul_eq_mul_right hYpos hdef
      nlinarith [hk_bounds.2.2]
    obtain ⟨P₀, hP₀Def⟩ := hDef_ne
    obtain ⟨P₁, hP₁Def, P₂, hP₂Def, h10, h20, h12, _, _, hm01, hm02⟩ := hdeg_ge2 P₀ hP₀Def
    -- No 4th element P₃ ∈ Def can exist (else P₃ has a neighbor Q ≠ P₃; if Q ∉ {P₀, P₁, P₂} or
    -- if Q ∈ {P₁, P₂} then we get TWO disjoint edges in H_D -> sum of 4 deficits = 2|Y| > total deficit!)
    have hno_disj_edges : ∀ A₁ A₂ B₁ B₂ : Finset C,
        A₁ ∈ Def → A₂ ∈ Def → B₁ ∈ Def → B₂ ∈ Def →
        A₁ ≠ A₂ → B₁ ≠ B₂ → A₁ ≠ B₁ → A₁ ≠ B₂ → A₂ ≠ B₁ → A₂ ≠ B₂ →
        palMultL G φ A₁ + palMultL G φ A₂ = Fintype.card Y →
        palMultL G φ B₁ + palMultL G φ B₂ = Fintype.card Y → False := by
      intro A₁ A₂ B₁ B₂ hA1 hA2 hB1 hB2 h1 h2 h3 h4 h5 h6 hmA hmB
      let S4 : Finset (Finset C) := {A₁, A₂, B₁, B₂}
      have hsub : S4 ⊆ Def := by
        intro R hR; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun R => Fintype.card Y - palMultL G φ R) hsub
      have hsum4 : ∑ R ∈ S4, (Fintype.card Y - palMultL G φ R) = 2 * Fintype.card Y := by
        dsimp only [S4]
        rw [Finset.sum_insert (by simp [h1, h3, h4]), Finset.sum_insert (by simp [h5, h6]),
            Finset.sum_pair h2]
        have l1 := palMultL_le_card_Y G ha hG hφ (Finset.mem_filter.mp hA1).1
        have l2 := palMultL_le_card_Y G ha hG hφ (Finset.mem_filter.mp hA2).1
        have l3 := palMultL_le_card_Y G ha hG hφ (Finset.mem_filter.mp hB1).1
        have l4 := palMultL_le_card_Y G ha hG hφ (Finset.mem_filter.mp hB2).1
        omega
      omega
    -- P₁ must have a neighbor other than P₀: it can only be P₂ (else disjoint edge with P₀-P₂)!
    obtain ⟨Q₁, hQ₁Def, Q₂, hQ₂Def, hQ1ne, hQ2ne, hQ12ne, _, _, hm1Q1, hm1Q2⟩ := hdeg_ge2 P₁ hP₁Def
    have hP12_adj : palMultL G φ P₁ + palMultL G φ P₂ = Fintype.card Y := by
      by_cases h1 : Q₁ = P₀
      · -- Then Q₂ ≠ P₀; if Q₂ ≠ P₂ then {P₁, Q₂} and {P₀, P₂} are disjoint edges!
        by_cases h2 : Q₂ = P₂
        · rwa [h2] at hm1Q2
        · exfalso
          exact hno_disj_edges P₁ Q₂ P₀ P₂ hP₁Def hQ₂Def hP₀Def hP₂Def
            hQ2ne.symm h20.symm h10 h12 (fun h => hQ12ne (h1.trans h.symm)) h2 hm1Q2 hm02
      · by_cases h2 : Q₁ = P₂
        · rwa [h2] at hm1Q1
        · exfalso
          exact hno_disj_edges P₁ Q₁ P₀ P₂ hP₁Def hQ₁Def hP₀Def hP₂Def
            hQ1ne.symm h20.symm h10 h12 h1 h2 hm1Q1 hm02
    -- Therefore m(P₀) = m(P₁) = m(P₂) = |Y| / 2!
    have hm_half : 2 * palMultL G φ P₀ = Fintype.card Y ∧
        palMultL G φ P₁ = palMultL G φ P₀ ∧ palMultL G φ P₂ = palMultL G φ P₀ := by omega
    -- And Def = {P₀, P₁, P₂} (any 4th element P₃ has a neighbor ≠ P₃, giving a disjoint edge with one of the triangle edges!)
    have hDef_triple : Def = {P₀, P₁, P₂} := by
      ext R; constructor
      · intro hRDef
        by_contra hnot
        have hR0 : R ≠ P₀ := fun h => hnot (by simp [h])
        have hR1 : R ≠ P₁ := fun h => hnot (by simp [h])
        have hR2 : R ≠ P₂ := fun h => hnot (by simp [h])
        obtain ⟨W₁, hW₁Def, _, _, hW1ne, _, _, _, _, hmRW, _⟩ := hdeg_ge2 R hRDef
        by_cases hW0 : W₁ = P₀
        · exact hno_disj_edges R P₀ P₁ P₂ hRDef hP₀Def hP₁Def hP₂Def
            hR0 h12 hR1 hR2 h10.symm h20.symm (hW0 ▸ hmRW) hP12_adj
        · by_cases hW1 : W₁ = P₁
          · exact hno_disj_edges R P₁ P₀ P₂ hRDef hP₁Def hP₀Def hP₂Def
              hR1 h20.symm hR0 hR2 h10 h12 (hW1 ▸ hmRW) hm02
          · exact hno_disj_edges R W₁ P₀ P₁ hRDef hW₁Def hP₀Def hP₁Def
              hW1ne.symm h10.symm hR0 hR1 hW0 hW1 hmRW hm01
      · intro hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> assumption
    -- Compute total deficit = 3 * (|Y|/2), forcing 2 * b = (2 * k - 1) * a!
    have htot_def : 2 * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) = 3 * Fintype.card Y := by
      rw [← hDef_sum, hDef_triple, Finset.sum_insert (by simp [h10.symm, h20.symm]), Finset.sum_pair h12]
      omega
    have h2b : 2 * b = (2 * k - 1) * a := by
      rw [hPXk1] at hdef
      have h1 := congrArg (2 * ·) hdef
      have h2 : (3 * a + 2 * b) * Fintype.card Y = (2 * (k + 1) * a) * Fintype.card Y := by
        calc (3 * a + 2 * b) * Fintype.card Y
            = a * (3 * Fintype.card Y) + 2 * (b * Fintype.card Y) := by ring
          _ = a * (2 * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + 2 * (b * Fintype.card Y) := by rw [← htot_def]
          _ = 2 * (a * ∑ P ∈ PX, (Fintype.card Y - palMultL G φ P) + b * Fintype.card Y) := by ring
          _ = 2 * (a * (k + 1) * Fintype.card Y) := h1
          _ = (2 * (k + 1) * a) * Fintype.card Y := by ring
      have h3 := Nat.eq_of_mul_eq_mul_right hYpos h2
      have h4 : 2 * k * a = a + 2 * b := by nlinarith only [h3]
      rw [Nat.sub_mul, one_mul, h4]; omega
    have ha_even : 2 ∣ a := by
      have : 2 ∣ (2 * k - 1) * a := ⟨b, h2b.symm⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp this with hodd2 | h2a
      · exfalso; rcases hodd2 with ⟨m, hm⟩; omega
      · exact h2a
    rcases ha_even with ⟨s, has⟩
    have hbs : b = (2 * k - 1) * s := by
      have : 2 * b = 2 * ((2 * k - 1) * s) := by rw [h2b, has]; ring
      omega
    refine ⟨h2b, s, has, hbs, ?_⟩
    -- Build HasHalfIntegralStructure s k with (H2)!
    let Fulls := PX \ Def
    have hFulls_card : Fulls.card = k - 2 := by
      have hsub : Def ⊆ PX := Finset.filter_subset _ _
      have hD3 : Def.card = 3 := by
        rw [hDef_triple, Finset.card_insert_of_notMem (by simp [h10.symm, h20.symm]), Finset.card_pair h12]
      have := Finset.card_sdiff_of_subset hsub
      unfold Fulls; omega
    have hFull_eq : ∀ Q ∈ Fulls, palMultL G φ Q = Fintype.card Y := fun Q hQ => by
      rcases Finset.mem_sdiff.mp hQ with ⟨hQPX, hQnD⟩
      have hge : Fintype.card Y ≤ palMultL G φ Q := by
        by_contra hlt; push Not at hlt; exact hQnD (Finset.mem_filter.mpr ⟨hQPX, hlt⟩)
      exact le_antisymm (palMultL_le_card_Y G ha hG hφ hQPX) hge
    let eFull : Fin (k - 2) ≃ { P : Finset C // P ∈ Fulls } :=
      (Fintype.equivFinOfCardEq (by simp [hFulls_card])).symm
    let Xpart : Fin (k - 2) → Finset X := fun i =>
      Finset.univ.filter (fun x : X => G.paletteL φ x = (eFull i).1)
    let P3 : Fin 3 → Finset C := ![P₀, P₁, P₂]
    have hP3_inj : Function.Injective P3 := by
      intro i j hEq
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (h10 hEq).elim
        | exact (h20 hEq).elim
        | exact (h12 hEq).elim
        | exact (h10 hEq.symm).elim
        | exact (h20 hEq.symm).elim
        | exact (h12 hEq.symm).elim
    have hP3_mem : ∀ i : Fin 3, P3 i ∈ Def := fun i => by fin_cases i <;> assumption
    let A : Fin 3 → Finset X := fun i => Finset.univ.filter (fun x : X => G.paletteL φ x = P3 i)
    -- Color intersection sets C_omit m = P3 i ∩ P3 j for {i, j, m} = {0, 1, 2}
    let Comit : Fin 3 → Finset C := fun
      | 0 => P₁ ∩ P₂
      | 1 => P₀ ∩ P₂
      | 2 => P₀ ∩ P₁
    -- Every color c in P3 i belongs to a UNIQUE Comit m with m ≠ i!
    have hcol_disj : ∀ (c : C),
        ¬ (c ∈ P₀ ∧ c ∈ P₁ ∧ c ∈ P₂) := by
      intro c ⟨h0, h1, h2⟩
      obtain ⟨Q, _, _, hSc, _⟩ := hpair_of_col P₀ hP₀Def c h0
      have h1in : P₁ ∈ ({P₀, Q} : Finset (Finset C)) := by
        rw [← hSc]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP₁Def).1, h1⟩
      have h2in : P₂ ∈ ({P₀, Q} : Finset (Finset C)) := by
        rw [← hSc]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP₂Def).1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
      exact h12 ((h1in.resolve_left h10).trans (h2in.resolve_left h20).symm)
    have hP3_split : P₀ = (P₀ ∩ P₁) ∪ (P₀ ∩ P₂) ∧
        P₁ = (P₀ ∩ P₁) ∪ (P₁ ∩ P₂) ∧ P₂ = (P₀ ∩ P₂) ∪ (P₁ ∩ P₂) := by
      have hcover : ∀ i : Fin 3, ∀ c ∈ P3 i, ∃ j : Fin 3, j ≠ i ∧ c ∈ P3 j := by
        intro i c hc
        obtain ⟨Q, hQDef, hQne, hSc, _⟩ := hpair_of_col (P3 i) (hP3_mem i) c hc
        have hcQ : c ∈ Q := by
          have : Q ∈ PX.filter (fun R => c ∈ R) := by rw [hSc]; simp
          exact (Finset.mem_filter.mp this).2
        rw [hDef_triple] at hQDef
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQDef
        rcases hQDef with rfl | rfl | rfl
        · exact ⟨0, fun h => hQne (by rw [← h]; rfl), hcQ⟩
        · exact ⟨1, fun h => hQne (by rw [← h]; rfl), hcQ⟩
        · exact ⟨2, fun h => hQne (by rw [← h]; rfl), hcQ⟩
      refine ⟨?_, ?_, ?_⟩
      · ext c; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hc0; obtain ⟨j, hjne, hcj⟩ := hcover 0 c hc0
          fin_cases j
          · exact False.elim (hjne rfl)
          · exact Or.inl ⟨hc0, hcj⟩
          · exact Or.inr ⟨hc0, hcj⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · ext c; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hc1; obtain ⟨j, hjne, hcj⟩ := hcover 1 c hc1
          fin_cases j
          · exact Or.inl ⟨hcj, hc1⟩
          · exact False.elim (hjne rfl)
          · exact Or.inr ⟨hc1, hcj⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · ext c; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hc2; obtain ⟨j, hjne, hcj⟩ := hcover 2 c hc2
          fin_cases j
          · exact Or.inl ⟨hcj, hc2⟩
          · exact Or.inr ⟨hcj, hc2⟩
          · exact False.elim (hjne rfl)
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hComit_card : ∀ m : Fin 3, (Comit m).card = s := by
      have hcardP : ∀ i : Fin 3, (P3 i).card = 2 * s := fun i => by
        rw [← has]
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (hP3_mem i)).1 with ⟨x, _, hEq⟩
        rw [← hEq]
        exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
      have hc0 := hcardP 0; have hc1 := hcardP 1; have hc2 := hcardP 2
      dsimp only [P3] at hc0 hc1 hc2
      have h0 : (P₀ ∩ P₁).card + (P₀ ∩ P₂).card = 2 * s := by
        rw [← Finset.card_union_of_disjoint, ← hP3_split.1]; exact hc0
        rw [Finset.disjoint_left]; intro c h1 h2
        exact hcol_disj c ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have h1 : (P₀ ∩ P₁).card + (P₁ ∩ P₂).card = 2 * s := by
        rw [← Finset.card_union_of_disjoint, ← hP3_split.2.1]; exact hc1
        rw [Finset.disjoint_left]; intro c h1 h2
        exact hcol_disj c ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have h2 : (P₀ ∩ P₂).card + (P₁ ∩ P₂).card = 2 * s := by
        rw [← Finset.card_union_of_disjoint, ← hP3_split.2.2]; exact hc2
        rw [Finset.disjoint_left]; intro c h1 h2
        exact hcol_disj c ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h1).2⟩
      intro m; fin_cases m <;> dsimp [Comit] <;> omega
    let E_omit : Fin 3 → Finset E := fun m => Finset.univ.filter (fun e : E => φ e ∈ Comit m)
    have hX'_eq : ∀ x : X, x ∈ Finset.univ \ Finset.univ.biUnion Xpart ↔ ∃ i : Fin 3, x ∈ A i := by
      intro x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists, A,
        Finset.mem_filter]
      constructor
      · intro hnot
        have hdefx : G.paletteL φ x ∈ Def := by
          by_contra hnotD
          have hmemF : G.paletteL φ x ∈ Fulls :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hnotD⟩
          let i := eFull.symm ⟨G.paletteL φ x, hmemF⟩
          apply hnot i
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (eFull.apply_symm_apply ⟨G.paletteL φ x, hmemF⟩).symm⟩
        rw [hDef_triple] at hdefx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdefx
        rcases hdefx with h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
      · rintro ⟨i, hi⟩ j hxj
        have hmemF := (eFull j).2
        have hEq : (eFull j).1 = P3 i := (Finset.mem_filter.mp hxj).2.symm.trans hi
        exact (Finset.mem_sdiff.mp hmemF).2 (hEq.symm ▸ hP3_mem i)
    -- Disjointness between Fulls and Comit m
    have hComit_notFull : ∀ m : Fin 3, ∀ Q ∈ Fulls, Disjoint (Comit m) Q := by
      intro m Q hQ
      have hQPX := (Finset.mem_sdiff.mp hQ).1
      have hQfull := hFull_eq Q hQ
      fin_cases m <;> dsimp [Comit]
      · exact Disjoint.mono_left Finset.inter_subset_left
          ((full_class_properties G ha hG hφ hQPX hQfull).1 P₁ (Finset.mem_filter.mp hP₁Def).1
            (fun h => (Finset.mem_sdiff.mp hQ).2 (h ▸ hP₁Def))).symm
      · exact Disjoint.mono_left Finset.inter_subset_left
          ((full_class_properties G ha hG hφ hQPX hQfull).1 P₀ (Finset.mem_filter.mp hP₀Def).1
            (fun h => (Finset.mem_sdiff.mp hQ).2 (h ▸ hP₀Def))).symm
      · exact Disjoint.mono_left Finset.inter_subset_left
          ((full_class_properties G ha hG hφ hQPX hQfull).1 P₀ (Finset.mem_filter.mp hP₀Def).1
            (fun h => (Finset.mem_sdiff.mp hQ).2 (h ▸ hP₀Def))).symm
    refine ⟨Xpart, ?_, ?_, Or.inr ⟨A, E_omit, ?_, hX'_eq, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i j hij
      rw [Finset.disjoint_left]; intro x hx1 hx2; apply hij
      exact eFull.injective (Subtype.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
    · intro i
      have hmem := (eFull i).2
      rw [← has]
      exact (full_class_properties G ha hG hφ (Finset.mem_sdiff.mp hmem).1 (hFull_eq _ hmem)).2.2
    · intro i j hij
      rw [Finset.disjoint_left]; intro x hx1 hx2; apply hij
      exact hP3_inj ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    · intro i j hij
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      fin_cases i <;> fin_cases j <;> simp only [Comit, Finset.mem_inter] at h1 h2
      all_goals try exact hij rfl
      all_goals exact hcol_disj (φ e) ⟨by tauto, by tauto, by tauto⟩
    · intro e
      rw [hX'_eq (G.left e)]
      constructor
      · rintro ⟨i, hi⟩
        have hce : φ e ∈ P3 i := by
          rw [← (Finset.mem_filter.mp hi).2]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        fin_cases i
        · dsimp only [P3] at hce; rw [hP3_split.1] at hce
          rcases Finset.mem_union.mp hce with h | h
          · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        · dsimp only [P3] at hce; rw [hP3_split.2.1] at hce
          rcases Finset.mem_union.mp hce with h | h
          · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        · dsimp only [P3] at hce; rw [hP3_split.2.2] at hce
          rcases Finset.mem_union.mp hce with h | h
          · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · rintro ⟨m, hm⟩
        have hcm := (Finset.mem_filter.mp hm).2
        have hcL : φ e ∈ G.paletteL φ (G.left e) :=
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        have hdefL : G.paletteL φ (G.left e) ∈ Def := by
          by_contra hnotD
          have hmemF : G.paletteL φ (G.left e) ∈ Fulls :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotD⟩
          exact Finset.disjoint_left.mp (hComit_notFull m _ hmemF) hcm hcL
        rw [hDef_triple] at hdefL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdefL
        rcases hdefL with h | h | h
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · intro m e he hmA
      have hcm := (Finset.mem_filter.mp he).2
      have hcL : φ e ∈ P3 m := by
        rw [← (Finset.mem_filter.mp hmA).2]
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      fin_cases m <;> simp only [Comit, P3, Finset.mem_inter] at hcm hcL <;>
        exact hcol_disj (φ e) ⟨by tauto, by tauto, by tauto⟩
    · -- ∀ m x, x ∈ X' → x ∉ A m → subDegL (E_omit m) x = s
      intro m x hxX' hxnAm
      obtain ⟨i, hi⟩ := (hX'_eq x).mp hxX'
      have hxpal : G.paletteL φ x = P3 i := (Finset.mem_filter.mp hi).2
      have hne : i ≠ m := fun h => hxnAm (h ▸ hi)
      have hCsub : Comit m ⊆ P3 i := by
        fin_cases m <;> fin_cases i <;> try exact False.elim (hne rfl)
        all_goals dsimp [Comit, P3]; first | exact Finset.inter_subset_left | exact Finset.inter_subset_right
      rw [← hComit_card m]
      unfold BipMultigraph.subDegL
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      · intro e₁ he₁ e₂ he₂ hEq
        by_contra hneE
        exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hneE
          (Or.inl ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)) hEq
      · intro c hc
        have hcP : c ∈ G.paletteL φ x := hxpal.symm ▸ hCsub hc
        rcases Finset.mem_image.mp hcP with ⟨e, he, hφe⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe.symm ▸ hc⟩,
          (Finset.mem_filter.mp he).2⟩, hφe⟩
    · -- ∀ m y, subDegR (E_omit m) y = s
      intro m y
      rw [← hComit_card m]
      unfold BipMultigraph.subDegR
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      · intro e₁ he₁ e₂ he₂ hEq
        by_contra hneE
        exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hneE
          (Or.inr ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)) hEq
      · intro c hc
        -- Every color c ∈ Comit m appears at EVERY y ∈ Y (since pY = 1 and c appears in P3)!
        have hcY : c ∈ G.paletteR φ y := by
          have hexP : ∃ P ∈ PX, c ∈ P := by
            fin_cases m <;> dsimp [Comit] at hc
            · exact ⟨P₁, (Finset.mem_filter.mp hP₁Def).1, (Finset.mem_inter.mp hc).1⟩
            · exact ⟨P₀, (Finset.mem_filter.mp hP₀Def).1, (Finset.mem_inter.mp hc).1⟩
            · exact ⟨P₀, (Finset.mem_filter.mp hP₀Def).1, (Finset.mem_inter.mp hc).1⟩
          rcases hexP with ⟨P, hPPX, hcP⟩
          rcases Finset.mem_image.mp hPPX with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hcP with ⟨e, _, rfl⟩
          have hEqR : G.paletteR φ y = G.paletteR φ (G.right e) :=
            Finset.card_le_one.mp hPY1.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [hEqR]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        rcases Finset.mem_image.mp hcY with ⟨e, he, hφe⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe.symm ▸ hc⟩,
          (Finset.mem_filter.mp he).2⟩, hφe⟩

/-- Theorem 4(2a): Universal lower bounds `š(G) ≥ k + 2` for `a ∤ b` and `š(G) ≥ k + 3` for `a ∤ 2b`. -/
theorem theorem_4_nonintegral_lower_bounds (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hndiv : ¬ (a ∣ b))
    (G : BipMultigraph X Y E) (hG : G.IsBiregular a b) :
    let k := (b + a - 1) / a
    k + 2 ≤ G.paletteIndex ∧ (¬ (a ∣ 2 * b) → k + 3 ≤ G.paletteIndex) := by
  dsimp only
  set k := (b + a - 1) / a
  obtain ⟨n₀, φ₀, hφ₀, hcard₀⟩ := exists_coloring_paletteIndex G
  obtain ⟨hge, heq⟩ := theorem_4_nonintegral_core a b ha hab hndiv G hG φ₀ hφ₀
  rw [hcard₀] at hge heq
  refine ⟨hge, fun hnd2 => ?_⟩
  by_contra hlt
  have hEq2 : G.paletteIndex = k + 2 := by omega
  obtain ⟨h2b, _⟩ := heq hEq2
  exact hnd2 ⟨2 * k - 1, by rw [h2b, mul_comm]⟩

/-- Immediate consequence: `5 ≤ G.paletteIndex` for every `(3, 5)`-biregular multigraph! -/
theorem paletteIndex_ge_five_of_35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    5 ≤ G.paletteIndex := by
  have h := (theorem_4_nonintegral_lower_bounds 3 5 (by omega) (by omega) (by decide) G hG).2 (by decide)
  norm_num at h
  exact h

end Theorem4NonIntegral
end PaletteIndexBiregular
