/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FactorBound
public import PaletteIndexBiregular.TwoThree

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

set_option maxHeartbeats 1100000

lemma no_five_palettes {C : Type*} (a : ℕ) (ha57 : a = 5 ∨ a = 7)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular a (a+2))
    (φ : E → C) (hφ : G.IsProperColoring φ) (hcard5 : (G.palettes φ).card = 5) : False := by
  let PX := Finset.univ.image (G.paletteL φ)
  let PY := Finset.univ.image (G.paletteR φ)
  have hdisjXY : Disjoint PX PY := by
    rw [Finset.disjoint_left]; intro S hSX hSY
    rcases Finset.mem_image.mp hSX with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hSY with ⟨y, _, hEq⟩
    have h1 := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    have h2 := (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
    rw [hEq] at h2; omega
  have hsum_card : PX.card + PY.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisjXY, ← hcard5, palettes_eq_union]
    <;> rfl
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  have hdc : a * Fintype.card X = (a + 2) * Fintype.card Y := biregular_card_eq G hG
  have hPY_pos : 1 ≤ PY.card := by
    obtain ⟨y0⟩ := hG.2.1
    exact Finset.card_pos.mpr ⟨G.paletteR φ y0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hPX_ge2 : 2 ≤ PX.card := by
    have h1 : Fintype.card X ≤ PX.card * Fintype.card Y := by
      conv_lhs => rw [← sum_palMultL G φ]
      calc ∑ P ∈ PX, palMultL G φ P ≤ ∑ _P ∈ PX, Fintype.card Y :=
            Finset.sum_le_sum (fun P hP => palMultL_le_card_Y G (by omega) hG hφ hP)
        _ = PX.card * Fintype.card Y := by simp
    rcases ha57 with rfl | rfl <;> by_contra! hn <;> nlinarith
  have hP_card : ∀ P ∈ PX, P.card = a := fun P hP => by
    rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
    exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
  have hR_card : ∀ R ∈ PY, R.card = a + 2 := fun R hR => by
    rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
    exact (card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y)
  have hfreq_eq : ∀ c : C,
      ∑ P ∈ PX.filter (fun P => c ∈ P), palMultL G φ P =
      ∑ R ∈ PY.filter (fun R => c ∈ R), palMultR G φ R := fun c => by
    rw [← color_freq_eq_sum_palMultL G φ c, color_freq_left_eq_right G hφ c,
        color_freq_eq_sum_palMultR G φ c]
  have hcases : (PX.card = 4 ∧ PY.card = 1) ∨ (PX.card = 2 ∧ PY.card = 3) ∨
      (PX.card = 3 ∧ PY.card = 2) := by omega
  rcases hcases with ⟨hPX4, hPY1⟩ | ⟨hPX2, hPY3⟩ | ⟨hPX3, hPY2⟩
  · -- Case (4, 1): all colors live in the single Y-palette R₀ of size a + 2 = 2r + 1 -> contradicts Theorem 3(3a)!
    obtain ⟨R₀, hPYeq⟩ := Finset.card_eq_one.mp hPY1
    have hR0_mem : R₀ ∈ PY := by rw [hPYeq]; simp
    have hR0_card : R₀.card = a + 2 := hR_card R₀ hR0_mem
    let r := (a + 1) / 2
    have hr_val : 2 * r - 1 = a ∧ 2 * r + 1 = a + 2 ∧ 3 ≤ r := by rcases ha57 with rfl | rfl <;> decide
    let eR : { c : C // c ∈ R₀ } ≃ Fin (2 * r + 1) := Fintype.equivFinOfCardEq (by simp [hR0_card, hr_val.2.1])
    have hall_in_R0 : ∀ e : E, φ e ∈ R₀ := fun e => by
      have h1 : G.paletteR φ (G.right e) ∈ PY := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hPYeq, Finset.mem_singleton] at h1
      rw [← h1]
      simp only [BipMultigraph.paletteR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e,rfl,rfl⟩
    let φ' : E → Fin (2 * r + 1) := fun e => eR ⟨φ e, hall_in_R0 e⟩
    have hφ' : G.IsProperColoring φ' := fun e₁ e₂ hne hinc hEq =>
      hφ e₁ e₂ hne hinc (congrArg Subtype.val (eR.injective hEq))
    have hcard_eq : (G.palettes φ').card = (G.palettes φ).card := by
      let f : Fin (2 * r + 1) → C := fun c => (eR.symm c).1
      have hf_inj : Function.Injective f := fun c₁ c₂ hEq => eR.symm.injective (Subtype.ext hEq)
      have hcomp : f ∘ φ' = φ := funext (fun e => by simp [f, φ'])
      conv_rhs => rw [← hcomp]
      exact (palettes_card_comp_inj G φ' hf_inj).symm
    have hG' : G.IsBiregular (2 * r - 1) (2 * r + 1) := by rw [hr_val.1, hr_val.2.1]; exact hG
    have hlb := ((theorem_3_factor_lower_bound r (by omega) G hG').2 φ' hφ').2.1
    omega
  · apply forbid_two_three PX PY (palMultL G φ) (palMultR G φ) a (a+2)
      hPX2 hPY3 hP_card hR_card (fun _ => palMultL_pos G φ) (fun _ => palMultR_pos G φ) hfreq_eq
    · unfold PX PY
      rw [sum_palMultL, sum_palMultR]; exact hdc
    · omega
  · apply forbid_two_three PY PX (palMultR G φ) (palMultL G φ) (a+2) a
      hPY2 hPX3 hR_card hP_card (fun _ => palMultR_pos G φ) (fun _ => palMultL_pos G φ)
      (fun c => (hfreq_eq c).symm)
    · unfold PX PY
      rw [sum_palMultL, sum_palMultR]; exact hdc.symm
    · omega

/-- **Theorem 3(3b):** Unrestricted lower bound `š(G) ≥ 6` for `(5, 7)`- and `(7, 9)`-biregular
multigraphs (without restricting the color budget). -/
theorem paletteIndex_ge_six_of_57_or_79 (a : ℕ) (ha57 : a = 5 ∨ a = 7)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular a (a + 2)) :
    6 ≤ G.paletteIndex := by
  have hge5 : 5 ≤ G.paletteIndex := by
    have hndiv : ¬ (a ∣ a + 2) := by rcases ha57 with rfl | rfl <;> decide
    have hndiv2 : ¬ (a ∣ 2 * (a + 2)) := by rcases ha57 with rfl | rfl <;> decide
    have h := (theorem_4_nonintegral_lower_bounds a (a + 2) (by omega) (by omega) hndiv G hG).2 hndiv2
    have hk : (a + 2 + a - 1) / a = 2 := by rcases ha57 with rfl | rfl <;> decide
    rw [hk] at h; exact h
  by_contra hlt; push Not at hlt
  have hpi5 : G.paletteIndex = 5 := by omega
  obtain ⟨N, φ, hφ, hcard5⟩ := exists_coloring_paletteIndex G
  rw [hpi5] at hcard5
  exact no_five_palettes a ha57 G hG φ hφ hcard5

end PaletteIndexBiregular
