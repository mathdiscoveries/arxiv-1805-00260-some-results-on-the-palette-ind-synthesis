/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.Theorem2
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

/-! # Missing pairs in five-colorings -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

section Corollary21

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Helper: in any proper `5`-edge-coloring of a `(3, 5)`-biregular multigraph, every `y ∈ Y`
receives all `5` colors (`Finset.univ`), and every `x ∈ X` misses a unique unordered pair of
distinct colors. -/
lemma palette5_basic (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (φ : E → Fin 5) (hφ : G.IsProperColoring φ) :
    3 ∣ Fintype.card Y ∧
    (∀ y : Y, G.paletteR φ y = Finset.univ) ∧
    (∀ x : X, (Finset.univ \ G.paletteL φ x).card = 2) ∧
    (∀ c : Fin 5, (Finset.univ.filter (fun x : X => c ∉ G.paletteL φ x)).card =
      2 * (Fintype.card Y / 3)) ∧
    (∀ c : Fin 5, ∑ d ∈ Finset.univ.erase c, G.missingPairCount φ c d =
      2 * (Fintype.card Y / 3)) := by
  have hdc : 3 * Fintype.card X = 5 * Fintype.card Y := biregular_card_eq G hG
  have h3dvd : 3 ∣ Fintype.card Y := by
    have : 3 ∣ 5 * Fintype.card Y := ⟨Fintype.card X, by omega⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 5) this)
  have hq : Fintype.card Y = 3 * (Fintype.card Y / 3) := (Nat.mul_div_cancel' h3dvd).symm
  have hXeq : Fintype.card X = 5 * (Fintype.card Y / 3) := by omega
  have hallY : ∀ y : Y, G.paletteR φ y = Finset.univ := fun y =>
    Finset.eq_univ_of_card _ (by
      rw [(card_paletteR_of_proper G hφ y).trans (hG.2.2.2 y), Fintype.card_fin])
  have hmiss2 : ∀ x : X, (Finset.univ \ G.paletteL φ x).card = 2 := fun x => by
    have h3 : (G.paletteL φ x).card = 3 := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
  have hmiss_c : ∀ c : Fin 5,
      (Finset.univ.filter (fun x : X => c ∉ G.paletteL φ x)).card =
      2 * (Fintype.card Y / 3) := by
    intro c
    have hseen : (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card = Fintype.card Y := by
      refine Eq.trans ?_ ((color_freq_left_eq_right G hφ c).trans ?_)
      · apply congrArg Finset.card
        ext x; simp only [Finset.mem_filter]
      · refine Eq.trans ?_ (Finset.card_univ : (Finset.univ : Finset Y).card = _)
        apply congrArg Finset.card
        ext y; simp [hallY]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset X)) (p := fun x => c ∈ G.paletteL φ x)
    rw [hseen, Finset.card_univ] at hpart
    omega
  have hsum_pair : ∀ c : Fin 5, ∑ d ∈ Finset.univ.erase c, G.missingPairCount φ c d =
      2 * (Fintype.card Y / 3) := by
    intro c
    rw [← hmiss_c c]
    unfold BipMultigraph.missingPairCount
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hc : c ∉ G.paletteL φ x
    · rw [ite_eq_left hc]
      have hcard1 : ((Finset.univ.erase c).filter (fun d => d ∉ G.paletteL φ x)).card = 1 := by
        have hEq : (Finset.univ.erase c).filter (fun d => d ∉ G.paletteL φ x) =
            (Finset.univ \ G.paletteL φ x).erase c := by
          ext d; simp [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩), hmiss2 x]
      simpa only [hc, not_false_eq_true, true_and, Finset.card_filter] using hcard1
    · simp [hc]
  exact ⟨h3dvd, hallY, hmiss2, hmiss_c, hsum_pair⟩

/-- Helper: in any proper `5`-coloring, the number of `X`-palettes equals half the sum of degrees
in the missing-pair support graph `L` on `Fin 5`. -/
lemma palette5_support_edges (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (φ : E → Fin 5) (hφ : G.IsProperColoring φ) :
    let PX := Finset.univ.image (G.paletteL φ)
    let adj : Fin 5 → Fin 5 → Prop := fun c d => c ≠ d ∧ 0 < G.missingPairCount φ c d
    (G.palettes φ).card = PX.card + 1 ∧
    ∑ c : Fin 5, (Finset.univ.filter (fun d => adj c d)).card = 2 * PX.card := by
  dsimp only
  let PX := Finset.univ.image (G.paletteL φ)
  let adj : Fin 5 → Fin 5 → Prop := fun c d => c ≠ d ∧ 0 < G.missingPairCount φ c d
  obtain ⟨_, hallY, hmiss2, _, _⟩ := palette5_basic G hG φ hφ
  have hPY : Finset.univ.image (G.paletteR φ) = {Finset.univ} := by
    ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl⟩; exact hallY y
    · rintro rfl; obtain ⟨y0⟩ := hG.2.1; exact ⟨y0, hallY y0⟩
  have hnotmem : (Finset.univ : Finset (Fin 5)) ∉ PX := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
    have h3 : (G.paletteL φ x).card = 3 := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
    rw [hEq, Finset.card_univ, Fintype.card_fin] at h3; omega
  have hpal : (G.palettes φ).card = PX.card + 1 := by
    have hu : G.palettes φ = PX ∪ Finset.univ.image (G.paletteR φ) := by
      rw [palettes_eq_union]
      ext P; simp only [PX, Finset.mem_union, Finset.mem_image]
    rw [hu, hPY, Finset.union_singleton, Finset.card_insert_of_notMem hnotmem]
  -- Ordered pairs (c, d) with adj c d biject with (P ∈ PX, c ∈ univ \ P) since each P misses 2 colors!
  have hdeg_sum : ∑ c : Fin 5, (Finset.univ.filter (fun d => adj c d)).card = 2 * PX.card := by
    have hbij : ∑ c : Fin 5, (Finset.univ.filter (fun d => adj c d)).card =
        ∑ P ∈ PX, (Finset.univ \ P).card := by
      -- For each P ∈ PX and each c ∈ univ \ P, there is a unique d ∈ (univ \ P).erase c,
      -- and conversely each (c, d) with adj c d determines P = univ \ {c, d} ∈ PX!
      have h1 : ∀ c : Fin 5,
          (Finset.univ.filter (fun d => adj c d)).card =
          (PX.filter (fun P => c ∉ P)).card := by
        intro c
        refine Finset.card_bij (fun d _ => Finset.univ \ ({c, d} : Finset (Fin 5))) ?_ ?_ ?_
        · intro d hd
          rcases (Finset.mem_filter.mp hd).2 with ⟨hcd, hpos⟩
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          rcases (Finset.mem_filter.mp hx).2 with ⟨hc, hd'⟩
          have hsub : ({c, d} : Finset (Fin 5)) ⊆ Finset.univ \ G.paletteL φ x := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩
            · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd'⟩
          have hmissEq : ({c, d} : Finset (Fin 5)) = Finset.univ \ G.paletteL φ x :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hcd, hmiss2 x])
          have hPeq : Finset.univ \ ({c, d} : Finset (Fin 5)) = G.paletteL φ x := by
            rw [hmissEq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
          rw [hPeq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hc⟩
        · intro d₁ hd₁ d₂ hd₂ hEq
          have hne1 : c ≠ d₁ := (Finset.mem_filter.mp hd₁).2.1
          have hne2 : c ≠ d₂ := (Finset.mem_filter.mp hd₂).2.1
          have hpair : ({c, d₁} : Finset (Fin 5)) = {c, d₂} := by
            have := congrArg (fun S => Finset.univ \ S) hEq
            simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
          have hd1_in : d₁ ∈ ({c, d₂} : Finset (Fin 5)) := by rw [← hpair]; simp
          rcases Finset.mem_insert.mp hd1_in with h | h
          · exact False.elim (hne1 h.symm)
          · exact Finset.mem_singleton.mp h
        · intro P hP
          rcases Finset.mem_filter.mp hP with ⟨hPPX, hcnP⟩
          rcases Finset.mem_image.mp hPPX with ⟨x, _, rfl⟩
          have hgt1 : 1 < (Finset.univ \ G.paletteL φ x).card := by rw [hmiss2 x]; omega
          obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne hgt1 c
          have hdn : d ∉ G.paletteL φ x := (Finset.mem_sdiff.mp hd).2
          have hsub : ({c, d} : Finset (Fin 5)) = Finset.univ \ G.paletteL φ x :=
            Finset.eq_of_subset_of_card_le (by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnP⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdn⟩)
              (by rw [Finset.card_pair hdc.symm, hmiss2 x])
          refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc.symm,
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnP, hdn⟩⟩⟩, ?_⟩
          rw [hsub, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      rw [Finset.sum_congr rfl (fun c _ => h1 c)]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro P _
      have : (Finset.univ \ P).card = (Finset.univ.filter (fun c => c ∉ P)).card := by
        congr 1; ext c; simp [Finset.mem_sdiff]
      rw [this, Finset.card_filter]
    rw [hbij]
    have hterm : ∀ P ∈ PX, (Finset.univ \ P).card = 2 := fun P hP => by
      rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩; exact hmiss2 x
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hpal, hdeg_sum⟩

/-- Helper: build an explicit `Equiv.Perm (Fin 5)` from 5 pairwise distinct elements. -/
lemma exists_perm5_of_distinct (a₀ a₁ a₂ a₃ a₄ : Fin 5)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    ∃ σ : Equiv.Perm (Fin 5),
      σ 0 = a₀ ∧ σ 1 = a₁ ∧ σ 2 = a₂ ∧ σ 3 = a₃ ∧ σ 4 = a₄ := by
  let f : Fin 5 → Fin 5 := ![a₀, a₁, a₂, a₃, a₄]
  have hinj : Function.Injective f := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  exact ⟨σ, rfl, rfl, rfl, rfl, rfl⟩

end Corollary21
end PaletteIndexBiregular
