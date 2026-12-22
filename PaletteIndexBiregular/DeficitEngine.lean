/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Palette multiplicities, deficits and regular subpart colorings -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

section DeficitEngine

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Class multiplicity `m(P) = |{x ∈ X | paletteL φ x = P}|`. -/
noncomputable def palMultL {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (P : Finset C) : ℕ :=
  (Finset.univ.filter (fun x : X => G.paletteL φ x = P)).card

/-- Class multiplicity on `Y`: `|{y ∈ Y | paletteR φ y = R}|`. -/
noncomputable def palMultR {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (R : Finset C) : ℕ :=
  (Finset.univ.filter (fun y : Y => G.paletteR φ y = R)).card

lemma sum_palMultL {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) :
    ∑ P ∈ Finset.univ.image (G.paletteL φ), palMultL G φ P = Fintype.card X := by
  unfold palMultL
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset X) (Finset.univ.image (G.paletteL φ)) (G.paletteL φ)
  have hf : Finset.univ.filter (fun x : X => G.paletteL φ x ∈ Finset.univ.image (G.paletteL φ)) =
      Finset.univ := by ext x; simp
  rw [hf, Finset.card_univ] at h
  exact h

lemma sum_palMultR {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) :
    ∑ R ∈ Finset.univ.image (G.paletteR φ), palMultR G φ R = Fintype.card Y := by
  unfold palMultR
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset Y) (Finset.univ.image (G.paletteR φ)) (G.paletteR φ)
  have hf : Finset.univ.filter (fun y : Y => G.paletteR φ y ∈ Finset.univ.image (G.paletteR φ)) =
      Finset.univ := by ext y; simp
  rw [hf, Finset.card_univ] at h
  exact h

lemma color_freq_eq_sum_palMultL {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (c : C) :
    (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card =
      ∑ P ∈ (Finset.univ.image (G.paletteL φ)).filter (fun P => c ∈ P), palMultL G φ P := by
  symm
  let PX := Finset.univ.image (G.paletteL φ)
  have h1 := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x))
    (PX.filter (fun P => c ∈ P)) (G.paletteL φ)
  have hf : (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).filter
      (fun x => G.paletteL φ x ∈ PX.filter (fun P => c ∈ P)) =
      Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, PX, Finset.mem_image]
    tauto
  rw [hf] at h1; rw [← h1]
  apply Finset.sum_congr rfl; intro P hP
  have hcP := (Finset.mem_filter.mp hP).2
  unfold palMultL; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ hcP, h⟩, fun h => h.2⟩

lemma color_freq_eq_sum_palMultR {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (c : C) :
    (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card =
      ∑ R ∈ (Finset.univ.image (G.paletteR φ)).filter (fun R => c ∈ R), palMultR G φ R := by
  symm
  let PY := Finset.univ.image (G.paletteR φ)
  have h1 := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y))
    (PY.filter (fun R => c ∈ R)) (G.paletteR φ)
  have hf : (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).filter
      (fun y => G.paletteR φ y ∈ PY.filter (fun R => c ∈ R)) =
      Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, PY, Finset.mem_image]
    tauto
  rw [hf] at h1; rw [← h1]
  apply Finset.sum_congr rfl; intro R hR
  have hcR := (Finset.mem_filter.mp hR).2
  unfold palMultR; congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ hcR, h⟩, fun h => h.2⟩

lemma color_freq_left_eq_right {C : Type*} (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) (c : C) :
    (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card =
    (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card := by
  rw [color_class_card_eq_left G hφ c, color_class_card_eq_right G hφ c]

lemma palMultL_pos {C : Type*} (G : BipMultigraph X Y E) (φ : E → C)
    {P : Finset C} (hP : P ∈ Finset.univ.image (G.paletteL φ)) :
    0 < palMultL G φ P := by
  rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma palMultR_pos {C : Type*} (G : BipMultigraph X Y E) (φ : E → C)
    {R : Finset C} (hR : R ∈ Finset.univ.image (G.paletteR φ)) :
    0 < palMultR G φ R := by
  rcases Finset.mem_image.mp hR with ⟨y, _, rfl⟩
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma palMultL_le_card_Y {C : Type*} (G : BipMultigraph X Y E) {a b : ℕ}
    (ha : 1 ≤ a) (hG : G.IsBiregular a b) {φ : E → C} (hφ : G.IsProperColoring φ)
    {P : Finset C} (hP : P ∈ Finset.univ.image (G.paletteL φ)) :
    palMultL G φ P ≤ Fintype.card Y := by
  rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
  have hcard : (G.paletteL φ x).card = a := (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G.paletteL φ x).card)
  calc palMultL G φ (G.paletteL φ x)
      ≤ ∑ Q ∈ (Finset.univ.image (G.paletteL φ)).filter (fun Q => c ∈ Q), palMultL G φ Q :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hc⟩)
    _ = (Finset.univ.filter (fun x' : X => c ∈ G.paletteL φ x')).card :=
          (color_freq_eq_sum_palMultL G φ c).symm
    _ = (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card :=
          color_freq_left_eq_right G hφ c
    _ ≤ Fintype.card Y := Finset.card_filter_le _ _

/-- **Deficit Sharing Principle:** For any subset `S` of `X`-palettes all containing color `c`,
`(S.card - 1) * |Y| ≤ ∑ P ∈ S, (|Y| - palMultL G φ P)`. -/
lemma deficit_sharing {C : Type*} (G : BipMultigraph X Y E) {a b : ℕ}
    (ha : 1 ≤ a) (hG : G.IsBiregular a b) {φ : E → C} (hφ : G.IsProperColoring φ)
    {S : Finset (Finset C)} (hSsub : S ⊆ Finset.univ.image (G.paletteL φ))
    {c : C} (hc : ∀ P ∈ S, c ∈ P) :
    (S.card - 1) * Fintype.card Y ≤ ∑ P ∈ S, (Fintype.card Y - palMultL G φ P) := by
  have hsum_le : ∑ P ∈ S, palMultL G φ P ≤ Fintype.card Y := by
    have hsub : S ⊆ (Finset.univ.image (G.paletteL φ)).filter (fun P => c ∈ P) :=
      fun P hP => Finset.mem_filter.mpr ⟨hSsub hP, hc P hP⟩
    calc ∑ P ∈ S, palMultL G φ P
        ≤ ∑ P ∈ (Finset.univ.image (G.paletteL φ)).filter (fun P => c ∈ P), palMultL G φ P :=
            Finset.sum_le_sum_of_subset hsub
      _ = (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card :=
            (color_freq_eq_sum_palMultL G φ c).symm
      _ = (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card :=
            color_freq_left_eq_right G hφ c
      _ ≤ Fintype.card Y := Finset.card_filter_le _ _
  have hadd : (∑ P ∈ S, (Fintype.card Y - palMultL G φ P)) + (∑ P ∈ S, palMultL G φ P) =
      S.card * Fintype.card Y := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ P ∈ S, (Fintype.card Y - palMultL G φ P) + palMultL G φ P = Fintype.card Y :=
      fun P hP => Nat.sub_add_cancel (palMultL_le_card_Y G ha hG hφ (hSsub hP))
    rw [Finset.sum_congr rfl h1]; simp
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · have hmul : (S.card - 1) * Fintype.card Y + Fintype.card Y = S.card * Fintype.card Y := by
      cases hcS : S.card with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega

/-- A full `X`-palette class (`palMultL G φ P = |Y|`) is disjoint from all other `X`-palettes,
appears at every `y ∈ Y`, and its vertex class `X_P` satisfies `G.IsRegularSubPart a X_P`. -/
lemma full_class_properties {C : Type*} (G : BipMultigraph X Y E) {a b : ℕ}
    (ha : 1 ≤ a) (hG : G.IsBiregular a b) {φ : E → C} (hφ : G.IsProperColoring φ)
    {P : Finset C} (hP : P ∈ Finset.univ.image (G.paletteL φ))
    (hfull : palMultL G φ P = Fintype.card Y) :
    (∀ Q ∈ Finset.univ.image (G.paletteL φ), Q ≠ P → Disjoint P Q) ∧
    (∀ c ∈ P, ∀ y : Y, c ∈ G.paletteR φ y) ∧
    G.IsRegularSubPart a (Finset.univ.filter (fun x : X => G.paletteL φ x = P)) := by
  have hPcard : P.card = a := by
    rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
    exact (card_paletteL_of_proper G hφ x).trans (hG.2.2.1 x)
  have hdisj : ∀ Q ∈ Finset.univ.image (G.paletteL φ), Q ≠ P → Disjoint P Q := by
    intro Q hQ hne
    rw [Finset.disjoint_left]; intro c hcP hcQ
    have h1 : palMultL G φ P + palMultL G φ Q ≤ Fintype.card Y := by
      have hsub : ({P, Q} : Finset (Finset C)) ⊆
          (Finset.univ.image (G.paletteL φ)).filter (fun R => c ∈ R) := by
        intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR'
        · exact Finset.mem_filter.mpr ⟨hP, hcP⟩
        · rw [Finset.mem_singleton.mp hR']; exact Finset.mem_filter.mpr ⟨hQ, hcQ⟩
      calc palMultL G φ P + palMultL G φ Q
          = ∑ R ∈ ({P, Q} : Finset (Finset C)), palMultL G φ R := (Finset.sum_pair hne.symm).symm
        _ ≤ ∑ R ∈ (Finset.univ.image (G.paletteL φ)).filter (fun R => c ∈ R), palMultL G φ R :=
            Finset.sum_le_sum_of_subset hsub
        _ = (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card := (color_freq_eq_sum_palMultL G φ c).symm
        _ = (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card := color_freq_left_eq_right G hφ c
        _ ≤ Fintype.card Y := Finset.card_filter_le _ _
    have hpos := palMultL_pos G φ hQ
    omega
  have hallY : ∀ c ∈ P, ∀ y : Y, c ∈ G.paletteR φ y := by
    intro c hcP y
    have hge : Fintype.card Y ≤ (Finset.univ.filter (fun y' : Y => c ∈ G.paletteR φ y')).card := by
      rw [← color_freq_left_eq_right G hφ c, color_freq_eq_sum_palMultL G φ c, ← hfull]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hP, hcP⟩)
    have hEq := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _) hge)
    have hy : y ∈ Finset.univ.filter (fun y' : Y => c ∈ G.paletteR φ y') := by rw [hEq]; exact Finset.mem_univ y
    exact (Finset.mem_filter.mp hy).2
  refine ⟨hdisj, hallY, ?_⟩
  intro y
  rw [← hPcard]
  refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨heL, _⟩
    have hPe := (Finset.mem_filter.mp heL).2
    rw [← hPe]
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro e₁ he₁ e₂ he₂ hEq
    by_contra hne
    exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne
      (Or.inr ((Finset.mem_filter.mp he₁).2.2.trans (Finset.mem_filter.mp he₂).2.2.symm)) hEq
  · intro c hcP
    have hcy := hallY c hcP y
    rcases Finset.mem_image.mp hcy with ⟨e, he, hφe⟩
    have heR := (Finset.mem_filter.mp he).2
    have hcx : c ∈ G.paletteL φ (G.left e) :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hφe⟩
    have hPalEq : G.paletteL φ (G.left e) = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hne) hcP hcx
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPalEq⟩, heR⟩, hφe⟩

/-- Total deficit identity: `a * ∑_{P ∈ PX} (|Y| - m(P)) = (a * |PX| - b) * |Y|`. -/
lemma sum_deficit_identity {C : Type*} (G : BipMultigraph X Y E) {a b : ℕ}
    (ha : 1 ≤ a) (hG : G.IsBiregular a b) {φ : E → C} (hφ : G.IsProperColoring φ) :
    let PX := Finset.univ.image (G.paletteL φ)
    b ≤ a * PX.card ∧
    a * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + b * Fintype.card Y =
      a * PX.card * Fintype.card Y := by
  dsimp only
  let PX := Finset.univ.image (G.paletteL φ)
  have hadd : (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + Fintype.card X =
      PX.card * Fintype.card Y := by
    rw [← sum_palMultL G φ, ← Finset.sum_add_distrib]
    have h1 : ∀ P ∈ PX, (Fintype.card Y - palMultL G φ P) + palMultL G φ P = Fintype.card Y :=
      fun P hP => Nat.sub_add_cancel (palMultL_le_card_Y G ha hG hφ hP)
    rw [Finset.sum_congr rfl h1]; simp
  have hcardEq := biregular_card_eq G hG
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr hG.2.1
  have hmul : a * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + b * Fintype.card Y =
      a * PX.card * Fintype.card Y := by
    calc a * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + b * Fintype.card Y
        = a * (∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + a * Fintype.card X := by rw [hcardEq]
      _ = a * ((∑ P ∈ PX, (Fintype.card Y - palMultL G φ P)) + Fintype.card X) := by ring
      _ = a * (PX.card * Fintype.card Y) := by rw [hadd]
      _ = a * PX.card * Fintype.card Y := by ring
  refine ⟨?_, hmul⟩
  have hle : b * Fintype.card Y ≤ a * PX.card * Fintype.card Y := by omega
  exact Nat.le_of_mul_le_mul_right hle hYpos

/-- Helper: König coloring of a regular `a`-subpart `S ⊆ X` with `a` colors gives every `x ∈ S`
and every `y ∈ Y` the full palette `Fin a`. -/
lemma konig_regular_subpart (G : BipMultigraph X Y E) {a b : ℕ}
    (hG : G.IsBiregular a b) {S : Finset X} (hS : G.IsRegularSubPart a S) :
    ∃ φ : { e : E // G.left e ∈ S } → Fin a,
      (∀ e₁ e₂ : { e : E // G.left e ∈ S }, e₁ ≠ e₂ →
        (G.left e₁.1 = G.left e₂.1 ∨ G.right e₁.1 = G.right e₂.1) → φ e₁ ≠ φ e₂) ∧
      (∀ x ∈ S, ∀ c : Fin a, ∃ e : { e : E // G.left e ∈ S }, G.left e.1 = x ∧ φ e = c) ∧
      (∀ y : Y, ∀ c : Fin a, ∃ e : { e : E // G.left e ∈ S }, G.right e.1 = y ∧ φ e = c) := by
  let ES := Finset.univ.filter (fun e : E => G.left e ∈ S)
  have hL : ∀ x : X, G.subDegL ES x ≤ a := fun x => by
    have hle : G.subDegL ES x ≤ G.degL x :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    rw [hG.2.2.1 x] at hle; exact hle
  have hR : ∀ y : Y, G.subDegR ES y ≤ a := fun y => by
    have hEq : G.subDegR ES y = (Finset.univ.filter (fun e : E => G.left e ∈ S ∧ G.right e = y)).card := by
      unfold BipMultigraph.subDegR; congr 1; ext e; simp [ES]
    rw [hEq, hS y]
  obtain ⟨φ0, hφ0⟩ := konig_subgraph_coloring G ES a hL hR
  let φ : { e : E // G.left e ∈ S } → Fin a := fun e => φ0 ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
  have hprop : ∀ e₁ e₂ : { e : E // G.left e ∈ S }, e₁ ≠ e₂ →
      (G.left e₁.1 = G.left e₂.1 ∨ G.right e₁.1 = G.right e₂.1) → φ e₁ ≠ φ e₂ := fun e₁ e₂ hne hor =>
    hφ0 ⟨e₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁.2⟩⟩
      ⟨e₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂.2⟩⟩
      (fun h => hne (Subtype.ext (congrArg (fun e : {e : E // e ∈ ES} => e.val) h))) hor
  refine ⟨φ, hprop, ?_, ?_⟩
  · intro x hx c
    let incX := (Finset.univ : Finset { e : E // G.left e ∈ S }).filter (fun e => G.left e.1 = x)
    have hcard : incX.card = a := by
      rw [← hG.2.2.1 x]
      unfold BipMultigraph.degL BipMultigraph.subDegL
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e he
        have heL := (Finset.mem_filter.mp he).2
        exact ⟨⟨e, heL.symm ▸ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, rfl⟩
    have himg : (incX.image φ).card = a := by
      rw [Finset.card_image_of_injOn, hcard]
      intro e₁ he₁ e₂ he₂ hEq
      by_contra hne
      exact hprop e₁ e₂ hne (Or.inl ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)) hEq
    have hEq := Finset.eq_univ_of_card (incX.image φ) (by simpa using himg)
    have hc : c ∈ incX.image φ := by rw [hEq]; exact Finset.mem_univ c
    rcases Finset.mem_image.mp hc with ⟨e, he, hφe⟩
    exact ⟨e, (Finset.mem_filter.mp he).2, hφe⟩
  · intro y c
    let incY := (Finset.univ : Finset { e : E // G.left e ∈ S }).filter (fun e => G.right e.1 = y)
    have hcard : incY.card = a := by
      rw [← hS y]
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.mp he).2⟩
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨heS, heR⟩
        exact ⟨⟨e, heS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
    have himg : (incY.image φ).card = a := by
      rw [Finset.card_image_of_injOn, hcard]
      intro e₁ he₁ e₂ he₂ hEq
      by_contra hne
      exact hprop e₁ e₂ hne (Or.inr ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)) hEq
    have hEq := Finset.eq_univ_of_card (incY.image φ) (by simpa using himg)
    have hc : c ∈ incY.image φ := by rw [hEq]; exact Finset.mem_univ c
    rcases Finset.mem_image.mp hc with ⟨e, he, hφe⟩
    exact ⟨e, (Finset.mem_filter.mp he).2, hφe⟩

end DeficitEngine

end PaletteIndexBiregular
