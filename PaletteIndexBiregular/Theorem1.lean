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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1: Unconditional MF-Subgraph and Cyclic Interval `5`-Coloring

Proves unconditionally in pure-kernel Lean 4 that every finite nonempty `(3, 5)`-biregular
bipartite loopless multigraph `G = (X, Y)` admits:
1. An admissible `Y`-saturating matching `M` with `Φ(M) ≤ 4|Y|`;
2. Local Lemma 1.1 (deletion gain and addition cost bounds for all three unfixed profiles);
3. Claim 1.2 via one shortest residual path per eligible endpoint pair;
4. An MF-subgraph `(M, B)` via Hoffman's bipartite subgraph theorem;
5. A cyclic interval `5`-coloring `φ : E → ZMod 5` producing at most `6` palettes (`š(G) ≤ 6`).
-/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1600000

-- Keep the decision procedure stored by the graph definitions when the
-- vertex or color type has a more specific instance at the use site.
private lemma memFiltered {α : Type*} {p : α → Prop} {d : DecidablePred p}
    {s : Finset α} {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter _ _ _ _ _

private lemma memMapped {α β : Type*} {d : DecidableEq β} {f : α → β}
    {s : Finset α} {b : β} : b ∈ @Finset.image α β d f s ↔ ∃ a ∈ s, f a = b :=
  @Finset.mem_image _ _ _ _ _ _

section Theorem1

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-! ## Helpers for Matching Degrees and Multiplicities -/

lemma sum_mult_left (G : BipMultigraph X Y E) (y : Y) :
    ∑ x : X, G.mult x y = G.degR y := by
  unfold BipMultigraph.mult BipMultigraph.degR BipMultigraph.subDegR
  have h1 := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun e : E => G.right e = y)) (Finset.univ : Finset X) G.left
  simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro x _
  congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

lemma sum_mult_right (G : BipMultigraph X Y E) (x : X) :
    ∑ y : Y, G.mult x y = G.degL x := by
  unfold BipMultigraph.mult BipMultigraph.degL BipMultigraph.subDegL
  have h1 := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun e : E => G.left e = x)) (Finset.univ : Finset Y) G.right
  simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro y _
  congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mult_le_degL (G : BipMultigraph X Y E) (x : X) (y : Y) : G.mult x y ≤ G.degL x := by
  rw [← sum_mult_right G x]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)

lemma mult_le_degR (G : BipMultigraph X Y E) (x : X) (y : Y) : G.mult x y ≤ G.degR y := by
  rw [← sum_mult_left G y]
  exact Finset.single_le_sum (f := fun x => G.mult x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

lemma isMatching_iff_subDeg (G : BipMultigraph X Y E) (M : Finset E) :
    (G.IsMatching M ∧ G.SaturatesY M) ↔
      (∀ x : X, G.subDegL M x ≤ 1) ∧ (∀ y : Y, G.subDegR M y = 1) := by
  constructor
  · rintro ⟨hM, hSat⟩
    constructor
    · intro x
      unfold BipMultigraph.subDegL
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      by_contra hne
      exact (hM e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne).1
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    · intro y
      unfold BipMultigraph.subDegR
      have hle : (M.filter (fun e => G.right e = y)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        by_contra hne
        exact (hM e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne).2
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
      obtain ⟨e, heM, heR⟩ := hSat y
      have hge : 1 ≤ (M.filter (fun e => G.right e = y)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, heR⟩⟩
      omega
  · rintro ⟨hL, hR⟩
    constructor
    · intro e₁ he₁ e₂ he₂ hne
      constructor
      · intro hEq
        have hsub : ({e₁, e₂} : Finset E) ⊆ M.filter (fun e => G.left e = G.left e₁) := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
          · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨he₂, hEq.symm⟩
        have h2 : 2 ≤ G.subDegL M (G.left e₁) := by
          calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
        have := hL (G.left e₁); omega
      · intro hEq
        have hsub : ({e₁, e₂} : Finset E) ⊆ M.filter (fun e => G.right e = G.right e₁) := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
          · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨he₂, hEq.symm⟩
        have h2 : 2 ≤ G.subDegR M (G.right e₁) := by
          calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
        have := hR (G.right e₁); omega
    · intro y
      have hpos : 0 < (M.filter (fun e => G.right e = y)).card := by
        unfold BipMultigraph.subDegR at hR; rw [hR y]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

lemma coversLeft_iff_subDegL_eq_one (G : BipMultigraph X Y E) {M : Finset E}
    (hL : ∀ x, G.subDegL M x ≤ 1) (x : X) :
    G.CoversLeft M x ↔ G.subDegL M x = 1 := by
  constructor
  · rintro ⟨e, heM, heL⟩
    have hpos : 1 ≤ G.subDegL M x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, heL⟩⟩
    have := hL x; omega
  · intro h1
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by unfold BipMultigraph.subDegL at h1; omega :
      0 < (M.filter (fun e => G.left e = x)).card)
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

/-! ## Step 1: Admissible Matching Initialization and `Φ(M) ≤ 4|Y|` -/

lemma potentialAt35_le_four (G : BipMultigraph X Y E) (y : Y) (d : ℕ) :
    G.potentialAt35 y d ≤ 4 := by
  unfold BipMultigraph.potentialAt35
  split_ifs <;> split <;> decide

theorem potential35_le_four_card_Y (G : BipMultigraph X Y E) (M : Finset E) :
    G.potential35 M ≤ 4 * Fintype.card Y := by
  unfold BipMultigraph.potential35
  calc ∑ y ∈ Finset.univ.filter (fun y => ¬ G.IsFixedHigh y),
          G.potentialAt35 y (G.unmatchedDeg M y)
      ≤ ∑ _y ∈ Finset.univ.filter (fun y => ¬ G.IsFixedHigh y), 4 :=
          Finset.sum_le_sum (fun y _ => potentialAt35_le_four G y _)
    _ = (Finset.univ.filter (fun y => ¬ G.IsFixedHigh y)).card * 4 := by simp
    _ ≤ Fintype.card Y * 4 := Nat.mul_le_mul_right 4 (Finset.card_filter_le _ _)
    _ = 4 * Fintype.card Y := mul_comm _ _

lemma triple_edge_unique_endpoints (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {x₁ x₂ : X} {y₁ y₂ : Y} :
    (G.mult x₁ y₁ = 3 → G.mult x₂ y₁ = 3 → x₁ = x₂) ∧
    (G.mult x₁ y₁ = 3 → G.mult x₁ y₂ > 0 → y₁ = y₂) := by
  constructor
  · intro h1 h2
    by_contra hne
    have hsum : G.mult x₁ y₁ + G.mult x₂ y₁ ≤ G.degR y₁ := by
      rw [← sum_mult_left G y₁]
      calc G.mult x₁ y₁ + G.mult x₂ y₁
          = ∑ x ∈ ({x₁, x₂} : Finset X), G.mult x y₁ := by rw [Finset.sum_pair hne]
        _ ≤ ∑ x : X, G.mult x y₁ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have := hG.2.2.2 y₁; omega
  · intro h1 h2
    by_contra hne
    have hsum : G.mult x₁ y₁ + G.mult x₁ y₂ ≤ G.degL x₁ := by
      rw [← sum_mult_right G x₁]
      calc G.mult x₁ y₁ + G.mult x₁ y₂
          = ∑ y ∈ ({y₁, y₂} : Finset Y), G.mult x₁ y := (Finset.sum_pair hne).symm
        _ ≤ ∑ y : Y, G.mult x₁ y := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have := hG.2.2.1 x₁; omega

lemma exists_admissible_matching_35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    ∃ M : Finset E, G.IsAdmissibleMatching35 M := by
  let Yfix : Finset Y := Finset.univ.filter G.IsFixedHigh
  let Xfix : Finset X := Finset.univ.filter (fun x => ∃ y : Y, G.mult x y = 3)
  let X' := { x : X // x ∉ Xfix }
  let Y' := { y : Y // y ∉ Yfix }
  let E' := { e : E // G.left e ∉ Xfix ∧ G.right e ∉ Yfix }
  let G' : BipMultigraph X' Y' E' := ⟨fun e => ⟨G.left e.1, e.2.1⟩, fun e => ⟨G.right e.1, e.2.2⟩⟩
  have hL' : ∀ x : X', G'.degL x ≤ 3 := by
    intro x
    have hle : G'.degL x ≤ G.degL x.1 := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro e he
      exact memFiltered.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (memFiltered.mp he).2⟩
    have := hG.2.2.1 x.1; omega
  have hR' : ∀ y : Y', 3 ≤ G'.degR y := by
    intro y
    have hEq : G'.degR y = G.degR y.1 := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he
        exact memFiltered.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (memFiltered.mp he).2⟩
      · intro e he
        have heR : G.right e = y.1 := (Finset.mem_filter.mp he).2
        have hnotX : G.left e ∉ Xfix := by
          intro hX
          rcases (Finset.mem_filter.mp hX).2 with ⟨y₀, hy₀⟩
          have hpos : G.mult (G.left e) y.1 > 0 :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heR⟩⟩
          have hyEq : y₀ = y.1 := (triple_edge_unique_endpoints G hG (x₂ := G.left e)).2 hy₀ hpos
          exact y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.left e, hyEq ▸ hy₀⟩)
        exact ⟨⟨e, hnotX, heR.symm ▸ y.2⟩,
          memFiltered.mpr ⟨Finset.mem_univ _, Subtype.ext heR⟩, rfl⟩
    rw [hEq, hG.2.2.2 y.1]; omega
  obtain ⟨M', hM'match, hM'sat⟩ := exists_matching_saturating_Y_of_deg_bound G' 3 (by omega) hL' hR'
  -- Pick one triple edge for each y ∈ Yfix
  have hex_fix : ∀ y ∈ Yfix, ∃ e : E, G.right e = y ∧ G.mult (G.left e) y = 3 := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨x, hxy⟩
    have hpos : 0 < G.mult x y := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    rcases (Finset.mem_filter.mp he).2 with ⟨heL, heR⟩
    exact ⟨e, heR, heL.symm ▸ hxy⟩
  choose eFix heFixR heFixM using fun y (hy : y ∈ Yfix) => hex_fix y hy
  let Mfix : Finset E := Yfix.attach.image (fun y => eFix y.1 y.2)
  let M : Finset E := M'.image Subtype.val ∪ Mfix
  refine ⟨M, ?_, ?_, ?_⟩
  · -- Matching
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_union.mp he₁ with h1' | h1f <;> rcases Finset.mem_union.mp he₂ with h2' | h2f
    · rcases Finset.mem_image.mp h1' with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨a₂, ha₂, rfl⟩
      have hne' : a₁ ≠ a₂ := fun h => hne (congrArg Subtype.val h)
      have ⟨hL, hR⟩ := hM'match a₁ ha₁ a₂ ha₂ hne'
      exact ⟨fun h => hL (Subtype.ext h), fun h => hR (Subtype.ext h)⟩
    · rcases Finset.mem_image.mp h1' with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp h2f with ⟨y₂, _, rfl⟩
      constructor
      · intro hEq; apply a₁.2.1; rw [hEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y₂.1, heFixM y₂.1 y₂.2⟩
      · intro hEq; apply a₁.2.2; rw [hEq, heFixR y₂.1 y₂.2]; exact y₂.2
    · rcases Finset.mem_image.mp h1f with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨a₂, _, rfl⟩
      constructor
      · intro hEq; apply a₂.2.1; rw [← hEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y₁.1, heFixM y₁.1 y₁.2⟩
      · intro hEq; apply a₂.2.2; rw [← hEq, heFixR y₁.1 y₁.2]; exact y₁.2
    · rcases Finset.mem_image.mp h1f with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp h2f with ⟨y₂, _, rfl⟩
      have hyne : y₁.1 ≠ y₂.1 := fun h => hne (by rw [show y₁ = y₂ from Subtype.ext h])
      rw [heFixR y₁.1 y₁.2, heFixR y₂.1 y₂.2]
      refine ⟨fun hL => hyne ?_, hyne⟩
      have hm1 := heFixM y₁.1 y₁.2
      have hm2 := heFixM y₂.1 y₂.2
      rw [hL] at hm1
      exact (triple_edge_unique_endpoints G hG (x₂ := G.left (eFix y₂.1 y₂.2))).2 hm1 (by omega)
  · -- SaturatesY
    intro y
    by_cases hy : y ∈ Yfix
    · exact ⟨eFix y hy, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩),
        heFixR y hy⟩
    · obtain ⟨e', he'M, he'R⟩ := hM'sat ⟨y, hy⟩
      exact ⟨e'.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he'M), congrArg Subtype.val he'R⟩
  · -- Fixes every triple edge
    intro y x hxy
    have hy : y ∈ Yfix := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxy⟩
    refine ⟨eFix y hy, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩),
      ?_, heFixR y hy⟩
    exact (triple_edge_unique_endpoints G hG (y₂ := y)).1 (heFixM y hy) hxy

/-! ## Step 2: Local Lemma 1.1 and Claim 1.2 -/

lemma potentialAt35_diff_mono (G : BipMultigraph X Y E) (y : Y) {a b m : ℕ}
    (hm : m ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    G.potentialAt35 y a - G.potentialAt35 y (a - m) ≤
    G.potentialAt35 y b - G.potentialAt35 y (b - m) := by
  unfold BipMultigraph.potentialAt35
  have ha : a ≤ 4 := by omega
  have hm4 : m ≤ 4 := by omega
  split_ifs <;> interval_cases a <;> interval_cases b <;> interval_cases m <;>
    first | omega | decide

/-- **Local Lemma 1.1(1) (Deletion Gain):** For any unfixed `y ∈ Y'` and `D ⊆ W ⊆ X` with
`e_G(W, y) ≤ 4`, `∑_{x ∈ D} (f_y(w(W)) - f_y(w(W) - μ(x, y))) ≥ 3 * (w(D) - 2)`. -/
lemma local_lemma_1_1_deletion (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {y : Y} (hy : ¬ G.IsFixedHigh y) {W D : Finset X} (hDW : D ⊆ W)
    (hW4 : ∑ x ∈ W, G.mult x y ≤ 4) :
    3 * ((∑ x ∈ D, G.mult x y) - 2) ≤
      ∑ x ∈ D, (G.potentialAt35 y (∑ z ∈ W, G.mult z y) -
        G.potentialAt35 y ((∑ z ∈ W, G.mult z y) - G.mult x y)) := by
  have hmult_le2 : ∀ x : X, G.mult x y ≤ 2 := by
    intro x
    have h3 : G.mult x y ≤ 3 := by have := mult_le_degL G x y; have := hG.2.2.1 x; omega
    have hne3 : G.mult x y ≠ 3 := fun h => hy ⟨x, h⟩
    omega
  have hDleW : ∑ x ∈ D, G.mult x y ≤ ∑ x ∈ W, G.mult x y :=
    Finset.sum_le_sum_of_subset hDW
  -- First reduce from W to D by convexity!
  have hstep1 : ∑ x ∈ D, (G.potentialAt35 y (∑ z ∈ D, G.mult z y) -
        G.potentialAt35 y ((∑ z ∈ D, G.mult z y) - G.mult x y)) ≤
      ∑ x ∈ D, (G.potentialAt35 y (∑ z ∈ W, G.mult z y) -
        G.potentialAt35 y ((∑ z ∈ W, G.mult z y) - G.mult x y)) := by
    apply Finset.sum_le_sum; intro x hx
    exact potentialAt35_diff_mono G y (Finset.single_le_sum (f := fun x => G.mult x y) (fun _ _ => Nat.zero_le _) hx) hDleW hW4
  refine le_trans ?_ hstep1
  -- Decompose D by mult x y ∈ {0, 1, 2}
  let D1 := D.filter (fun x => G.mult x y = 1)
  let D2 := D.filter (fun x => G.mult x y = 2)
  let c1 := D1.card
  let c2 := D2.card
  have hwD : ∑ x ∈ D, G.mult x y = 2 * c2 + c1 := by
    have h1 : ∀ x ∈ D, G.mult x y = (if G.mult x y = 2 then 2 else 0) + (if G.mult x y = 1 then 1 else 0) := by
      intro x _; have := hmult_le2 x; interval_cases G.mult x y <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, smul_eq_mul,
      D1, D2, c1, c2]
    omega
  have hsumD : ∑ x ∈ D, (G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - G.mult x y)) =
      c2 * (G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - 2)) +
      c1 * (G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - 1)) := by
    have h1 : ∀ x ∈ D,
        G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - G.mult x y) =
        (if G.mult x y = 2 then G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - 2) else 0) +
        (if G.mult x y = 1 then G.potentialAt35 y (2 * c2 + c1) - G.potentialAt35 y (2 * c2 + c1 - 1) else 0) := by
      intro x _; have := hmult_le2 x
      interval_cases h : G.mult x y <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, smul_eq_mul,
      D1, D2, c1, c2]
  rw [hwD, hsumD]
  have hc_le : 2 * c2 + c1 ≤ 4 := by omega
  have hc1 : c1 ≤ 4 := by omega
  have hc2 : c2 ≤ 2 := by omega
  by_cases h2ex : ∃ x : X, G.mult x y = 2
  · unfold BipMultigraph.potentialAt35
    simp only [h2ex, ↓reduceIte]
    interval_cases c2 <;> interval_cases c1 <;> first | omega | decide
  · have hc20 : c2 = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h2; exact h2ex ⟨x, h2⟩
    unfold BipMultigraph.potentialAt35
    simp only [h2ex, ↓reduceIte, hc20]
    interval_cases c1 <;> first | omega | decide

/-- **Local Lemma 1.1(2) (Addition Cost):** For any unfixed `y ∈ Y'`, `W ⊆ X` with `e_G(W, y) ≤ 4`,
and `u : Option X` (either `none` or `some u₀` with `u₀ ∈ W`), the total addition cost over
`j ∉ W` with `e_G(W \ {u}, y) + μ(j, y) ≤ 4` is at most `4` if `u = none` and at most `3` if
`u = some u₀` with `u₀ ∈ W` and `μ(u₀, y) > 0`. -/
lemma local_lemma_1_1_addition (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {y : Y} (hy : ¬ G.IsFixedHigh y) {W : Finset X}
    (hW4 : ∑ x ∈ W, G.mult x y ≤ 4) (u : Option X)
    (hu : ∀ u₀, u = some u₀ → u₀ ∈ W ∧ 0 < G.mult u₀ y) :
    let d := ∑ x ∈ W, G.mult x y
    let wu := match u with | none => 0 | some u₀ => G.mult u₀ y
    let d' := d - wu
    (∑ j ∈ (Finset.univ \ W).filter (fun j => d' + G.mult j y ≤ 4),
      (G.potentialAt35 y (d' + G.mult j y) - G.potentialAt35 y d')) ≤
    (if u.isSome then 3 else 4) := by
  have hmult_le2 : ∀ x : X, G.mult x y ≤ 2 := by
    intro x
    have h3 : G.mult x y ≤ 3 := by have := mult_le_degL G x y; have := hG.2.2.1 x; omega
    have hne3 : G.mult x y ≠ 3 := fun h => hy ⟨x, h⟩
    omega
  intro d wu d'

  let Out := Finset.univ \ W
  let O1 := Out.filter (fun j => G.mult j y = 1)
  let O2 := Out.filter (fun j => G.mult j y = 2)
  let c1 := O1.card
  let c2 := O2.card
  have hOut_sum : ∑ j ∈ Out, G.mult j y = 2 * c2 + c1 := by
    have h1 : ∀ j ∈ Out, G.mult j y = (if G.mult j y = 2 then 2 else 0) + (if G.mult j y = 1 then 1 else 0) := by
      intro j _; have := hmult_le2 j; interval_cases G.mult j y <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, smul_eq_mul,
      O1, O2, c1, c2]
    omega
  have htotal : d + (2 * c2 + c1) = 5 := by
    rw [← hOut_sum]
    have hpart : (∑ x ∈ W, G.mult x y) + (∑ x ∈ Out, G.mult x y) = ∑ x : X, G.mult x y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp [Out]
    rw [hpart, sum_mult_left G y, hG.2.2.2 y]
  have hsum_eq :
      (∑ j ∈ Out.filter (fun j => d' + G.mult j y ≤ 4),
        (G.potentialAt35 y (d' + G.mult j y) - G.potentialAt35 y d')) =
      (if d' + 2 ≤ 4 then c2 * (G.potentialAt35 y (d' + 2) - G.potentialAt35 y d') else 0) +
      (if d' + 1 ≤ 4 then c1 * (G.potentialAt35 y (d' + 1) - G.potentialAt35 y d') else 0) := by
    rw [Finset.sum_filter]
    have h1 : ∀ j ∈ Out,
        (if d' + G.mult j y ≤ 4 then G.potentialAt35 y (d' + G.mult j y) - G.potentialAt35 y d' else 0) =
        (if G.mult j y = 2 then (if d' + 2 ≤ 4 then G.potentialAt35 y (d' + 2) - G.potentialAt35 y d' else 0) else 0) +
        (if G.mult j y = 1 then (if d' + 1 ≤ 4 then G.potentialAt35 y (d' + 1) - G.potentialAt35 y d' else 0) else 0) := by
      intro j _; have := hmult_le2 j
      interval_cases h : G.mult j y <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    by_cases ha : d' + 2 ≤ 4 <;> by_cases hb : d' + 1 ≤ 4 <;>
      simp only [ha, hb, ↓reduceIte, Finset.sum_ite, Finset.sum_const,
        mul_zero, add_zero, zero_add, smul_eq_mul, O1, O2, c1, c2]

  have hd : d ≤ 4 := hW4
  have hc2 : c2 ≤ 2 := by omega
  have hc1 : c1 ≤ 5 := by omega
  rw [hsum_eq]
  cases u with
  | none =>
    have hwu0 : wu = 0 := rfl
    have hd'eq : d' = d := by omega
    rw [hd'eq]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases h2ex : ∃ x : X, G.mult x y = 2
    · unfold BipMultigraph.potentialAt35
      simp only [h2ex, ↓reduceIte]
      interval_cases d <;> interval_cases c2 <;> interval_cases c1 <;> first | omega | decide
    · have hc20 : c2 = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h2; exact h2ex ⟨j, h2⟩
      unfold BipMultigraph.potentialAt35
      simp only [h2ex, ↓reduceIte, hc20]
      interval_cases d <;> interval_cases c1 <;> first | omega | decide
  | some u₀ =>
    obtain ⟨hu₀W, hu₀pos⟩ := hu u₀ rfl
    have hwu_le_d : wu ≤ d := Finset.single_le_sum (f := fun x => G.mult x y) (fun _ _ => Nat.zero_le _) hu₀W
    have hwu_le2 : wu ≤ 2 := hmult_le2 u₀
    have hwu_pos : 1 ≤ wu := hu₀pos
    simp only [Option.isSome_some, ↓reduceIte]
    by_cases h2ex : ∃ x : X, G.mult x y = 2
    · unfold BipMultigraph.potentialAt35
      simp only [h2ex, ↓reduceIte]
      have hd'_def : d' = d - wu := rfl
      rw [hd'_def]
      interval_cases d <;> interval_cases wu <;> interval_cases c2 <;> interval_cases c1 <;> first | omega | decide
    · have hc20 : c2 = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h2; exact h2ex ⟨j, h2⟩
      have hwu1 : wu = 1 := by
        have hne2 : wu ≠ 2 := fun h => h2ex ⟨u₀, h⟩
        omega
      unfold BipMultigraph.potentialAt35
      simp only [h2ex, ↓reduceIte, hc20]
      have hd'_def : d' = d - 1 := by omega
      rw [hd'_def]
      interval_cases d <;> interval_cases c1 <;> first | omega | decide

/-- One exchange from an uncovered vertex of removal gain at least four.
Only shortest alternating paths in the graph without the forced pairs
are needed. A search may choose any shortest path to a given endpoint. -/
def GainExchange35 (G : BipMultigraph X Y E) (M : Finset E) (u z : X) (N : Finset E) : Prop :=
  let U := Finset.univ.filter (fun x => ¬ G.CoversLeft M x)
  let Y' := Finset.univ.filter (fun y => ¬ G.IsFixedHigh y)
  let X' := Finset.univ.filter (fun x => ¬ ∃ y : Y, G.mult x y = 3)
  let E' := {e : E // G.left e ∈ X' ∧ G.right e ∈ Y'}
  let G' : BipMultigraph {x : X // x ∈ X'} {y : Y // y ∈ Y'} E' :=
    ⟨fun e => ⟨G.left e.1, e.2.1⟩, fun e => ⟨G.right e.1, e.2.2⟩⟩
  let M' : Finset E' := Finset.univ.filter (fun e : E' => e.1 ∈ M)
  ∃ (hu : u ∈ X') (hz : z ∈ X') (es : List E'),
    u ∈ U ∧ G.CoversLeft M z ∧
    4 ≤ ∑ y ∈ Y', (G.potentialAt35 y (∑ x ∈ U, G.mult x y) -
      G.potentialAt35 y ((∑ x ∈ U, G.mult x y) - G.mult u y)) ∧
    ResPath G' M' (.inl ⟨u,hu⟩) (.inl ⟨z,hz⟩) es ∧
    (∀ es', ResPath G' M' (.inl ⟨u,hu⟩) (.inl ⟨z,hz⟩) es' → es.length ≤ es'.length) ∧
    N = symmDiff M ((@List.toFinset E' (fun a b => Classical.propDecidable (a = b)) es).image Subtype.val)

/-- A table with one shortest toggle for each eligible reachable pair.
Values outside that domain are ignored. -/
def Samples35 (G : BipMultigraph X Y E) (M : Finset E) (pick : X → X → Finset E) : Prop :=
  ∀ u z, (∃ N, GainExchange35 G M u z N) → GainExchange35 G M u z (pick u z)

lemma exists_samples35 (G : BipMultigraph X Y E) (M : Finset E) :
    ∃ pick, Samples35 G M pick := by
  have h : ∀ u z, ∃ N, (∃ P, GainExchange35 G M u z P) → GainExchange35 G M u z N := by
    intro u z
    by_cases hp : ∃ P, GainExchange35 G M u z P
    · exact ⟨hp.choose, fun _ => hp.choose_spec⟩
    · exact ⟨M, fun h' => (hp h').elim⟩
  choose pick hp using h
  exact ⟨pick, hp⟩

/-- Restricted stopping form of Claim 1.2. If no admissible gain exchange
strictly decreases the potential, the uncovered vertices satisfy the cut test. -/
theorem claim_1_2_of_no_gain_exchange (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M : Finset E} (hMadm : G.IsAdmissibleMatching35 M)
    {pick : X → X → Finset E} (hsamp : Samples35 G M pick)
    (hstop : ∀ u z, GainExchange35 G M u z (pick u z) →
      G.IsAdmissibleMatching35 (pick u z) → G.potential35 M ≤ G.potential35 (pick u z)) :
    ∀ T : Finset X, (∀ x ∈ T, ¬ G.CoversLeft M x) →
      2 * T.card ≤ ∑ y : Y, min 2 (∑ x ∈ T, G.mult x y) := by
  intro T hTU
  by_contra hlt
  push_neg at hlt
  have hdegT : ∑ y : Y, ∑ x ∈ T, G.mult x y = 3 * T.card := by
    rw [Finset.sum_comm]
    have h1 : ∀ x ∈ T, ∑ y : Y, G.mult x y = 3 := fun x _ => (sum_mult_right G x).trans (hG.2.2.1 x)
    rw [Finset.sum_congr rfl h1]; simp [mul_comm]
  have hexcess : T.card < ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) := by
    have h1 : ∀ y : Y, min 2 (∑ x ∈ T, G.mult x y) + ((∑ x ∈ T, G.mult x y) - 2) =
        ∑ x ∈ T, G.mult x y := fun y => by omega
    have hsum := Finset.sum_add_distrib (s := (Finset.univ : Finset Y))
      (f := fun y => min 2 (∑ x ∈ T, G.mult x y)) (g := fun y => (∑ x ∈ T, G.mult x y) - 2)
    have h2 : ∑ y : Y, (min 2 (∑ x ∈ T, G.mult x y) + ((∑ x ∈ T, G.mult x y) - 2)) =
        ∑ y : Y, ∑ x ∈ T, G.mult x y := Finset.sum_congr rfl (fun y _ => h1 y)
    omega
  let U : Finset X := Finset.univ.filter (fun x => ¬ G.CoversLeft M x)
  have hTUsub : T ⊆ U := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU x hx⟩
  let Y' : Finset Y := Finset.univ.filter (fun y => ¬ G.IsFixedHigh y)
  have hdU_eq : ∀ y : Y, G.unmatchedDeg M y = ∑ x ∈ U, G.mult x y := by
    intro y
    unfold BipMultigraph.unmatchedDeg BipMultigraph.mult
    have h1 := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft M (G.left e))) U G.left
    have hfilt : (Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft M (G.left e))).filter
        (fun e => G.left e ∈ U) =
        Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft M (G.left e)) := by
      ext e; simp [U]
    rw [hfilt] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro x hx
    congr 1; ext e
    have hxU := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨heR, _⟩, heL⟩; exact ⟨heL, heR⟩
    · rintro ⟨heL, heR⟩; exact ⟨⟨heR, heL.symm ▸ hxU⟩, heL⟩
  have hdU_le4 : ∀ y : Y, ∑ x ∈ U, G.mult x y ≤ 4 := by
    intro y
    obtain ⟨e, heM, heR⟩ := hMadm.2.1 y
    have hnotU : G.left e ∉ U := fun h => (Finset.mem_filter.mp h).2 ⟨e, heM, rfl⟩
    have hpos : 1 ≤ G.mult (G.left e) y :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heR⟩⟩
    have hsum : (∑ x ∈ U, G.mult x y) + G.mult (G.left e) y ≤ ∑ x : X, G.mult x y := by
      rw [add_comm, ← Finset.sum_insert hnotU (f := fun x => G.mult x y)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [sum_mult_left G y, hG.2.2.2 y] at hsum; omega
  -- Every y ∈ Y_fix has d_T(y) ≤ d_U(y) ≤ 2!
  have hYfix_le2 : ∀ y : Y, G.IsFixedHigh y → ∑ x ∈ T, G.mult x y ≤ 2 := by
    rintro y ⟨x₀, hx₀⟩
    obtain ⟨e, heM, heL, heR⟩ := hMadm.2.2 y x₀ hx₀
    have hnotU : x₀ ∉ U := fun h => (Finset.mem_filter.mp h).2 ⟨e, heM, heL⟩
    have hsum : (∑ x ∈ U, G.mult x y) + G.mult x₀ y ≤ ∑ x : X, G.mult x y := by
      rw [add_comm, ← Finset.sum_insert hnotU (f := fun x => G.mult x y)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [sum_mult_left G y, hG.2.2.2 y] at hsum
    have hle := Finset.sum_le_sum_of_subset (f := fun x => G.mult x y) hTUsub
    omega
  have hexcessY' : T.card < ∑ y ∈ Y', ((∑ x ∈ T, G.mult x y) - 2) := by
    have hEq : ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) = ∑ y ∈ Y', ((∑ x ∈ T, G.mult x y) - 2) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ Y')
      intro y _ hyNot
      have hfix : G.IsFixedHigh y := by
        by_contra hn; exact hyNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have := hYfix_le2 y hfix; omega
    omega
  -- Define removal gain g(u) and apply Local Lemma 1.1(1)
  let g : X → ℕ := fun u =>
    ∑ y ∈ Y', (G.potentialAt35 y (∑ z ∈ U, G.mult z y) -
      G.potentialAt35 y ((∑ z ∈ U, G.mult z y) - G.mult u y))
  have hg_sum : 3 * T.card < ∑ u ∈ T, g u := by
    have h1 : ∑ u ∈ T, g u =
        ∑ y ∈ Y', ∑ u ∈ T, (G.potentialAt35 y (∑ z ∈ U, G.mult z y) -
          G.potentialAt35 y ((∑ z ∈ U, G.mult z y) - G.mult u y)) := Finset.sum_comm
    rw [h1]
    have h2 : 3 * ∑ y ∈ Y', ((∑ x ∈ T, G.mult x y) - 2) ≤
        ∑ y ∈ Y', ∑ u ∈ T, (G.potentialAt35 y (∑ z ∈ U, G.mult z y) -
          G.potentialAt35 y ((∑ z ∈ U, G.mult z y) - G.mult u y)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro y hy
      exact local_lemma_1_1_deletion G hG (Finset.mem_filter.mp hy).2 hTUsub (hdU_le4 y)
    omega
  -- By pigeonhole, some u ∈ T has g u ≥ 4!
  have hex_u : ∃ u ∈ T, 4 ≤ g u := by
    by_contra hall; push_neg at hall
    have hle : ∑ u ∈ T, g u ≤ ∑ _u ∈ T, 3 := Finset.sum_le_sum (fun u hu => Nat.le_of_lt_succ (hall u hu))
    simp only [Finset.sum_const, smul_eq_mul] at hle; omega
  rcases hex_u with ⟨u, huT, hgu4⟩
  have huU : u ∈ U := hTUsub huT
  -- Since g u ≥ 4 > 0, u has some neighbor y* ∈ Y' with mult u y* > 0!
  have hex_ystar : ∃ ystar ∈ Y', 0 < G.mult u ystar := by
    by_contra hno; push_neg at hno
    have h0 : g u = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      have hmy : G.mult u y = 0 := Nat.eq_zero_of_le_zero (hno y hy)
      simp [hmy]
    omega
  rcases hex_ystar with ⟨ystar, hystarY', hystar_pos⟩
  -- Build induced subgraph G' on X' = {x | ¬ ∃ y, mult x y = 3} and Y'
  let X' : Finset X := Finset.univ.filter (fun x => ¬ ∃ y : Y, G.mult x y = 3)
  have huX' : u ∈ X' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨y, hy3⟩
    obtain ⟨e, heM, heL, _⟩ := hMadm.2.2 y u hy3
    exact (Finset.mem_filter.mp huU).2 ⟨e, heM, heL⟩
  let E' := { e : E // G.left e ∈ X' ∧ G.right e ∈ Y' }
  let G' : BipMultigraph { x : X // x ∈ X' } { y : Y // y ∈ Y' } E' :=
    ⟨fun e => ⟨G.left e.1, e.2.1⟩, fun e => ⟨G.right e.1, e.2.2⟩⟩
  let M' : Finset E' := Finset.univ.filter (fun e : E' => e.1 ∈ M)
  -- Matching partner m(y) for every y : Y
  have hM_deg := (isMatching_iff_subDeg G M).mp ⟨hMadm.1, hMadm.2.1⟩
  choose eY heYM heYR using hMadm.2.1
  let m : Y → X := fun y => G.left (eY y)
  have hm_inj : Function.Injective m := by
    intro y₁ y₂ hEq
    by_contra hne
    have hene : eY y₁ ≠ eY y₂ := fun h => hne ((heYR y₁).symm.trans ((congrArg G.right h).trans (heYR y₂)))
    exact (hMadm.1 (eY y₁) (heYM y₁) (eY y₂) (heYM y₂) hene).1 hEq
  have hm_cov : ∀ y : Y, G.CoversLeft M (m y) := fun y => ⟨eY y, heYM y, rfl⟩
  have hm_X' : ∀ y ∈ Y', m y ∈ X' := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨y₀, hy₀⟩
    have hpos : 0 < G.mult (m y) y :=
      Finset.card_pos.mpr ⟨eY y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heYR y⟩⟩
    have hyEq := (triple_edge_unique_endpoints G hG (x₂ := m y)).2 hy₀ hpos
    exact (Finset.mem_filter.mp hy).2 ⟨m y, hyEq ▸ hy₀⟩
  -- Reachable set R ⊆ Y' from Sum.inl ⟨u, huX'⟩ in ResStep G' M'
  let reach : { x : X // x ∈ X' } ⊕ { y : Y // y ∈ Y' } → Prop :=
    Relation.ReflTransGen (ResStep G' M') (Sum.inl ⟨u, huX'⟩)
  let R : Finset Y := Y'.filter (fun y => ∃ hy : y ∈ Y', reach (Sum.inr ⟨y, hy⟩))
  let Z : Finset X := R.image m
  have hystar_R : ystar ∈ R := by
    refine Finset.mem_filter.mpr ⟨hystarY', hystarY', Relation.ReflTransGen.single ?_⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp hystar_pos
    rcases (Finset.mem_filter.mp he).2 with ⟨heL, heR⟩
    have henotM : e ∉ M := fun hM => (Finset.mem_filter.mp huU).2 ⟨e, hM, heL⟩
    exact ⟨⟨e, heL.symm ▸ huX', heR.symm ▸ hystarY'⟩, by simp [M', henotM],
      Subtype.ext heL, Subtype.ext heR⟩
  have hZ_card : Z.card = R.card := Finset.card_image_of_injective R hm_inj
  have hZ_disj_U : ∀ z ∈ Z, z ∉ U := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    exact fun hU => (Finset.mem_filter.mp hU).2 (hm_cov y)
  have hZ_reach : ∀ z ∈ Z, ∃ hzX' : z ∈ X', reach (Sum.inl ⟨z, hzX'⟩) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hyR, rfl⟩
    rcases Finset.mem_filter.mp hyR with ⟨hyY', _, hyreach⟩
    refine ⟨hm_X' y hyY', Relation.ReflTransGen.tail hyreach ?_⟩
    exact ⟨⟨eY y, hm_X' y hyY', (heYR y).symm ▸ hyY'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heYM y⟩, rfl, Subtype.ext (heYR y)⟩
  -- For every z ∈ Z and y ∈ Y' with mult z y > 0, y ∈ R!
  have hZ_closed : ∀ z ∈ Z, ∀ y ∈ Y', 0 < G.mult z y → y ∈ R := by
    intro z hzZ y hyY' hpos
    by_cases hzm : z = m y
    · rcases Finset.mem_image.mp hzZ with ⟨y', hy'R, hy'eq⟩
      have := hm_inj (hy'eq.trans hzm)
      rwa [← this]
    · obtain ⟨hzX', hzreach⟩ := hZ_reach z hzZ
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases (Finset.mem_filter.mp he).2 with ⟨heL, heR⟩
      have henotM : e ∉ M := by
        intro heM
        have hEqE : e = eY y := by
          have h1 : (M.filter (fun e' => G.right e' = y)).card = 1 := hM_deg.2 y
          exact Finset.card_le_one.mp h1.le
            _ (Finset.mem_filter.mpr ⟨heM, heR⟩) _ (Finset.mem_filter.mpr ⟨heYM y, heYR y⟩)
        exact hzm (heL.symm.trans (congrArg G.left hEqE))
      refine Finset.mem_filter.mpr ⟨hyY', hyY', Relation.ReflTransGen.tail hzreach ?_⟩
      exact ⟨⟨e, heL.symm ▸ hzX', heR.symm ▸ hyY'⟩, by simp [M', henotM],
        Subtype.ext heL, Subtype.ext heR⟩
  -- For EVERY z ∈ Z, toggling the shortest ResPath from u to z yields an admissible matching M_z
  -- with unmatched set U_z = insert z (U.erase u), so d_{U \ {u}}(y) + mult z y ≤ 4 AND Φ(M) ≤ Φ(M_z)!
  have htoggle : ∀ z ∈ Z,
      (∀ y ∈ Y', (∑ x ∈ U.erase u, G.mult x y) + G.mult z y ≤ 4) ∧
      g u ≤ ∑ y ∈ Y', (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
        G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) := by
    intro z hzZ
    obtain ⟨hzX', hzreach⟩ := hZ_reach z hzZ
    have hex : ∃ n : ℕ, ∃ es : List E', es.length = n ∧
        ResPath G' M' (Sum.inl ⟨u, huX'⟩) (Sum.inl ⟨z, hzX'⟩) es := by
      obtain ⟨es, hes⟩ := resPath_of_reflTransGen G' M' hzreach
      exact ⟨es.length, es, rfl, hes⟩
    have hzcov : G.CoversLeft M z := by
      by_contra hn
      exact hZ_disj_U z hzZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have hs : GainExchange35 G M u z (pick u z) := by
      apply hsamp u z
      obtain ⟨es, hlen, hp⟩ := Nat.find_spec hex
      refine ⟨_,huX',hzX',es,huU,hzcov,hgu4,hp,?_,rfl⟩
      intro es' hp'
      rw [hlen]
      exact Nat.find_min' hex ⟨es', rfl, hp'⟩
    have hselected := hstop u z hs
    obtain ⟨_,_,es,_,_,_,hp,hshort,hpick⟩ := hs
    have hnd : es.Nodup := resPath_nodup_of_min G' M' hp hshort
    obtain ⟨hdegL', hdegR'⟩ := resPath_toggle_deg G' M' hp hnd
    letI : DecidableEq E' := fun a b => Classical.propDecidable (a = b)
    let Mz : Finset E := symmDiff M (es.toFinset.image Subtype.val)
    have hzu_ne : z ≠ u := fun h => hZ_disj_U z hzZ (h.symm ▸ huU)
    -- Check degrees of Mz in G!
    have hMz_subDegL : ∀ x : X, G.subDegL Mz x =
        if x = u then 1 else if x = z then 0 else G.subDegL M x := by
      intro x
      by_cases hxX' : x ∈ X'
      · -- Split M into M ∩ E' and M \ E' (no edge in es leaves E'!)
        have hM_subDegL' : G'.subDegL M' ⟨x, hxX'⟩ = G.subDegL M x := by
          unfold BipMultigraph.subDegL
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            rcases memFiltered.mp he with ⟨heM', heL⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heM').2, congrArg Subtype.val heL⟩
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heM, heL⟩
            have hyY' : G.right e ∈ Y' := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rintro ⟨x₀, hx₀⟩
              have hpos : 0 < G.mult x (G.right e) :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL, rfl⟩⟩
              -- Wait: if G.right e ∈ Y_fix, then since M is admissible, the edge e ∈ M incident with G.right e
              -- MUST have G.left e = x₀ with mult x₀ (G.right e) = 3, contradicting x ∈ X'!
              obtain ⟨ef, hefM, hefL, hefR⟩ := hMadm.2.2 (G.right e) x₀ hx₀
              have hEqE : e = ef := Finset.card_le_one.mp (hM_deg.2 (G.right e)).le
                _ (Finset.mem_filter.mpr ⟨heM, rfl⟩) _ (Finset.mem_filter.mpr ⟨hefM, hefR⟩)
              rw [hEqE, hefL] at heL
              exact (Finset.mem_filter.mp hxX').2 ⟨G.right e, heL.symm ▸ hx₀⟩
            exact ⟨⟨e, heL.symm ▸ hxX', hyY'⟩,
              memFiltered.mpr ⟨memFiltered.mpr ⟨Finset.mem_univ _, heM⟩, Subtype.ext heL⟩, rfl⟩
        have hMz_eq' : G'.subDegL (symmDiff M' es.toFinset) ⟨x, hxX'⟩ = G.subDegL Mz x := by
          unfold BipMultigraph.subDegL
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            rcases memFiltered.mp he with ⟨heSD, heL⟩
            refine Finset.mem_filter.mpr ⟨?_, congrArg Subtype.val heL⟩
            simp only [Mz, Finset.mem_symmDiff, Finset.mem_image] at heSD ⊢
            rcases heSD with ⟨heM', henot⟩ | ⟨hees, henotM'⟩
            · left; refine ⟨(Finset.mem_filter.mp heM').2, ?_⟩
              rintro ⟨e', he', hEq⟩; exact henot (Subtype.ext hEq ▸ he')
            · right; refine ⟨⟨e, hees, rfl⟩, fun heM => henotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩)⟩
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heMz, heL⟩
            have hyY' : G.right e ∈ Y' := by
              rcases Finset.mem_symmDiff.mp heMz with ⟨heM, _⟩ | ⟨heIm, _⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rintro ⟨x₀, hx₀⟩
                obtain ⟨ef, hefM, hefL, hefR⟩ := hMadm.2.2 (G.right e) x₀ hx₀
                have hEqE : e = ef := Finset.card_le_one.mp (hM_deg.2 (G.right e)).le
                  _ (Finset.mem_filter.mpr ⟨heM, rfl⟩) _ (Finset.mem_filter.mpr ⟨hefM, hefR⟩)
                rw [hEqE, hefL] at heL
                exact (Finset.mem_filter.mp hxX').2 ⟨G.right e, heL.symm ▸ hx₀⟩
              · rcases Finset.mem_image.mp heIm with ⟨e', _, rfl⟩; exact e'.2.2
            refine ⟨⟨e, heL.symm ▸ hxX', hyY'⟩, memFiltered.mpr ⟨?_, Subtype.ext heL⟩, rfl⟩
            simp only [Mz, Finset.mem_symmDiff, Finset.mem_image] at heMz ⊢
            rcases heMz with ⟨heM, hnot⟩ | ⟨⟨e', he', hEq⟩, hnotM⟩
            · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩, fun h => hnot ⟨_, h, rfl⟩⟩
            · right; refine ⟨?_, fun h => hnotM (Finset.mem_filter.mp h).2⟩
              have : e' = ⟨e, heL.symm ▸ hxX', hyY'⟩ := Subtype.ext hEq
              rwa [← this]
        have hd := hdegL' ⟨x, hxX'⟩
        erw [hMz_eq', hM_subDegL'] at hd
        have hu0 : G.subDegL M u = 0 := by
          have := (coversLeft_iff_subDegL_eq_one G hM_deg.1 u).not.mp (Finset.mem_filter.mp huU).2
          have := hM_deg.1 u; omega
        have hz1 : G.subDegL M z = 1 := by
          have hzcov : G.CoversLeft M z := by
            rcases Finset.mem_image.mp hzZ with ⟨y, _, rfl⟩; exact hm_cov y
          exact (coversLeft_iff_subDegL_eq_one G hM_deg.1 z).mp hzcov
        by_cases hxu : x = u
        · subst hxu; simp only [Sum.inl.injEq, Subtype.mk.injEq, ↓reduceIte, hzu_ne] at hd ⊢; omega
        · by_cases hxz : x = z
          · subst hxz; simp only [Sum.inl.injEq, Subtype.mk.injEq, hzu_ne, Ne.symm hzu_ne, ↓reduceIte] at hd ⊢; omega
          · simp only [Sum.inl.injEq, Subtype.mk.injEq, hxu, hxz, Ne.symm hxu, Ne.symm hxz, ↓reduceIte] at hd ⊢; omega
      · -- x ∉ X': neither u nor z, and no edge in es has left e = x!
        have hxu : x ≠ u := fun h => hxX' (h.symm ▸ huX')
        have hxz : x ≠ z := fun h => hxX' (h.symm ▸ hzX')
        simp only [hxu, hxz, ↓reduceIte]
        unfold BipMultigraph.subDegL
        congr 1; ext e
        simp only [Mz, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_image]
        constructor
        · rintro ⟨⟨heM, _⟩ | ⟨⟨e', _, rfl⟩, _⟩, heL⟩
          · exact ⟨heM, heL⟩
          · exact False.elim (hxX' (heL ▸ e'.2.1))
        · rintro ⟨heM, heL⟩
          refine ⟨Or.inl ⟨heM, ?_⟩, heL⟩
          rintro ⟨e', _, rfl⟩; exact hxX' (heL ▸ e'.2.1)
    have hMz_subDegR : ∀ y : Y, G.subDegR Mz y = 1 := by
      intro y
      by_cases hyY' : y ∈ Y'
      · have hM_subDegR' : G'.subDegR M' ⟨y, hyY'⟩ = G.subDegR M y := by
          unfold BipMultigraph.subDegR
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            rcases memFiltered.mp he with ⟨heM', heR⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heM').2, congrArg Subtype.val heR⟩
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heM, heR⟩
            have hxX' : G.left e ∈ X' := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rintro ⟨y₀, hy₀⟩
              have hpos : 0 < G.mult (G.left e) y :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heR⟩⟩
              have hyEq := (triple_edge_unique_endpoints G hG (x₂ := G.left e)).2 hy₀ hpos
              exact (Finset.mem_filter.mp hyY').2 ⟨G.left e, hyEq ▸ hy₀⟩
            exact ⟨⟨e, hxX', heR.symm ▸ hyY'⟩,
              memFiltered.mpr ⟨memFiltered.mpr ⟨Finset.mem_univ _, heM⟩, Subtype.ext heR⟩, rfl⟩
        have hMz_eq' : G'.subDegR (symmDiff M' es.toFinset) ⟨y, hyY'⟩ = G.subDegR Mz y := by
          unfold BipMultigraph.subDegR
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            rcases memFiltered.mp he with ⟨heSD, heR⟩
            refine Finset.mem_filter.mpr ⟨?_, congrArg Subtype.val heR⟩
            simp only [Mz, Finset.mem_symmDiff, Finset.mem_image] at heSD ⊢
            rcases heSD with ⟨heM', henot⟩ | ⟨hees, henotM'⟩
            · left; refine ⟨(Finset.mem_filter.mp heM').2, ?_⟩
              rintro ⟨e', he', hEq⟩; exact henot (Subtype.ext hEq ▸ he')
            · right; refine ⟨⟨e, hees, rfl⟩, fun heM => henotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩)⟩
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heMz, heR⟩
            have hxX' : G.left e ∈ X' := by
              rcases Finset.mem_symmDiff.mp heMz with ⟨heM, _⟩ | ⟨heIm, _⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rintro ⟨y₀, hy₀⟩
                have hpos : 0 < G.mult (G.left e) y :=
                  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heR⟩⟩
                have hyEq := (triple_edge_unique_endpoints G hG (x₂ := G.left e)).2 hy₀ hpos
                exact (Finset.mem_filter.mp hyY').2 ⟨G.left e, hyEq ▸ hy₀⟩
              · rcases Finset.mem_image.mp heIm with ⟨e', _, rfl⟩; exact e'.2.1
            refine ⟨⟨e, hxX', heR.symm ▸ hyY'⟩, memFiltered.mpr ⟨?_, Subtype.ext heR⟩, rfl⟩
            simp only [Mz, Finset.mem_symmDiff, Finset.mem_image] at heMz ⊢
            rcases heMz with ⟨heM, hnot⟩ | ⟨⟨e', he', hEq⟩, hnotM⟩
            · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩, fun h => hnot ⟨_, h, rfl⟩⟩
            · right; refine ⟨?_, fun h => hnotM (Finset.mem_filter.mp h).2⟩
              have : e' = ⟨e, hxX', heR.symm ▸ hyY'⟩ := Subtype.ext hEq
              rwa [← this]
        have hd := hdegR' ⟨y, hyY'⟩
        erw [hMz_eq', hM_subDegR'] at hd
        simp only [reduceCtorEq, ↓reduceIte] at hd
        have := hM_deg.2 y; omega
      · -- y ∉ Y': no edge in es has right e = y!
        have hEq : G.subDegR Mz y = G.subDegR M y := by
          unfold BipMultigraph.subDegR; congr 1; ext e
          simp only [Mz, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨heM, _⟩ | ⟨⟨e', _, rfl⟩, _⟩, heR⟩
            · exact ⟨heM, heR⟩
            · exact False.elim (hyY' (heR ▸ e'.2.2))
          · rintro ⟨heM, heR⟩
            refine ⟨Or.inl ⟨heM, ?_⟩, heR⟩
            rintro ⟨e', _, rfl⟩; exact hyY' (heR ▸ e'.2.2)
        rw [hEq, hM_deg.2 y]
    have hMz_degL_le : ∀ x : X, G.subDegL Mz x ≤ 1 := fun x => by
      rw [hMz_subDegL x]; split_ifs; exact le_rfl; exact Nat.zero_le 1; exact hM_deg.1 x
    have hMz_adm : G.IsAdmissibleMatching35 Mz := by
      have ⟨hm, hs⟩ := (isMatching_iff_subDeg G Mz).mpr ⟨hMz_degL_le, hMz_subDegR⟩
      refine ⟨hm, hs, fun y x hxy => ?_⟩
      obtain ⟨e, heM, heL, heR⟩ := hMadm.2.2 y x hxy
      refine ⟨e, Finset.mem_symmDiff.mpr (Or.inl ⟨heM, ?_⟩), heL, heR⟩
      intro he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp e'.2.2).2 ⟨x, heR.symm ▸ hxy⟩
    -- Compute unmatchedDeg Mz y = (∑ x ∈ U.erase u, mult x y) + mult z y!
    have hUz_deg : ∀ y : Y, G.unmatchedDeg Mz y = (∑ x ∈ U.erase u, G.mult x y) + G.mult z y := by
      intro y
      let Uz : Finset X := Finset.univ.filter (fun x => ¬ G.CoversLeft Mz x)
      have hUz_eq : Uz = insert z (U.erase u) := by
        ext x
        simp only [Uz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, U]
        rw [coversLeft_iff_subDegL_eq_one G hMz_degL_le x,
            coversLeft_iff_subDegL_eq_one G hM_deg.1 x, hMz_subDegL x]
        by_cases hxu : x = u
        · subst hxu; simp [hzu_ne.symm]
        · by_cases hxz : x = z
          · subst hxz; simp [hzu_ne]
          · simp [hxu, hxz]
      have hdUz : G.unmatchedDeg Mz y = ∑ x ∈ Uz, G.mult x y := by
        unfold BipMultigraph.unmatchedDeg BipMultigraph.mult
        have h1 := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft Mz (G.left e))) Uz G.left
        have hfilt : (Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft Mz (G.left e))).filter
            (fun e => G.left e ∈ Uz) =
            Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft Mz (G.left e)) := by
          ext e; simp [Uz]
        rw [hfilt] at h1; rw [← h1]
        apply Finset.sum_congr rfl; intro x hx
        congr 1; ext e
        have hxU := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨heR, _⟩, heL⟩ => ⟨heL, heR⟩, fun ⟨heL, heR⟩ => ⟨⟨heR, heL.symm ▸ hxU⟩, heL⟩⟩
      have hznot : z ∉ U.erase u := fun h => hZ_disj_U z hzZ (Finset.mem_of_mem_erase h)
      rw [hdUz, hUz_eq, Finset.sum_insert hznot, add_comm]
    -- Also unmatchedDeg Mz y ≤ 4 because Mz saturates Y!
    have hUz_le4 : ∀ y : Y, G.unmatchedDeg Mz y ≤ 4 := by
      intro y
      obtain ⟨e, heM, heR⟩ := hMz_adm.2.1 y
      have hcov : G.CoversLeft Mz (G.left e) := ⟨e, heM, rfl⟩
      have hlt : G.unmatchedDeg Mz y < G.degR y := by
        unfold BipMultigraph.unmatchedDeg BipMultigraph.degR BipMultigraph.subDegR
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2.1⟩,
          fun hEq => ?_⟩
        have hmem : e ∈ Finset.univ.filter (fun e' => G.right e' = y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩
        rw [← hEq] at hmem
        exact (Finset.mem_filter.mp hmem).2.2 hcov
      have := hG.2.2.2 y; omega
    constructor
    · intro y _; rw [← hUz_deg y]; exact hUz_le4 y
    · -- From Φ(M) ≤ Φ(Mz), deduce g u ≤ c(z)!
      have heq : pick u z = Mz := hpick
      rw [heq] at hselected
      have hphi := hselected hMz_adm
      unfold BipMultigraph.potential35 at hphi
      change (∑ y ∈ Y', G.potentialAt35 y (G.unmatchedDeg M y)) ≤
        ∑ y ∈ Y', G.potentialAt35 y (G.unmatchedDeg Mz y) at hphi
      have hmid_le_U : ∀ y ∈ Y',
          G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y) ≤
          G.potentialAt35 y (∑ x ∈ U, G.mult x y) := by
        intro y _
        have h1 : (∑ x ∈ U.erase u, G.mult x y) + G.mult u y = ∑ x ∈ U, G.mult x y :=
          Finset.sum_erase_add _ _ huU
        have hle : ∑ x ∈ U.erase u, G.mult x y ≤ ∑ x ∈ U, G.mult x y := by omega
        have h4 := hdU_le4 y
        unfold BipMultigraph.potentialAt35
        split_ifs <;>
          (set a := ∑ x ∈ U.erase u, G.mult x y; set b := ∑ x ∈ U, G.mult x y;
           have ha : a ≤ 4 := (by omega); interval_cases a <;> interval_cases b <;> first | omega | decide)
      have hmid_le_Uz : ∀ y ∈ Y',
          G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y) ≤
          G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) := by
        intro y hy
        have h4 : (∑ x ∈ U.erase u, G.mult x y) + G.mult z y ≤ 4 := by rw [← hUz_deg y]; exact hUz_le4 y
        unfold BipMultigraph.potentialAt35
        split_ifs <;>
          (set a := ∑ x ∈ U.erase u, G.mult x y; set b := a + G.mult z y;
           have hab : a ≤ b := Nat.le_add_right _ _;
           have ha : a ≤ 4 := (by omega); interval_cases a <;> interval_cases b <;> first | omega | decide)
      have hg_add : g u + ∑ y ∈ Y', G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y) =
          ∑ y ∈ Y', G.potentialAt35 y (G.unmatchedDeg M y) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y hy
        have h1 : (∑ x ∈ U.erase u, G.mult x y) + G.mult u y = ∑ x ∈ U, G.mult x y :=
          Finset.sum_erase_add _ _ huU
        have hsub : (∑ x ∈ U, G.mult x y) - G.mult u y = ∑ x ∈ U.erase u, G.mult x y := by omega
        rw [hsub, hdU_eq y]
        exact Nat.sub_add_cancel (hmid_le_U y hy)
      have hc_add : (∑ y ∈ Y', (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
            G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y))) +
          ∑ y ∈ Y', G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y) =
          ∑ y ∈ Y', G.potentialAt35 y (G.unmatchedDeg Mz y) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y hy
        rw [hUz_deg y]
        exact Nat.sub_add_cancel (hmid_le_Uz y hy)
      omega
  -- Sum c(z) over z ∈ Z and apply Local Lemma 1.1(2) on R!
  have hsum_c_ge : 4 * Z.card ≤ ∑ z ∈ Z, ∑ y ∈ Y',
      (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
        G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) := by
    calc 4 * Z.card = ∑ _z ∈ Z, 4 := by simp [mul_comm]
      _ ≤ ∑ _z ∈ Z, g u := Finset.sum_le_sum (fun _ _ => hgu4)
      _ ≤ _ := Finset.sum_le_sum (fun z hz => (htoggle z hz).2)
  have hsum_c_lt : ∑ z ∈ Z, ∑ y ∈ Y',
      (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
        G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) < 4 * R.card := by
    rw [Finset.sum_comm]
    -- Every term with y ∉ R has mult z y = 0 for all z ∈ Z (by hZ_closed!), so sum restricts to R!
    have hrestrict : ∑ y ∈ Y', ∑ z ∈ Z,
          (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
            G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) =
        ∑ y ∈ R, ∑ z ∈ Z,
          (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
            G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hyY' hynR
      apply Finset.sum_eq_zero; intro z hzZ
      have hmz0 : G.mult z y = 0 := by
        by_contra hne; exact hynR (hZ_closed z hzZ y hyY' (Nat.pos_of_ne_zero hne))
      simp [hmz0]
    rw [hrestrict]
    -- At each y ∈ R, Z ⊆ (univ \ U).filter (fun j => d' + mult j y ≤ 4)!
    have hterm_le : ∀ y ∈ R,
        ∑ z ∈ Z, (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
          G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) ≤
        if y = ystar then 3 else 4 := by
      intro y hyR
      have hyY' : y ∈ Y' := (Finset.mem_filter.mp hyR).1
      have hyNotFix : ¬ G.IsFixedHigh y := (Finset.mem_filter.mp hyY').2
      have hZsub : Z ⊆ (Finset.univ \ U).filter
          (fun j => (∑ x ∈ U.erase u, G.mult x y) + G.mult j y ≤ 4) := by
        intro z hzZ
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ_disj_U z hzZ⟩, (htoggle z hzZ).1 y hyY'⟩
      have h1 : ∑ z ∈ Z, (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
            G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) ≤
          ∑ j ∈ (Finset.univ \ U).filter
            (fun j => (∑ x ∈ U.erase u, G.mult x y) + G.mult j y ≤ 4),
            (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult j y) -
              G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) :=
        Finset.sum_le_sum_of_subset hZsub
      have hsub_eq : (∑ x ∈ U, G.mult x y) - G.mult u y = ∑ x ∈ U.erase u, G.mult x y := by
        have := Finset.sum_erase_add U (fun x => G.mult x y) huU; omega
      by_cases hyEq : y = ystar
      · subst hyEq
        simp only [↓reduceIte]
        have hloc := local_lemma_1_1_addition G hG hyNotFix (hdU_le4 y) (some u)
          (fun u₀ h => by injection h with h'; subst h'; exact ⟨huU, hystar_pos⟩)
        dsimp only at hloc
        rw [hsub_eq] at hloc
        exact le_trans h1 hloc
      · simp only [hyEq, ↓reduceIte]
        by_cases hpos : 0 < G.mult u y
        · have hloc := local_lemma_1_1_addition G hG hyNotFix (hdU_le4 y) (some u)
            (fun u₀ h => by injection h with h'; subst h'; exact ⟨huU, hpos⟩)
          dsimp only at hloc; rw [hsub_eq] at hloc; exact (le_trans (le_trans h1 hloc) (by decide : 3 ≤ 4))
        · have hm0 : G.mult u y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hpos)
          have hEqU : ∑ x ∈ U.erase u, G.mult x y = ∑ x ∈ U, G.mult x y := by omega
          have hloc := local_lemma_1_1_addition G hG hyNotFix (hdU_le4 y) none (fun _ h => by cases h)
          dsimp only at hloc; simp only [Nat.sub_zero] at hloc
          rw [hEqU] at h1 ⊢
          exact le_trans h1 hloc
    have hlt_sum : ∑ y ∈ R, ∑ z ∈ Z,
          (G.potentialAt35 y ((∑ x ∈ U.erase u, G.mult x y) + G.mult z y) -
            G.potentialAt35 y (∑ x ∈ U.erase u, G.mult x y)) < ∑ _y ∈ R, 4 := by
      apply Finset.sum_lt_sum
      · intro y hyR; have := hterm_le y hyR; split_ifs at this <;> omega
      · refine ⟨ystar, hystar_R, ?_⟩
        have := hterm_le ystar hystar_R; simp only [↓reduceIte] at this; omega
    simp only [Finset.sum_const, smul_eq_mul] at hlt_sum
    omega
  omega

/-- **Claim 1.2:** An admissible matching `M` minimizing `G.potential35 M` satisfies the
Hoffman cut inequality `2|T| ≤ ∑_{y : Y} min 2 (e_G(T, y))` for every subset `T` of uncovered
left vertices `U = X \ V(M)`. -/
theorem claim_1_2_of_min_potential (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M : Finset E} (hMadm : G.IsAdmissibleMatching35 M)
    (hmin : ∀ M' : Finset E, G.IsAdmissibleMatching35 M' → G.potential35 M ≤ G.potential35 M') :
    ∀ T : Finset X, (∀ x ∈ T, ¬ G.CoversLeft M x) →
      2 * T.card ≤ ∑ y : Y, min 2 (∑ x ∈ T, G.mult x y) := by
  obtain ⟨pick, hp⟩ := exists_samples35 G M
  exact claim_1_2_of_no_gain_exchange G hG hMadm hp (fun _ _ _ hN => hmin _ hN)

/-! ## Step 3 & Step 4: MF-Subgraph and Cyclic Interval `5`-Coloring -/

/-- The circulation argument uses only the cut test for this particular matching. -/
theorem mf_of_cut35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M : Finset E} (hMadm : G.IsAdmissibleMatching35 M)
    (hClaim : ∀ T : Finset X, (∀ x ∈ T, ¬ G.CoversLeft M x) →
      2 * T.card ≤ ∑ y : Y, min 2 (∑ x ∈ T, G.mult x y)) :
    ∃ B : Finset E, G.IsMFSubgraph M B := by
  -- Apply Hoffman's bipartite subgraph theorem to G₀ = G - M!
  let E0 := { e : E // e ∉ M }
  let G0 : BipMultigraph X Y E0 := ⟨fun e => G.left e.1, fun e => G.right e.1⟩
  have hM_deg := (isMatching_iff_subDeg G M).mp ⟨hMadm.1, hMadm.2.1⟩
  have hdeg0L : ∀ x : X, G0.degL x = if G.CoversLeft M x then 2 else 3 := by
    intro x
    have h1 : G0.degL x + G.subDegL M x = G.degL x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      have hcard : (Finset.univ.filter (fun e : E0 => G0.left e = x)).card =
          ((Finset.univ \ M).filter (fun e : E => G.left e = x)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩,
            (Finset.mem_filter.mp he).2⟩
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, heL⟩
          exact ⟨⟨e, (Finset.mem_sdiff.mp heS).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, rfl⟩
      rw [hcard, ← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hx3 := hG.2.2.1 x
    have hcov := coversLeft_iff_subDegL_eq_one G hM_deg.1 x
    have hle := hM_deg.1 x
    split_ifs with hc
    · rw [hcov.mp hc] at h1; omega
    · have : G.subDegL M x = 0 := by have := hcov.not.mp hc; omega
      omega
  have hdeg0R : ∀ y : Y, G0.degR y = 4 := by
    intro y
    have h1 : G0.degR y + G.subDegR M y = G.degR y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      have hcard : (Finset.univ.filter (fun e : E0 => G0.right e = y)).card =
          ((Finset.univ \ M).filter (fun e : E => G.right e = y)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩,
            (Finset.mem_filter.mp he).2⟩
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, heR⟩
          exact ⟨⟨e, (Finset.mem_sdiff.mp heS).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
      rw [hcard, ← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [hM_deg.2 y, hG.2.2.2 y] at h1; omega
  let lX : X → ℕ := fun x => if G.CoversLeft M x then 0 else 2
  let uX : X → ℕ := fun x => if G.CoversLeft M x then 1 else 2
  let lY : Y → ℕ := fun _ => 2
  let uY : Y → ℕ := fun _ => 2
  obtain ⟨B0, hB0L, hB0R⟩ := hoffman_bipartite_subgraph G0 lX uX lY uY
    (fun x => by dsimp [lX, uX]; split_ifs <;> omega)
    (fun _ => le_rfl)
    (by
      -- Cut 1: ∑_{x ∈ AX} lX x ≤ 2|AY| + e_{G0}(AX, Y \ AY)
      intro AX AY
      let T := AX.filter (fun x => ¬ G.CoversLeft M x)
      have hlX_eq : ∑ x ∈ AX, lX x = 2 * T.card := by
        have h1 : ∀ x ∈ AX, lX x = if ¬ G.CoversLeft M x then 2 else 0 := fun x _ => by
          dsimp [lX]; split_ifs <;> omega
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, T]
        omega
      rw [hlX_eq]
      have hC := hClaim T (fun x hx => (Finset.mem_filter.mp hx).2)
      refine le_trans hC ?_
      -- Split ∑_{y : Y} min 2 (e_G(T, y)) over AY (≤ 2 each) and Y \ AY (≤ e_{G0}(AX, y) each)!
      have hsplit : ∑ y : Y, min 2 (∑ x ∈ T, G.mult x y) =
          (∑ y ∈ AY, min 2 (∑ x ∈ T, G.mult x y)) +
          (∑ y ∈ Finset.univ \ AY, min 2 (∑ x ∈ T, G.mult x y)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext y; simp
      rw [hsplit]
      have hAY_le : ∑ y ∈ AY, min 2 (∑ x ∈ T, G.mult x y) ≤ ∑ y ∈ AY, uY y :=
        Finset.sum_le_sum (fun y _ => Nat.min_le_left _ _)
      have hOut_le : ∑ y ∈ Finset.univ \ AY, min 2 (∑ x ∈ T, G.mult x y) ≤
          (Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e ∉ AY)).card := by
        have h1 : ∑ y ∈ Finset.univ \ AY, min 2 (∑ x ∈ T, G.mult x y) ≤
            ∑ y ∈ Finset.univ \ AY, ∑ x ∈ T, G.mult x y :=
          Finset.sum_le_sum (fun y _ => Nat.min_le_right _ _)
        refine le_trans h1 ?_
        -- Every edge between T and Y \ AY avoids M (since T ⊆ U!), so it lies in E0!
        have hcard_T : ∑ y ∈ Finset.univ \ AY, ∑ x ∈ T, G.mult x y =
            (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e ∉ AY)).card := by
          have hfib := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e ∉ AY))
            (Finset.univ \ AY) G.right
          have hfilt : (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e ∉ AY)).filter
              (fun e => G.right e ∈ Finset.univ \ AY) =
              Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e ∉ AY) := by
            ext e; simp
          rw [hfilt] at hfib; rw [← hfib]
          apply Finset.sum_congr rfl; intro y hy
          have hynAY : y ∉ AY := (Finset.mem_sdiff.mp hy).2
          have hfib2 := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e = y)) T G.left
          have hfilt2 : (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e = y)).filter
              (fun e => G.left e ∈ T) =
              Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e = y) := by
            ext e; simp; tauto
          rw [hfilt2] at hfib2
          have hEqR : (Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e ∉ AY)).filter
              (fun e => G.right e = y) =
              Finset.univ.filter (fun e : E => G.left e ∈ T ∧ G.right e = y) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ hynAY⟩, h2⟩⟩
          rw [hEqR, ← hfib2]
          apply Finset.sum_congr rfl; intro x hx
          unfold BipMultigraph.mult; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hL, hR⟩ => ⟨⟨hL.symm ▸ hx, hR⟩, hL⟩, fun ⟨⟨_, hR⟩, hL⟩ => ⟨hL, hR⟩⟩
        rw [hcard_T]
        let remaining := Finset.univ.filter (fun e : E0 => G0.left e ∈ AX ∧ G0.right e ∉ AY)
        refine le_trans ?_ (Finset.card_image_le (s := remaining) (f := fun e : E0 => e.1))
        apply Finset.card_le_card
        intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨heT, henAY⟩
        have he0 : e ∉ M := fun heM => (Finset.mem_filter.mp heT).2 ⟨e, heM, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨e, he0⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp heT).1, henAY⟩, rfl⟩
      omega)
    (by
      -- Cut 2: 2|SY| ≤ ∑_{x ∈ BX} uX x + e_{G0}(X \ BX, SY)
      intro BX SY
      have h4SY : 4 * SY.card = ∑ x : X, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card := by
        have hfib1 := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ.filter (fun e : E0 => G0.right e ∈ SY)) (Finset.univ : Finset X) G0.left
        simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hfib1
        have hfib2 := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ : Finset E0) SY G0.right
        have hsum4 : ∑ y ∈ SY, (Finset.univ.filter (fun e : E0 => G0.right e = y)).card = 4 * SY.card := by
          have h1 : ∀ y ∈ SY, (Finset.univ.filter (fun e : E0 => G0.right e = y)).card = 4 := fun y _ => hdeg0R y
          rw [Finset.sum_congr rfl h1]; simp [mul_comm]
        rw [← hsum4, hfib2, ← hfib1]
        apply Finset.sum_congr rfl; intro x _
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      -- Split ∑_{x : X} e0(x, SY) = ∑_{x ∈ BX} e0(x, SY) + e0(X \ BX, SY)
      have hsplit : ∑ x : X, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card =
          (∑ x ∈ BX, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card) +
          (Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY)).card := by
        have h1 : ∑ x : X, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card =
            (∑ x ∈ BX, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card) +
            (∑ x ∈ Finset.univ \ BX, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext x; simp
        rw [h1]; congr 1
        have hfib := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY))
          (Finset.univ \ BX) G0.left
        have hfilt : (Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY)).filter
            (fun e => G0.left e ∈ Finset.univ \ BX) =
            Finset.univ.filter (fun e : E0 => G0.left e ∉ BX ∧ G0.right e ∈ SY) := by ext e; simp; tauto
        rw [hfilt] at hfib; rw [← hfib]
        apply Finset.sum_congr rfl; intro x hx
        have hxnBX := (Finset.mem_sdiff.mp hx).2
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hL, hR⟩ => ⟨⟨hL.symm ▸ hxnBX, hR⟩, hL⟩, fun ⟨⟨_, hR⟩, hL⟩ => ⟨hL, hR⟩⟩
      -- For every x ∈ BX, `2 * uX x ≥ e0(x, SY)`? Wait: if x ∈ U (uX = 2), deg0 = 3, so `2 * 2 = 4 ≥ 3 ≥ e0(x, SY)`!
      -- If x ∈ V(M) (uX = 1), deg0 = 2, so `2 * 1 = 2 ≥ 2 ≥ e0(x, SY)`!!
      -- WHOA!! `e0(x, SY) ≤ 2 * uX x` ALWAYS!!
      -- WAIT A SECOND! Look at that:
      -- `4 * |SY| = ∑_{x ∈ BX} e0(x, SY) + e0(X \ BX, SY) ≤ ∑_{x ∈ BX} (2 * uX x) + 2 * e0(X \ BX, SY)`
      -- `= 2 * (∑_{x ∈ BX} uX x + e0(X \ BX, SY))`!!
      -- Divide by 2: `2 * |SY| ≤ ∑_{x ∈ BX} uX x + e0(X \ BX, SY)` in FIVE LINES!!
      have hle_2uX : ∀ x ∈ BX,
          (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤ 2 * uX x := by
        intro x _
        have hle : (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤ G0.degL x :=
          Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
        have hd := hdeg0L x
        dsimp only [uX]; split_ifs at hd ⊢ <;> omega
      have hsum_BX : ∑ x ∈ BX, (Finset.univ.filter (fun e : E0 => G0.left e = x ∧ G0.right e ∈ SY)).card ≤
          2 * ∑ x ∈ BX, uX x := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hle_2uX
      have hSY_lY : ∑ y ∈ SY, lY y = 2 * SY.card := by simp [lY, mul_comm]
      omega)
  let B : Finset E := B0.image Subtype.val
  have hsubL : ∀ x : X, G.subDegL B x = G0.subDegL B0 x := by
    intro x; unfold BipMultigraph.subDegL; symm
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heB0, heL⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heB0, heL⟩
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heB, heL⟩
      rcases Finset.mem_image.mp heB with ⟨e', he'B0, rfl⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he'B0, heL⟩, rfl⟩
  have hsubR : ∀ y : Y, G.subDegR B y = G0.subDegR B0 y := by
    intro y; unfold BipMultigraph.subDegR; symm
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heB0, heR⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heB0, heR⟩
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heB, heR⟩
      rcases Finset.mem_image.mp heB with ⟨e', he'B0, rfl⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he'B0, heR⟩, rfl⟩
  refine ⟨B, hMadm.1, hMadm.2.1, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_right]; intro e heB heM
    rcases Finset.mem_image.mp heB with ⟨e', _, rfl⟩; exact e'.2 heM
  · intro y; rw [hsubR y]; have := hB0R y; dsimp [lY, uY] at this; omega
  · intro x hncov; rw [hsubL x]; have := hB0L x; dsimp [lX, uX] at this; simp only [hncov, ↓reduceIte] at this; omega
  · intro x hcov; rw [hsubL x]; have := hB0L x; dsimp [lX, uX] at this; simp only [hcov, ↓reduceIte] at this; omega

theorem exists_mf_subgraph_35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    ∃ M B : Finset E, G.IsMFSubgraph M B := by
  let Adms : Finset (Finset E) := Finset.univ.filter G.IsAdmissibleMatching35
  have hne : Adms.Nonempty := by
    obtain ⟨M₀, hM₀⟩ := exists_admissible_matching_35 G hG
    exact ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image Adms G.potential35 hne
  have hMadm : G.IsAdmissibleMatching35 M := (Finset.mem_filter.mp hMmem).2
  have hClaim := claim_1_2_of_min_potential G hG hMadm
    (fun M' hM' => hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩))
  exact ⟨M, mf_of_cut35 G hG hMadm hClaim⟩

/-- Helper: cyclic interval membership for concrete subsets of `ZMod 5`. -/
lemma isCyclicInterval_zmod5_3 (a : ZMod 5) :
    IsCyclicInterval ({a, a + 1, a + 2} : Finset (ZMod 5)) := by
  refine ⟨a, 3, by omega, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp

lemma isCyclicInterval_zmod5_univ :
    IsCyclicInterval (Finset.univ : Finset (ZMod 5)) := by
  refine ⟨0, 5, le_rfl, ?_⟩
  ext z
  simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, zero_add, true_iff]
  refine ⟨z.val, z.val_lt, ?_⟩
  exact ZMod.natCast_zmod_val z

/-- **Theorem 1 (Step 4): Coordinating an MF-subgraph `(M, B)` into a cyclic interval `5`-coloring.** -/
theorem cyclic_interval_5_coloring_of_mf (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M B : Finset E} (hMF : G.IsMFSubgraph M B) :
    ∃ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ := by
  rcases hMF with ⟨hM, hSat, hMB_disj, hBY, hBU, hBV⟩
  have hM_deg := (isMatching_iff_subDeg G M).mp ⟨hM, hSat⟩
  let A : Finset E := (Finset.univ \ M) \ B
  have hpartE : ∀ e : E, (e ∈ M ∧ e ∉ A ∧ e ∉ B) ∨ (e ∉ M ∧ e ∈ A ∧ e ∉ B) ∨ (e ∉ M ∧ e ∉ A ∧ e ∈ B) := by
    intro e
    by_cases h1 : e ∈ M
    · left; exact ⟨h1, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h1,
        Finset.disjoint_left.mp hMB_disj h1⟩
    · by_cases h2 : e ∈ B
      · right; right; exact ⟨h1, fun h => (Finset.mem_sdiff.mp h).2 h2, h2⟩
      · right; left; exact ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩, h2⟩
  have hdeg_splitL : ∀ x : X, G.subDegL M x + G.subDegL A x + G.subDegL B x = 3 := by
    intro x
    rw [← hG.2.2.1 x]
    unfold BipMultigraph.degL BipMultigraph.subDegL
    have hdisjMA : Disjoint M A := Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    have hunion : M ∪ A ∪ B = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpartE e with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> tauto
    rw [← hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Finset.disjoint_union_left.mpr ⟨hMB_disj, hdisjAB⟩)), Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjMA)]
  have hdeg_splitR : ∀ y : Y, G.subDegR M y + G.subDegR A y + G.subDegR B y = 5 := by
    intro y
    rw [← hG.2.2.2 y]
    unfold BipMultigraph.degR BipMultigraph.subDegR
    have hdisjMA : Disjoint M A := Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
    have hunion : M ∪ A ∪ B = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpartE e with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> tauto
    rw [← hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Finset.disjoint_union_left.mpr ⟨hMB_disj, hdisjAB⟩)), Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjMA)]
  have hAY : ∀ y : Y, G.subDegR A y = 2 := fun y => by
    have := hdeg_splitR y; rw [hM_deg.2 y, hBY y] at this; omega
  have hAX_le : ∀ x : X, G.subDegL A x ≤ 2 := fun x => by
    have := hdeg_splitL x
    by_cases hc : G.CoversLeft M x
    · rw [(coversLeft_iff_subDegL_eq_one G hM_deg.1 x).mp hc] at this; omega
    · rw [hBU x hc] at this; omega
  have hBX_le : ∀ x : X, G.subDegL B x ≤ 2 := fun x => by
    by_cases hc : G.CoversLeft M x
    · have := hBV x hc; omega
    · rw [hBU x hc]
  -- Extract path-endpoint matchings pairA, pairB and 2-color their union!
  obtain ⟨pairA, hpairA, hcolA⟩ :=
    bipartite_deg2_path_matching_and_coloring G A.card A le_rfl (fun y => Or.inr (hAY y)) hAX_le
  obtain ⟨pairB, hpairB, hcolB⟩ :=
    bipartite_deg2_path_matching_and_coloring G B.card B le_rfl (fun y => Or.inr (hBY y)) hBX_le
  let SA : Finset X := Finset.univ.filter (fun x => G.subDegL A x = 1)
  let SB : Finset X := Finset.univ.filter (fun x => G.subDegL B x = 1)
  obtain ⟨β, hβA, hβB⟩ := exists_two_coloring_two_matchings pairA pairB (SA.card + SB.card) SA SB le_rfl
    (fun x hx => by
      have ⟨h1, h2, h3⟩ := hpairA x (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2, h3⟩)
    (fun x hx => by
      have ⟨h1, h2, h3⟩ := hpairB x (Finset.mem_filter.mp hx).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2, h3⟩)
  obtain ⟨cA, hcA_prop, hcA_miss⟩ := hcolA β (fun x hx => hβA x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  obtain ⟨cB, hcB_prop, hcB_miss⟩ := hcolB β (fun x hx => hβB x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  -- Map colors to ZMod 5: M -> 0; A false -> 1, A true -> 4; B false -> 2, B true -> 3!
  -- Notice: if β x = false: A-edge has cA = true -> 4 (misses 1); B-edge has cB = true -> 3 (misses 2)!
  --         if β x = true:  A-edge has cA = false -> 1 (misses 4); B-edge has cB = false -> 2 (misses 3)!
  let φ : E → ZMod 5 := fun e =>
    if e ∈ M then 0
    else if e ∈ A then (if cA e then 4 else 1)
    else (if cB e then 3 else 2)
  have hφ_prop : G.IsProperColoring φ := by
    rw [isProperColoring_iff]
    intro e₁ e₂ hne hor
    rcases hpartE e₁ with ⟨h1M, h1nA, h1nB⟩ | ⟨h1nM, h1A, h1nB⟩ | ⟨h1nM, h1nA, h1B⟩ <;>
    rcases hpartE e₂ with ⟨h2M, h2nA, h2nB⟩ | ⟨h2nM, h2A, h2nB⟩ | ⟨h2nM, h2nA, h2B⟩
    · rcases hor with hL | hR
      · exact False.elim ((hM e₁ h1M e₂ h2M hne).1 hL)
      · exact False.elim ((hM e₁ h1M e₂ h2M hne).2 hR)
    · simp only [φ, h1M, h2nM, h2A, ↓reduceIte]; cases cA e₂ <;> decide
    · simp only [φ, h1M, h2nM, h2nA, ↓reduceIte]; cases cB e₂ <;> decide
    · simp only [φ, h1nM, h1A, h2M, ↓reduceIte]; cases cA e₁ <;> decide
    · simp only [φ, h1nM, h1A, h2nM, h2A, ↓reduceIte]
      have hneC := hcA_prop e₁ h1A e₂ h2A hne hor
      cases h1 : cA e₁ <;> cases h2 : cA e₂ <;> simp_all <;> decide
    · simp only [φ, h1nM, h1A, h2nM, h2nA, ↓reduceIte]
      cases cA e₁ <;> cases cB e₂ <;> decide
    · simp only [φ, h1nM, h1nA, h2M, ↓reduceIte]; cases cB e₁ <;> decide
    · simp only [φ, h1nM, h1nA, h2nM, h2A, ↓reduceIte]
      cases cB e₁ <;> cases cA e₂ <;> decide
    · simp only [φ, h1nM, h1nA, h2nM, h2nA, ↓reduceIte]
      have hneC := hcB_prop e₁ h1B e₂ h2B hne hor
      cases h1 : cB e₁ <;> cases h2 : cB e₂ <;> simp_all <;> decide
  refine ⟨φ, hφ_prop, ?_⟩
  rintro (x | y)
  · rw [toMultigraph_palette_inl]
    have hcard3 : (G.paletteL φ x).card = 3 := (card_paletteL_of_proper G hφ_prop x).trans (hG.2.2.1 x)
    -- Helper: if S has card 3 and S ⊆ T with T.card = 3, then S = T!
    have hsub3 : ∀ T : Finset (ZMod 5), T.card = 3 → G.paletteL φ x ⊆ T → G.paletteL φ x = T :=
      fun T hT hsub => Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hcov : G.CoversLeft M x
    · have hMx1 : G.subDegL M x = 1 := (coversLeft_iff_subDegL_eq_one G hM_deg.1 x).mp hcov
      have hB_le1 := hBV x hcov
      by_cases hB0 : G.subDegL B x = 0
      · -- (d_M, d_A, d_B) = (1, 2, 0): misses {2, 3}, palette = {4, 0, 1}!
        have hEq : G.paletteL φ x = {(4 : ZMod 5), 4 + 1, 4 + 2} := by
          apply hsub3 _ (by decide)
          intro c hc
          rcases memMapped.mp hc with ⟨e, he, rfl⟩
          have heL := (Finset.mem_filter.mp he).2
          rcases hpartE e with ⟨h1M, _, _⟩ | ⟨h1nM, h1A, _⟩ | ⟨_, _, h1B⟩
          · simp only [φ, h1M, ↓reduceIte]; decide
          · simp only [φ, h1nM, h1A, ↓reduceIte]; cases cA e <;> decide
          · exfalso
            have hpos : 0 < G.subDegL B x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨h1B, heL⟩⟩
            omega
        rw [hEq]; exact isCyclicInterval_zmod5_3 4
      · -- (d_M, d_A, d_B) = (1, 1, 1): misses {1, 2} if β x = false, {3, 4} if β x = true!
        have hB1 : G.subDegL B x = 1 := by omega
        have hA1 : G.subDegL A x = 1 := by have := hdeg_splitL x; omega
        cases hβx : β x
        · -- β x = false -> A-edge gets 4, B-edge gets 3, M-edge gets 0 -> palette {3, 4, 0}!
          have hEq : G.paletteL φ x = {(3 : ZMod 5), 3 + 1, 3 + 2} := by
            apply hsub3 _ (by decide)
            intro c hc
            rcases memMapped.mp hc with ⟨e, he, rfl⟩
            have heL := (Finset.mem_filter.mp he).2
            rcases hpartE e with ⟨h1M, _, _⟩ | ⟨h1nM, h1A, _⟩ | ⟨h1nM, h1nA, h1B⟩
            · simp only [φ, h1M, ↓reduceIte]; decide
            · have hcA := hcA_miss x hA1 e h1A heL
              simp only [φ, h1nM, h1A, hcA, hβx, Bool.not_false, ↓reduceIte]; decide
            · have hcB := hcB_miss x hB1 e h1B heL
              simp only [φ, h1nM, h1nA, hcB, hβx, Bool.not_false, ↓reduceIte]; decide
          rw [hEq]; exact isCyclicInterval_zmod5_3 3
        · -- β x = true -> A-edge gets 1, B-edge gets 2, M-edge gets 0 -> palette {0, 1, 2}!
          have hEq : G.paletteL φ x = {(0 : ZMod 5), 0 + 1, 0 + 2} := by
            apply hsub3 _ (by decide)
            intro c hc
            rcases memMapped.mp hc with ⟨e, he, rfl⟩
            have heL := (Finset.mem_filter.mp he).2
            rcases hpartE e with ⟨h1M, _, _⟩ | ⟨h1nM, h1A, _⟩ | ⟨h1nM, h1nA, h1B⟩
            · simp only [φ, h1M, ↓reduceIte]; decide
            · have hcA := hcA_miss x hA1 e h1A heL
              simp only [φ, h1nM, h1A, hcA, hβx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
            · have hcB := hcB_miss x hB1 e h1B heL
              simp only [φ, h1nM, h1nA, hcB, hβx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          rw [hEq]; exact isCyclicInterval_zmod5_3 0
    · -- x ∈ U: (d_M, d_A, d_B) = (0, 1, 2): misses {0, 1} if β x = false, {0, 4} if β x = true!
      have hM0 : G.subDegL M x = 0 := by
        have := (coversLeft_iff_subDegL_eq_one G hM_deg.1 x).not.mp hcov
        have := hM_deg.1 x; omega
      have hB2 := hBU x hcov
      have hA1 : G.subDegL A x = 1 := by have := hdeg_splitL x; omega
      cases hβx : β x
      · -- β x = false -> A-edge gets 4, B-edges in {2, 3} -> palette {2, 3, 4}!
        have hEq : G.paletteL φ x = {(2 : ZMod 5), 2 + 1, 2 + 2} := by
          apply hsub3 _ (by decide)
          intro c hc
          rcases memMapped.mp hc with ⟨e, he, rfl⟩
          have heL := (Finset.mem_filter.mp he).2
          rcases hpartE e with ⟨h1M, _, _⟩ | ⟨h1nM, h1A, _⟩ | ⟨h1nM, h1nA, _⟩
          · exact False.elim (hcov ⟨e, h1M, heL⟩)
          · have hcA := hcA_miss x hA1 e h1A heL
            simp only [φ, h1nM, h1A, hcA, hβx, Bool.not_false, ↓reduceIte]; decide
          · simp only [φ, h1nM, h1nA, ↓reduceIte]; cases cB e <;> decide
        rw [hEq]; exact isCyclicInterval_zmod5_3 2
      · -- β x = true -> A-edge gets 1, B-edges in {2, 3} -> palette {1, 2, 3}!
        have hEq : G.paletteL φ x = {(1 : ZMod 5), 1 + 1, 1 + 2} := by
          apply hsub3 _ (by decide)
          intro c hc
          rcases memMapped.mp hc with ⟨e, he, rfl⟩
          have heL := (Finset.mem_filter.mp he).2
          rcases hpartE e with ⟨h1M, _, _⟩ | ⟨h1nM, h1A, _⟩ | ⟨h1nM, h1nA, _⟩
          · exact False.elim (hcov ⟨e, h1M, heL⟩)
          · have hcA := hcA_miss x hA1 e h1A heL
            simp only [φ, h1nM, h1A, hcA, hβx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          · simp only [φ, h1nM, h1nA, ↓reduceIte]; cases cB e <;> decide
        rw [hEq]; exact isCyclicInterval_zmod5_3 1
  · -- Every y ∈ Y has full palette univ : Finset (ZMod 5)
    rw [toMultigraph_palette_inr]
    have hcard5 : (G.paletteR φ y).card = 5 := (card_paletteR_of_proper G hφ_prop y).trans (hG.2.2.2 y)
    have hEq : G.paletteR φ y = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard5)
    rw [hEq]
    exact isCyclicInterval_zmod5_univ

/-- Every cyclic interval `5`-coloring of a `(3, 5)`-biregular multigraph uses at most `6` palettes. -/
lemma cyclic_interval_5_palettes_le_six (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {φ : E → ZMod 5} (hφ : G.IsCyclicIntervalColoring φ) :
    (G.palettes φ).card ≤ 6 := by
  have hsub : G.palettes φ ⊆
      insert Finset.univ ((Finset.univ : Finset (ZMod 5)).image
        (fun a => (Finset.range 3).image (fun i : ℕ => a + (i : ZMod 5)))) := by
    intro S hS
    rcases memMapped.mp hS with ⟨v, _, rfl⟩
    rcases v with x | y
    · rw [toMultigraph_palette_inl]
      have hcard3 : (G.paletteL φ x).card = 3 := (card_paletteL_of_proper G hφ.1 x).trans (hG.2.2.1 x)
      rcases hφ.2 (Sum.inl x) with ⟨a, len, hlen5, hEq⟩
      rw [toMultigraph_palette_inl] at hEq
      have hlen3 : len = 3 := by
        have hinj : Set.InjOn (fun i : ℕ => a + (i : ZMod 5)) (Finset.range len) := by
          intro i₁ hi₁ i₂ hi₂ hE
          simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
          have h1 : (i₁ : ZMod 5) = (i₂ : ZMod 5) := add_left_cancel hE
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at h2
          exact h2
        rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_range] at hcard3
        exact hcard3
      subst hlen3
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hEq.symm⟩)
    · rw [toMultigraph_palette_inr]
      have hcard5 : (G.paletteR φ y).card = 5 := (card_paletteR_of_proper G hφ.1 y).trans (hG.2.2.2 y)
      exact Finset.mem_insert.mpr (Or.inl (Finset.eq_univ_of_card _ (by simpa using hcard5)))
  calc (G.palettes φ).card
      ≤ (insert Finset.univ ((Finset.univ : Finset (ZMod 5)).image
          (fun a => (Finset.range 3).image (fun i : ℕ => a + (i : ZMod 5))))).card :=
          Finset.card_le_card hsub
    _ ≤ 1 + ((Finset.univ : Finset (ZMod 5)).image (fun a => (Finset.range 3).image (fun i : ℕ => a + (i : ZMod 5)))).card := by
          have := Finset.card_insert_le (Finset.univ : Finset (ZMod 5))
            ((Finset.univ : Finset (ZMod 5)).image
              (fun a => (Finset.range 3).image (fun i : ℕ => a + (i : ZMod 5))))
          omega
    _ ≤ 1 + (Finset.univ : Finset (ZMod 5)).card := Nat.add_le_add_left Finset.card_image_le 1
    _ = 6 := by simp

theorem paletteIndex_le_six_of_35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    G.paletteIndex ≤ 6 := by
  obtain ⟨M, B, hMF⟩ := exists_mf_subgraph_35 G hG
  obtain ⟨φ, hφ⟩ := cyclic_interval_5_coloring_of_mf G hG hMF
  exact le_trans (paletteIndex_le G hφ.1) (cyclic_interval_5_palettes_le_six G hG hφ)

end Theorem1

end PaletteIndexBiregular
