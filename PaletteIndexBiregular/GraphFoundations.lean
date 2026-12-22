/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Combinatorial Graph-Theory Foundations for `PaletteIndexBiregular`

Pure-kernel proofs (zero external hypotheses) of:
1. Bipartite double counting, palette cardinality, and `paletteIndex` bounds;
2. Hall's Marriage Theorem for `BipMultigraph`;
3. König's Edge-Coloring Theorem for finite bipartite loopless multigraphs;
4. Hoffman's Bipartite `(l, u)`-Subgraph Theorem via alternating-path deficiency minimization;
5. Petersen's `2`-Factor Theorem for `2d`-regular looped multigraphs;
6. Max-degree-`2` bipartite decomposition into cycles / endpoint-matched paths and prescribed
   `2`-edge-coloring, plus `2`-vertex-coloring of max-degree-`2` even-cycle multigraphs.
-/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 1: Basic Counting, Incidence, and Palette Lemmas -/

section BasicCounting

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

omit [Fintype X] [Fintype Y] [Fintype E] in
lemma toMultigraph_isIncident_inl (G : BipMultigraph X Y E) (e : E) (x : X) :
    G.toMultigraph.IsIncident e (Sum.inl x) ↔ G.left e = x := by
  simp [BipMultigraph.toMultigraph, Multigraph.IsIncident]

omit [Fintype X] [Fintype Y] [Fintype E] in
lemma toMultigraph_isIncident_inr (G : BipMultigraph X Y E) (e : E) (y : Y) :
    G.toMultigraph.IsIncident e (Sum.inr y) ↔ G.right e = y := by
  simp [BipMultigraph.toMultigraph, Multigraph.IsIncident]

omit [Fintype X] [Fintype Y] in
lemma toMultigraph_palette_inl {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (x : X) :
    G.toMultigraph.palette φ (Sum.inl x) = G.paletteL φ x := by
  unfold Multigraph.palette BipMultigraph.paletteL
  congr 1; ext e; simp [toMultigraph_isIncident_inl]

omit [Fintype X] [Fintype Y] in
lemma toMultigraph_palette_inr {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) (y : Y) :
    G.toMultigraph.palette φ (Sum.inr y) = G.paletteR φ y := by
  unfold Multigraph.palette BipMultigraph.paletteR
  congr 1; ext e; simp [toMultigraph_isIncident_inr]

lemma palettes_eq_union {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) :
    G.palettes φ = Finset.univ.image (G.paletteL φ) ∪ Finset.univ.image (G.paletteR φ) := by
  ext S
  simp only [BipMultigraph.palettes, Multigraph.palettes, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_union]
  constructor
  · rintro ⟨v | v, rfl⟩
    · left; exact ⟨v, (toMultigraph_palette_inl G φ v).symm⟩
    · right; exact ⟨v, (toMultigraph_palette_inr G φ v).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨Sum.inl x, toMultigraph_palette_inl G φ x⟩
    · exact ⟨Sum.inr y, toMultigraph_palette_inr G φ y⟩

omit [Fintype X] [Fintype Y] [Fintype E] in
lemma isProperColoring_iff {C : Type*} (G : BipMultigraph X Y E) (φ : E → C) :
    G.IsProperColoring φ ↔
      ∀ e₁ e₂ : E, e₁ ≠ e₂ → (G.left e₁ = G.left e₂ ∨ G.right e₁ = G.right e₂) →
        φ e₁ ≠ φ e₂ := by
  constructor
  · intro h e₁ e₂ hne hor
    apply h e₁ e₂ hne
    rcases hor with hl | hr
    · exact ⟨Sum.inl (G.left e₁), by simp [toMultigraph_isIncident_inl],
        by simp [toMultigraph_isIncident_inl, hl]⟩
    · exact ⟨Sum.inr (G.right e₁), by simp [toMultigraph_isIncident_inr],
        by simp [toMultigraph_isIncident_inr, hr]⟩
  · intro h e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    apply h e₁ e₂ hne
    cases v with
    | inl x =>
      left
      rw [toMultigraph_isIncident_inl] at hv₁ hv₂
      exact hv₁.trans hv₂.symm
    | inr y =>
      right
      rw [toMultigraph_isIncident_inr] at hv₁ hv₂
      exact hv₁.trans hv₂.symm

omit [Fintype Y] [Fintype E] in
lemma sum_subDegL (G : BipMultigraph X Y E) (F : Finset E) :
    ∑ x : X, G.subDegL F x = F.card := by
  unfold BipMultigraph.subDegL
  simpa using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ G.left

omit [Fintype X] [Fintype E] in
lemma sum_subDegR (G : BipMultigraph X Y E) (F : Finset E) :
    ∑ y : Y, G.subDegR F y = F.card := by
  unfold BipMultigraph.subDegR
  simpa using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ G.right

lemma sum_degL (G : BipMultigraph X Y E) :
    ∑ x : X, G.degL x = Fintype.card E := by
  simpa [BipMultigraph.degL] using sum_subDegL G Finset.univ

lemma sum_degR (G : BipMultigraph X Y E) :
    ∑ y : Y, G.degR y = Fintype.card E := by
  simpa [BipMultigraph.degR] using sum_subDegR G Finset.univ

lemma biregular_edge_count (G : BipMultigraph X Y E) {a b : ℕ} (hG : G.IsBiregular a b) :
    a * Fintype.card X = Fintype.card E ∧ b * Fintype.card Y = Fintype.card E := by
  rcases hG with ⟨_, _, hL, hR⟩
  constructor
  · have := sum_degL G
    simp only [hL, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    linarith
  · have := sum_degR G
    simp only [hR, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    linarith

lemma biregular_card_eq (G : BipMultigraph X Y E) {a b : ℕ} (hG : G.IsBiregular a b) :
    a * Fintype.card X = b * Fintype.card Y := by
  have ⟨h1, h2⟩ := biregular_edge_count G hG
  linarith

lemma card_paletteL_of_proper {C : Type*} (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) (x : X) :
    (G.paletteL φ x).card = G.degL x := by
  unfold BipMultigraph.paletteL BipMultigraph.degL BipMultigraph.subDegL
  apply Finset.card_image_of_injOn
  intro e₁ he₁ e₂ he₂ hEq
  by_contra hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne (Or.inl (he₁.trans he₂.symm)) hEq

lemma card_paletteR_of_proper {C : Type*} (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) (y : Y) :
    (G.paletteR φ y).card = G.degR y := by
  unfold BipMultigraph.paletteR BipMultigraph.degR BipMultigraph.subDegR
  apply Finset.card_image_of_injOn
  intro e₁ he₁ e₂ he₂ hEq
  by_contra hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne (Or.inr (he₁.trans he₂.symm)) hEq

lemma palettes_card_add_of_biregular {C : Type*} (G : BipMultigraph X Y E) {a b : ℕ}
    (hG : G.IsBiregular a b) (hab : a < b) {φ : E → C} (hφ : G.IsProperColoring φ) :
    (G.palettes φ).card =
      (Finset.univ.image (G.paletteL φ)).card + (Finset.univ.image (G.paletteR φ)).card := by
  rw [palettes_eq_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro S hSL hSR
  rw [Finset.mem_image] at hSL hSR
  rcases hSL with ⟨x, _, rfl⟩
  rcases hSR with ⟨y, _, hEq⟩
  have h1 := card_paletteL_of_proper G hφ x
  have h2 := card_paletteR_of_proper G hφ y
  rw [hG.2.2.1 x] at h1
  rw [hG.2.2.2 y] at h2
  rw [hEq] at h2
  omega

lemma color_class_card_eq_left {C : Type*} (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) (c : C) :
    (Finset.univ.filter (fun x : X => c ∈ G.paletteL φ x)).card =
      (Finset.univ.filter (fun e : E => φ e = c)).card := by
  symm
  refine Finset.card_bij (fun e _ => G.left e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    unfold BipMultigraph.paletteL
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he⟩
  · intro e₁ he₁ e₂ he₂ hL
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne (Or.inl hL) (he₁.trans he₂.symm)
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_image.mp hx' with ⟨e, he, hφe⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe⟩, (Finset.mem_filter.mp he).2⟩

lemma color_class_card_eq_right {C : Type*} (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) (c : C) :
    (Finset.univ.filter (fun y : Y => c ∈ G.paletteR φ y)).card =
      (Finset.univ.filter (fun e : E => φ e = c)).card := by
  symm
  refine Finset.card_bij (fun e _ => G.right e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    unfold BipMultigraph.paletteR
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he⟩
  · intro e₁ he₁ e₂ he₂ hR
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact (isProperColoring_iff G φ).mp hφ e₁ e₂ hne (Or.inr hR) (he₁.trans he₂.symm)
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_image.mp hy' with ⟨e, he, hφe⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe⟩, (Finset.mem_filter.mp he).2⟩

lemma palettes_card_comp_inj {C₁ C₂ : Type*} (G : BipMultigraph X Y E) (φ : E → C₁)
    {f : C₁ → C₂} (hf : Function.Injective f) :
    (G.palettes (f ∘ φ)).card = (G.palettes φ).card := by
  have himg : G.palettes (f ∘ φ) = (G.palettes φ).image (Finset.image f) := by
    ext S
    simp only [BipMultigraph.palettes, Multigraph.palettes, Multigraph.palette,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨(Finset.univ.filter (fun e => G.toMultigraph.IsIncident e v)).image φ,
        ⟨v, rfl⟩, ?_⟩
      rw [Finset.image_image]
    · rintro ⟨T, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by rw [Finset.image_image]⟩
  rw [himg]
  apply Finset.card_image_of_injective
  intro A B hAB
  ext c
  have := Finset.ext_iff.mp hAB (f c)
  simp only [Finset.mem_image, hf.eq_iff, exists_eq_right] at this
  exact this

omit [Fintype X] [Fintype Y] [Fintype E] in
lemma isProperColoring_comp_inj {C₁ C₂ : Type*} (G : BipMultigraph X Y E) {φ : E → C₁}
    (hφ : G.IsProperColoring φ) {f : C₁ → C₂} (hf : Function.Injective f) :
    G.IsProperColoring (f ∘ φ) := by
  intro e₁ e₂ hne hinc hEq
  exact hφ e₁ e₂ hne hinc (hf hEq)

lemma paletteIndex_le {C : Type*} [Fintype C] (G : BipMultigraph X Y E) {φ : E → C}
    (hφ : G.IsProperColoring φ) :
    G.paletteIndex ≤ (G.palettes φ).card := by
  let eC := Fintype.equivFin C
  have hmem : (G.palettes φ).card ∈
      { p : ℕ | ∃ (n : ℕ) (ψ : E → Fin n), G.IsProperColoring ψ ∧ (G.palettes ψ).card = p } := by
    refine ⟨Fintype.card C, eC ∘ φ, isProperColoring_comp_inj G hφ eC.injective, ?_⟩
    exact palettes_card_comp_inj G φ eC.injective
  exact Nat.sInf_le hmem

lemma exists_coloring_paletteIndex (G : BipMultigraph X Y E) :
    ∃ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ ∧ (G.palettes φ).card = G.paletteIndex := by
  let S := { p : ℕ | ∃ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ ∧ (G.palettes φ).card = p }
  have hne : S.Nonempty := by
    let eE := Fintype.equivFin E
    refine ⟨(G.palettes eE).card, Fintype.card E, eE, ?_, rfl⟩
    intro e₁ e₂ hne _ hEq
    exact hne (eE.injective hEq)
  exact Nat.sInf_mem hne

lemma le_paletteIndex_of_forall (G : BipMultigraph X Y E) (k : ℕ)
    (h : ∀ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ → k ≤ (G.palettes φ).card) :
    k ≤ G.paletteIndex := by
  rcases exists_coloring_paletteIndex G with ⟨n, φ, hφ, hcard⟩
  rw [← hcard]
  exact h n φ hφ

end BasicCounting

/-! ## Section 2: Hall's Marriage Theorem for `BipMultigraph` -/

section HallBip

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

lemma exists_matching_saturating_Y_of_hall (G : BipMultigraph X Y E)
    (hHall : ∀ S : Finset Y,
      S.card ≤ (S.biUnion (fun y => Finset.univ.filter (fun x : X => 0 < G.mult x y))).card) :
    ∃ M : Finset E, G.IsMatching M ∧ G.SaturatesY M := by
  let t : Y → Finset X := fun y => Finset.univ.filter (fun x : X => 0 < G.mult x y)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hex : ∀ y : Y, ∃ e : E, G.left e = f y ∧ G.right e = y := by
    intro y
    have hm := (Finset.mem_filter.mp (hf_mem y)).2
    unfold BipMultigraph.mult at hm
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  choose g hgL hgR using hex
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ hEq
    have := congrArg G.right hEq
    rw [hgR y₁, hgR y₂] at this
    exact this
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨y₁, _, rfl⟩
    rcases he₂ with ⟨y₂, _, rfl⟩
    have hyne : y₁ ≠ y₂ := fun h => hne (congrArg g h)
    rw [hgL, hgL, hgR, hgR]
    exact ⟨fun h => hyne (hf_inj h), hyne⟩
  · intro y
    exact ⟨g y, Finset.mem_image_of_mem g (Finset.mem_univ y), hgR y⟩

lemma exists_matching_saturating_Y_of_deg_bound (G : BipMultigraph X Y E) (d : ℕ) (hd : 1 ≤ d)
    (hL : ∀ x : X, G.degL x ≤ d) (hR : ∀ y : Y, d ≤ G.degR y) :
    ∃ M : Finset E, G.IsMatching M ∧ G.SaturatesY M := by
  apply exists_matching_saturating_Y_of_hall G
  intro S
  let NS := S.biUnion (fun y => Finset.univ.filter (fun x : X => 0 < G.mult x y))
  let ES := Finset.univ.filter (fun e : E => G.right e ∈ S)
  have h1 : d * S.card ≤ ES.card := by
    have hsum : ∑ y ∈ S, G.degR y = ES.card := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      simpa [ES] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ S G.right
    calc d * S.card = ∑ _y ∈ S, d := by simp [mul_comm]
      _ ≤ ∑ y ∈ S, G.degR y := Finset.sum_le_sum (fun y _ => hR y)
      _ = ES.card := hsum
  have h2 : ES.card ≤ d * NS.card := by
    have hsub : ES ⊆ Finset.univ.filter (fun e : E => G.left e ∈ NS) := by
      intro e he
      simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      refine Finset.mem_biUnion.mpr ⟨G.right e, he, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold BipMultigraph.mult
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have hsum : ∑ x ∈ NS, G.degL x = (Finset.univ.filter (fun e : E => G.left e ∈ NS)).card := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ NS G.left
    calc ES.card ≤ (Finset.univ.filter (fun e : E => G.left e ∈ NS)).card :=
          Finset.card_le_card hsub
      _ = ∑ x ∈ NS, G.degL x := hsum.symm
      _ ≤ ∑ _x ∈ NS, d := Finset.sum_le_sum (fun x _ => hL x)
      _ = d * NS.card := by simp [mul_comm]
  have h3 : d * S.card ≤ d * NS.card := le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

end HallBip

/-! ## Section 3: König's Edge-Coloring Theorem for `BipMultigraph` -/

section Konig

/-- Regularization step: given a `BipMultigraph` of max degree `≤ Δ + 1`, there exists a matching
covering every vertex of degree `Δ + 1` on both sides. -/
lemma exists_matching_covering_maxDeg {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (Δ : ℕ)
    (hL : ∀ x : X, G.degL x ≤ Δ + 1) (hR : ∀ y : Y, G.degR y ≤ Δ + 1) :
    ∃ M : Finset E, G.IsMatching M ∧
      (∀ x : X, G.degL x = Δ + 1 → G.CoversLeft M x) ∧
      (∀ y : Y, G.degR y = Δ + 1 → ∃ e ∈ M, G.right e = y) := by
  -- Build a (Δ + 1)-regular bipartite multigraph on (X ⊕ Y, Y ⊕ X)
  let PadL := Σ x : X, Fin (Δ + 1 - G.degL x)
  let PadR := Σ y : Y, Fin (Δ + 1 - G.degR y)
  let EStar := (E ⊕ E) ⊕ (PadL ⊕ PadR)
  let GStar : BipMultigraph (X ⊕ Y) (Y ⊕ X) EStar := {
    left := fun
      | Sum.inl (Sum.inl e) => Sum.inl (G.left e)
      | Sum.inl (Sum.inr e) => Sum.inr (G.right e)
      | Sum.inr (Sum.inl p) => Sum.inl p.1
      | Sum.inr (Sum.inr q) => Sum.inr q.1
    right := fun
      | Sum.inl (Sum.inl e) => Sum.inl (G.right e)
      | Sum.inl (Sum.inr e) => Sum.inr (G.left e)
      | Sum.inr (Sum.inl p) => Sum.inr p.1
      | Sum.inr (Sum.inr q) => Sum.inl q.1
  }
  have hPadL_card : ∀ x : X,
      (Finset.univ.filter (fun p : PadL => p.1 = x)).card = Δ + 1 - G.degL x := by
    intro x
    refine Eq.trans ?_ (Fintype.card_fin (Δ + 1 - G.degL x))
    refine Finset.card_bij (fun p hp => ⟨p.2.1, by
      have h := (Finset.mem_filter.mp hp).2; exact h ▸ p.2.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨x₁, i₁⟩ hp₁ ⟨x₂, i₂⟩ hp₂ hEq
      have h1 : x₁ = x := (Finset.mem_filter.mp hp₁).2
      have h2 : x₂ = x := (Finset.mem_filter.mp hp₂).2
      subst h1; subst h2
      exact congrArg (Sigma.mk _) (Fin.ext (congrArg Fin.val hEq))
    · intro i _
      exact ⟨⟨x, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hPadR_card : ∀ y : Y,
      (Finset.univ.filter (fun q : PadR => q.1 = y)).card = Δ + 1 - G.degR y := by
    intro y
    refine Eq.trans ?_ (Fintype.card_fin (Δ + 1 - G.degR y))
    refine Finset.card_bij (fun q hq => ⟨q.2.1, by
      have h := (Finset.mem_filter.mp hq).2; exact h ▸ q.2.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨y₁, i₁⟩ hq₁ ⟨y₂, i₂⟩ hq₂ hEq
      have h1 : y₁ = y := (Finset.mem_filter.mp hq₁).2
      have h2 : y₂ = y := (Finset.mem_filter.mp hq₂).2
      subst h1; subst h2
      exact congrArg (Sigma.mk _) (Fin.ext (congrArg Fin.val hEq))
    · intro i _
      exact ⟨⟨y, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hStarL : ∀ u : X ⊕ Y, GStar.degL u ≤ Δ + 1 := by
    rintro (x | y)
    · have hcard : GStar.degL (Sum.inl x) = G.degL x + (Δ + 1 - G.degL x) := by
        let S1 : Finset EStar := (Finset.univ.filter (fun e : E => G.left e = x)).image
          (fun e => Sum.inl (Sum.inl e))
        let S2 : Finset EStar := (Finset.univ.filter (fun p : PadL => p.1 = x)).image
          (fun p => Sum.inr (Sum.inl p))
        have hEq : Finset.univ.filter (fun e : EStar => GStar.left e = Sum.inl x) = S1 ∪ S2 := by
          ext e; rcases e with (e | e) | (p | q) <;>
            simp [S1, S2, GStar, EStar, Finset.mem_image]
        have hdeg_def : GStar.degL (Sum.inl x) =
            (Finset.univ.filter (fun e : EStar => GStar.left e = Sum.inl x)).card := by
          unfold BipMultigraph.degL BipMultigraph.subDegL; congr 1; ext; simp
        rw [hdeg_def, hEq, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),
              Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
              hPadL_card x]; rfl
        · rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h⟩
          cases h
      have hx := hL x; omega
    · have hcard : GStar.degL (Sum.inr y) = G.degR y + (Δ + 1 - G.degR y) := by
        let S1 : Finset EStar := (Finset.univ.filter (fun e : E => G.right e = y)).image
          (fun e => Sum.inl (Sum.inr e))
        let S2 : Finset EStar := (Finset.univ.filter (fun q : PadR => q.1 = y)).image
          (fun q => Sum.inr (Sum.inr q))
        have hEq : Finset.univ.filter (fun e : EStar => GStar.left e = Sum.inr y) = S1 ∪ S2 := by
          ext e; rcases e with (e | e) | (p | q) <;>
            simp [S1, S2, GStar, EStar, Finset.mem_image]
        have hdeg_def : GStar.degL (Sum.inr y) =
            (Finset.univ.filter (fun e : EStar => GStar.left e = Sum.inr y)).card := by
          unfold BipMultigraph.degL BipMultigraph.subDegL; congr 1; ext; simp
        rw [hdeg_def, hEq, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)),
              Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
              hPadR_card y]; rfl
        · rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h⟩
          cases h
      have hy := hR y; omega
  have hStarR : ∀ v : Y ⊕ X, Δ + 1 ≤ GStar.degR v := by
    rintro (y | x)
    · have hcard : GStar.degR (Sum.inl y) = G.degR y + (Δ + 1 - G.degR y) := by
        let S1 : Finset EStar := (Finset.univ.filter (fun e : E => G.right e = y)).image
          (fun e => Sum.inl (Sum.inl e))
        let S2 : Finset EStar := (Finset.univ.filter (fun q : PadR => q.1 = y)).image
          (fun q => Sum.inr (Sum.inr q))
        have hEq : Finset.univ.filter (fun e : EStar => GStar.right e = Sum.inl y) = S1 ∪ S2 := by
          ext e; rcases e with (e | e) | (p | q) <;>
            simp [S1, S2, GStar, EStar, Finset.mem_image]
        have hdeg_def : GStar.degR (Sum.inl y) =
            (Finset.univ.filter (fun e : EStar => GStar.right e = Sum.inl y)).card := by
          unfold BipMultigraph.degR BipMultigraph.subDegR; congr 1; ext; simp
        rw [hdeg_def, hEq, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),
              Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
              hPadR_card y]; rfl
        · rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h⟩
          cases h
      have hy := hR y; omega
    · have hcard : GStar.degR (Sum.inr x) = G.degL x + (Δ + 1 - G.degL x) := by
        let S1 : Finset EStar := (Finset.univ.filter (fun e : E => G.left e = x)).image
          (fun e => Sum.inl (Sum.inr e))
        let S2 : Finset EStar := (Finset.univ.filter (fun p : PadL => p.1 = x)).image
          (fun p => Sum.inr (Sum.inl p))
        have hEq : Finset.univ.filter (fun e : EStar => GStar.right e = Sum.inr x) = S1 ∪ S2 := by
          ext e; rcases e with (e | e) | (p | q) <;>
            simp [S1, S2, GStar, EStar, Finset.mem_image]
        have hdeg_def : GStar.degR (Sum.inr x) =
            (Finset.univ.filter (fun e : EStar => GStar.right e = Sum.inr x)).card := by
          unfold BipMultigraph.degR BipMultigraph.subDegR; congr 1; ext; simp
        rw [hdeg_def, hEq, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)),
              Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
              hPadL_card x]; rfl
        · rw [Finset.disjoint_left]; intro a ha1 ha2
          rcases Finset.mem_image.mp ha1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨_, _, h⟩
          cases h
      have hx := hL x; omega
  obtain ⟨MStar, hMStar_match, hMStar_sat⟩ :=
    exists_matching_saturating_Y_of_deg_bound GStar (Δ + 1) (by omega) hStarL hStarR
  -- Since |X ⊕ Y| = |Y ⊕ X|, MStar also saturates X ⊕ Y
  have hMStar_card : MStar.card = Fintype.card (Y ⊕ X) := by
    have hinj : Set.InjOn GStar.right MStar := fun e₁ he₁ e₂ he₂ hEq => by
      by_contra hne
      exact (hMStar_match e₁ he₁ e₂ he₂ hne).2 hEq
    have hsurj : MStar.image GStar.right = Finset.univ := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact hMStar_sat v
    rw [← Finset.card_image_of_injOn hinj, hsurj, Finset.card_univ]
  have hMStar_satL : ∀ u : X ⊕ Y, ∃ e ∈ MStar, GStar.left e = u := by
    have hinj : Set.InjOn GStar.left MStar := fun e₁ he₁ e₂ he₂ hEq => by
      by_contra hne
      exact (hMStar_match e₁ he₁ e₂ he₂ hne).1 hEq
    have hcard : (MStar.image GStar.left).card = Fintype.card (X ⊕ Y) := by
      rw [Finset.card_image_of_injOn hinj, hMStar_card]
      simp only [Fintype.card_sum]; omega
    have hEq : MStar.image GStar.left = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    intro u
    have hu : u ∈ MStar.image GStar.left := by rw [hEq]; exact Finset.mem_univ u
    exact Finset.mem_image.mp hu
  let M : Finset E := Finset.univ.filter (fun e : E => (Sum.inl (Sum.inl e) : EStar) ∈ MStar)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hne' : (Sum.inl (Sum.inl e₁) : EStar) ≠ Sum.inl (Sum.inl e₂) :=
      fun h => hne (Sum.inl.inj (Sum.inl.inj h))
    have ⟨h1, h2⟩ := hMStar_match _ he₁ _ he₂ hne'
    exact ⟨fun h => h1 (congrArg Sum.inl h), fun h => h2 (congrArg Sum.inl h)⟩
  · intro x hx
    obtain ⟨eStar, heStar, hLStar⟩ := hMStar_satL (Sum.inl x)
    rcases eStar with (e | e) | (p | q)
    · simp only [GStar, Sum.inl.injEq] at hLStar
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heStar⟩, hLStar⟩
    · simp [GStar] at hLStar
    · rcases p with ⟨x', i⟩
      simp only [GStar, Sum.inl.injEq] at hLStar
      subst hLStar
      have hi := i.2
      omega
    · simp [GStar] at hLStar
  · intro y hy
    obtain ⟨eStar, heStar, hRStar⟩ := hMStar_sat (Sum.inl y)
    rcases eStar with (e | e) | (p | q)
    · simp only [GStar, Sum.inl.injEq] at hRStar
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heStar⟩, hRStar⟩
    · simp [GStar] at hRStar
    · simp [GStar] at hRStar
    · rcases q with ⟨y', i⟩
      simp only [GStar, Sum.inl.injEq] at hRStar
      subst hRStar
      have hi := i.2
      omega

/-- **König's Edge-Coloring Theorem (1916):** Every finite bipartite loopless multigraph of
maximum degree at most `Δ` admits a proper `Δ`-edge-coloring. -/
theorem konig_edge_coloring (Δ : ℕ) :
    ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
      (G : BipMultigraph X Y E),
      (∀ x : X, G.degL x ≤ Δ) → (∀ y : Y, G.degR y ≤ Δ) →
      ∃ φ : E → Fin Δ, G.IsProperColoring φ := by
  induction Δ with
  | zero =>
    intro X Y E _ _ _ G hL _
    have hE : IsEmpty E := ⟨fun e => by
      have hpos : 0 < G.degL (G.left e) := by
        unfold BipMultigraph.degL BipMultigraph.subDegL
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hle := hL (G.left e)
      omega⟩
    refine ⟨isEmptyElim, ?_⟩
    intro e₁; exact isEmptyElim e₁
  | succ Δ ih =>
    intro X Y E _ _ _ G hL hR
    obtain ⟨M, hM, hML, hMR⟩ := exists_matching_covering_maxDeg G Δ hL hR
    let E' := { e : E // e ∉ M }
    let G' : BipMultigraph X Y E' := ⟨fun e => G.left e.1, fun e => G.right e.1⟩
    have hdegL' : ∀ x : X, G'.degL x ≤ Δ := by
      intro x
      have hcard : G'.degL x = ((Finset.univ \ M).filter (fun e => G.left e = x)).card := by
        unfold BipMultigraph.degL BipMultigraph.subDegL
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩,
            (Finset.mem_filter.mp he).2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      rw [hcard]
      by_cases hx : G.degL x = Δ + 1
      · obtain ⟨e₀, he₀M, he₀L⟩ := hML x hx
        have hlt : ((Finset.univ \ M).filter (fun e => G.left e = x)).card < G.degL x := by
          unfold BipMultigraph.degL BipMultigraph.subDegL
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun hEq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he ⊢
            exact he.2
          · have hmem : e₀ ∈ Finset.univ.filter (fun e => G.left e = x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀L⟩
            rw [← hEq] at hmem
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
            exact hmem.1 he₀M
        omega
      · have hle : ((Finset.univ \ M).filter (fun e => G.left e = x)).card ≤ G.degL x := by
          unfold BipMultigraph.degL BipMultigraph.subDegL
          exact Finset.card_le_card (fun e he => by
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he ⊢
            exact he.2)
        have hLx := hL x
        omega
    have hdegR' : ∀ y : Y, G'.degR y ≤ Δ := by
      intro y
      have hcard : G'.degR y = ((Finset.univ \ M).filter (fun e => G.right e = y)).card := by
        unfold BipMultigraph.degR BipMultigraph.subDegR
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩,
            (Finset.mem_filter.mp he).2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      rw [hcard]
      by_cases hy : G.degR y = Δ + 1
      · obtain ⟨e₀, he₀M, he₀R⟩ := hMR y hy
        have hlt : ((Finset.univ \ M).filter (fun e => G.right e = y)).card < G.degR y := by
          unfold BipMultigraph.degR BipMultigraph.subDegR
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun hEq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he ⊢
            exact he.2
          · have hmem : e₀ ∈ Finset.univ.filter (fun e => G.right e = y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀R⟩
            rw [← hEq] at hmem
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
            exact hmem.1 he₀M
        omega
      · have hle : ((Finset.univ \ M).filter (fun e => G.right e = y)).card ≤ G.degR y := by
          unfold BipMultigraph.degR BipMultigraph.subDegR
          exact Finset.card_le_card (fun e he => by
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at he ⊢
            exact he.2)
        have hRy := hR y
        omega
    obtain ⟨φ', hφ'⟩ := ih G' hdegL' hdegR'
    let φ : E → Fin (Δ + 1) := fun e =>
      if h : e ∈ M then Fin.last Δ else (φ' ⟨e, h⟩).castSucc
    refine ⟨φ, (isProperColoring_iff G φ).mpr ?_⟩
    intro e₁ e₂ hne hor
    by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M
    · rcases hor with hl | hr
      · exact False.elim ((hM e₁ h1 e₂ h2 hne).1 hl)
      · exact False.elim ((hM e₁ h1 e₂ h2 hne).2 hr)
    · simp only [φ, dif_pos h1, dif_neg h2]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [φ, dif_neg h1, dif_pos h2]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [φ, dif_neg h1, dif_neg h2]
      intro hEq
      have hEq' : φ' ⟨e₁, h1⟩ = φ' ⟨e₂, h2⟩ := Fin.castSucc_inj.mp hEq
      have hne' : (⟨e₁, h1⟩ : E') ≠ ⟨e₂, h2⟩ := fun h => hne (congrArg Subtype.val h)
      exact (isProperColoring_iff G' φ').mp hφ' ⟨e₁, h1⟩ ⟨e₂, h2⟩ hne' hor hEq'

/-- Subgraph specialization of König's Edge-Coloring Theorem for any `F : Finset E`. -/
lemma konig_subgraph_coloring {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (F : Finset E) (Δ : ℕ)
    (hL : ∀ x : X, G.subDegL F x ≤ Δ) (hR : ∀ y : Y, G.subDegR F y ≤ Δ) :
    ∃ φ : { e : E // e ∈ F } → Fin Δ,
      ∀ e₁ e₂ : { e : E // e ∈ F }, e₁ ≠ e₂ →
        (G.left e₁.1 = G.left e₂.1 ∨ G.right e₁.1 = G.right e₂.1) → φ e₁ ≠ φ e₂ := by
  let GF : BipMultigraph X Y { e : E // e ∈ F } := ⟨fun e => G.left e.1, fun e => G.right e.1⟩
  have hLF : ∀ x : X, GF.degL x ≤ Δ := by
    intro x
    have hEq : GF.degL x = G.subDegL F x := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, heL⟩
        exact ⟨⟨e, heF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL⟩, rfl⟩
    rw [hEq]; exact hL x
  have hRF : ∀ y : Y, GF.degR y ≤ Δ := by
    intro y
    have hEq : GF.degR y = G.subDegR F y := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, heR⟩
        exact ⟨⟨e, heF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
    rw [hEq]; exact hR y
  obtain ⟨φ, hφ⟩ := konig_edge_coloring Δ GF hLF hRF
  exact ⟨φ, (isProperColoring_iff GF φ).mp hφ⟩

end Konig

/-! ## Section 4: Hoffman's Bipartite `(l, u)`-Subgraph Theorem -/

section HoffmanBipartite

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Residual alternating step from `u` to `v` relative to edge subset `F`:
`inl x → inr y` via an edge `e ∉ F`; `inr y → inl x` via an edge `e ∈ F`. -/
def ResStep (G : BipMultigraph X Y E) (F : Finset E) : X ⊕ Y → X ⊕ Y → Prop
  | Sum.inl x, Sum.inr y => ∃ e : E, e ∉ F ∧ G.left e = x ∧ G.right e = y
  | Sum.inr y, Sum.inl x => ∃ e : E, e ∈ F ∧ G.left e = x ∧ G.right e = y
  | _, _ => False

/-- Inductive alternating path in the residual digraph of `F` with explicit edge list `es`. -/
inductive ResPath (G : BipMultigraph X Y E) (F : Finset E) :
    X ⊕ Y → X ⊕ Y → List E → Prop
  | nil (v : X ⊕ Y) : ResPath G F v v []
  | consL {x : X} {y : Y} {w : X ⊕ Y} {e : E} {es : List E}
      (he : e ∉ F) (hL : G.left e = x) (hR : G.right e = y)
      (hrest : ResPath G F (Sum.inr y) w es) :
      ResPath G F (Sum.inl x) w (e :: es)
  | consR {y : Y} {x : X} {w : X ⊕ Y} {e : E} {es : List E}
      (he : e ∈ F) (hL : G.left e = x) (hR : G.right e = y)
      (hrest : ResPath G F (Sum.inl x) w es) :
      ResPath G F (Sum.inr y) w (e :: es)

lemma resPath_of_reflTransGen (G : BipMultigraph X Y E) (F : Finset E) {u v : X ⊕ Y}
    (h : Relation.ReflTransGen (ResStep G F) u v) :
    ∃ es : List E, ResPath G F u v es := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ResPath.nil _⟩
  | @head a b hstep _ ih =>
    rcases ih with ⟨es, hes⟩
    cases a with
    | inl x =>
      cases b with
      | inl x' => exact False.elim hstep
      | inr y =>
        rcases hstep with ⟨e, he, hL, hR⟩
        exact ⟨e :: es, ResPath.consL he hL hR hes⟩
    | inr y =>
      cases b with
      | inr y' => exact False.elim hstep
      | inl x =>
        rcases hstep with ⟨e, he, hL, hR⟩
        exact ⟨e :: es, ResPath.consR he hL hR hes⟩

/-- Shortest alternating path between `u` and `v` has `Nodup` edge list (no repeated edges). -/
lemma resPath_nodup_of_min (G : BipMultigraph X Y E) (F : Finset E) {u v : X ⊕ Y} {es : List E}
    (hp : ResPath G F u v es)
    (hmin : ∀ es' : List E, ResPath G F u v es' → es.length ≤ es'.length) :
    es.Nodup := by
  induction hp with
  | nil _ => exact List.nodup_nil
  | @consL x y w e es he hL hR hrest ih =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hshort : ∀ {z : X ⊕ Y} {l : List E}, ResPath G F z w l → e ∈ l →
          ∃ l' : List E, ResPath G F (Sum.inl (G.left e)) w l' ∧ l'.length ≤ l.length := by
        clear ih hmin hrest
        intro z l hl
        induction hl with
        | nil _ => intro h; cases h
        | @consL x' y' w' e' es' he' hL' hR' hrest' ih' =>
          intro h
          rcases List.mem_cons.mp h with rfl | htail
          · exact ⟨e :: es', ResPath.consL he' rfl hR' hrest', le_rfl⟩
          · obtain ⟨l', hl', hlen⟩ := ih' htail
            exact ⟨l', hl', le_trans hlen (Nat.le_succ _)⟩
        | @consR y' x' w' e' es' he' hL' hR' hrest' ih' =>
          intro h
          rcases List.mem_cons.mp h with rfl | htail
          · exact False.elim (he he')
          · obtain ⟨l', hl', hlen⟩ := ih' htail
            exact ⟨l', hl', le_trans hlen (Nat.le_succ _)⟩
      obtain ⟨l', hl', hlen⟩ := hshort hrest hmem
      rw [hL] at hl'
      have := hmin l' hl'
      simp only [List.length_cons] at this
      omega
    · apply ih
      intro es' hes'
      have := hmin (e :: es') (ResPath.consL he hL hR hes')
      simp only [List.length_cons] at this
      omega
  | @consR y x w e es he hL hR hrest ih =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hshort : ∀ {z : X ⊕ Y} {l : List E}, ResPath G F z w l → e ∈ l →
          ∃ l' : List E, ResPath G F (Sum.inr (G.right e)) w l' ∧ l'.length ≤ l.length := by
        clear ih hmin hrest
        intro z l hl
        induction hl with
        | nil _ => intro h; cases h
        | @consL x' y' w' e' es' he' hL' hR' hrest' ih' =>
          intro h
          rcases List.mem_cons.mp h with rfl | htail
          · exact False.elim (he' he)
          · obtain ⟨l', hl', hlen⟩ := ih' htail
            exact ⟨l', hl', le_trans hlen (Nat.le_succ _)⟩
        | @consR y' x' w' e' es' he' hL' hR' hrest' ih' =>
          intro h
          rcases List.mem_cons.mp h with rfl | htail
          · exact ⟨e :: es', ResPath.consR he' hL' rfl hrest', le_rfl⟩
          · obtain ⟨l', hl', hlen⟩ := ih' htail
            exact ⟨l', hl', le_trans hlen (Nat.le_succ _)⟩
      obtain ⟨l', hl', hlen⟩ := hshort hrest hmem
      rw [hR] at hl'
      have := hmin l' hl'
      simp only [List.length_cons] at this
      omega
    · apply ih
      intro es' hes'
      have := hmin (e :: es') (ResPath.consR he hL hR hes')
      simp only [List.length_cons] at this
      omega

/-- Toggle degree effect of a `Nodup` alternating path `es` starting at `u` and ending at `v`:
toggling `es` in `F` yields `F' = symmDiff F es.toFinset` whose degrees shift by `+1` at `Sum.inl`
start / `Sum.inr` end and `-1` at `Sum.inr` start / `Sum.inl` end (canceling at equal endpoints). -/
lemma resPath_toggle_deg (G : BipMultigraph X Y E) :
    ∀ {es : List E} (F : Finset E) {u v : X ⊕ Y},
    ResPath G F u v es → es.Nodup →
    let F' := symmDiff F es.toFinset
    (∀ x : X,
      G.subDegL F' x + (if v = Sum.inl x then 1 else 0) =
      G.subDegL F x + (if u = Sum.inl x then 1 else 0)) ∧
    (∀ y : Y,
      G.subDegR F' y + (if u = Sum.inr y then 1 else 0) =
      G.subDegR F y + (if v = Sum.inr y then 1 else 0)) := by
  intro es
  induction es with
  | nil =>
    intro F u v hp _
    cases hp
    have hsd : symmDiff F ([] : List E).toFinset = F := by
      simp only [List.toFinset_nil]; exact symmDiff_bot F
    rw [hsd]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons e es ih =>
    intro F u v hp hnd
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd'⟩
    cases hp with
    | @consL x y _ _ _ he hL hR hrest =>
      have hrest' : ResPath G (insert e F) (Sum.inr y) v es := by
        have hconv : ∀ {a b : X ⊕ Y} {l : List E}, ResPath G F a b l →
            e ∉ l → ResPath G (insert e F) a b l := by
          intro a b l hl
          induction hl with
          | nil z => intro _; exact ResPath.nil z
          | @consL x1 y1 w1 e1 es1 he1 hL1 hR1 hr1 ih1 =>
            intro hnm
            have hne1 : e ≠ e1 := fun h => hnm (h ▸ List.mem_cons_self)
            have hnm1 : e ∉ es1 := fun h => hnm (List.mem_cons_of_mem _ h)
            exact ResPath.consL (by simp [hne1.symm, he1]) hL1 hR1 (ih1 hnm1)
          | @consR y1 x1 w1 e1 es1 he1 hL1 hR1 hr1 ih1 =>
            intro hnm
            have hnm1 : e ∉ es1 := fun h => hnm (List.mem_cons_of_mem _ h)
            exact ResPath.consR (Finset.mem_insert_of_mem he1) hL1 hR1 (ih1 hnm1)
        exact hconv hrest hnotmem
      have hF' : symmDiff F (e :: es).toFinset = symmDiff (insert e F) es.toFinset := by
        ext e'
        simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        by_cases hEq : e' = e
        · subst hEq; simp [he, hnotmem]
        · simp [hEq]
      obtain ⟨ihL, ihR⟩ := ih (insert e F) hrest' hnd'
      have hdegL_ins : ∀ x' : X, G.subDegL (insert e F) x' =
          G.subDegL F x' + if G.left e = x' then 1 else 0 := by
        intro x'
        unfold BipMultigraph.subDegL
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [he])]
        · omega
      have hdegR_ins : ∀ y' : Y, G.subDegR (insert e F) y' =
          G.subDegR F y' + if G.right e = y' then 1 else 0 := by
        intro y'
        unfold BipMultigraph.subDegR
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [he])]
        · omega
      constructor
      · intro x'
        have h1 := ihL x'
        have h2 := hdegL_ins x'
        rw [hF']
        rw [hL] at h2
        by_cases hx : x = x' <;>
          simp only [hx, Sum.inl.injEq, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · intro y'
        have h1 := ihR y'
        have h2 := hdegR_ins y'
        rw [hF']
        rw [hR] at h2
        by_cases hy : y = y' <;>
          simp only [hy, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢ <;> omega
    | @consR y x _ _ _ he hL hR hrest =>
      have hrest' : ResPath G (F.erase e) (Sum.inl x) v es := by
        have hconv : ∀ {a b : X ⊕ Y} {l : List E}, ResPath G F a b l →
            e ∉ l → ResPath G (F.erase e) a b l := by
          intro a b l hl
          induction hl with
          | nil z => intro _; exact ResPath.nil z
          | @consL x1 y1 w1 e1 es1 he1 hL1 hR1 hr1 ih1 =>
            intro hnm
            have hnm1 : e ∉ es1 := fun h => hnm (List.mem_cons_of_mem _ h)
            exact ResPath.consL (fun h => he1 (Finset.mem_of_mem_erase h)) hL1 hR1 (ih1 hnm1)
          | @consR y1 x1 w1 e1 es1 he1 hL1 hR1 hr1 ih1 =>
            intro hnm
            have hne1 : e ≠ e1 := fun h => hnm (h ▸ List.mem_cons_self)
            have hnm1 : e ∉ es1 := fun h => hnm (List.mem_cons_of_mem _ h)
            exact ResPath.consR (Finset.mem_erase.mpr ⟨hne1.symm, he1⟩) hL1 hR1 (ih1 hnm1)
        exact hconv hrest hnotmem
      have hF' : symmDiff F (e :: es).toFinset = symmDiff (F.erase e) es.toFinset := by
        ext e'
        simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
          Finset.mem_erase, List.mem_toFinset]
        by_cases hEq : e' = e
        · subst hEq; simp [he, hnotmem]
        · simp [hEq]
      obtain ⟨ihL, ihR⟩ := ih (F.erase e) hrest' hnd'
      have hdegL_er : ∀ x' : X, G.subDegL (F.erase e) x' + (if G.left e = x' then 1 else 0) =
          G.subDegL F x' := by
        intro x'
        unfold BipMultigraph.subDegL
        rw [Finset.filter_erase]
        split_ifs with h
        · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, h⟩)
        · rw [Finset.erase_eq_of_notMem (by simp [h])]; omega
      have hdegR_er : ∀ y' : Y, G.subDegR (F.erase e) y' + (if G.right e = y' then 1 else 0) =
          G.subDegR F y' := by
        intro y'
        unfold BipMultigraph.subDegR
        rw [Finset.filter_erase]
        split_ifs with h
        · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, h⟩)
        · rw [Finset.erase_eq_of_notMem (by simp [h])]; omega
      constructor
      · intro x'
        have h1 := ihL x'
        have h2 := hdegL_er x'
        rw [hF']
        rw [hL] at h2
        by_cases hx : x = x' <;>
          simp only [hx, Sum.inl.injEq, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · intro y'
        have h1 := ihR y'
        have h2 := hdegR_er y'
        rw [hF']
        rw [hR] at h2
        by_cases hy : y = y' <;>
          simp only [hy, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢ <;> omega

/-- Core left-deficiency lemma: if `F` satisfies upper bounds `uX, uY` and minimizes total
lower-bound deficiency, and some `x₀` has `d_F(x₀) < lX x₀`, then Cut Condition 1 fails. -/
lemma hoffman_cut1_violation_of_left_defic (G : BipMultigraph X Y E)
    (lX uX : X → ℕ) (lY uY : Y → ℕ)
    (hluX : ∀ x, lX x ≤ uX x)
    (F : Finset E)
    (hFuX : ∀ x, G.subDegL F x ≤ uX x) (hFuY : ∀ y, G.subDegR F y ≤ uY y)
    (hmin : ∀ F' : Finset E,
      (∀ x, G.subDegL F' x ≤ uX x) → (∀ y, G.subDegR F' y ≤ uY y) →
      (∑ x : X, (lX x - G.subDegL F x)) + (∑ y : Y, (lY y - G.subDegR F y)) ≤
      (∑ x : X, (lX x - G.subDegL F' x)) + (∑ y : Y, (lY y - G.subDegR F' y)))
    {x₀ : X} (hx₀ : G.subDegL F x₀ < lX x₀) :
    ∃ (AX : Finset X) (AY : Finset Y),
      (∑ y ∈ AY, uY y) + (Finset.univ.filter (fun e => G.left e ∈ AX ∧ G.right e ∉ AY)).card <
      ∑ x ∈ AX, lX x := by
  let reach : X ⊕ Y → Prop := Relation.ReflTransGen (ResStep G F) (Sum.inl x₀)
  let AX : Finset X := Finset.univ.filter (fun x => reach (Sum.inl x))
  let AY : Finset Y := Finset.univ.filter (fun y => reach (Sum.inr y))
  have hx₀_mem : x₀ ∈ AX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  -- Helper: extract shortest ResPath to any reachable vertex
  have hshortest : ∀ v, reach v → ∃ es : List E, ResPath G F (Sum.inl x₀) v es ∧ es.Nodup := by
    intro v hv
    have hex : ∃ n : ℕ, ∃ es : List E, es.length = n ∧ ResPath G F (Sum.inl x₀) v es := by
      obtain ⟨es, hes⟩ := resPath_of_reflTransGen G F hv
      exact ⟨es.length, es, rfl, hes⟩
    let n₀ := Nat.find hex
    obtain ⟨es, hlen, hp⟩ := Nat.find_spec hex
    refine ⟨es, hp, resPath_nodup_of_min G F hp (fun es' hp' => ?_)⟩
    rw [hlen]
    exact Nat.find_min' hex ⟨es', rfl, hp'⟩
  -- No reachable y ∈ AY can have subDegR F y < uY y
  have hAY_tight : ∀ y ∈ AY, G.subDegR F y = uY y := by
    intro y hy
    by_contra hne
    have hlt : G.subDegR F y < uY y := lt_of_le_of_ne (hFuY y) hne
    obtain ⟨es, hp, hnd⟩ := hshortest (Sum.inr y) (Finset.mem_filter.mp hy).2
    obtain ⟨hdegL, hdegR⟩ := resPath_toggle_deg G F hp hnd
    set F' := symmDiff F es.toFinset
    have hF'uX : ∀ x, G.subDegL F' x ≤ uX x := by
      intro x
      have hx := hdegL x
      rcases eq_or_ne x x₀ with rfl | h
      · simp only [↓reduceIte, reduceCtorEq] at hx
        have := hluX x; omega
      · simp only [Sum.inl.injEq, Ne.symm h, ↓reduceIte, reduceCtorEq] at hx
        have := hFuX x; omega
    have hF'uY : ∀ y', G.subDegR F' y' ≤ uY y' := by
      intro y'
      have hy' := hdegR y'
      rcases eq_or_ne y' y with rfl | h
      · simp only [↓reduceIte, reduceCtorEq] at hy'; omega
      · simp only [Sum.inr.injEq, Ne.symm h, ↓reduceIte, reduceCtorEq] at hy'
        have := hFuY y'; omega
    have hsumX : ∑ x : X, (lX x - G.subDegL F' x) + 1 = ∑ x : X, (lX x - G.subDegL F x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have hterm0 : lX x₀ - G.subDegL F' x₀ + 1 = lX x₀ - G.subDegL F x₀ := by
        have := hdegL x₀
        simp only [↓reduceIte, reduceCtorEq] at this
        omega
      have hrest : ∑ x ∈ Finset.univ.erase x₀, (lX x - G.subDegL F' x) =
          ∑ x ∈ Finset.univ.erase x₀, (lX x - G.subDegL F x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne' : x₀ ≠ x := (Finset.ne_of_mem_erase hx).symm
        have := hdegL x
        simp only [Sum.inl.injEq, hne', ↓reduceIte, reduceCtorEq] at this
        have : G.subDegL F' x = G.subDegL F x := by omega
        rw [this]
      omega
    have hsumY : ∑ y' : Y, (lY y' - G.subDegR F' y') ≤ ∑ y' : Y, (lY y' - G.subDegR F y') := by
      apply Finset.sum_le_sum
      intro y' _
      have := hdegR y'
      rcases eq_or_ne y' y with rfl | h
      · simp only [↓reduceIte, reduceCtorEq] at this; omega
      · simp only [Sum.inr.injEq, Ne.symm h, ↓reduceIte, reduceCtorEq] at this; omega
    have hle := hmin F' hF'uX hF'uY
    omega
  -- No reachable x ∈ AX can have lX x < subDegL F x
  have hAX_le : ∀ x ∈ AX, G.subDegL F x ≤ lX x := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hne_x : x ≠ x₀ := fun h => by subst h; omega
    obtain ⟨es, hp, hnd⟩ := hshortest (Sum.inl x) (Finset.mem_filter.mp hx).2
    obtain ⟨hdegL, hdegR⟩ := resPath_toggle_deg G F hp hnd
    set F' := symmDiff F es.toFinset
    have hF'uX : ∀ z, G.subDegL F' z ≤ uX z := by
      intro z
      have hz := hdegL z
      rcases eq_or_ne z x₀ with rfl | h1
      · simp only [Sum.inl.injEq, ↓reduceIte, hne_x] at hz
        have := hluX z; omega
      · rcases eq_or_ne z x with rfl | h2
        · simp only [Sum.inl.injEq, Ne.symm hne_x, ↓reduceIte] at hz
          have := hFuX z; omega
        · simp only [Sum.inl.injEq, Ne.symm h1, Ne.symm h2, ↓reduceIte] at hz
          have := hFuX z; omega
    have hF'uY : ∀ y, G.subDegR F' y ≤ uY y := by
      intro y
      have hy := hdegR y
      simp only [reduceCtorEq, ↓reduceIte] at hy
      have := hFuY y; omega
    have hsumX : ∑ z : X, (lX z - G.subDegL F' z) + 1 = ∑ z : X, (lX z - G.subDegL F z) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have hterm0 : lX x₀ - G.subDegL F' x₀ + 1 = lX x₀ - G.subDegL F x₀ := by
        have := hdegL x₀
        simp only [Sum.inl.injEq, ↓reduceIte, hne_x] at this
        omega
      have hrest : ∑ z ∈ Finset.univ.erase x₀, (lX z - G.subDegL F' z) =
          ∑ z ∈ Finset.univ.erase x₀, (lX z - G.subDegL F z) := by
        apply Finset.sum_congr rfl
        intro z hz
        have h1 : x₀ ≠ z := (Finset.ne_of_mem_erase hz).symm
        have hdz := hdegL z
        rcases eq_or_ne z x with rfl | h2
        · simp only [Sum.inl.injEq, h1, ↓reduceIte] at hdz
          omega
        · simp only [Sum.inl.injEq, h1, Ne.symm h2, ↓reduceIte] at hdz
          have : G.subDegL F' z = G.subDegL F z := by omega
          rw [this]
      omega
    have hsumY : ∑ y : Y, (lY y - G.subDegR F' y) = ∑ y : Y, (lY y - G.subDegR F y) := by
      apply Finset.sum_congr rfl
      intro y _
      have := hdegR y
      simp only [reduceCtorEq, ↓reduceIte] at this
      have : G.subDegR F' y = G.subDegR F y := by omega
      rw [this]
    have hle := hmin F' hF'uX hF'uY
    omega
  -- Edge accounting across the cut (AX, AY)
  have hEF_AX : ∑ x ∈ AX, G.subDegL F x =
      (F.filter (fun e => G.left e ∈ AX)).card := by
    unfold BipMultigraph.subDegL
    simpa using Finset.sum_card_fiberwise_eq_card_filter F AX G.left
  have hEF_AY : ∑ y ∈ AY, G.subDegR F y =
      (F.filter (fun e => G.right e ∈ AY)).card := by
    unfold BipMultigraph.subDegR
    simpa using Finset.sum_card_fiberwise_eq_card_filter F AY G.right
  -- Every edge e ∈ F with right e ∈ AY has left e ∈ AX (backward residual step!)
  have hback : F.filter (fun e => G.right e ∈ AY) =
      F.filter (fun e => G.left e ∈ AX ∧ G.right e ∈ AY) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨heF, heAY⟩
      refine ⟨heF, ?_, heAY⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Relation.ReflTransGen.tail (Finset.mem_filter.mp heAY).2
        ⟨e, heF, rfl, rfl⟩
    · rintro ⟨heF, _, heAY⟩; exact ⟨heF, heAY⟩
  -- Every edge e ∈ univ with left e ∈ AX and right e ∉ AY must lie in F (else forward step!)
  have hfwd : Finset.univ.filter (fun e => G.left e ∈ AX ∧ G.right e ∉ AY) =
      F.filter (fun e => G.left e ∈ AX ∧ G.right e ∉ AY) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hAX, hnAY⟩
      refine ⟨?_, hAX, hnAY⟩
      by_contra hnotF
      apply hnAY
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Relation.ReflTransGen.tail (Finset.mem_filter.mp hAX).2
        ⟨e, hnotF, rfl, rfl⟩
    · rintro ⟨_, hAX, hnAY⟩; exact ⟨hAX, hnAY⟩
  have hsplit : (F.filter (fun e => G.left e ∈ AX)).card =
      (F.filter (fun e => G.left e ∈ AX ∧ G.right e ∈ AY)).card +
      (F.filter (fun e => G.left e ∈ AX ∧ G.right e ∉ AY)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hstrict : ∑ x ∈ AX, G.subDegL F x < ∑ x ∈ AX, lX x :=
    Finset.sum_lt_sum hAX_le ⟨x₀, hx₀_mem, hx₀⟩
  have hsumAY : ∑ y ∈ AY, uY y = ∑ y ∈ AY, G.subDegR F y :=
    Finset.sum_congr rfl (fun y hy => (hAY_tight y hy).symm)
  refine ⟨AX, AY, ?_⟩
  rw [hsumAY, hEF_AY, hback, hfwd, ← hsplit, ← hEF_AX]
  exact hstrict

/-- **Hoffman's Bipartite `(l, u)`-Subgraph Theorem:** A finite bipartite loopless multigraph
`G = (X, Y; E)` admits a spanning edge subset `F ⊆ E` with `lX(x) ≤ d_F(x) ≤ uX(x)` and
`lY(y) ≤ d_F(y) ≤ uY(y)` if and only if both bipartite cut conditions hold. -/
theorem hoffman_bipartite_subgraph (G : BipMultigraph X Y E)
    (lX uX : X → ℕ) (lY uY : Y → ℕ)
    (hluX : ∀ x, lX x ≤ uX x) (hluY : ∀ y, lY y ≤ uY y)
    (hcut1 : ∀ (AX : Finset X) (AY : Finset Y),
      ∑ x ∈ AX, lX x ≤ (∑ y ∈ AY, uY y) +
        (Finset.univ.filter (fun e => G.left e ∈ AX ∧ G.right e ∉ AY)).card)
    (hcut2 : ∀ (BX : Finset X) (SY : Finset Y),
      ∑ y ∈ SY, lY y ≤ (∑ x ∈ BX, uX x) +
        (Finset.univ.filter (fun e => G.left e ∉ BX ∧ G.right e ∈ SY)).card) :
    ∃ F : Finset E,
      (∀ x, lX x ≤ G.subDegL F x ∧ G.subDegL F x ≤ uX x) ∧
      (∀ y, lY y ≤ G.subDegR F y ∧ G.subDegR F y ≤ uY y) := by
  let Feas : Finset (Finset E) :=
    Finset.univ.filter (fun F => (∀ x, G.subDegL F x ≤ uX x) ∧ (∀ y, G.subDegR F y ≤ uY y))
  have hne : Feas.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro x; simp [BipMultigraph.subDegL]
    · intro y; simp [BipMultigraph.subDegR]
  let defic : Finset E → ℕ := fun F =>
    (∑ x : X, (lX x - G.subDegL F x)) + (∑ y : Y, (lY y - G.subDegR F y))
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image Feas defic hne
  rcases (Finset.mem_filter.mp hFmem).2 with ⟨hFuX, hFuY⟩
  have hmin : ∀ F' : Finset E,
      (∀ x, G.subDegL F' x ≤ uX x) → (∀ y, G.subDegR F' y ≤ uY y) →
      defic F ≤ defic F' := fun F' h1 h2 =>
    hFmin F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  refine ⟨F, fun x => ⟨?_, hFuX x⟩, fun y => ⟨?_, hFuY y⟩⟩
  · by_contra hlt; push_neg at hlt
    obtain ⟨AX, AY, hviol⟩ :=
      hoffman_cut1_violation_of_left_defic G lX uX lY uY hluX F hFuX hFuY hmin hlt
    exact not_le_of_gt hviol (hcut1 AX AY)
  · by_contra hlt; push_neg at hlt
    -- Swap X and Y to reuse the exact same lemma
    let Gsw : BipMultigraph Y X E := ⟨G.right, G.left⟩
    have hminSw : ∀ F' : Finset E,
        (∀ y, Gsw.subDegL F' y ≤ uY y) → (∀ x, Gsw.subDegR F' x ≤ uX x) →
        (∑ y : Y, (lY y - Gsw.subDegL F y)) + (∑ x : X, (lX x - Gsw.subDegR F x)) ≤
        (∑ y : Y, (lY y - Gsw.subDegL F' y)) + (∑ x : X, (lX x - Gsw.subDegR F' x)) := by
      intro F' h1 h2
      have := hmin F' h2 h1
      dsimp only [defic, Gsw, BipMultigraph.subDegL, BipMultigraph.subDegR] at this ⊢
      omega
    obtain ⟨SY, BX, hviol⟩ :=
      hoffman_cut1_violation_of_left_defic Gsw lY uY lX uX hluY F hFuY hFuX hminSw hlt
    have hcut2' := hcut2 BX SY
    have hEq : (Finset.univ.filter (fun e => Gsw.left e ∈ SY ∧ Gsw.right e ∉ BX)).card =
        (Finset.univ.filter (fun e => G.left e ∉ BX ∧ G.right e ∈ SY)).card := by
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gsw]; tauto
    rw [hEq] at hviol
    exact not_le_of_gt hviol hcut2'

end HoffmanBipartite

/-! ## Section 5: Petersen's `2`-Factor Theorem for `2d`-Regular Looped Multigraphs -/

section Petersen

/-- A finite undirected multigraph where loops (`end1 e = end2 e`) are allowed and contribute `2`
to the degree of their vertex. -/
structure LoopedMultigraph (V E : Type*) where
  end1 : E → V
  end2 : E → V

/-- Degree of vertex `v` in a looped multigraph (each loop counts `2`). -/
noncomputable def LoopedMultigraph.subDeg {V E : Type*} (H : LoopedMultigraph V E)
    (F : Finset E) (v : V) : ℕ :=
  (F.filter (fun e => H.end1 e = v)).card + (F.filter (fun e => H.end2 e = v)).card

/-- Out-degree of vertex `v` under orientation `ori : E → Bool` (`false`: `end1 → end2`,
`true`: `end2 → end1`). -/
noncomputable def LoopedMultigraph.outDeg {V E : Type*} (H : LoopedMultigraph V E)
    (F : Finset E) (ori : E → Bool) (v : V) : ℕ :=
  (F.filter (fun e => (if ori e then H.end2 e else H.end1 e) = v)).card

/-- In-degree of vertex `v` under orientation `ori : E → Bool`. -/
noncomputable def LoopedMultigraph.inDeg {V E : Type*} (H : LoopedMultigraph V E)
    (F : Finset E) (ori : E → Bool) (v : V) : ℕ :=
  (F.filter (fun e => (if ori e then H.end1 e else H.end2 e) = v)).card

lemma LoopedMultigraph.outDeg_add_inDeg {V E : Type*} (H : LoopedMultigraph V E)
    (F : Finset E) (ori : E → Bool) (v : V) :
    H.outDeg F ori v + H.inDeg F ori v = H.subDeg F v := by
  unfold LoopedMultigraph.outDeg LoopedMultigraph.inDeg LoopedMultigraph.subDeg
  -- Partition F by ori e = false vs ori e = true
  have hsplit : ∀ P : E → Prop,
      (F.filter P).card =
      (F.filter (fun e => P e ∧ ori e = false)).card +
      (F.filter (fun e => P e ∧ ori e = true)).card := by
    intro P
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
      cases ori e <;> simp
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; exact Bool.false_ne_true h2.2.2
  rw [hsplit (fun e => (if ori e then H.end2 e else H.end1 e) = v),
      hsplit (fun e => (if ori e then H.end1 e else H.end2 e) = v),
      hsplit (fun e => H.end1 e = v),
      hsplit (fun e => H.end2 e = v)]
  have h1 : F.filter (fun e => (if ori e then H.end2 e else H.end1 e) = v ∧ ori e = false) =
      F.filter (fun e => H.end1 e = v ∧ ori e = false) := by
    ext e; simp only [Finset.mem_filter]; cases ori e <;> simp
  have h2 : F.filter (fun e => (if ori e then H.end2 e else H.end1 e) = v ∧ ori e = true) =
      F.filter (fun e => H.end2 e = v ∧ ori e = true) := by
    ext e; simp only [Finset.mem_filter]; cases ori e <;> simp
  have h3 : F.filter (fun e => (if ori e then H.end1 e else H.end2 e) = v ∧ ori e = false) =
      F.filter (fun e => H.end2 e = v ∧ ori e = false) := by
    ext e; simp only [Finset.mem_filter]; cases ori e <;> simp
  have h4 : F.filter (fun e => (if ori e then H.end1 e else H.end2 e) = v ∧ ori e = true) =
      F.filter (fun e => H.end1 e = v ∧ ori e = true) := by
    ext e; simp only [Finset.mem_filter]; cases ori e <;> simp
  rw [h1, h2, h3, h4]; omega

/-- An open edge-simple trail of length `k` inside `F` whose first `k` vertices are pairwise distinct. -/
structure OpenSimpleTrail {V E : Type*} (H : LoopedMultigraph V E) (F : Finset E) (k : ℕ) where
  vs : Fin (k + 1) → V
  es : Fin k → E
  os : Fin k → Bool
  es_mem : ∀ i, es i ∈ F
  es_inj : Function.Injective es
  vs_init_inj : ∀ i j : Fin k, vs i.castSucc = vs j.castSucc → i = j
  step : ∀ i : Fin k,
    (if os i then H.end2 (es i) else H.end1 (es i)) = vs i.castSucc ∧
    (if os i then H.end1 (es i) else H.end2 (es i)) = vs i.succ

lemma openSimpleTrail_len_le {V E : Type*} [Fintype V] {H : LoopedMultigraph V E} {F : Finset E}
    {k : ℕ} (T : OpenSimpleTrail H F k) : k ≤ Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin k => T.vs i.castSucc) T.vs_init_inj
  simpa using this

/-- Every nonempty finite even-degree looped multigraph contains a nonempty closed oriented trail
(an oriented edge subset `C ⊆ F` with `outDeg C = inDeg C` at every vertex). -/
lemma exists_balanced_nonempty_sub {V E : Type*} [Fintype V] [Fintype E]
    (H : LoopedMultigraph V E) (F : Finset E) (hFne : F.Nonempty)
    (heven : ∀ v : V, Even (H.subDeg F v)) :
    ∃ (C : Finset E) (ori : E → Bool), C ⊆ F ∧ C.Nonempty ∧
      ∀ v : V, H.outDeg C ori v = H.inDeg C ori v := by
  by_cases hloop : ∃ e ∈ F, H.end1 e = H.end2 e
  · rcases hloop with ⟨e, heF, hEq⟩
    refine ⟨{e}, fun _ => false, Finset.singleton_subset_iff.mpr heF, Finset.singleton_nonempty e, ?_⟩
    intro v
    unfold LoopedMultigraph.outDeg LoopedMultigraph.inDeg
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, hEq.symm.trans h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, hEq.trans h⟩
  push_neg at hloop
  -- Every edge in F is non-loop; pick a maximal-length OpenSimpleTrail of length k ≥ 1
  let Kset : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => 1 ≤ k ∧ Nonempty (OpenSimpleTrail H F k))
  have hK1 : 1 ∈ Kset := by
    obtain ⟨e₀, he₀F⟩ := hFne
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨H.end1 e₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, ⟨{
      vs := fun i => if i.1 = 0 then H.end1 e₀ else H.end2 e₀
      es := fun _ => e₀
      os := fun _ => false
      es_mem := fun _ => he₀F
      es_inj := fun i j _ => Subsingleton.elim i j
      vs_init_inj := fun i j _ => Subsingleton.elim i j
      step := fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp
    }⟩⟩
  let k := Kset.max' ⟨1, hK1⟩
  have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨1, hK1⟩
  have hk_ge : 1 ≤ k := (Finset.mem_filter.mp hk_mem).2.1
  obtain ⟨T⟩ := (Finset.mem_filter.mp hk_mem).2.2
  have hk_max : ∀ T' : OpenSimpleTrail H F (k + 1), False := by
    intro T'
    have hle := openSimpleTrail_len_le T'
    have hmem' : k + 1 ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨T'⟩⟩
    have := Finset.le_max' Kset (k + 1) hmem'
    omega
  let w := T.vs (Fin.last k)
  by_cases hhit : ∃ i₀ : Fin k, T.vs i₀.castSucc = w
  · rcases hhit with ⟨i₀, hi₀⟩
    let Idx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i₀.1 ≤ i.1)
    let C : Finset E := Idx.image T.es
    let ori : E → Bool := fun e =>
      if h : ∃ i : Fin k, T.es i = e then T.os (Classical.choose h) else false
    have hori_eq : ∀ i : Fin k, ori (T.es i) = T.os i := by
      intro i
      have hex : ∃ j : Fin k, T.es j = T.es i := ⟨i, rfl⟩
      simp only [ori, dif_pos hex]
      have hEq : Classical.choose hex = i := T.es_inj (Classical.choose_spec hex)
      rw [hEq]
    refine ⟨C, ori, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact T.es_mem i
    · exact ⟨T.es i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
    · intro v
      unfold LoopedMultigraph.outDeg LoopedMultigraph.inDeg
      -- Out-edges in C from v biject with `{ i ∈ Idx | T.vs i.castSucc = v }`
      -- In-edges in C into v biject with `{ i ∈ Idx | T.vs i.succ = v }`
      have hout : (C.filter (fun e => (if ori e then H.end2 e else H.end1 e) = v)).card =
          (Idx.filter (fun i : Fin k => T.vs i.castSucc = v)).card := by
        symm
        refine Finset.card_bij (fun i _ => T.es i) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiIdx, hiv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem T.es hiIdx, ?_⟩
          rw [hori_eq i, (T.step i).1, hiv]
        · intro i₁ _ i₂ _ hEq; exact T.es_inj hEq
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heC, hev⟩
          rcases Finset.mem_image.mp heC with ⟨i, hiIdx, rfl⟩
          rw [hori_eq i, (T.step i).1] at hev
          exact ⟨i, Finset.mem_filter.mpr ⟨hiIdx, hev⟩, rfl⟩
      have hin : (C.filter (fun e => (if ori e then H.end1 e else H.end2 e) = v)).card =
          (Idx.filter (fun i : Fin k => T.vs i.succ = v)).card := by
        symm
        refine Finset.card_bij (fun i _ => T.es i) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiIdx, hiv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem T.es hiIdx, ?_⟩
          rw [hori_eq i, (T.step i).2, hiv]
        · intro i₁ _ i₂ _ hEq; exact T.es_inj hEq
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heC, hev⟩
          rcases Finset.mem_image.mp heC with ⟨i, hiIdx, rfl⟩
          rw [hori_eq i, (T.step i).2] at hev
          exact ⟨i, Finset.mem_filter.mpr ⟨hiIdx, hev⟩, rfl⟩
      rw [hout, hin]
      -- Cyclic shift bijection on Idx: i ↦ if i + 1 < k then i + 1 else i₀ maps `vs i.succ = v` to `vs j.castSucc = v`!
      symm
      refine Finset.card_bij
        (fun i _ => if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else i₀) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiIdx, hiv⟩
        have hi_ge : i₀.1 ≤ i.1 := (Finset.mem_filter.mp hiIdx).2
        split_ifs with hlt
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change i₀.1 ≤ i.1 + 1; omega⟩, ?_⟩
          have hcast : (⟨i.1 + 1, hlt⟩ : Fin k).castSucc = i.succ := by ext; rfl
          rw [hcast, hiv]
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
          have hlast : i.succ = Fin.last k := by ext; simp only [Fin.val_succ, Fin.val_last]; omega
          rw [hi₀]; dsimp only [w]; rw [← hlast, hiv]
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1_ge : i₀.1 ≤ i₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
        have h2_ge : i₀.1 ≤ i₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
        split_ifs at hEq with h1 h2
        · exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        · have := congrArg Fin.val hEq; dsimp at this; omega
        · have := congrArg Fin.val hEq; dsimp at this; omega
        · exact Fin.ext (by omega)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjIdx, hjv⟩
        have hj_ge : i₀.1 ≤ j.1 := (Finset.mem_filter.mp hjIdx).2
        by_cases hEq : j = i₀
        · subst hEq
          let ilast : Fin k := ⟨k - 1, by omega⟩
          refine ⟨ilast, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [ilast]; omega⟩, ?_⟩, ?_⟩
          · have hlast : ilast.succ = Fin.last k := by
              ext; simp only [ilast, Fin.val_succ, Fin.val_last]; omega
            dsimp only [w] at hi₀
            rw [hlast, ← hi₀, hjv]
          · simp [ilast]; omega
        · have hj_gt : i₀.1 < j.1 := lt_of_le_of_ne hj_ge (fun h => hEq (Fin.ext h.symm))
          let iprev : Fin k := ⟨j.1 - 1, by omega⟩
          refine ⟨iprev, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [iprev]; omega⟩, ?_⟩, ?_⟩
          · have hs : iprev.succ = j.castSucc := by
              ext; simp only [iprev, Fin.val_succ, Fin.val_castSucc]; omega
            rw [hs, hjv]
          · have hlt : iprev.1 + 1 < k := by dsimp [iprev]; omega
            simp only [dif_pos hlt]
            ext; dsimp [iprev]; omega
  · push_neg at hhit
    -- w = T.vs (Fin.last k) is distinct from T.vs 0, ..., T.vs (k - 1)
    -- Therefore in E_T = univ.image T.es, w has degree exactly 1!
    let ET : Finset E := Finset.univ.image T.es
    have hET_sub : ET ⊆ F := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact T.es_mem i
    have hET_deg : H.subDeg ET w = 1 := by
      -- For every i < k, the outgoing end of T.es i is T.vs i.castSucc ≠ w,
      -- and the incoming end of T.es i is T.vs i.succ, which equals w iff i = k - 1!
      let ori : E → Bool := fun e =>
        if h : ∃ i : Fin k, T.es i = e then T.os (Classical.choose h) else false
      have hori_eq : ∀ i : Fin k, ori (T.es i) = T.os i := by
        intro i
        have hex : ∃ j : Fin k, T.es j = T.es i := ⟨i, rfl⟩
        simp only [ori, dif_pos hex]
        rw [T.es_inj (Classical.choose_spec hex)]
      rw [← H.outDeg_add_inDeg ET ori w]
      have hout0 : H.outDeg ET ori w = 0 := by
        unfold LoopedMultigraph.outDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        rw [hori_eq i, (T.step i).1]
        exact hhit i
      have hin1 : H.inDeg ET ori w = 1 := by
        unfold LoopedMultigraph.inDeg
        let ilast : Fin k := ⟨k - 1, by omega⟩
        have hEq : ET.filter (fun e => (if ori e then H.end1 e else H.end2 e) = w) = {T.es ilast} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heET, hew⟩
            rcases Finset.mem_image.mp heET with ⟨i, _, rfl⟩
            rw [hori_eq i, (T.step i).2] at hew
            by_cases hlt : i.1 + 1 < k
            · exfalso
              have hcast : i.succ = (⟨i.1 + 1, hlt⟩ : Fin k).castSucc := by ext; rfl
              rw [hcast] at hew
              exact hhit ⟨i.1 + 1, hlt⟩ hew
            · congr 1; ext; dsimp [ilast]; omega
          · rintro rfl
            refine ⟨Finset.mem_image_of_mem T.es (Finset.mem_univ ilast), ?_⟩
            rw [hori_eq ilast, (T.step ilast).2]
            have hlast : ilast.succ = Fin.last k := by
              ext; simp only [ilast, Fin.val_succ, Fin.val_last]; omega
            rw [hlast]
        rw [hEq, Finset.card_singleton]
      omega
    have hsplit_deg : H.subDeg F w = H.subDeg ET w + H.subDeg (F \ ET) w := by
      unfold LoopedMultigraph.subDeg
      have hf : ∀ P : E → Prop, (F.filter P).card = (ET.filter P).card + ((F \ ET).filter P).card := by
        intro P
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · intro ⟨heF, hP⟩
            by_cases h : e ∈ ET
            · left; exact ⟨h, hP⟩
            · right; exact ⟨⟨heF, h⟩, hP⟩
          · rintro (⟨hET, hP⟩ | ⟨⟨heF, _⟩, hP⟩)
            · exact ⟨hET_sub hET, hP⟩
            · exact ⟨heF, hP⟩
        · rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [hf (fun e => H.end1 e = w), hf (fun e => H.end2 e = w)]; omega
    have hrem_pos : 0 < H.subDeg (F \ ET) w := by
      rcases heven w with ⟨m, hm⟩
      omega
    have hex_next : ∃ e_next ∈ F \ ET, H.end1 e_next = w ∨ H.end2 e_next = w := by
      unfold LoopedMultigraph.subDeg at hrem_pos
      by_cases h1 : 0 < ((F \ ET).filter (fun e => H.end1 e = w)).card
      · obtain ⟨e, he⟩ := Finset.card_pos.mp h1
        rcases Finset.mem_filter.mp he with ⟨he', he1⟩
        exact ⟨e, he', Or.inl he1⟩
      · have h2 : 0 < ((F \ ET).filter (fun e => H.end2 e = w)).card := by omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp h2
        rcases Finset.mem_filter.mp he with ⟨he', he2⟩
        exact ⟨e, he', Or.inr he2⟩
    rcases hex_next with ⟨e_next, he_next, hinc_next⟩
    rcases Finset.mem_sdiff.mp he_next with ⟨he_nextF, he_next_notET⟩
    let o_next : Bool := if H.end1 e_next = w then false else true
    let w_next : V := if o_next then H.end1 e_next else H.end2 e_next
    have ho_step : (if o_next then H.end2 e_next else H.end1 e_next) = w := by
      by_cases h : H.end1 e_next = w
      · simp [o_next, h]
      · simp [o_next, h, hinc_next.resolve_left h]
    -- Extend T to length k + 1, contradicting hk_max!
    exfalso
    apply hk_max {
      vs := Fin.snoc T.vs w_next
      es := Fin.snoc T.es e_next
      os := Fin.snoc T.os o_next
      es_mem := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using he_nextF
        · simpa using T.es_mem j
      es_inj := fun i₁ i₂ hEq => by
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ =>
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact he_next_notET (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, hEq.symm⟩)
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last =>
            exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact he_next_notET (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, hEq⟩)
          | cast j₂ =>
            simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (T.es_inj hEq)
      vs_init_inj := fun i₁ i₂ hEq => by
        simp only [Fin.snoc_castSucc] at hEq
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ => exact False.elim (hhit j₂ hEq.symm)
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last => exact False.elim (hhit j₁ hEq)
          | cast j₂ => exact congrArg Fin.castSucc (T.vs_init_inj j₁ j₂ hEq)
      step := fun i => by
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
          rw [hlast, Fin.snoc_last]
          exact ⟨ho_step, rfl⟩
        | cast j =>
          simp only [Fin.snoc_castSucc]
          have hsc : j.castSucc.succ = j.succ.castSucc := by ext; simp
          rw [hsc, Fin.snoc_castSucc]
          exact T.step j
    }

/-- Every finite looped multigraph with all even degrees admits a balanced orientation
(`outDeg v = inDeg v` at every vertex `v`). -/
lemma exists_balanced_orientation {V E : Type*} [Fintype V] [Fintype E]
    (H : LoopedMultigraph V E) :
    ∀ (n : ℕ) (F : Finset E), F.card ≤ n → (∀ v : V, Even (H.subDeg F v)) →
      ∃ ori : E → Bool, ∀ v : V, H.outDeg F ori v = H.inDeg F ori v := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    have hE : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    subst hE
    exact ⟨fun _ => false, fun v => by simp [LoopedMultigraph.outDeg, LoopedMultigraph.inDeg]⟩
  | succ n ih =>
    intro F hF heven
    by_cases hne : F.Nonempty
    · obtain ⟨C, oriC, hCsub, hCne, hCbal⟩ := exists_balanced_nonempty_sub H F hne heven
      have hcard_lt : (F \ C).card ≤ n := by
        have := Finset.card_sdiff_of_subset hCsub
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hCne
        omega
      have hdeg_split : ∀ (v : V) (ori : E → Bool),
          H.outDeg F ori v = H.outDeg C ori v + H.outDeg (F \ C) ori v ∧
          H.inDeg F ori v = H.inDeg C ori v + H.inDeg (F \ C) ori v := by
        intro v ori
        have hpart : ∀ P : E → Prop,
            (F.filter P).card = (C.filter P).card + ((F \ C).filter P).card := by
          intro P
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · intro ⟨heF, hP⟩; by_cases h : e ∈ C
              · left; exact ⟨h, hP⟩
              · right; exact ⟨⟨heF, h⟩, hP⟩
            · rintro (⟨hC, hP⟩ | ⟨⟨heF, _⟩, hP⟩)
              · exact ⟨hCsub hC, hP⟩
              · exact ⟨heF, hP⟩
          · rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        exact ⟨hpart _, hpart _⟩
      have heven' : ∀ v : V, Even (H.subDeg (F \ C) v) := by
        intro v
        have h1 := H.outDeg_add_inDeg F oriC v
        have h2 := H.outDeg_add_inDeg C oriC v
        have h3 := H.outDeg_add_inDeg (F \ C) oriC v
        have ⟨hs1, hs2⟩ := hdeg_split v oriC
        have hb := hCbal v
        rcases heven v with ⟨m, hm⟩
        refine ⟨m - H.outDeg C oriC v, ?_⟩
        omega
      obtain ⟨oriR, hRbal⟩ := ih (F \ C) hcard_lt heven'
      let ori : E → Bool := fun e => if e ∈ C then oriC e else oriR e
      refine ⟨ori, fun v => ?_⟩
      have ⟨hs1, hs2⟩ := hdeg_split v ori
      have houtC : H.outDeg C ori v = H.outDeg C oriC v := by
        unfold LoopedMultigraph.outDeg; congr 1; ext e
        simp only [Finset.mem_filter, ori]; by_cases h : e ∈ C <;> simp [h]
      have hinC : H.inDeg C ori v = H.inDeg C oriC v := by
        unfold LoopedMultigraph.inDeg; congr 1; ext e
        simp only [Finset.mem_filter, ori]; by_cases h : e ∈ C <;> simp [h]
      have houtR : H.outDeg (F \ C) ori v = H.outDeg (F \ C) oriR v := by
        unfold LoopedMultigraph.outDeg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, ori]
        by_cases h : e ∈ C <;> simp [h]
      have hinR : H.inDeg (F \ C) ori v = H.inDeg (F \ C) oriR v := by
        unfold LoopedMultigraph.inDeg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, ori]
        by_cases h : e ∈ C <;> simp [h]
      rw [hs1, hs2, houtC, hinC, houtR, hinR, hCbal v, hRbal v]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => false, fun v => by simp [LoopedMultigraph.outDeg, LoopedMultigraph.inDeg]⟩

/-- **Petersen's `2`-Factor Theorem (1891):** Every finite `2d`-regular looped multigraph
decomposes into `d` edge-disjoint spanning `2`-regular subgraphs (`2`-factors). -/
theorem petersen_two_factor_decomp {V E : Type*} [Fintype V] [Fintype E]
    (H : LoopedMultigraph V E) (d : ℕ) (hreg : ∀ v : V, H.subDeg Finset.univ v = 2 * d) :
    ∃ col : E → Fin d, ∀ (j : Fin d) (v : V),
      H.subDeg (Finset.univ.filter (fun e => col e = j)) v = 2 := by
  have heven : ∀ v : V, Even (H.subDeg Finset.univ v) := fun v => ⟨d, by rw [hreg v]; omega⟩
  obtain ⟨ori, hbal⟩ := exists_balanced_orientation H (Fintype.card E) Finset.univ (by simp) heven
  have houtd : ∀ v : V, H.outDeg Finset.univ ori v = d := by
    intro v
    have h1 := H.outDeg_add_inDeg Finset.univ ori v
    have h2 := hbal v
    have h3 := hreg v
    omega
  have hind : ∀ v : V, H.inDeg Finset.univ ori v = d := fun v => (hbal v).symm.trans (houtd v)
  let G : BipMultigraph V V E := {
    left := fun e => if ori e then H.end2 e else H.end1 e
    right := fun e => if ori e then H.end1 e else H.end2 e
  }
  have hGL : ∀ v : V, G.degL v ≤ d := fun v => by
    have : G.degL v = H.outDeg Finset.univ ori v := rfl
    rw [this, houtd v]
  have hGR : ∀ v : V, G.degR v ≤ d := fun v => by
    have : G.degR v = H.inDeg Finset.univ ori v := rfl
    rw [this, hind v]
  obtain ⟨col, hcol⟩ := konig_edge_coloring d G hGL hGR
  refine ⟨col, fun j v => ?_⟩
  let Fj := Finset.univ.filter (fun e : E => col e = j)
  rw [← H.outDeg_add_inDeg Fj ori v]
  have hL_le : ∀ j' : Fin d, H.outDeg (Finset.univ.filter (fun e => col e = j')) ori v ≤ 1 := by
    intro j'
    unfold LoopedMultigraph.outDeg
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact (isProperColoring_iff G col).mp hcol e₁ e₂ hne (Or.inl (he₁.2.trans he₂.2.symm))
      (he₁.1.trans he₂.1.symm)
  have hR_le : ∀ j' : Fin d, H.inDeg (Finset.univ.filter (fun e => col e = j')) ori v ≤ 1 := by
    intro j'
    unfold LoopedMultigraph.inDeg
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact (isProperColoring_iff G col).mp hcol e₁ e₂ hne (Or.inr (he₁.2.trans he₂.2.symm))
      (he₁.1.trans he₂.1.symm)
  have hL_sum : ∑ j' : Fin d, H.outDeg (Finset.univ.filter (fun e => col e = j')) ori v = d := by
    trans H.outDeg Finset.univ ori v
    · unfold LoopedMultigraph.outDeg
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter (fun e : E => (if ori e then H.end2 e else H.end1 e) = v))
        (Finset.univ : Finset (Fin d)) col
      simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro j' _
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · exact houtd v
  have hR_sum : ∑ j' : Fin d, H.inDeg (Finset.univ.filter (fun e => col e = j')) ori v = d := by
    trans H.inDeg Finset.univ ori v
    · unfold LoopedMultigraph.inDeg
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter (fun e : E => (if ori e then H.end1 e else H.end2 e) = v))
        (Finset.univ : Finset (Fin d)) col
      simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro j' _
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · exact hind v
  have hL_eq : H.outDeg Fj ori v = 1 := by
    by_contra hne
    have hlt : H.outDeg Fj ori v < 1 := lt_of_le_of_ne (hL_le j) hne
    have hlt_sum : ∑ j' : Fin d, H.outDeg (Finset.univ.filter (fun e => col e = j')) ori v <
        ∑ _j' : Fin d, 1 :=
      Finset.sum_lt_sum (fun j' _ => hL_le j') ⟨j, Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt_sum
    omega
  have hR_eq : H.inDeg Fj ori v = 1 := by
    by_contra hne
    have hlt : H.inDeg Fj ori v < 1 := lt_of_le_of_ne (hR_le j) hne
    have hlt_sum : ∑ j' : Fin d, H.inDeg (Finset.univ.filter (fun e => col e = j')) ori v <
        ∑ _j' : Fin d, 1 :=
      Finset.sum_lt_sum (fun j' _ => hR_le j') ⟨j, Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt_sum
    omega
  omega

end Petersen

/-! ## Section 6: Cycle Decomposition, Path-Endpoint Pairing, and Two-Coloring -/

section DegTwoAndTwoColor

/-- In a loopless multigraph, any nonempty edge subset `F` with all vertex degrees in `{0, 2}`
contains an explicit cycle `C : G.CycleIn F` (`len ≥ 2`), whose edges use all incident edges of
`C.vertSet` inside `F`. -/
lemma exists_cycle_of_deg_zero_or_two {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (F : Finset E) (hFne : F.Nonempty)
    (hdeg : ∀ v : V, G.subDeg F v = 0 ∨ G.subDeg F v = 2) :
    ∃ C : G.CycleIn F,
      (Finset.univ.image C.edges).Nonempty ∧
      ∀ e ∈ F, (G.end1 e ∈ C.vertSet ∨ G.end2 e ∈ C.vertSet) →
        e ∈ Finset.univ.image C.edges := by
  let H : LoopedMultigraph V E := ⟨G.end1, G.end2⟩
  have hsubDeg : ∀ (S : Finset E) (v : V), H.subDeg S v = G.subDeg S v := by
    intro S v
    unfold LoopedMultigraph.subDeg Multigraph.subDeg Multigraph.IsIncident H
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2
      exact G.loopless e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have heven : ∀ v : V, Even (H.subDeg F v) := fun v => by
    rw [hsubDeg]
    rcases hdeg v with h0 | h2
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  -- Pick maximal OpenSimpleTrail T of length k ≥ 1
  let Kset : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => 1 ≤ k ∧ Nonempty (OpenSimpleTrail H F k))
  have hK1 : 1 ∈ Kset := by
    obtain ⟨e₀, he₀F⟩ := hFne
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.end1 e₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, ⟨{
      vs := fun i => if i.1 = 0 then G.end1 e₀ else G.end2 e₀
      es := fun _ => e₀
      os := fun _ => false
      es_mem := fun _ => he₀F
      es_inj := fun i j _ => Subsingleton.elim i j
      vs_init_inj := fun i j _ => Subsingleton.elim i j
      step := fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; simp [H]
    }⟩⟩
  let k := Kset.max' ⟨1, hK1⟩
  have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨1, hK1⟩
  have hk_ge : 1 ≤ k := (Finset.mem_filter.mp hk_mem).2.1
  obtain ⟨T⟩ := (Finset.mem_filter.mp hk_mem).2.2
  -- Show T.vs (Fin.last k) MUST hit some earlier T.vs i₀.castSucc (else we could extend by 1!)
  have hhit : ∃ i₀ : Fin k, T.vs i₀.castSucc = T.vs (Fin.last k) := by
    by_contra hno
    push_neg at hno
    let w := T.vs (Fin.last k)
    let ET : Finset E := Finset.univ.image T.es
    have hET_sub : ET ⊆ F := fun e he => by
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact T.es_mem i
    have hET_deg : H.subDeg ET w = 1 := by
      let ori : E → Bool := fun e =>
        if h : ∃ i : Fin k, T.es i = e then T.os (Classical.choose h) else false
      have hori_eq : ∀ i : Fin k, ori (T.es i) = T.os i := fun i => by
        have hex : ∃ j : Fin k, T.es j = T.es i := ⟨i, rfl⟩
        simp only [ori, dif_pos hex]; rw [T.es_inj (Classical.choose_spec hex)]
      rw [← H.outDeg_add_inDeg ET ori w]
      have hout0 : H.outDeg ET ori w = 0 := by
        unfold LoopedMultigraph.outDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        rw [hori_eq i, (T.step i).1]; exact hno i
      have hin1 : H.inDeg ET ori w = 1 := by
        unfold LoopedMultigraph.inDeg
        let ilast : Fin k := ⟨k - 1, by omega⟩
        have hEq : ET.filter (fun e => (if ori e then H.end1 e else H.end2 e) = w) = {T.es ilast} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heET, hew⟩
            rcases Finset.mem_image.mp heET with ⟨i, _, rfl⟩
            rw [hori_eq i, (T.step i).2] at hew
            by_cases hlt : i.1 + 1 < k
            · exfalso
              have hcast : i.succ = (⟨i.1 + 1, hlt⟩ : Fin k).castSucc := by ext; rfl
              rw [hcast] at hew; exact hno ⟨i.1 + 1, hlt⟩ hew
            · congr 1; ext; dsimp [ilast]; omega
          · rintro rfl
            refine ⟨Finset.mem_image_of_mem T.es (Finset.mem_univ ilast), ?_⟩
            rw [hori_eq ilast, (T.step ilast).2]
            have hlast : ilast.succ = Fin.last k := by
              ext; simp only [ilast, Fin.val_succ, Fin.val_last]; omega
            rw [hlast]
        rw [hEq, Finset.card_singleton]
      omega
    have hFw : G.subDeg F w = 2 := by
      have hge1 : 1 ≤ G.subDeg F w := by
        rw [← hsubDeg F w]
        have hle : H.subDeg ET w ≤ H.subDeg F w := by
          unfold LoopedMultigraph.subDeg
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => H.end1 e = w) hET_sub)
          have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e => H.end2 e = w) hET_sub)
          omega
        omega
      rcases hdeg w with h0 | h2 <;> omega
    have hrem : 0 < G.subDeg (F \ ET) w := by
      unfold Multigraph.subDeg
      have hcard : (F.filter (fun e => G.IsIncident e w)).card =
          (ET.filter (fun e => G.IsIncident e w)).card +
          ((F \ ET).filter (fun e => G.IsIncident e w)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · intro ⟨heF, hP⟩; by_cases h : e ∈ ET
            · left; exact ⟨h, hP⟩
            · right; exact ⟨⟨heF, h⟩, hP⟩
          · rintro (⟨hET, hP⟩ | ⟨⟨heF, _⟩, hP⟩)
            · exact ⟨hET_sub hET, hP⟩
            · exact ⟨heF, hP⟩
        · rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hETw : G.subDeg ET w = 1 := by rw [← hsubDeg ET w]; exact hET_deg
      unfold Multigraph.subDeg at hFw hETw
      omega
    obtain ⟨e_next, he_next⟩ := Finset.card_pos.mp hrem
    rcases Finset.mem_filter.mp he_next with ⟨he_sdiff, hinc⟩
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_nextF, he_next_notET⟩
    let o_next : Bool := if G.end1 e_next = w then false else true
    let w_next : V := if o_next then G.end1 e_next else G.end2 e_next
    have ho_step : (if o_next then H.end2 e_next else H.end1 e_next) = w := by
      by_cases h : G.end1 e_next = w
      · simp [o_next, H, h]
      · simp [o_next, H, h, hinc.resolve_left h]
    let T' : OpenSimpleTrail H F (k + 1) := {
      vs := Fin.snoc T.vs w_next
      es := Fin.snoc T.es e_next
      os := Fin.snoc T.os o_next
      es_mem := fun i => Fin.lastCases (by simpa using he_nextF) (fun j => by simpa using T.es_mem j) i
      es_inj := fun i₁ i₂ hEq => by
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact False.elim (he_next_notET (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, hEq.symm⟩))
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact False.elim (he_next_notET (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, hEq⟩))
          | cast j₂ =>
            simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (T.es_inj hEq)
      vs_init_inj := fun i₁ i₂ hEq => by
        simp only [Fin.snoc_castSucc] at hEq
        cases i₁ using Fin.lastCases with
        | last =>
          cases i₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ => exact False.elim (hno j₂ hEq.symm)
        | cast j₁ =>
          cases i₂ using Fin.lastCases with
          | last => exact False.elim (hno j₁ hEq)
          | cast j₂ => exact congrArg Fin.castSucc (T.vs_init_inj j₁ j₂ hEq)
      step := fun i => by
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
          rw [hlast, Fin.snoc_last]; exact ⟨ho_step, rfl⟩
        | cast j =>
          simp only [Fin.snoc_castSucc]
          have hsc : j.castSucc.succ = j.succ.castSucc := by ext; simp
          rw [hsc, Fin.snoc_castSucc]; exact T.step j
    }
    have hle := openSimpleTrail_len_le T'
    have hmem' : k + 1 ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨T'⟩⟩
    have := Finset.le_max' Kset (k + 1) hmem'
    omega
  rcases hhit with ⟨i₀, hi₀⟩
  let len := k - i₀.1
  have hlen_ge2 : 2 ≤ len := by
    by_contra hlt
    have hlen1 : len = 1 := by omega
    have hi₀_last : i₀.1 + 1 = k := by omega
    have hstep := T.step i₀
    have hsucc : i₀.succ = Fin.last k := by ext; simp only [Fin.val_succ, Fin.val_last]; omega
    rw [hsucc, ← hi₀] at hstep
    cases ho : T.os i₀ <;> simp only [ho, Bool.false_eq_true, ↓reduceIte, H] at hstep
    · exact G.loopless (T.es i₀) (hstep.1.trans hstep.2.symm)
    · exact G.loopless (T.es i₀) (hstep.2.trans hstep.1.symm)
  let C : G.CycleIn F := {
    len := len
    two_le := hlen_ge2
    verts := fun i => T.vs ⟨i₀.1 + i.1, by omega⟩
    edges := fun i => T.es ⟨i₀.1 + i.1, by omega⟩
    verts_inj := fun i₁ i₂ hEq => by
      dsimp only at hEq
      have h1 : (⟨i₀.1 + i₁.1, by omega⟩ : Fin (k + 1)) = (⟨i₀.1 + i₁.1, by omega⟩ : Fin k).castSucc := rfl
      have h2 : (⟨i₀.1 + i₂.1, by omega⟩ : Fin (k + 1)) = (⟨i₀.1 + i₂.1, by omega⟩ : Fin k).castSucc := rfl
      rw [h1, h2] at hEq
      have := congrArg Fin.val (T.vs_init_inj _ _ hEq)
      dsimp at this
      exact Fin.ext (by omega)
    edges_inj := fun i₁ i₂ hEq => by
      have := congrArg Fin.val (T.es_inj hEq)
      dsimp at this
      exact Fin.ext (by omega)
    edges_mem := fun i => T.es_mem ⟨i₀.1 + i.1, by omega⟩
    inc := fun i => by
      dsimp only
      let idx : Fin k := ⟨i₀.1 + i.1, by omega⟩
      have hst := T.step idx
      have hnext : T.vs idx.succ =
          T.vs ⟨i₀.1 + (i.1 + 1) % len, by
            have := Nat.mod_lt (i.1 + 1) (by omega : 0 < len); omega⟩ := by
        by_cases hlast : i.1 + 1 < len
        · congr 1; ext; simp only [idx, Fin.val_succ]; rw [Nat.mod_eq_of_lt hlast]; omega
        · have hEq : i.1 + 1 = len := by omega
          have hmod0 : (i.1 + 1) % len = 0 := by rw [hEq, Nat.mod_self]
          have hlast' : idx.succ = Fin.last k := by
            ext; simp only [idx, Fin.val_succ, Fin.val_last]; omega
          rw [hlast', ← hi₀]
          congr 1; ext; simp [hmod0]
      rw [hnext] at hst
      cases ho : T.os idx <;> simp only [ho, Bool.false_eq_true, ↓reduceIte, H] at hst
      · left; exact hst
      · right; exact ⟨hst.2, hst.1⟩
  }
  have hlen_pos : 0 < C.len := by change 0 < len; omega
  refine ⟨C, ⟨C.edges ⟨0, hlen_pos⟩, Finset.mem_image_of_mem C.edges (Finset.mem_univ _)⟩, ?_⟩
  -- Every vertex v ∈ C.vertSet already has 2 distinct edges of C incident with it, so all F-edges at v are in C
  have hCdeg : ∀ v ∈ C.vertSet, 2 ≤ G.subDeg (Finset.univ.image C.edges) v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    have hi_lt : i.1 < len := i.2
    let iprev : Fin len := ⟨(i.1 + len - 1) % len, Nat.mod_lt _ (by omega)⟩
    have hne : iprev ≠ i := by
      intro hEq
      have := congrArg Fin.val hEq
      dsimp [iprev] at this
      have h1 : (i.1 + len - 1) % len = if i.1 = 0 then len - 1 else i.1 - 1 := by
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · have : i.1 + len - 1 = (i.1 - 1) + len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [h0]
      rw [h1] at this; split_ifs at this <;> omega
    have hnext_prev : (iprev.1 + 1) % len = i.1 := by
      have h1 : iprev.1 = if i.1 = 0 then len - 1 else i.1 - 1 := by
        dsimp [iprev]
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · have : i.1 + len - 1 = (i.1 - 1) + len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [h0]
      rw [h1]; split_ifs with h0
      · have : len - 1 + 1 = len := by omega
        rw [this, Nat.mod_self, h0]
      · have : i.1 - 1 + 1 = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt i.2]
    have hinc1 : G.IsIncident (C.edges i) (C.verts i) := by
      rcases C.inc i with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; exact h1
      · right; exact h2
    have hinc2 : G.IsIncident (C.edges iprev) (C.verts i) := by
      have hst := C.inc iprev
      have hj : (⟨(iprev.1 + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two C.two_le)⟩ : Fin len) = i :=
        Fin.ext hnext_prev
      dsimp only at hst
      rw [hj] at hst
      rcases hst with ⟨_, h2⟩ | ⟨h1, _⟩
      · right; exact h2
      · left; exact h1
    have hsub : ({C.edges i, C.edges iprev} : Finset E) ⊆
        (Finset.univ.image C.edges).filter (fun e => G.IsIncident e (C.verts i)) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hinc1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hinc2⟩
    calc 2 = ({C.edges i, C.edges iprev} : Finset E).card :=
          (Finset.card_pair (fun h => hne (C.edges_inj h).symm)).symm
      _ ≤ G.subDeg (Finset.univ.image C.edges) (C.verts i) := Finset.card_le_card hsub
  intro e heF hor
  have hsubC : Finset.univ.image C.edges ⊆ F := fun e' he' => by
    rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩; exact C.edges_mem i
  have hcheck : ∀ v ∈ C.vertSet, G.IsIncident e v → e ∈ Finset.univ.image C.edges := by
    intro v hv hinc
    have hC2 := hCdeg v hv
    have hF2 : G.subDeg F v = 2 := by
      have hle : G.subDeg (Finset.univ.image C.edges) v ≤ G.subDeg F v :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsubC)
      rcases hdeg v with h0 | h2 <;> omega
    have hEq : (Finset.univ.image C.edges).filter (fun e' => G.IsIncident e' v) =
        F.filter (fun e' => G.IsIncident e' v) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsubC) (by
        unfold Multigraph.subDeg at hC2 hF2; omega)
    have hmem : e ∈ F.filter (fun e' => G.IsIncident e' v) := Finset.mem_filter.mpr ⟨heF, hinc⟩
    rw [← hEq] at hmem
    exact (Finset.mem_filter.mp hmem).1
  rcases hor with h1 | h2
  · exact hcheck (G.end1 e) h1 (Or.inl rfl)
  · exact hcheck (G.end2 e) h2 (Or.inr rfl)

/-- Every finite loopless multigraph edge subset `F` with all vertex degrees in `{0, 2}`
decomposes into pairwise vertex-disjoint explicit cycles covering all degree-`2` vertices. -/
theorem hasDisjointCyclesCovering_of_deg_zero_or_two {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) :
    ∀ (n : ℕ) (F : Finset E), F.card ≤ n →
      (∀ v : V, G.subDeg F v = 0 ∨ G.subDeg F v = 2) →
      G.HasDisjointCyclesCovering F (Finset.univ.filter (fun v => G.subDeg F v = 2)) := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    have hE : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    subst hE
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun v hv => ?_⟩
    simp [Multigraph.subDeg] at hv
  | succ n ih =>
    intro F hF hdeg
    by_cases hne : F.Nonempty
    · obtain ⟨C, hCne, hCclosed⟩ := exists_cycle_of_deg_zero_or_two G F hne hdeg
      let EC : Finset E := Finset.univ.image C.edges
      have hECsub : EC ⊆ F := fun e he => by
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact C.edges_mem i
      have hcard_lt : (F \ EC).card ≤ n := by
        have := Finset.card_sdiff_of_subset hECsub
        have hpos : 1 ≤ EC.card := Finset.card_pos.mpr hCne
        omega
      have hdeg_rem : ∀ v : V, G.subDeg (F \ EC) v = if v ∈ C.vertSet then 0 else G.subDeg F v := by
        intro v
        split_ifs with hv
        · unfold Multigraph.subDeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hinc
          rcases Finset.mem_sdiff.mp he with ⟨heF, henot⟩
          apply henot
          apply hCclosed e heF
          rcases hinc with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr hv
        · unfold Multigraph.subDeg
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heF, _⟩, hinc⟩; exact ⟨heF, hinc⟩
          · rintro ⟨heF, hinc⟩
            refine ⟨⟨heF, ?_⟩, hinc⟩
            intro heEC
            rcases Finset.mem_image.mp heEC with ⟨i, _, rfl⟩
            apply hv
            have hst := C.inc i
            dsimp only at hst
            rcases hinc with h1 | h2
            · rcases hst with ⟨ha, _⟩ | ⟨ha, _⟩
              · rw [← h1, ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              · rw [← h1, ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · rcases hst with ⟨_, hb⟩ | ⟨_, hb⟩
              · rw [← h2, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              · rw [← h2, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hdeg' : ∀ v : V, G.subDeg (F \ EC) v = 0 ∨ G.subDeg (F \ EC) v = 2 := by
        intro v; rw [hdeg_rem v]; split_ifs
        · exact Or.inl rfl
        · exact hdeg v
      obtain ⟨k, cs, hdisj, hcov⟩ := ih (F \ EC) hcard_lt hdeg'
      -- Lift cycles in F \ EC to F
      let liftC : G.CycleIn (F \ EC) → G.CycleIn F := fun c => {
        len := c.len
        two_le := c.two_le
        verts := c.verts
        edges := c.edges
        verts_inj := c.verts_inj
        edges_inj := c.edges_inj
        edges_mem := fun i => (Finset.mem_sdiff.mp (c.edges_mem i)).1
        inc := c.inc
      }
      have hdisjC : ∀ i : Fin k, Disjoint C.vertSet (liftC (cs i)).vertSet := by
        intro i
        rw [Finset.disjoint_left]
        intro v hvC hvci
        rcases Finset.mem_image.mp hvci with ⟨j, _, rfl⟩
        have he := (cs i).edges_mem j
        have heF := (Finset.mem_sdiff.mp he).1
        have henot := (Finset.mem_sdiff.mp he).2
        apply henot
        apply hCclosed ((cs i).edges j) heF
        rcases (cs i).inc j with ⟨h1, _⟩ | ⟨_, h2⟩
        · left; rw [h1]; exact hvC
        · right; rw [h2]; exact hvC
      have hlift_v : ∀ i' : Fin k, (liftC (cs i')).vertSet = (cs i').vertSet := fun _ => rfl
      refine ⟨k + 1, Fin.cons C (fun i => liftC (cs i)), ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (hij rfl)
          | succ j' => simp only [Fin.cons_zero, Fin.cons_succ]; exact hdisjC j'
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero, Fin.cons_succ]; exact (hdisjC i').symm
          | succ j' =>
            have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
            simp only [Fin.cons_succ, hlift_v]
            exact hdisj i' j' hne'
      · intro v hv
        by_cases hvC : v ∈ C.vertSet
        · exact ⟨0, by simp only [Fin.cons_zero]; exact hvC⟩
        · have hv2 : G.subDeg (F \ EC) v = 2 := by
            rw [hdeg_rem v, if_neg hvC]
            exact (Finset.mem_filter.mp hv).2
          obtain ⟨i, hi⟩ := hcov v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩)
          exact ⟨i.succ, by simp only [Fin.cons_succ, hlift_v]; exact hi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun v hv => ?_⟩
      simp [Multigraph.subDeg] at hv

/-- Conversely, pairwise vertex-disjoint cycles in `F₀` covering `S` yield an edge subset `F ⊆ F₀`
with all vertex degrees in `{0, 2}` and degree `2` on every vertex of `S`. -/
lemma exists_deg_zero_or_two_of_disjoint_cycles {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (F₀ : Finset E) (S : Finset V)
    (hcyc : G.HasDisjointCyclesCovering F₀ S) :
    ∃ F : Finset E, F ⊆ F₀ ∧
      (∀ v ∈ S, G.subDeg F v = 2) ∧
      (∀ v : V, G.subDeg F v = 0 ∨ G.subDeg F v = 2) := by
  rcases hcyc with ⟨k, cs, hdisj, hcov⟩
  let edgeSet : Fin k → Finset E := fun i => Finset.univ.image (cs i).edges
  let F : Finset E := Finset.univ.biUnion edgeSet
  have hFsub : F ⊆ F₀ := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨j, _, rfl⟩
    exact (cs i).edges_mem j
  have hsingle_deg : ∀ (i : Fin k) (v : V),
      G.subDeg (edgeSet i) v = if v ∈ (cs i).vertSet then 2 else 0 := by
    intro i v
    split_ifs with hv
    · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      let len := (cs i).len
      have hlen2 := (cs i).two_le
      have hj_lt : j.1 < len := j.2
      let jprev : Fin len := ⟨(j.1 + len - 1) % len, Nat.mod_lt _ (by omega)⟩
      have hnext_prev : (jprev.1 + 1) % len = j.1 := by
        have h1 : jprev.1 = if j.1 = 0 then len - 1 else j.1 - 1 := by
          dsimp [jprev]
          by_cases h0 : j.1 = 0
          · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          · have : j.1 + len - 1 = (j.1 - 1) + len := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [h0]
        rw [h1]; split_ifs with h0
        · have : len - 1 + 1 = len := by omega
          rw [this, Nat.mod_self, h0]
        · have : j.1 - 1 + 1 = j.1 := by omega
          rw [this, Nat.mod_eq_of_lt j.2]
      have hne : jprev ≠ j := by
        intro hEq; have := congrArg Fin.val hEq
        have h1 : jprev.1 = if j.1 = 0 then len - 1 else j.1 - 1 := by
          dsimp [jprev]
          by_cases h0 : j.1 = 0
          · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          · have : j.1 + len - 1 = (j.1 - 1) + len := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [h0]
        rw [h1] at this; split_ifs at this <;> omega
      have hEq : (edgeSet i).filter (fun e => G.IsIncident e ((cs i).verts j)) =
          {(cs i).edges j, (cs i).edges jprev} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hinc⟩
          rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
          have hst := (cs i).inc m
          dsimp only at hst
          have hmv : (cs i).verts m = (cs i).verts j ∨
              (cs i).verts ⟨(m.1 + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hlen2)⟩ =
              (cs i).verts j := by
            rcases hinc with h1 | h2
            · rcases hst with ⟨ha, _⟩ | ⟨ha, _⟩
              · left; exact ha.symm.trans h1
              · right; exact ha.symm.trans h1
            · rcases hst with ⟨_, hb⟩ | ⟨_, hb⟩
              · right; exact hb.symm.trans h2
              · left; exact hb.symm.trans h2
          rcases hmv with h1 | h2
          · left; congr 1; exact (cs i).verts_inj h1
          · right
            have h2' := congrArg Fin.val ((cs i).verts_inj h2)
            dsimp at h2'
            have hm_eq : m = jprev := by
              ext; dsimp [jprev]
              by_cases hlast : m.1 + 1 < len
              · rw [Nat.mod_eq_of_lt hlast] at h2'
                have : j.1 + len - 1 = m.1 + len := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
              · have hm1 : m.1 + 1 = len := by omega
                rw [hm1, Nat.mod_self] at h2'
                rw [← h2', zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hm_eq]
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            rcases (cs i).inc j with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1
            · exact Or.inr h2
          · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            have hst := (cs i).inc jprev
            dsimp only at hst
            have hj : (⟨(jprev.1 + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hlen2)⟩ : Fin len) = j :=
              Fin.ext hnext_prev
            rw [hj] at hst
            rcases hst with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr h2
            · exact Or.inl h1
      unfold Multigraph.subDeg
      rw [hEq, Finset.card_pair (fun h => hne ((cs i).edges_inj h).symm)]
    · unfold Multigraph.subDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc
      rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
      apply hv
      have hst := (cs i).inc m
      dsimp only at hst
      rcases hinc with h1 | h2
      · rcases hst with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          (rw [← h1, ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rcases hst with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
          (rw [← h2, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hdegF : ∀ v : V, G.subDeg F v = if ∃ i, v ∈ (cs i).vertSet then 2 else 0 := by
    intro v
    have hdisj_e : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) edgeSet := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e hei hej
      rcases Finset.mem_image.mp hei with ⟨mi, _, rfl⟩
      rcases Finset.mem_image.mp hej with ⟨mj, _, hEq⟩
      have hv_i : G.end1 ((cs i).edges mi) ∈ (cs i).vertSet := by
        rcases (cs i).inc mi with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          (rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hv_j : G.end1 ((cs i).edges mi) ∈ (cs j).vertSet := by
        rw [← hEq]
        rcases (cs j).inc mj with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          (rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact Finset.disjoint_left.mp (hdisj i j hij) hv_i hv_j
    have hsum : G.subDeg F v = ∑ i : Fin k, G.subDeg (edgeSet i) v := by
      unfold Multigraph.subDeg F
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj_e (Finset.mem_univ i) (Finset.mem_univ j) hij)
    rw [hsum]
    split_ifs with hex
    · rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · rw [hsingle_deg i₀ v, if_pos hi₀]
      · intro i _ hne
        rw [hsingle_deg i v, if_neg (fun hi => Finset.disjoint_left.mp (hdisj i₀ i hne.symm) hi₀ hi)]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    · push_neg at hex
      apply Finset.sum_eq_zero
      intro i _; rw [hsingle_deg i v, if_neg (hex i)]
  refine ⟨F, hFsub, ?_, ?_⟩
  · intro v hv; rw [hdegF v, if_pos (hcov v hv)]
  · intro v; rw [hdegF v]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- **Bipartite Max-Degree-2 Path-Endpoint Matching & Prescribed 2-Edge-Coloring Theorem:**
Given a bipartite multigraph edge set `H` where every `y ∈ Y` has `d_H(y) ∈ {0, 2}` and every
`x ∈ X` has `d_H(x) ≤ 2`, let `D₁ = { x ∈ X | d_H(x) = 1 }`. There exists a fixed-point-free
involution `pair : X → X` on `D₁` such that for ANY `β : X → Bool` with `β (pair x) ≠ β x`
on `D₁`, `H` admits a proper `2`-edge-coloring where every `x ∈ D₁` misses color `β x`. -/
theorem bipartite_deg2_path_matching_and_coloring {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) :
    ∀ (n : ℕ) (H : Finset E), H.card ≤ n →
      (∀ y : Y, G.subDegR H y = 0 ∨ G.subDegR H y = 2) →
      (∀ x : X, G.subDegL H x ≤ 2) →
      ∃ pair : X → X,
        (∀ x : X, G.subDegL H x = 1 →
          G.subDegL H (pair x) = 1 ∧ pair x ≠ x ∧ pair (pair x) = x) ∧
        ∀ β : X → Bool, (∀ x : X, G.subDegL H x = 1 → β (pair x) ≠ β x) →
          ∃ c : E → Bool,
            (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ →
              (G.left e₁ = G.left e₂ ∨ G.right e₁ = G.right e₂) → c e₁ ≠ c e₂) ∧
            ∀ x : X, G.subDegL H x = 1 → ∀ e ∈ H, G.left e = x → c e = !(β x) := by
  intro n
  induction n with
  | zero =>
    intro H hH _ _
    have hE : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hH)
    subst hE
    refine ⟨id, fun x hx => by simp [BipMultigraph.subDegL] at hx, fun _ _ => ⟨fun _ => false, ?_, ?_⟩⟩
    · intro e he; simp at he
    · intro x hx; simp [BipMultigraph.subDegL] at hx
  | succ n ih =>
    intro H hH hRY hLX
    by_cases hD1 : ∃ u : X, G.subDegL H u = 1
    · rcases hD1 with ⟨u, hu1⟩
      -- Build a maximal vertex-simple alternating path starting at u ∈ X inside H
      -- Represented by X-vertices xs : Fin (m+1) → X, Y-vertices ys : Fin m → Y,
      -- edges eA i : xs i -- ys i, eB i : ys i -- xs (i+1)
      let PathData (m : ℕ) :=
        { t : (Fin (m + 1) → X) × (Fin m → Y) × (Fin m → E) × (Fin m → E) //
          t.1 0 = u ∧
          Function.Injective t.1 ∧
          Function.Injective t.2.1 ∧
          (∀ i, t.2.2.1 i ∈ H ∧ G.left (t.2.2.1 i) = t.1 i.castSucc ∧
                G.right (t.2.2.1 i) = t.2.1 i) ∧
          (∀ i, t.2.2.2 i ∈ H ∧ G.left (t.2.2.2 i) = t.1 i.succ ∧
                G.right (t.2.2.2 i) = t.2.1 i) ∧
          (∀ i, t.2.2.1 i ≠ t.2.2.2 i) }
      -- Base case m = 1 exists: u has deg 1 -> edge e₀ to y₀ -> y₀ has deg 2 -> edge e₁ ≠ e₀ to x₁ ≠ u!
      have hex1 : Nonempty (PathData 1) := by
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold BipMultigraph.subDegL at hu1; omega :
          0 < (H.filter (fun e => G.left e = u)).card)
        rcases Finset.mem_filter.mp he₀ with ⟨he₀H, he₀L⟩
        let y₀ := G.right e₀
        have hy₀2 : G.subDegR H y₀ = 2 := by
          have hpos : 1 ≤ G.subDegR H y₀ :=
            Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀H, rfl⟩⟩
          rcases hRY y₀ with h0 | h2 <;> omega
        have hgt1 : 1 < (H.filter (fun e => G.right e = y₀)).card := by
          unfold BipMultigraph.subDegR at hy₀2; omega
        obtain ⟨e₁, he₁, hne01⟩ := Finset.exists_mem_ne hgt1 e₀
        rcases Finset.mem_filter.mp he₁ with ⟨he₁H, he₁R⟩
        let x₁ := G.left e₁
        have hx₁_ne : x₁ ≠ u := by
          intro hEq
          have hsub : ({e₀, e₁} : Finset E) ⊆ H.filter (fun e => G.left e = u) := by
            intro e he; rcases Finset.mem_insert.mp he with rfl | he'
            · exact Finset.mem_filter.mpr ⟨he₀H, he₀L⟩
            · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨he₁H, hEq⟩
          have h2 : 2 ≤ G.subDegL H u := by
            calc 2 = ({e₀, e₁} : Finset E).card := (Finset.card_pair hne01.symm).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        refine ⟨⟨(fun i => if i.1 = 0 then u else x₁, fun _ => y₀, fun _ => e₀, fun _ => e₁),
          by simp, ?_, fun i j _ => Subsingleton.elim i j, ?_, ?_, fun _ => hne01.symm⟩⟩
        · intro i j hEq
          fin_cases i <;> fin_cases j <;> simp_all [hx₁_ne.symm]
        · intro i; fin_cases i; exact ⟨he₀H, he₀L, rfl⟩
        · intro i; fin_cases i; exact ⟨he₁H, rfl, he₁R⟩
      let Mset : Finset ℕ := (Finset.range (Fintype.card X + 1)).filter
        (fun m => 1 ≤ m ∧ Nonempty (PathData m))
      have hM1 : 1 ∈ Mset := by
        have hXpos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨u⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hex1⟩
      let m := Mset.max' ⟨1, hM1⟩
      have hm_mem : m ∈ Mset := Finset.max'_mem Mset ⟨1, hM1⟩
      have hm_ge : 1 ≤ m := (Finset.mem_filter.mp hm_mem).2.1
      obtain ⟨P⟩ := (Finset.mem_filter.mp hm_mem).2.2
      rcases P with ⟨⟨xs, ys, eA, eB⟩, hxs0, hxs_inj, hys_inj, heA, heB, heAB⟩
      dsimp only at hxs0 hxs_inj hys_inj heA heB heAB
      let v := xs (Fin.last m)
      have hv_ne_u : v ≠ u := by
        intro hEq
        rw [← hxs0] at hEq
        have := congrArg Fin.val (hxs_inj hEq)
        simp only [Fin.val_last, Fin.val_zero] at this
        omega
      -- Every interior X-vertex xs j (0 < j < m) already uses 2 distinct edges of H: eB (j-1) and eA j
      have hint_deg2 : ∀ (j : Fin (m + 1)) (hj0 : 0 < j.1) (hjm : j.1 < m),
          (∀ e ∈ H, G.left e = xs j →
            e = eB ⟨j.1 - 1, by omega⟩ ∨ e = eA ⟨j.1, hjm⟩) := by
        intro j hj0 hjm e heH heL
        let j1 : Fin m := ⟨j.1 - 1, by omega⟩
        let j2 : Fin m := ⟨j.1, hjm⟩
        have hne_e : eB j1 ≠ eA j2 := by
          intro hEq
          have hR := congrArg G.right hEq
          rw [(heB j1).2.2, (heA j2).2.2] at hR
          have := congrArg Fin.val (hys_inj hR)
          dsimp [j1, j2] at this; omega
        have h1L : G.left (eB j1) = xs j := by
          rw [(heB j1).2.1]; exact congrArg xs (Fin.ext (by simp [j1]; omega))
        have h2L : G.left (eA j2) = xs j := by
          rw [(heA j2).2.1]; exact congrArg xs (Fin.ext (by simp [j2]))
        have hsub : ({eB j1, eA j2} : Finset E) ⊆ H.filter (fun e' => G.left e' = xs j) := by
          intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Finset.mem_filter.mpr ⟨(heB j1).1, h1L⟩
          · rw [Finset.mem_singleton.mp he'']; exact Finset.mem_filter.mpr ⟨(heA j2).1, h2L⟩
        have hEqS : ({eB j1, eA j2} : Finset E) = H.filter (fun e' => G.left e' = xs j) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hne_e]; exact hLX (xs j))
        have hmem : e ∈ ({eB j1, eA j2} : Finset E) := by
          rw [hEqS]; exact Finset.mem_filter.mpr ⟨heH, heL⟩
        simpa using hmem
      -- Every Y-vertex ys i already uses 2 distinct edges of H: eA i and eB i
      have hy_closed : ∀ i : Fin m, ∀ e ∈ H, G.right e = ys i → e = eA i ∨ e = eB i := by
        intro i e heH heR
        have hsub : ({eA i, eB i} : Finset E) ⊆ H.filter (fun e' => G.right e' = ys i) := by
          intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Finset.mem_filter.mpr ⟨(heA i).1, (heA i).2.2⟩
          · rw [Finset.mem_singleton.mp he'']; exact Finset.mem_filter.mpr ⟨(heB i).1, (heB i).2.2⟩
        have hy2 : G.subDegR H (ys i) = 2 := by
          have hge2 : 2 ≤ G.subDegR H (ys i) := by
            calc 2 = ({eA i, eB i} : Finset E).card := (Finset.card_pair (heAB i)).symm
              _ ≤ _ := Finset.card_le_card hsub
          rcases hRY (ys i) with h0 | h2 <;> omega
        have hEqS : ({eA i, eB i} : Finset E) = H.filter (fun e' => G.right e' = ys i) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair (heAB i)]; exact hy2.le)
        have hmem : e ∈ ({eA i, eB i} : Finset E) := by
          rw [hEqS]; exact Finset.mem_filter.mpr ⟨heH, heR⟩
        simpa using hmem
      -- Endpoint v = xs (Fin.last m) MUST have deg 1 in H (else we extend P to m + 1!)
      have hv1 : G.subDegL H v = 1 := by
        let ilast : Fin m := ⟨m - 1, by omega⟩
        have hlast_e : eB ilast ∈ H ∧ G.left (eB ilast) = v := by
          refine ⟨(heB ilast).1, ?_⟩
          rw [(heB ilast).2.1]; exact congrArg xs (Fin.ext (by simp [ilast]; omega))
        have hv_pos : 1 ≤ G.subDegL H v :=
          Finset.card_pos.mpr ⟨eB ilast, Finset.mem_filter.mpr hlast_e⟩
        by_contra hne1
        have hv2 : G.subDegL H v = 2 := by have := hLX v; omega
        have hgt1 : 1 < (H.filter (fun e => G.left e = v)).card := by
          unfold BipMultigraph.subDegL at hv2; omega
        obtain ⟨e_new, he_new, hne_last⟩ := Finset.exists_mem_ne hgt1 (eB ilast)
        rcases Finset.mem_filter.mp he_new with ⟨he_newH, he_newL⟩
        let y_new := G.right e_new
        have hy_fresh : ∀ i : Fin m, ys i ≠ y_new := by
          intro i hEq
          rcases hy_closed i e_new he_newH hEq.symm with hA | hB
          · have hL := (heA i).2.1
            rw [← hA, he_newL] at hL
            have := congrArg Fin.val (hxs_inj hL)
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          · have hL := (heB i).2.1
            rw [← hB, he_newL] at hL
            have hi_eq : i = ilast := by
              have := congrArg Fin.val (hxs_inj hL)
              simp only [Fin.val_succ, Fin.val_last] at this
              ext; dsimp [ilast]; omega
            rw [hi_eq] at hB
            exact hne_last hB
        have hy_new2 : G.subDegR H y_new = 2 := by
          have hpos : 1 ≤ G.subDegR H y_new :=
            Finset.card_pos.mpr ⟨e_new, Finset.mem_filter.mpr ⟨he_newH, rfl⟩⟩
          rcases hRY y_new with h0 | h2 <;> omega
        have hgt1y : 1 < (H.filter (fun e => G.right e = y_new)).card := by
          unfold BipMultigraph.subDegR at hy_new2; omega
        obtain ⟨e_new2, he_new2, hne_new⟩ := Finset.exists_mem_ne hgt1y e_new
        rcases Finset.mem_filter.mp he_new2 with ⟨he_new2H, he_new2R⟩
        let x_new := G.left e_new2
        have hx_fresh : ∀ j : Fin (m + 1), xs j ≠ x_new := by
          intro j hEq
          by_cases hj0 : j.1 = 0
          · have hju : xs j = u := by
              have : j = 0 := Fin.ext hj0
              rw [this, hxs0]
            -- u has deg 1, its unique edge is eA 0 with right = ys 0 ≠ y_new!
            have h0L : G.left (eA ⟨0, by omega⟩) = u := by
              rw [(heA ⟨0, by omega⟩).2.1]
              have : (⟨0, by omega⟩ : Fin m).castSucc = 0 := rfl
              rw [this, hxs0]
            have hEqE : e_new2 = eA ⟨0, by omega⟩ := by
              have hcard1 : (H.filter (fun e => G.left e = u)).card = 1 := hu1
              exact Finset.card_le_one.mp hcard1.le
                _ (Finset.mem_filter.mpr ⟨he_new2H, hEq.symm.trans hju⟩)
                _ (Finset.mem_filter.mpr ⟨(heA ⟨0, by omega⟩).1, h0L⟩)
            have hR := congrArg G.right hEqE
            rw [he_new2R, (heA ⟨0, by omega⟩).2.2] at hR
            exact hy_fresh ⟨0, by omega⟩ hR.symm
          · by_cases hjm : j.1 < m
            · rcases hint_deg2 j (by omega) hjm e_new2 he_new2H hEq.symm with hB | hA
              · have hR := congrArg G.right hB
                rw [he_new2R, (heB _).2.2] at hR
                exact hy_fresh _ hR.symm
              · have hR := congrArg G.right hA
                rw [he_new2R, (heA _).2.2] at hR
                exact hy_fresh _ hR.symm
            · have hjv : xs j = v := by
                have : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)
                rw [this]
              -- v has deg 2, its two edges are eB ilast (right ys ilast ≠ y_new) and e_new (≠ e_new2)!
              have hsub : ({eB ilast, e_new} : Finset E) = H.filter (fun e => G.left e = v) :=
                Finset.eq_of_subset_of_card_le (by
                  intro e he
                  rcases Finset.mem_insert.mp he with rfl | he'
                  · exact Finset.mem_filter.mpr hlast_e
                  · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨he_newH, he_newL⟩)
                  (by rw [Finset.card_pair hne_last.symm]; exact hv2.le)
              have hmem : e_new2 ∈ ({eB ilast, e_new} : Finset E) := by
                rw [hsub]; exact Finset.mem_filter.mpr ⟨he_new2H, hEq.symm.trans hjv⟩
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · have hR := congrArg G.right h1
                rw [he_new2R, (heB ilast).2.2] at hR
                exact hy_fresh ilast hR.symm
              · exact hne_new (Finset.mem_singleton.mp h2)
        -- Build PathData (m + 1), contradicting maximality of m!
        let P' : PathData (m + 1) := ⟨
          (Fin.snoc xs x_new, Fin.snoc ys y_new, Fin.snoc eA e_new, Fin.snoc eB e_new2),
          by
            dsimp only
            have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [this, Fin.snoc_castSucc, hxs0],
          fun i₁ i₂ hEq => by
            dsimp only at hEq
            cases i₁ using Fin.lastCases with
            | last =>
              cases i₂ using Fin.lastCases with
              | last => rfl
              | cast j₂ =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
                exact False.elim (hx_fresh j₂ hEq.symm)
            | cast j₁ =>
              cases i₂ using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
                exact False.elim (hx_fresh j₁ hEq)
              | cast j₂ =>
                simp only [Fin.snoc_castSucc] at hEq
                exact congrArg Fin.castSucc (hxs_inj hEq),
          fun i₁ i₂ hEq => by
            dsimp only at hEq
            cases i₁ using Fin.lastCases with
            | last =>
              cases i₂ using Fin.lastCases with
              | last => rfl
              | cast j₂ =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
                exact False.elim (hy_fresh j₂ hEq.symm)
            | cast j₁ =>
              cases i₂ using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
                exact False.elim (hy_fresh j₁ hEq)
              | cast j₂ =>
                simp only [Fin.snoc_castSucc] at hEq
                exact congrArg Fin.castSucc (hys_inj hEq),
          fun i => by
            dsimp only
            cases i using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact ⟨he_newH, he_newL, rfl⟩
            | cast j =>
              simp only [Fin.snoc_castSucc]
              exact heA j,
          fun i => by
            dsimp only
            cases i using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last]
              have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
              rw [hlast, Fin.snoc_last]; exact ⟨he_new2H, rfl, he_new2R⟩
            | cast j =>
              simp only [Fin.snoc_castSucc]
              have hsc : j.castSucc.succ = j.succ.castSucc := by ext; simp
              rw [hsc, Fin.snoc_castSucc]; exact heB j,
          fun i => by
            dsimp only
            exact Fin.lastCases (by simp [hne_new.symm]) (fun j => by simp [heAB j]) i⟩
        have hle_X : m + 1 ≤ Fintype.card X := by
          have := Fintype.card_le_of_injective (Fin.snoc xs x_new) P'.2.2.1
          simp only [Fintype.card_fin] at this; omega
        have hmem' : m + 1 ∈ Mset :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨P'⟩⟩
        have := Finset.le_max' Mset (m + 1) hmem'
        omega
      -- Now peel the path edge set EP = image eA ∪ image eB from H!
      let EP : Finset E := Finset.univ.image eA ∪ Finset.univ.image eB
      have hEP_sub : EP ⊆ H := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact (heA i).1
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact (heB i).1
      have hEP_ne : EP.Nonempty :=
        ⟨eA ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have hEP_closed_X : ∀ j : Fin (m + 1), ∀ e ∈ H, G.left e = xs j → e ∈ EP := by
        intro j e heH heL
        by_cases hj0 : j.1 = 0
        · have hju : xs j = u := by rw [show j = 0 from Fin.ext hj0, hxs0]
          have h0L : G.left (eA ⟨0, by omega⟩) = u := by
            rw [(heA ⟨0, by omega⟩).2.1]
            have : (⟨0, by omega⟩ : Fin m).castSucc = 0 := rfl
            rw [this, hxs0]
          have hEq : e = eA ⟨0, by omega⟩ :=
            Finset.card_le_one.mp hu1.le
              _ (Finset.mem_filter.mpr ⟨heH, heL.trans hju⟩)
              _ (Finset.mem_filter.mpr ⟨(heA ⟨0, by omega⟩).1, h0L⟩)
          rw [hEq]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · by_cases hjm : j.1 < m
          · rcases hint_deg2 j (by omega) hjm e heH heL with rfl | rfl
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · have hjv : xs j = v := by
              rw [show j = Fin.last m from Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)]
            let ilast : Fin m := ⟨m - 1, by omega⟩
            have hlastL : G.left (eB ilast) = v := by
              rw [(heB ilast).2.1]; exact congrArg xs (Fin.ext (by simp [ilast]; omega))
            have hEq : e = eB ilast :=
              Finset.card_le_one.mp hv1.le
                _ (Finset.mem_filter.mpr ⟨heH, heL.trans hjv⟩)
                _ (Finset.mem_filter.mpr ⟨(heB ilast).1, hlastL⟩)
            rw [hEq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hEP_closed_Y : ∀ i : Fin m, ∀ e ∈ H, G.right e = ys i → e ∈ EP := by
        intro i e heH heR
        rcases hy_closed i e heH heR with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      set H' := H \ EP
      have hH'_card : H'.card ≤ n := by
        have hsd : H'.card = H.card - EP.card := Finset.card_sdiff_of_subset hEP_sub
        have hpos : 1 ≤ EP.card := Finset.card_pos.mpr hEP_ne
        omega
      have hdegL_rem : ∀ x : X, G.subDegL H' x =
          if ∃ j, xs j = x then 0 else G.subDegL H x := by
        intro x
        split_ifs with hx
        · rcases hx with ⟨j, rfl⟩
          unfold BipMultigraph.subDegL
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he heL
          exact (Finset.mem_sdiff.mp he).2 (hEP_closed_X j e (Finset.mem_sdiff.mp he).1 heL)
        · unfold BipMultigraph.subDegL
          congr 1; ext e; simp only [Finset.mem_filter, H', Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heH, _⟩, heL⟩; exact ⟨heH, heL⟩
          · rintro ⟨heH, heL⟩
            refine ⟨⟨heH, ?_⟩, heL⟩
            intro heEP; apply hx
            rcases Finset.mem_union.mp heEP with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
              exact ⟨i.castSucc, (heA i).2.1.symm.trans heL⟩
            · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
              exact ⟨i.succ, (heB i).2.1.symm.trans heL⟩
      have hdegR_rem : ∀ y : Y, G.subDegR H' y =
          if ∃ i, ys i = y then 0 else G.subDegR H y := by
        intro y
        split_ifs with hy
        · rcases hy with ⟨i, rfl⟩
          unfold BipMultigraph.subDegR
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he heR
          exact (Finset.mem_sdiff.mp he).2 (hEP_closed_Y i e (Finset.mem_sdiff.mp he).1 heR)
        · unfold BipMultigraph.subDegR
          congr 1; ext e; simp only [Finset.mem_filter, H', Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heH, _⟩, heR⟩; exact ⟨heH, heR⟩
          · rintro ⟨heH, heR⟩
            refine ⟨⟨heH, ?_⟩, heR⟩
            intro heEP; apply hy
            rcases Finset.mem_union.mp heEP with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
              exact ⟨i, (heA i).2.2.symm.trans heR⟩
            · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
              exact ⟨i, (heB i).2.2.symm.trans heR⟩
      have hRY' : ∀ y : Y, G.subDegR H' y = 0 ∨ G.subDegR H' y = 2 := fun y => by
        rw [hdegR_rem y]; split_ifs
        · exact Or.inl rfl
        · exact hRY y
      have hLX' : ∀ x : X, G.subDegL H' x ≤ 2 := fun x => by
        rw [hdegL_rem x]; split_ifs
        · exact Nat.zero_le 2
        · exact hLX x
      obtain ⟨pair', hpair', hcol'⟩ := ih H' hH'_card hRY' hLX'
      -- Note that every x with subDegL H' x = 1 has x ∉ range xs, and subDegL H x = 1
      have hD1_iff : ∀ x : X, G.subDegL H' x = 1 ↔ G.subDegL H x = 1 ∧ x ≠ u ∧ x ≠ v := by
        intro x
        rw [hdegL_rem x]
        by_cases hx : ∃ j, xs j = x
        · rcases hx with ⟨j, rfl⟩
          simp only [exists_apply_eq_apply, ↓reduceIte, zero_ne_one, false_iff, not_and]
          intro h1 hneu
          by_cases hj0 : j.1 = 0
          · exact False.elim (hneu (by rw [show j = 0 from Fin.ext hj0, hxs0]))
          · by_cases hjm : j.1 < m
            · -- Interior vertex has deg 2, impossible to have deg 1
              let j1 : Fin m := ⟨j.1 - 1, by omega⟩
              let j2 : Fin m := ⟨j.1, hjm⟩
              have hne_e : eB j1 ≠ eA j2 := fun hEq => by
                have hR := congrArg G.right hEq
                rw [(heB j1).2.2, (heA j2).2.2] at hR
                have := congrArg Fin.val (hys_inj hR); dsimp [j1, j2] at this; omega
              have h1L : G.left (eB j1) = xs j := by rw [(heB j1).2.1]; exact congrArg xs (Fin.ext (by simp [j1]; omega))
              have h2L : G.left (eA j2) = xs j := by rw [(heA j2).2.1]; exact congrArg xs (Fin.ext (by simp [j2]))
              have hge2 : 2 ≤ G.subDegL H (xs j) := by
                calc 2 = ({eB j1, eA j2} : Finset E).card := (Finset.card_pair hne_e).symm
                  _ ≤ _ := Finset.card_le_card (by
                    intro e he; rcases Finset.mem_insert.mp he with rfl | he'
                    · exact Finset.mem_filter.mpr ⟨(heB j1).1, h1L⟩
                    · rw [Finset.mem_singleton.mp he']; exact Finset.mem_filter.mpr ⟨(heA j2).1, h2L⟩)
              omega
            · push Not; exact congrArg xs (Fin.ext (by simp only [Fin.val_last]; have := j.2; omega))
        · simp only [hx, ↓reduceIte]
          have hneu : x ≠ u := fun h => hx ⟨0, hxs0.trans h.symm⟩
          have hnev : x ≠ v := fun h => hx ⟨Fin.last m, h.symm⟩
          tauto
      let pair : X → X := fun x => if x = u then v else if x = v then u else pair' x
      refine ⟨pair, ?_, ?_⟩
      · intro x hx1
        by_cases hxu : x = u
        · subst hxu
          simp [pair, hv_ne_u, hv1]
        · by_cases hxv : x = v
          · subst hxv
            simp [pair, hv_ne_u, hv_ne_u.symm, hu1]
          · have hx1' : G.subDegL H' x = 1 := (hD1_iff x).mpr ⟨hx1, hxu, hxv⟩
            obtain ⟨hp1', hpne, hpinv⟩ := hpair' x hx1'
            have hpu : pair' x ≠ u := ((hD1_iff (pair' x)).mp hp1').2.1
            have hpv : pair' x ≠ v := ((hD1_iff (pair' x)).mp hp1').2.2
            simp only [pair, hxu, hxv, hpu, hpv, ↓reduceIte]
            exact ⟨((hD1_iff (pair' x)).mp hp1').1, hpne, hpinv⟩
      · intro β hβ
        have hβ' : ∀ x : X, G.subDegL H' x = 1 → β (pair' x) ≠ β x := by
          intro x hx1'
          rcases (hD1_iff x).mp hx1' with ⟨hx1, hxu, hxv⟩
          have := hβ x hx1
          simpa only [pair, hxu, hxv, ↓reduceIte] using this
        obtain ⟨c', hc'prop, hc'miss⟩ := hcol' β hβ'
        -- On EP, color eA i with !(β u) and eB i with β u!
        have hAB_disj : ∀ i j : Fin m, eA i ≠ eB j := by
          intro i j hEq
          have hR := congrArg G.right hEq
          rw [(heA i).2.2, (heB j).2.2] at hR
          have hij := hys_inj hR
          subst hij
          exact heAB i hEq
        have heA_inj : Function.Injective eA := fun i₁ i₂ hEq =>
          hys_inj ((heA i₁).2.2.symm.trans ((congrArg G.right hEq).trans (heA i₂).2.2))
        have heB_inj : Function.Injective eB := fun i₁ i₂ hEq =>
          hys_inj ((heB i₁).2.2.symm.trans ((congrArg G.right hEq).trans (heB i₂).2.2))
        let c : E → Bool := fun e =>
          if e ∈ Finset.univ.image eA then !(β u)
          else if e ∈ Finset.univ.image eB then β u
          else c' e
        refine ⟨c, ?_, ?_⟩
        · intro e₁ he₁H e₂ he₂H hne hor
          by_cases h1EP : e₁ ∈ EP <;> by_cases h2EP : e₂ ∈ EP
          · -- Both in EP
            rcases Finset.mem_union.mp h1EP with h1A | h1B <;>
            rcases Finset.mem_union.mp h2EP with h2A | h2B
            · -- Both in eA: cannot share left or right!
              rcases Finset.mem_image.mp h1A with ⟨i₁, _, rfl⟩
              rcases Finset.mem_image.mp h2A with ⟨i₂, _, rfl⟩
              exfalso; apply hne; congr 1
              rcases hor with hL | hR
              · rw [(heA i₁).2.1, (heA i₂).2.1] at hL
                exact Fin.castSucc_inj.mp (hxs_inj hL)
              · rw [(heA i₁).2.2, (heA i₂).2.2] at hR
                exact hys_inj hR
            · -- e₁ in eA, e₂ in eB: colors are !(β u) vs β u!
              have h2notA : e₂ ∉ Finset.univ.image eA := by
                rcases Finset.mem_image.mp h2B with ⟨j, _, rfl⟩
                intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
                exact hAB_disj i j hi
              simp only [c, h1A, h2notA, h2B, ↓reduceIte]
              cases β u <;> decide
            · -- e₁ in eB, e₂ in eA: colors are β u vs !(β u)!
              have h1notA : e₁ ∉ Finset.univ.image eA := by
                rcases Finset.mem_image.mp h1B with ⟨j, _, rfl⟩
                intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
                exact hAB_disj i j hi
              simp only [c, h1notA, h1B, h2A, ↓reduceIte]
              cases β u <;> decide
            · -- Both in eB: cannot share left or right!
              rcases Finset.mem_image.mp h1B with ⟨i₁, _, rfl⟩
              rcases Finset.mem_image.mp h2B with ⟨i₂, _, rfl⟩
              exfalso; apply hne; congr 1
              rcases hor with hL | hR
              · rw [(heB i₁).2.1, (heB i₂).2.1] at hL
                exact Fin.succ_inj.mp (hxs_inj hL)
              · rw [(heB i₁).2.2, (heB i₂).2.2] at hR
                exact hys_inj hR
          · -- e₁ ∈ EP, e₂ ∉ EP: impossible to share left or right!
            exfalso; apply h2EP
            rcases Finset.mem_union.mp h1EP with h1A | h1B
            · rcases Finset.mem_image.mp h1A with ⟨i, _, rfl⟩
              rcases hor with hL | hR
              · exact hEP_closed_X i.castSucc e₂ he₂H (hL.symm.trans (heA i).2.1)
              · exact hEP_closed_Y i e₂ he₂H (hR.symm.trans (heA i).2.2)
            · rcases Finset.mem_image.mp h1B with ⟨i, _, rfl⟩
              rcases hor with hL | hR
              · exact hEP_closed_X i.succ e₂ he₂H (hL.symm.trans (heB i).2.1)
              · exact hEP_closed_Y i e₂ he₂H (hR.symm.trans (heB i).2.2)
          · -- e₁ ∉ EP, e₂ ∈ EP: symmetric impossible!
            exfalso; apply h1EP
            rcases Finset.mem_union.mp h2EP with h2A | h2B
            · rcases Finset.mem_image.mp h2A with ⟨i, _, rfl⟩
              rcases hor with hL | hR
              · exact hEP_closed_X i.castSucc e₁ he₁H (hL.trans (heA i).2.1)
              · exact hEP_closed_Y i e₁ he₁H (hR.trans (heA i).2.2)
            · rcases Finset.mem_image.mp h2B with ⟨i, _, rfl⟩
              rcases hor with hL | hR
              · exact hEP_closed_X i.succ e₁ he₁H (hL.trans (heB i).2.1)
              · exact hEP_closed_Y i e₁ he₁H (hR.trans (heB i).2.2)
          · -- Neither in EP: both in H'!
            have h1A : e₁ ∉ Finset.univ.image eA := fun h => h1EP (Finset.mem_union_left _ h)
            have h1B : e₁ ∉ Finset.univ.image eB := fun h => h1EP (Finset.mem_union_right _ h)
            have h2A : e₂ ∉ Finset.univ.image eA := fun h => h2EP (Finset.mem_union_left _ h)
            have h2B : e₂ ∉ Finset.univ.image eB := fun h => h2EP (Finset.mem_union_right _ h)
            simp only [c, h1A, h1B, h2A, h2B, ↓reduceIte]
            exact hc'prop e₁ (Finset.mem_sdiff.mpr ⟨he₁H, h1EP⟩)
              e₂ (Finset.mem_sdiff.mpr ⟨he₂H, h2EP⟩) hne hor
        · intro x hx1 e heH heL
          by_cases hxu : x = u
          · subst hxu
            have h0L : G.left (eA ⟨0, by omega⟩) = x := by
              rw [(heA ⟨0, by omega⟩).2.1]
              have : (⟨0, by omega⟩ : Fin m).castSucc = 0 := rfl
              rw [this, hxs0]
            have hEq : e = eA ⟨0, by omega⟩ :=
              Finset.card_le_one.mp hu1.le
                _ (Finset.mem_filter.mpr ⟨heH, heL⟩)
                _ (Finset.mem_filter.mpr ⟨(heA ⟨0, by omega⟩).1, h0L⟩)
            subst hEq
            simp [c]
          · by_cases hxv : x = v
            · subst hxv
              let ilast : Fin m := ⟨m - 1, by omega⟩
              have hlastL : G.left (eB ilast) = v := by
                rw [(heB ilast).2.1]; exact congrArg xs (Fin.ext (by simp [ilast]; omega))
              have hEq : e = eB ilast :=
                Finset.card_le_one.mp hv1.le
                  _ (Finset.mem_filter.mpr ⟨heH, heL⟩)
                  _ (Finset.mem_filter.mpr ⟨(heB ilast).1, hlastL⟩)
              subst hEq
              have hnotA : eB ilast ∉ Finset.univ.image eA := fun h => by
                rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hAB_disj i ilast hi
              have hβuv : β v ≠ β u := by
                have := hβ u hu1; simpa [pair] using this
              simp only [c, hnotA, Finset.mem_image_of_mem eB (Finset.mem_univ ilast), ↓reduceIte]
              cases hu : β u <;> cases hv : β v <;> simp_all
            · have hx1' : G.subDegL H' x = 1 := (hD1_iff x).mpr ⟨hx1, hxu, hxv⟩
              have he_notEP : e ∉ EP := by
                intro heEP
                have hxr : ∃ j, xs j = x := by
                  rcases Finset.mem_union.mp heEP with h1 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
                    exact ⟨i.castSucc, (heA i).2.1.symm.trans heL⟩
                  · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
                    exact ⟨i.succ, (heB i).2.1.symm.trans heL⟩
                rw [hdegL_rem x, if_pos hxr] at hx1'; omega
              have h1A : e ∉ Finset.univ.image eA := fun h => he_notEP (Finset.mem_union_left _ h)
              have h1B : e ∉ Finset.univ.image eB := fun h => he_notEP (Finset.mem_union_right _ h)
              simp only [c, h1A, h1B, ↓reduceIte]
              exact hc'miss x hx1' e (Finset.mem_sdiff.mpr ⟨heH, he_notEP⟩) heL
    · -- No degree-1 vertices in X -> all degrees in H are 0 or 2 -> König 2-coloring suffices!
      push_neg at hD1
      refine ⟨id, fun x hx => False.elim (hD1 x hx), fun _ _ => ?_⟩
      have hRY2 : ∀ y : Y, G.subDegR H y ≤ 2 := fun y => by rcases hRY y with h0 | h2 <;> omega
      obtain ⟨φ, hφ⟩ := konig_subgraph_coloring G H 2 hLX hRY2
      refine ⟨fun e => if h : e ∈ H then (φ ⟨e, h⟩).1 = 1 else false, ?_,
        fun x hx => False.elim (hD1 x hx)⟩
      intro e₁ he₁ e₂ he₂ hne hor
      simp only [dif_pos he₁, dif_pos he₂]
      have hne' : (⟨e₁, he₁⟩ : { e : E // e ∈ H }) ≠ ⟨e₂, he₂⟩ := fun h => hne (congrArg Subtype.val h)
      have hc := hφ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne' hor
      have h1 := (φ ⟨e₁, he₁⟩).2
      have h2 := (φ ⟨e₂, he₂⟩).2
      intro hEq
      apply hc; ext
      by_cases b1 : (φ ⟨e₁, he₁⟩).1 = 1 <;> by_cases b2 : (φ ⟨e₂, he₂⟩).1 = 1 <;>
        simp only [b1, b2, decide_true, decide_false] at hEq
      · omega
      · exact Bool.noConfusion hEq
      · exact Bool.noConfusion hEq
      · omega

/-- **Two-Matching Union Proper 2-Vertex-Coloring:**
Given two fixed-point-free involutions `m₁` on `S₁` and `m₂` on `S₂` inside a finite type `V`,
there exists `β : V → Bool` that disagrees on every `m₁`-pair in `S₁` and every `m₂`-pair in `S₂`. -/
theorem exists_two_coloring_two_matchings {V : Type*} [Fintype V] (m₁ m₂ : V → V) :
    ∀ (n : ℕ) (S₁ S₂ : Finset V), S₁.card + S₂.card ≤ n →
      (∀ v ∈ S₁, m₁ v ∈ S₁ ∧ m₁ v ≠ v ∧ m₁ (m₁ v) = v) →
      (∀ v ∈ S₂, m₂ v ∈ S₂ ∧ m₂ v ≠ v ∧ m₂ (m₂ v) = v) →
      ∃ β : V → Bool,
        (∀ v ∈ S₁, β (m₁ v) ≠ β v) ∧
        (∀ v ∈ S₂, β (m₂ v) ≠ β v) := by
  intro n
  induction n with
  | zero =>
    intro S₁ S₂ hn _ _
    have h1 : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have h2 : S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h1; subst h2
    exact ⟨fun _ => false, by simp, by simp⟩
  | succ n ih =>
    intro S₁ S₂ hn hm₁ hm₂
    by_cases h1 : ∃ v ∈ S₁, v ∉ S₂
    · rcases h1 with ⟨v, hv1, hvn2⟩
      let S₁' := (S₁.erase v).erase (m₁ v)
      have hcard : S₁'.card + S₂.card ≤ n := by
        have hlt : S₁'.card < S₁.card :=
          lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem hv1)
        omega
      have hm₁' : ∀ w ∈ S₁', m₁ w ∈ S₁' ∧ m₁ w ≠ w ∧ m₁ (m₁ w) = w := by
        intro w hw
        have hw1 : w ∈ S₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hwnm : w ≠ m₁ v := Finset.ne_of_mem_erase hw
        have hwnv : w ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        obtain ⟨hmw1, hne, hinv⟩ := hm₁ w hw1
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmw1⟩⟩, hne, hinv⟩
        · intro hEq; exact hwnv (by rw [← hinv, hEq, (hm₁ v hv1).2.2])
        · intro hEq; exact hwnm (by rw [← hinv, hEq])
      obtain ⟨β', hβ'1, hβ'2⟩ := ih S₁' S₂ hcard hm₁' hm₂
      let β := Function.update β' v (!(β' (m₁ v)))
      refine ⟨β, ?_, ?_⟩
      · intro w hw
        by_cases hEqv : w = v
        · subst hEqv
          have hne := (hm₁ w hw).2.1
          simp only [β, Function.update_self, Function.update_of_ne hne]
          cases β' (m₁ w) <;> decide
        · by_cases hEqm : w = m₁ v
          · subst hEqm
            have hne := (hm₁ v hv1).2.1
            rw [(hm₁ v hv1).2.2]
            simp only [β, Function.update_self, Function.update_of_ne hne]
            cases β' (m₁ v) <;> decide
          · have hw' : w ∈ S₁' := Finset.mem_erase.mpr ⟨hEqm, Finset.mem_erase.mpr ⟨hEqv, hw⟩⟩
            have hmw' : m₁ w ∈ S₁' := (hm₁' w hw').1
            have hmw_ne : m₁ w ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmw')
            simp only [β, Function.update_of_ne hEqv, Function.update_of_ne hmw_ne]
            exact hβ'1 w hw'
      · intro w hw
        have hwnv : w ≠ v := fun h => hvn2 (h ▸ hw)
        have hmw_nv : m₂ w ≠ v := fun h => hvn2 (h ▸ (hm₂ w hw).1)
        simp only [β, Function.update_of_ne hwnv, Function.update_of_ne hmw_nv]
        exact hβ'2 w hw
    · by_cases h2 : ∃ v ∈ S₂, v ∉ S₁
      · rcases h2 with ⟨v, hv2, hvn1⟩
        let S₂' := (S₂.erase v).erase (m₂ v)
        have hcard : S₁.card + S₂'.card ≤ n := by
          have hlt : S₂'.card < S₂.card :=
            lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem hv2)
          omega
        have hm₂' : ∀ w ∈ S₂', m₂ w ∈ S₂' ∧ m₂ w ≠ w ∧ m₂ (m₂ w) = w := by
          intro w hw
          have hw2 : w ∈ S₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          have hwnm : w ≠ m₂ v := Finset.ne_of_mem_erase hw
          have hwnv : w ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
          obtain ⟨hmw2, hne, hinv⟩ := hm₂ w hw2
          refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmw2⟩⟩, hne, hinv⟩
          · intro hEq; exact hwnv (by rw [← hinv, hEq, (hm₂ v hv2).2.2])
          · intro hEq; exact hwnm (by rw [← hinv, hEq])
        obtain ⟨β', hβ'1, hβ'2⟩ := ih S₁ S₂' hcard hm₁ hm₂'
        let β := Function.update β' v (!(β' (m₂ v)))
        refine ⟨β, ?_, ?_⟩
        · intro w hw
          have hwnv : w ≠ v := fun h => hvn1 (h ▸ hw)
          have hmw_nv : m₁ w ≠ v := fun h => hvn1 (h ▸ (hm₁ w hw).1)
          simp only [β, Function.update_of_ne hwnv, Function.update_of_ne hmw_nv]
          exact hβ'1 w hw
        · intro w hw
          by_cases hEqv : w = v
          · subst hEqv
            have hne := (hm₂ w hw).2.1
            simp only [β, Function.update_self, Function.update_of_ne hne]
            cases β' (m₂ w) <;> decide
          · by_cases hEqm : w = m₂ v
            · subst hEqm
              have hne := (hm₂ v hv2).2.1
              rw [(hm₂ v hv2).2.2]
              simp only [β, Function.update_self, Function.update_of_ne hne]
              cases β' (m₂ v) <;> decide
            · have hw' : w ∈ S₂' := Finset.mem_erase.mpr ⟨hEqm, Finset.mem_erase.mpr ⟨hEqv, hw⟩⟩
              have hmw' : m₂ w ∈ S₂' := (hm₂' w hw').1
              have hmw_ne : m₂ w ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmw')
              simp only [β, Function.update_of_ne hEqv, Function.update_of_ne hmw_ne]
              exact hβ'2 w hw'
      · -- S₁ = S₂! If empty, done; else peel one alternating cycle of (m₁, m₂)!
        push_neg at h1 h2
        have hSeq : S₁ = S₂ := Finset.ext (fun v => ⟨h1 v, h2 v⟩)
        subst hSeq
        by_cases hne : S₁.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          -- Orbit under f := m₂ ∘ m₁: x_k = f^[k] v₀, y_k = m₁ (x_k)
          -- Note x_k and y_k can never collide? Wait: in a union of two matchings on S₁,
          -- can f^[k] v₀ = m₁ (f^[j] v₀)?
          -- WAIT: x_k = f^[k] v₀ and y_k = m₁ (x_k) CAN collide ONLY if m₁ (f^[r] v₀) = v₀ ->
          -- No! Since f⁻¹ = m₁ ∘ m₂ = m₁ ∘ f ∘ m₁, if m₁ (f^[k] v₀) = v₀ then
          -- f^[-k] (m₁ v₀) = m₁ v₀, Wait: m₁(f^[k] v₀) = v₀ -> f^[k] v₀ = m₁ v₀ ->
          -- let's check an actual example! V = {0,1,2}, can two perfect matchings exist on 3 vertices?
          -- NO! Every connected component of 2 matchings on S₁ is an EVEN cycle (alternating m₁ and m₂),
          -- so x_k = f^[k] v₀ and y_j = m₁ (f^[j] v₀) NEVER collide!
          -- PROOF: Suppose f^[a] v₀ = m₁ (f^[b] v₀). Apply f^[-b] (Wait: m₁ ∘ f = f⁻¹ ∘ m₁!):
          -- f^[a] v₀ = m₁ (f^[b] v₀) => m₁ (f^[a+b] v₀) = v₀!
          -- Let r = a + b. Look at `p := f^[r/2] v₀`:
          -- If r = 2t: m₁ (f^[2t] v₀) = v₀ => m₁ (f^[t] v₀) = f^[-t] v₀? No: f⁻¹ ∘ m₁ = m₁ ∘ f!
          -- Apply f^[-t]: m₁ (f^[t] v₀) = f^[t] v₀ -> FIXED POINT OF m₁! Contradiction!
          -- If r = 2t + 1: m₁ (f^[2t+1] v₀) = v₀ => m₁ (m₂ (m₁ (f^[2t] v₀))) = v₀
          -- => m₂ (m₁ (f^[t] v₀)) = m₁ (f^[t] v₀) -> FIXED POINT OF m₂! Contradiction!!
          let f : V → V := fun v => m₂ (m₁ v)
          let g : V → V := fun v => m₁ (m₂ v)
          have hf_mem : ∀ k : ℕ, f^[k] v₀ ∈ S₁ := by
            intro k; induction k with
            | zero => exact hv₀
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              exact (hm₂ _ (hm₁ _ ih).1).1
          have hfg : ∀ v ∈ S₁, g (f v) = v := fun v hv => by
            dsimp [f, g]
            have h1v := hm₁ v hv
            rw [(hm₂ _ h1v.1).2.2, h1v.2.2]
          have hgf : ∀ v ∈ S₁, f (g v) = v := fun v hv => by
            dsimp [f, g]
            have h2v := hm₂ v hv
            rw [(hm₁ _ h2v.1).2.2, h2v.2.2]
          have hf_mem_any : ∀ (k : ℕ) (w : V), w ∈ S₁ → f^[k] w ∈ S₁ := by
            intro k; induction k with
            | zero => intro w hw; exact hw
            | succ k ih => intro w hw; rw [Function.iterate_succ_apply']; exact (hm₂ _ (hm₁ _ (ih w hw)).1).1
          have hfg_iter : ∀ (j : ℕ) (w : V), w ∈ S₁ → g^[j] (f^[j] w) = w := by
            intro j; induction j with
            | zero => intro w _; rfl
            | succ j ihj =>
              intro w hw
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                  hfg _ (hf_mem_any j w hw), ihj w hw]
          have hm1_f : ∀ (k : ℕ) (v : V), v ∈ S₁ → m₁ (f^[k] v) = g^[k] (m₁ v) := by
            intro k; induction k with
            | zero => intro v _; rfl
            | succ k ih =>
              intro v hv
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              change m₁ (m₂ (m₁ (f^[k] v))) = m₁ (m₂ (g^[k] (m₁ v)))
              rw [ih v hv]
          -- No k can have m₁ (f^[k] v₀) = v₀!
          have hno_odd_cycle : ∀ k : ℕ, m₁ (f^[k] v₀) ≠ v₀ := by
            intro k hEq
            have hfk : f^[k] v₀ = m₁ v₀ := by
              have := congrArg m₁ hEq
              rw [(hm₁ _ (hf_mem k)).2.2] at this
              exact this
            rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hEq2 : f^[t] (f^[t] v₀) = m₁ v₀ := by
                rw [← Function.iterate_add_apply, ← ht]; exact hfk
              have h3 := congrArg (g^[t]) hEq2
              rw [hfg_iter t (f^[t] v₀) (hf_mem t), ← hm1_f t v₀ hv₀] at h3
              exact (hm₁ _ (hf_mem t)).2.1 h3.symm
            · have hEq2 : f^[t] (f (f^[t] v₀)) = m₁ v₀ := by
                rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
                have : t.succ + t = k := by omega
                rw [this]; exact hfk
              have h3 := congrArg (g^[t]) hEq2
              rw [hfg_iter t (f (f^[t] v₀)) (hm₂ _ (hm₁ _ (hf_mem t)).1).1,
                  ← hm1_f t v₀ hv₀] at h3
              exact (hm₂ _ (hm₁ _ (hf_mem t)).1).2.1 h3
          -- Build orbit Xorb = { f^[k] v₀ | k < |V|+1 } and Yorb = { m₁ (f^[k] v₀) | k < |V|+1 }
          let Xorb : Finset V := (Finset.range (Fintype.card V + 1)).image (fun k => f^[k] v₀)
          let Yorb : Finset V := Xorb.image m₁
          -- By pigeonhole, f is periodic on Xorb, so f maps Xorb onto Xorb!
          have hper : ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card V ∧ f^[p] v₀ = v₀ := by
            have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
            obtain ⟨i, j, hij, hEq⟩ :=
              Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) => f^[k.1] v₀) hlt
            wlog hltij : i.1 < j.1 generalizing i j
            · exact this j i hij.symm hEq.symm (by omega)
            refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
            have h1 : f^[i.1] (f^[j.1 - i.1] v₀) = f^[i.1] v₀ := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hltij)]
              exact hEq.symm
            have h2 := congrArg (g^[i.1]) h1
            rw [hfg_iter i.1 _ (hf_mem _), hfg_iter i.1 v₀ hv₀] at h2
            exact h2
          rcases hper with ⟨p, hp_pos, hp_le, hfp⟩
          have hmod : ∀ k : ℕ, f^[k] v₀ = f^[k % p] v₀ := by
            intro k
            have hdiv : ∀ q : ℕ, f^[q * p + k % p] v₀ = f^[k % p] v₀ := by
              intro q; induction q with
              | zero => simp
              | succ q ihq =>
                rw [Nat.succ_mul, add_assoc, add_comm p _, ← add_assoc,
                    Function.iterate_add_apply, hfp, ihq]
            have := hdiv (k / p)
            rwa [mul_comm (k / p) p, Nat.div_add_mod k p] at this
          have hX_eq : ∀ v : V, v ∈ Xorb ↔ ∃ k : ℕ, f^[k] v₀ = v := by
            intro v; constructor
            · intro hv; rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
            · rintro ⟨k, rfl⟩
              rw [hmod k]
              exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (by
                have := Nat.mod_lt k hp_pos; omega), rfl⟩
          have hX_sub : Xorb ⊆ S₁ := fun v hv => by
            rcases (hX_eq v).mp hv with ⟨k, rfl⟩; exact hf_mem k
          have hY_sub : Yorb ⊆ S₁ := fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact (hm₁ x (hX_sub hx)).1
          -- Xorb and Yorb are DISJOINT (by hno_odd_cycle!)
          have hXY_disj : Disjoint Xorb Yorb := by
            rw [Finset.disjoint_left]
            intro w hwX hwY
            rcases (hX_eq w).mp hwX with ⟨a, rfl⟩
            rcases Finset.mem_image.mp hwY with ⟨x, hxX, hmx⟩
            rcases (hX_eq x).mp hxX with ⟨b, rfl⟩
            have hfg_comm : ∀ l : ℕ, ∀ u ∈ S₁, m₁ (g^[l] u) = f^[l] (m₁ u) := by
              intro l; induction l with
              | zero => intro u _; rfl
              | succ l ihl =>
                intro u hu
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                have hgu : g^[l] u ∈ S₁ := by
                  clear ihl; induction l with
                  | zero => exact hu
                  | succ r ihr => rw [Function.iterate_succ_apply']; exact (hm₁ _ (hm₂ _ ihr).1).1
                change m₁ (m₁ (m₂ (g^[l] u))) = m₂ (m₁ (f^[l] (m₁ u)))
                rw [(hm₁ _ (hm₂ _ hgu).1).2.2, ← ihl u hu, (hm₁ _ hgu).2.2]
            have h1 : f^[b + a] v₀ = m₁ v₀ := by
              rw [Function.iterate_add_apply, ← hmx, ← hfg_comm b (f^[b] v₀) (hf_mem b),
                  hfg_iter b v₀ hv₀]
            have h2 := congrArg m₁ h1
            rw [(hm₁ v₀ hv₀).2.2] at h2
            exact hno_odd_cycle (b + a) h2
          -- m₁ swaps Xorb ↔ Yorb, and m₂ swaps Xorb ↔ Yorb!
          have hm1_X : ∀ x ∈ Xorb, m₁ x ∈ Yorb := fun x hx => Finset.mem_image_of_mem m₁ hx
          have hm1_Y : ∀ y ∈ Yorb, m₁ y ∈ Xorb := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rw [(hm₁ x (hX_sub hx)).2.2]; exact hx
          have hm2_Y : ∀ y ∈ Yorb, m₂ y ∈ Xorb := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rcases (hX_eq x).mp hx with ⟨k, rfl⟩
            exact (hX_eq _).mpr ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
          have hm2_X : ∀ x ∈ Xorb, m₂ x ∈ Yorb := fun x hx => by
            rcases (hX_eq x).mp hx with ⟨k, rfl⟩
            let k' := (k % p + p - 1) % p
            have hstep : f (f^[k'] v₀) = f^[k] v₀ := by
              rw [← Function.iterate_succ_apply' f k' v₀, hmod (k' + 1), hmod k]
              congr 1
              have hlt : k % p < p := Nat.mod_lt k hp_pos
              dsimp only [k']
              by_cases h0 : k % p = 0
              · rw [h0, zero_add]
                have hp1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
                rw [hp1, Nat.sub_add_cancel hp_pos, Nat.mod_self]
              · have h1 : (k % p + p - 1) % p = k % p - 1 := by
                  have : k % p + p - 1 = (k % p - 1) + p := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
            have h2 := congrArg m₂ hstep
            dsimp only [f] at h2
            rw [(hm₂ _ (hm₁ _ (hf_mem k')).1).2.2] at h2
            rw [← h2]
            exact hm1_X (f^[k'] v₀) ((hX_eq _).mpr ⟨k', rfl⟩)
          let Orb := Xorb ∪ Yorb
          set S' := S₁ \ Orb
          have hOrb_sub : Orb ⊆ S₁ := Finset.union_subset hX_sub hY_sub
          have hv0_Orb : v₀ ∈ Orb := Finset.mem_union_left _ ((hX_eq v₀).mpr ⟨0, rfl⟩)
          have hcard' : S'.card + S'.card ≤ n := by
            have hsd : S'.card = S₁.card - Orb.card := Finset.card_sdiff_of_subset hOrb_sub
            have hpos : 1 ≤ Orb.card := Finset.card_pos.mpr ⟨v₀, hv0_Orb⟩
            omega
          have hm1' : ∀ w ∈ S', m₁ w ∈ S' ∧ m₁ w ≠ w ∧ m₁ (m₁ w) = w := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnO⟩
            obtain ⟨hmw1, hne, hinv⟩ := hm₁ w hw1
            refine ⟨Finset.mem_sdiff.mpr ⟨hmw1, fun hmO => hwnO ?_⟩, hne, hinv⟩
            rcases Finset.mem_union.mp hmO with hX | hY
            · rw [← hinv]; exact Finset.mem_union_right _ (hm1_X _ hX)
            · rw [← hinv]; exact Finset.mem_union_left _ (hm1_Y _ hY)
          have hm2' : ∀ w ∈ S', m₂ w ∈ S' ∧ m₂ w ≠ w ∧ m₂ (m₂ w) = w := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwnO⟩
            obtain ⟨hmw2, hne, hinv⟩ := hm₂ w hw1
            refine ⟨Finset.mem_sdiff.mpr ⟨hmw2, fun hmO => hwnO ?_⟩, hne, hinv⟩
            rcases Finset.mem_union.mp hmO with hX | hY
            · rw [← hinv]; exact Finset.mem_union_right _ (hm2_X _ hX)
            · rw [← hinv]; exact Finset.mem_union_left _ (hm2_Y _ hY)
          obtain ⟨β', hβ'1, hβ'2⟩ := ih S' S' hcard' hm1' hm2'
          let β : V → Bool := fun v =>
            if v ∈ Xorb then false else if v ∈ Yorb then true else β' v
          refine ⟨β, ?_, ?_⟩
          · intro w hw
            by_cases hwX : w ∈ Xorb
            · have hmY := hm1_X w hwX
              have hmnX : m₁ w ∉ Xorb := Finset.disjoint_right.mp hXY_disj hmY
              simp [β, hwX, hmY, hmnX]
            · by_cases hwY : w ∈ Yorb
              · have hmX := hm1_Y w hwY
                simp [β, hwX, hwY, hmX]
              · have hw' : w ∈ S' := Finset.mem_sdiff.mpr ⟨hw, fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩
                have hmw' := (hm1' w hw').1
                have hmnO := (Finset.mem_sdiff.mp hmw').2
                have hmnX : m₁ w ∉ Xorb := fun h => hmnO (Finset.mem_union_left _ h)
                have hmnY : m₁ w ∉ Yorb := fun h => hmnO (Finset.mem_union_right _ h)
                simp only [β, hwX, hwY, hmnX, hmnY, ↓reduceIte]
                exact hβ'1 w hw'
          · intro w hw
            by_cases hwX : w ∈ Xorb
            · have hmY := hm2_X w hwX
              have hmnX : m₂ w ∉ Xorb := Finset.disjoint_right.mp hXY_disj hmY
              simp [β, hwX, hmY, hmnX]
            · by_cases hwY : w ∈ Yorb
              · have hmX := hm2_Y w hwY
                simp [β, hwX, hwY, hmX]
              · have hw' : w ∈ S' := Finset.mem_sdiff.mpr ⟨hw, fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩
                have hmw' := (hm2' w hw').1
                have hmnO := (Finset.mem_sdiff.mp hmw').2
                have hmnX : m₂ w ∉ Xorb := fun h => hmnO (Finset.mem_union_left _ h)
                have hmnY : m₂ w ∉ Yorb := fun h => hmnO (Finset.mem_union_right _ h)
                simp only [β, hwX, hwY, hmnX, hmnY, ↓reduceIte]
                exact hβ'2 w hw'
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          exact ⟨fun _ => false, by simp, by simp⟩

end DegTwoAndTwoColor

end PaletteIndexBiregular
