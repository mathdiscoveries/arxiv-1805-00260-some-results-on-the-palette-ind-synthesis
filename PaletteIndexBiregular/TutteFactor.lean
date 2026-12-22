/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.TutteFiber
public import PaletteIndexBiregular.ParityCut
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Tutte gadget reduction and Lovász parity criterion

The matching criterion is proved in TutteMatching using Mathlib's
SimpleGraph.tutte. Here the auxiliary graph represents looped factors by
perfect matchings. -/

@[expose] public section

namespace PaletteIndexBiregular
open Classical

/-! ## The converse parity cut inequality -/

section TutteGadget

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

set_option maxHeartbeats 1600000 in
/-- Sufficiency of the parity cut condition via a minimum Tutte barrier.
Any Tutte barrier `W` of `tutteGraph G` (`|W| < o(T(G⁺) - W)`) cleans down to a minimal-size
barrier whose footprint at every vertex `v ∈ X ⊕ Y` is one of `S` (all 5 ports in `W`), `T`
(all 3 internals in `W`), or `R` (neither in `W`), yielding `2|S| + 3|T| < e_G(S, T) + q_odd(S, T)`. -/
theorem two_factor_of_lovasz_cut (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (hcut : ∀ S T : Finset (X ⊕ Y), Disjoint S T →
      G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card) :
    G.HasSpanningRegularPlus 2 := by
  -- Use the same equality instance as the abstract component and erase lemmas.
  letI : DecidableEq (TutteVert X Y E) := fun a b => propDecidable (a = b)
  rw [hasSpanningRegularPlus_two_iff_tutte G hG]
  apply tutte_one_factor_theorem (tutteGraph G)
  intro W₀
  by_contra hlt
  push Not at hlt
  -- Choose a barrier of minimum cardinality.
  let Bad := (Finset.univ : Finset (Finset (TutteVert X Y E))).filter
    (fun W => W.card < (oddComps (tutteGraph G) W).card)
  have hBad_ne : Bad.Nonempty := ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  obtain ⟨W, hWmem, hWmin⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  have hW_bad : W.card < (oddComps (tutteGraph G) W).card := (Finset.mem_filter.mp hWmem).2
  -- Restoring a vertex that touches at most two components loses at most
  -- one odd component, so the smaller deletion set would still be a barrier.
  have hmin_erase : ∀ u ∈ W,
      2 < ((sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj u z)).card := by
    intro u hu
    by_contra hle2
    push Not at hle2
    have hdiff := oddComps_erase_diff_le_one (tutteGraph G) W u hu hle2
    have hcard_er : (W.erase u).card + 1 = W.card := Finset.card_erase_add_one hu
    have her_bad : W.erase u ∈ Bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have := hWmin (W.erase u) her_bad
    omega
  -- Define internal set `I v` (3 vertices) and port set `P v` (5 vertices) for each v : X ⊕ Y
  let I : X ⊕ Y → Finset (TutteVert X Y E) := fun v =>
    (Finset.univ : Finset (Fin 3)).image (fun i => Sum.inl (v, i))
  let P : X ⊕ Y → Finset (TutteVert X Y E) := fun
    | Sum.inl x =>
        ((Finset.univ.filter (fun e : E => G.left e = x)).image
          (fun e => Sum.inr (Sum.inl (e, false)))) ∪
        ((Finset.univ : Finset (Fin 2)).image (fun j => Sum.inr (Sum.inr (x, j))))
    | Sum.inr y =>
        (Finset.univ.filter (fun e : E => G.right e = y)).image
          (fun e => Sum.inr (Sum.inl (e, true)))
  have hIP_adj : ∀ (v : X ⊕ Y), ∀ u ∈ I v, ∀ p ∈ P v, (tutteGraph G).Adj u p := by
    intro v u hu p hp
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases v with x | y
    · rcases Finset.mem_union.mp hp with hE | hL
      · rcases Finset.mem_image.mp hE with ⟨e, he, rfl⟩
        exact ⟨(Sum.inl_ne_inr), Or.inl (Finset.mem_filter.mp he).2⟩
      · rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
        exact ⟨(Sum.inl_ne_inr), Or.inl rfl⟩
    · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      exact ⟨(Sum.inl_ne_inr), Or.inl (Finset.mem_filter.mp he).2⟩
  -- Every port p ∈ P v has at most one neighbor outside I v.
  have hport_ext : ∀ (v : X ⊕ Y), ∀ p ∈ P v,
      ∃ ext : TutteVert X Y E, ∀ z : TutteVert X Y E,
        (tutteGraph G).Adj p z → z ∈ I v ∨ z = ext := by
    intro v p hp
    rcases v with x | y
    · rcases Finset.mem_union.mp hp with hE | hL
      · rcases Finset.mem_image.mp hE with ⟨e, he, rfl⟩
        have heL := (Finset.mem_filter.mp he).2
        refine ⟨Sum.inr (Sum.inl (e, true)), fun z hz => ?_⟩
        rcases hz with ⟨_, hrel | hrel⟩
        · cases z with
          | inl _ => simp [tutteRel] at hrel
          | inr r => cases r with
            | inl eb =>
              rcases eb with ⟨e', b⟩; cases b <;> simp [tutteRel] at hrel
              right; rw [hrel]
            | inr _ => simp [tutteRel] at hrel
        · cases z with
          | inl vi =>
            rcases vi with ⟨x' | y', i⟩ <;> simp [tutteRel] at hrel
            left; rw [← hrel, heL]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          | inr _ => simp [tutteRel] at hrel
      · rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
        refine ⟨Sum.inr (Sum.inr (x, 1 - j)), fun z hz => ?_⟩
        rcases hz with ⟨_, hrel | hrel⟩
        · cases z with
          | inl _ => simp [tutteRel] at hrel
          | inr r => cases r with
            | inl _ => simp [tutteRel] at hrel
            | inr xk =>
              rcases xk with ⟨x', k⟩; simp only [tutteRel] at hrel
              rcases hrel with ⟨rfl, hne⟩; right; congr 3; fin_cases j <;> fin_cases k <;> first | rfl | exact (hne rfl).elim
        · cases z with
          | inl vi =>
            rcases vi with ⟨x' | y', i⟩ <;> simp [tutteRel] at hrel
            left; rw [hrel]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          | inr r => cases r with
            | inl _ => simp [tutteRel] at hrel
            | inr xk =>
              rcases xk with ⟨x', k⟩; simp only [tutteRel] at hrel
              rcases hrel with ⟨rfl, hne⟩; right; congr 3; fin_cases j <;> fin_cases k <;> first | rfl | exact (hne rfl).elim
    · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      have heR := (Finset.mem_filter.mp he).2
      refine ⟨Sum.inr (Sum.inl (e, false)), fun z hz => ?_⟩
      rcases hz with ⟨_, hrel | hrel⟩
      · cases z <;> simp [tutteRel] at hrel
      · cases z with
        | inl vi =>
          rcases vi with ⟨x' | y', i⟩ <;> simp [tutteRel] at hrel
          left; rw [← hrel, heR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        | inr r => cases r with
          | inl eb =>
            rcases eb with ⟨e', b⟩; cases b <;> simp [tutteRel] at hrel
            right; rw [hrel]
          | inr _ => simp [tutteRel] at hrel
  -- Every internal vertex u ∈ I v has all its neighbors inside P v.
  have hint_nbrs : ∀ (v : X ⊕ Y), ∀ u ∈ I v, ∀ z : TutteVert X Y E,
      (tutteGraph G).Adj u z → z ∈ P v := by
    intro v u hu z hz
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases hz with ⟨_, hrel | hrel⟩
    · rcases v with x | y
      · cases z with
        | inl _ => simp [tutteRel] at hrel
        | inr r => cases r with
          | inl eb =>
            rcases eb with ⟨e, b⟩; cases b <;> simp [tutteRel] at hrel
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩)
          | inr xj =>
            rcases xj with ⟨x', j⟩; simp only [tutteRel] at hrel; subst hrel
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · cases z with
        | inl _ => simp [tutteRel] at hrel
        | inr r => cases r with
          | inl eb =>
            rcases eb with ⟨e, b⟩; cases b <;> simp [tutteRel] at hrel
            exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩
          | inr _ => simp [tutteRel] at hrel
    · cases z <;> simp [tutteRel] at hrel
  -- If all internals are deleted, a deleted port could touch only one
  -- surviving component, contradicting minimality.
  have hstate_T : ∀ v : X ⊕ Y, I v ⊆ W → Disjoint (P v) W := by
    intro v hIW
    rw [Finset.disjoint_left]; intro p hpP hpW
    obtain ⟨ext, hext⟩ := hport_ext v p hpP
    have hgt2 := hmin_erase p hpW
    -- Every component touching p must contain ext! So at most 1 component touches p.
    have hle1 : ((sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj p z)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro C₁ h1 C₂ h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨z₁, hz₁, hadj₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨z₂, hz₂, hadj₂⟩
      have hz₁notW : z₁ ∉ W := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, hEq⟩
        rw [← hEq] at hz₁; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₁).1).2
      have hz₂notW : z₂ ∉ W := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, hEq⟩
        rw [← hEq] at hz₂; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₂).1).2
      have h1e : z₁ = ext := (hext z₁ hadj₁).resolve_left (fun h => hz₁notW (hIW h))
      have h2e : z₂ = ext := (hext z₂ hadj₂).resolve_left (fun h => hz₂notW (hIW h))
      by_contra hne
      exact Finset.disjoint_left.mp
        (sgComps_pairwiseDisjoint (tutteGraph G) W (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
        (h1e ▸ hz₁) (h2e ▸ hz₂)
    omega
  -- (2) If ¬ (I v ⊆ W), then EITHER P v ⊆ W (and Disjoint (I v) W) OR Disjoint (I v ∪ P v) W.
  have hstate_SR : ∀ v : X ⊕ Y, ¬ (I v ⊆ W) →
      (P v ⊆ W ∧ Disjoint (I v) W) ∨ (Disjoint (I v) W ∧ Disjoint (P v) W) := by
    intro v hnotIW
    obtain ⟨u₀, hu₀I, hu₀notW⟩ := Finset.not_subset.mp hnotIW
    by_cases hPW : P v ⊆ W
    · left
      refine ⟨hPW, Finset.disjoint_left.mpr (fun u huI huW => ?_)⟩
      have hgt2 := hmin_erase u huW
      -- Every neighbor of u lies in P v ⊆ W, so 0 components touch u.
      have h0 : ((sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj u z)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro C hC ⟨z, hzC, hadj⟩
        rcases Finset.mem_image.mp hC with ⟨_, _, rfl⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzC).1).2 (hPW (hint_nbrs v u huI z hadj))
      omega
    · right
      obtain ⟨p₀, hp₀P, hp₀notW⟩ := Finset.not_subset.mp hPW
      -- All of (I v \ W) and (P v \ W) lie in the same component C₀ of tutteGraph G - W.
      let R := Finset.univ \ W
      have hu₀R : u₀ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀notW⟩
      have hp₀R : p₀ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₀notW⟩
      have hreach_I : ∀ u ∈ I v, u ∉ W → sgReach (tutteGraph G) R u₀ u := fun u huI hunW =>
        Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨hu₀R, hp₀R, hIP_adj v u₀ hu₀I p₀ hp₀P⟩)
          ⟨hp₀R, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hunW⟩,
            (hIP_adj v u huI p₀ hp₀P).symm⟩
      have hreach_P : ∀ p ∈ P v, p ∉ W → sgReach (tutteGraph G) R u₀ p := fun p hpP hpnW =>
        Relation.ReflTransGen.single ⟨hu₀R, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpnW⟩,
          hIP_adj v u₀ hu₀I p hpP⟩
      let C₀ := R.filter (fun z => sgReach (tutteGraph G) R u₀ z)
      have hC₀_comp : C₀ ∈ sgComps (tutteGraph G) W := Finset.mem_image.mpr ⟨u₀, hu₀R, rfl⟩
      constructor
      · -- No u ∈ I v can lie in W (all its non-W neighbors are in P v \ W ⊆ C₀ -> ≤ 1 touched comp.)
        rw [Finset.disjoint_left]; intro u huI huW
        have hgt2 := hmin_erase u huW
        have hle1 : ((sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj u z)).card ≤ 1 := by
          have hsub : (sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj u z) ⊆ {C₀} := by
            intro C hC
            rcases Finset.mem_filter.mp hC with ⟨hCcomp, z, hzC, hadj⟩
            have hzR : z ∈ R := by
              rcases Finset.mem_image.mp hCcomp with ⟨_, _, rfl⟩; exact (Finset.mem_filter.mp hzC).1
            have hzP : z ∈ P v := hint_nbrs v u huI z hadj
            have hzC₀ : z ∈ C₀ := Finset.mem_filter.mpr ⟨hzR, hreach_P z hzP (Finset.mem_sdiff.mp hzR).2⟩
            rw [Finset.mem_singleton]
            by_contra hne
            exact Finset.disjoint_left.mp (sgComps_pairwiseDisjoint (tutteGraph G) W hCcomp hC₀_comp hne) hzC hzC₀
          exact le_trans (Finset.card_le_card hsub) (by simp)
        omega
      · -- No p ∈ P v can lie in W (its non-W neighbors are in (I v \ W ⊆ C₀) plus at most 1 ext -> ≤ 2 comps.)
        rw [Finset.disjoint_left]; intro p hpP hpW
        have hgt2 := hmin_erase p hpW
        obtain ⟨ext, hext⟩ := hport_ext v p hpP
        have hle2 : ((sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj p z)).card ≤ 2 := by
          let Cext := R.filter (fun z => sgReach (tutteGraph G) R ext z)
          have hsub : (sgComps (tutteGraph G) W).filter (fun C => ∃ z ∈ C, (tutteGraph G).Adj p z) ⊆ {C₀, Cext} := by
            intro C hC
            rcases Finset.mem_filter.mp hC with ⟨hCcomp, z, hzC, hadj⟩
            have hzR : z ∈ R := by
              rcases Finset.mem_image.mp hCcomp with ⟨_, _, rfl⟩; exact (Finset.mem_filter.mp hzC).1
            rcases hext z hadj with hzI | rfl
            · have hzC₀ : z ∈ C₀ := Finset.mem_filter.mpr ⟨hzR, hreach_I z hzI (Finset.mem_sdiff.mp hzR).2⟩
              refine Finset.mem_insert.mpr (Or.inl ?_)
              by_contra hne
              exact Finset.disjoint_left.mp (sgComps_pairwiseDisjoint (tutteGraph G) W hCcomp hC₀_comp hne) hzC hzC₀
            · have hCext_comp : Cext ∈ sgComps (tutteGraph G) W := Finset.mem_image.mpr ⟨z, hzR, rfl⟩
              have hzCext : z ∈ Cext := Finset.mem_filter.mpr ⟨hzR, sgReach_refl _ _ z⟩
              refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
              by_contra hne
              exact Finset.disjoint_left.mp (sgComps_pairwiseDisjoint (tutteGraph G) W hCcomp hCext_comp hne) hzC hzCext
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        omega
  -- S and T are disjoint. The remaining vertices retain their entire block.
  let S : Finset (X ⊕ Y) := Finset.univ.filter (fun v => P v ⊆ W)
  let T : Finset (X ⊕ Y) := Finset.univ.filter (fun v => I v ⊆ W)
  have hI_card : ∀ v : X ⊕ Y, (I v).card = 3 := fun v => by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)]
    simp
  have hP_card : ∀ v : X ⊕ Y, (P v).card = 5 := by
    rintro (x | y)
    · dsimp only [P]
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]
        have hx3 : (Finset.univ.filter (fun e : E => G.left e = x)).card = 3 := hG.2.2.1 x
        simp [hx3]
      · rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        simp at h2
    · dsimp only [P]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)]
      exact hG.2.2.2 y
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro v hvS hvT
    have hPW := (Finset.mem_filter.mp hvS).2
    have hIW := (Finset.mem_filter.mp hvT).2
    have hd := hstate_T v hIW
    have hpne : (P v).Nonempty := Finset.card_pos.mp (by rw [hP_card v]; omega)
    obtain ⟨p, hp⟩ := hpne
    exact Finset.disjoint_left.mp hd hp (hPW hp)
  -- Helper: every TutteVert belongs to a unique block I v or P v
  have hW_eq : W = S.biUnion P ∪ T.biUnion I := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huW
      rcases u with ⟨v, i⟩ | ⟨⟨e, b⟩ | ⟨x, j⟩⟩
      · have huI : Sum.inl (v, i) ∈ I v := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        right; refine ⟨v, ?_, huI⟩
        by_contra hnot
        rcases hstate_SR v hnot with ⟨_, hd⟩ | ⟨hd, _⟩ <;> exact Finset.disjoint_left.mp hd huI huW
      · cases b
        · have huP : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          left; refine ⟨Sum.inl (G.left e), ?_, huP⟩
          by_cases hI : I (Sum.inl (G.left e)) ⊆ W
          · exact False.elim (Finset.disjoint_left.mp (hstate_T _ hI) huP huW)
          · rcases hstate_SR _ hI with ⟨hPW, _⟩ | ⟨_, hd⟩
            · exact hPW
            · exact False.elim (Finset.disjoint_left.mp hd huP huW)
        · have huP : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          left; refine ⟨Sum.inr (G.right e), ?_, huP⟩
          by_cases hI : I (Sum.inr (G.right e)) ⊆ W
          · exact False.elim (Finset.disjoint_left.mp (hstate_T _ hI) huP huW)
          · rcases hstate_SR _ hI with ⟨hPW, _⟩ | ⟨_, hd⟩
            · exact hPW
            · exact False.elim (Finset.disjoint_left.mp hd huP huW)
      · have huP : Sum.inr (Sum.inr (x, j)) ∈ P (Sum.inl x) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        left; refine ⟨Sum.inl x, ?_, huP⟩
        by_cases hI : I (Sum.inl x) ⊆ W
        · exact False.elim (Finset.disjoint_left.mp (hstate_T _ hI) huP huW)
        · rcases hstate_SR _ hI with ⟨hPW, _⟩ | ⟨_, hd⟩
          · exact hPW
          · exact False.elim (Finset.disjoint_left.mp hd huP huW)
    · rintro (⟨v, hPW, huP⟩ | ⟨v, hIW, huI⟩)
      · exact hPW huP
      · exact hIW huI
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (X ⊕ Y))) P := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
    rcases v₁ with x₁ | y₁ <;> rcases v₂ with x₂ | y₂ <;> dsimp only [P] at h1 h2
    · rcases Finset.mem_union.mp h1 with h1E | h1L <;> rcases Finset.mem_union.mp h2 with h2E | h2L
      · rcases Finset.mem_image.mp h1E with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp h2E with ⟨e₂, he₂, hEq⟩
        have heq : e₂ = e₁ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
        subst heq
        exact hne (congrArg Sum.inl ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2))
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1E
        simp at h2L
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1L
        simp at h2E
      · rcases Finset.mem_image.mp h1L with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2L with ⟨j₂, _, hEq⟩
        exact hne (congrArg Sum.inl (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).1.symm)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp at h1
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      simp at h2
    · rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, hEq⟩
      have heq : e₂ = e₁ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
      subst heq
      exact hne (congrArg Sum.inr ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2))
  have hI_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (X ⊕ Y))) I := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i₂, _, hEq⟩
    exact hne (Prod.mk.inj (Sum.inl.inj hEq)).1.symm
  have hW_card : W.card = 5 * S.card + 3 * T.card := by
    rw [hW_eq, Finset.card_union_of_disjoint]
    · rw [Finset.card_biUnion (hP_disj.subset (Finset.subset_univ _)),
          Finset.card_biUnion (hI_disj.subset (Finset.subset_univ _))]
      simp only [hP_card, hI_card, Finset.sum_const, smul_eq_mul]; omega
    · rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨v₁, _, huP⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨v₂, _, huI⟩
      rcases Finset.mem_image.mp huI with ⟨i, _, rfl⟩
      rcases v₁ with x₁ | y₁ <;> dsimp only [P] at huP <;> simp at huP
  -- Now bound (oddComps (tutteGraph G) W).card ≤ 3 * S.card + G.cutEdges S T + G.qOdd S T.
  -- Every odd component D ∈ oddComps (tutteGraph G) W falls into one of 3 disjoint families:
  -- (A) D = {Sum.inl (v, i)} for v ∈ S, i : Fin 3 (at most 3 * S.card);
  -- (B) D = {p} for a port p ∈ P v (v ∈ T) whose edge e lies between S and T (at most G.cutEdges S T);
  -- (C) D contains some vertex of I v ∪ P v for v ∈ R_G := univ \ (S ∪ T), in which case
  --     D = (⋃_{v ∈ C} (I v ∪ P v)) ∪ {T-ports of edges between C and T} for a unique component
  --     C ∈ G.remComponents S T with Odd (G.cutEdges C T) (at most G.qOdd S T).
  let R_G := Finset.univ \ (S ∪ T)
  let F_RG := Finset.univ.filter (fun e : E => Sum.inl (G.left e) ∈ R_G ∧ Sum.inr (G.right e) ∈ R_G)
  -- Paired ports with both endpoints in T form even components.
  -- Only isolated vertices and lifts of residual components contribute.
  let FamA : Finset (Finset (TutteVert X Y E)) :=
    (S ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => ({Sum.inl (p.1, p.2)} : Finset (TutteVert X Y E)))
  let Est : Finset E := Finset.univ.filter (fun e : E =>
    (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ T) ∨
    (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ S))
  let FamB : Finset (Finset (TutteVert X Y E)) :=
    Est.image (fun e =>
      if Sum.inl (G.left e) ∈ T then ({Sum.inr (Sum.inl (e, false))} : Finset (TutteVert X Y E))
      else ({Sum.inr (Sum.inl (e, true))} : Finset (TutteVert X Y E)))
  let liftedComp : Finset (X ⊕ Y) → Finset (TutteVert X Y E) := fun C =>
    C.biUnion (fun v => I v ∪ P v) ∪
    (Finset.univ.filter (fun e : E => Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ C)).image
      (fun e => Sum.inr (Sum.inl (e, false))) ∪
    (Finset.univ.filter (fun e : E => Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ T)).image
      (fun e => Sum.inr (Sum.inl (e, true)))
  let FamC : Finset (Finset (TutteVert X Y E)) :=
    ((G.remComponents S T).filter (fun C => Odd (G.cutEdges C T))).image liftedComp
  -- Prove oddComps (tutteGraph G) W ⊆ FamA ∪ FamB ∪ FamC.
  have hodd_sub : oddComps (tutteGraph G) W ⊆ FamA ∪ FamB ∪ FamC := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDcomp, hDodd⟩
    rcases Finset.mem_image.mp hDcomp with ⟨u₀, hu₀R, hDeq⟩
    have hu₀notW : u₀ ∉ W := (Finset.mem_sdiff.mp hu₀R).2
    -- Helper: characterization of D when u₀ has all neighbors in W (isolated singleton.)
    have hiso : (∀ z, (tutteGraph G).Adj u₀ z → z ∈ W) → D = {u₀} := by
      intro hall
      rw [← hDeq]; ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hreach⟩
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
          exact False.elim ((Finset.mem_sdiff.mp hstep.2.1).2 (hall _ hstep.2.2))
      · rintro rfl; exact ⟨hu₀R, sgReach_refl _ _ _⟩
    -- Helper: if u₀ and u₁ are adjacent outside W and every neighbor of u₀, u₁ outside W is in {u₀, u₁},
    -- then D = {u₀, u₁} (size 2, EVEN, contradicting hDodd.)
    have hpair_even : ∀ u₁ : TutteVert X Y E, u₁ ≠ u₀ → u₁ ∉ W → (tutteGraph G).Adj u₀ u₁ →
        (∀ z, (tutteGraph G).Adj u₀ z → z ∈ W ∨ z = u₁) →
        (∀ z, (tutteGraph G).Adj u₁ z → z ∈ W ∨ z = u₀) → False := by
      intro u₁ hne hu₁notW hadj01 h0 h1
      have hDeq2 : D = {u₀, u₁} := by
        rw [← hDeq]; ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hreach⟩
          have hstay : ∀ {w}, sgReach (tutteGraph G) (Finset.univ \ W) u₀ w → w = u₀ ∨ w = u₁ := by
            intro w hw; induction hw with
            | refl => exact Or.inl rfl
            | tail _ hstep ih =>
              have hbnotW := (Finset.mem_sdiff.mp hstep.2.1).2
              rcases ih with rfl | rfl
              · exact Or.inr ((h0 _ hstep.2.2).resolve_left hbnotW)
              · exact Or.inl ((h1 _ hstep.2.2).resolve_left hbnotW)
          exact hstay hreach
        · rintro (rfl | rfl)
          · exact ⟨hu₀R, sgReach_refl _ _ _⟩
          · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁notW⟩,
              Relation.ReflTransGen.single ⟨hu₀R, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁notW⟩, hadj01⟩⟩
      rw [hDeq2, Finset.card_pair hne.symm] at hDodd
      rcases hDodd with ⟨m, hm⟩; omega
    -- Helper: if D contains ANY vertex of I v ∪ P v for some v ∈ R_G, then D ∈ FamC.
    have hRG_case : ∀ v₀ ∈ R_G, ∀ u ∈ I v₀ ∪ P v₀, u ∈ D → D ∈ FamC := by
      intro v₀ hv₀R u huIP huD
      let C := R_G.filter (fun v => G.toMultigraph.ReachableIn F_RG v₀ v)
      have hC_mem : C ∈ G.remComponents S T := Finset.mem_image.mpr ⟨v₀, hv₀R, rfl⟩
      have hD_eq_lifted : D = liftedComp C := by
        -- Show every vertex in liftedComp C is in Finset.univ \ W and reachable from u in tutteGraph G - W,
        -- and no edge leaves liftedComp C outside W.
        have hlifted_notW : ∀ z ∈ liftedComp C, z ∉ W := by
          intro z hz hzW
          rcases Finset.mem_union.mp hz with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · rcases Finset.mem_biUnion.mp h1a with ⟨v, hvC, hvz⟩
              have hvR : v ∈ R_G := (Finset.mem_filter.mp hvC).1
              have hvnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ h)
              have hvnotT : v ∉ T := fun h => (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ h)
              rcases hstate_SR v (fun h => hvnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) with ⟨hPW, _⟩ | ⟨hdI, hdP⟩
              · exact hvnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPW⟩)
              · rcases Finset.mem_union.mp hvz with hzI | hzP
                · exact Finset.disjoint_left.mp hdI hzI hzW
                · exact Finset.disjoint_left.mp hdP hzP hzW
            · rcases Finset.mem_image.mp h1b with ⟨e, he, rfl⟩
              have hxT : Sum.inl (G.left e) ∈ T := (Finset.mem_filter.mp he).2.1
              have hpP : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              exact Finset.disjoint_left.mp (hstate_T _ (Finset.mem_filter.mp hxT).2) hpP hzW
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
            have hyT : Sum.inr (G.right e) ∈ T := (Finset.mem_filter.mp he).2.2
            have hpP : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
              Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            exact Finset.disjoint_left.mp (hstate_T _ (Finset.mem_filter.mp hyT).2) hpP hzW
        have hblock_conn : ∀ v ∈ C, ∀ a ∈ I v ∪ P v, ∀ b ∈ I v ∪ P v,
            sgReach (tutteGraph G) (Finset.univ \ W) a b := by
          intro v hvC a ha b hb
          have hvR : v ∈ R_G := (Finset.mem_filter.mp hvC).1
          have hmemL : ∀ z ∈ I v ∪ P v, z ∈ Finset.univ \ W := fun z hz =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              hlifted_notW z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hvC, hz⟩)))⟩
          let i₀ : TutteVert X Y E := Sum.inl (v, 0)
          have hi₀I : i₀ ∈ I v := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          obtain ⟨p₀, hp₀P⟩ : (P v).Nonempty := Finset.card_pos.mp (by rw [hP_card v]; omega)
          have hto_i₀ : ∀ z ∈ I v ∪ P v, sgReach (tutteGraph G) (Finset.univ \ W) z i₀ := by
            intro z hz
            rcases Finset.mem_union.mp hz with hzI | hzP
            · exact Relation.ReflTransGen.tail
                (Relation.ReflTransGen.single ⟨hmemL z hz, hmemL p₀ (Finset.mem_union_right _ hp₀P), hIP_adj v z hzI p₀ hp₀P⟩)
                ⟨hmemL p₀ (Finset.mem_union_right _ hp₀P), hmemL i₀ (Finset.mem_union_left _ hi₀I),
                  (hIP_adj v i₀ hi₀I p₀ hp₀P).symm⟩
            · exact Relation.ReflTransGen.single ⟨hmemL z hz, hmemL i₀ (Finset.mem_union_left _ hi₀I),
                (hIP_adj v i₀ hi₀I z hzP).symm⟩
          exact sgReach_trans _ _ (hto_i₀ a ha) (sgReach_symm _ _ (hto_i₀ b hb))
        have hC_reach_all : ∀ v ∈ C, sgReach (tutteGraph G) (Finset.univ \ W) (Sum.inl (v₀, 0)) (Sum.inl (v, 0)) := by
          intro v hvC
          have hr := (Finset.mem_filter.mp hvC).2
          induction hr with
          | refl => exact sgReach_refl _ _ _
          | tail hprev hstep ih =>
            rename_i a b
            have haC : a ∈ C := by
              rcases hstep with ⟨e, he, hor⟩
              have haR : a ∈ R_G := by
                rcases (Finset.mem_filter.mp he).2 with ⟨hL, hR⟩
                rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hL
                · exact hR
              exact Finset.mem_filter.mpr ⟨haR, hprev⟩
            have hbC : b ∈ C := by
              rcases hstep with ⟨e, he, hor⟩
              have hbR : b ∈ R_G := by
                rcases (Finset.mem_filter.mp he).2 with ⟨hL, hR⟩
                rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hR
                · exact hL
              exact Finset.mem_filter.mpr ⟨hbR, Relation.ReflTransGen.tail hprev ⟨e, he, hor⟩⟩
            rcases hstep with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              have hmemL : Sum.inr (Sum.inl (e, false)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨_, haC, Finset.mem_union_right _ hpL⟩)))⟩
              have hmemR : Sum.inr (Sum.inl (e, true)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨_, hbC, Finset.mem_union_right _ hpR⟩)))⟩
              exact sgReach_trans _ _ (sgReach_trans _ _ (ih haC)
                (hblock_conn _ haC _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                  _ (Finset.mem_union_right _ hpL)))
                (Relation.ReflTransGen.head ⟨hmemL, hmemR, ⟨(fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inl rfl⟩⟩
                  (hblock_conn _ hbC _ (Finset.mem_union_right _ hpR)
                    _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
            · have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              have hmemL : Sum.inr (Sum.inl (e, false)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨_, hbC, Finset.mem_union_right _ hpL⟩)))⟩
              have hmemR : Sum.inr (Sum.inl (e, true)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨_, haC, Finset.mem_union_right _ hpR⟩)))⟩
              exact sgReach_trans _ _ (sgReach_trans _ _ (ih haC)
                (hblock_conn _ haC _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                  _ (Finset.mem_union_right _ hpR)))
                (Relation.ReflTransGen.head ⟨hmemR, hmemL, ⟨(fun h => (Ne.symm Bool.false_ne_true) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inr rfl⟩⟩
                  (hblock_conn _ hbC _ (Finset.mem_union_right _ hpL)
                    _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
        -- Now prove `D = liftedComp C` by extensionality.
        have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨hv₀R, Relation.ReflTransGen.refl⟩
        have hDeq_u : D = (Finset.univ \ W).filter (fun z => sgReach (tutteGraph G) (Finset.univ \ W) (Sum.inl (v₀, 0)) z) := by
          rw [← hDeq] at huD ⊢
          have hu_reach := (Finset.mem_filter.mp huD).2
          have hu_to_v0 := hblock_conn v₀ hv₀C u huIP (Sum.inl (v₀, 0))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          exact sgComp_eq_of_mem (sgReach_trans _ _ hu_reach hu_to_v0)
        rw [hDeq_u]
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzR, hreach⟩
          -- Induct along hreach: liftedComp C is closed under non-W edges of tutteGraph G.
          have hclosed : ∀ {a b}, a ∈ liftedComp C → b ∉ W → (tutteGraph G).Adj a b → b ∈ liftedComp C := by
            intro a b ha hbnotW hadj
            have hC_sub_RG : C ⊆ R_G := Finset.filter_subset _ _
            have hnotS_of_notW_P : ∀ v : X ⊕ Y, ∀ p ∈ P v, p ∉ W → v ∉ S := fun v p hp hpnW hvS =>
              hpnW ((Finset.mem_filter.mp hvS).2 hp)
            have hnotT_of_notW_I : ∀ v : X ⊕ Y, ∀ u ∈ I v, u ∉ W → v ∉ T := fun v u hu hunW hvT =>
              hunW ((Finset.mem_filter.mp hvT).2 hu)
            have hmemC_step : ∀ {v₁ v₂ : X ⊕ Y} (e : E), v₁ ∈ C → v₂ ∈ R_G →
                ((G.toMultigraph.end1 e = v₁ ∧ G.toMultigraph.end2 e = v₂) ∨
                 (G.toMultigraph.end1 e = v₂ ∧ G.toMultigraph.end2 e = v₁)) → v₂ ∈ C := by
              intro v₁ v₂ e hv₁C hv₂R hor
              refine Finset.mem_filter.mpr ⟨hv₂R, Relation.ReflTransGen.tail (Finset.mem_filter.mp hv₁C).2 ?_⟩
              have hv₁R := hC_sub_RG hv₁C
              have heF : e ∈ F_RG := by
                change (Sum.inl (G.left e) = v₁ ∧ Sum.inr (G.right e) = v₂) ∨
                  (Sum.inl (G.left e) = v₂ ∧ Sum.inr (G.right e) = v₁) at hor
                rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm ▸ hv₁R, h2.symm ▸ hv₂R⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm ▸ hv₂R, h2.symm ▸ hv₁R⟩
              exact ⟨e, heF, hor⟩
            rcases Finset.mem_union.mp ha with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · rcases Finset.mem_biUnion.mp h1a with ⟨v, hvC, hav⟩
                rcases Finset.mem_union.mp hav with haI | haP
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨v, hvC, Finset.mem_union_right _ (hint_nbrs v a haI b hadj)⟩))
                · -- a ∈ P v with v ∈ C; inspect b directly via tutteRel
                  rcases v with x | y
                  · rcases Finset.mem_union.mp haP with hE | hL
                    · rcases Finset.mem_image.mp hE with ⟨e, he, rfl⟩
                      have heL := (Finset.mem_filter.mp he).2
                      rcases hadj with ⟨_, hrel | hrel⟩
                      · cases b with
                        | inl _ => simp [tutteRel] at hrel
                        | inr r => cases r with
                          | inl eb =>
                            rcases eb with ⟨e', fl⟩; cases fl <;> simp only [tutteRel] at hrel
                            · subst e'
                              -- b = (e, true) ∉ W, so Sum.inr (G.right e) ∉ S
                              have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
                                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                              have hynS : Sum.inr (G.right e) ∉ S := hnotS_of_notW_P _ _ hpR hbnotW
                              by_cases hyT : Sum.inr (G.right e) ∈ T
                              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,
                                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, heL.symm ▸ hvC, hyT⟩, rfl⟩)
                              · have hyR : Sum.inr (G.right e) ∈ R_G :=
                                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hynS, hyT]⟩
                                have hyC : Sum.inr (G.right e) ∈ C :=
                                  hmemC_step e hvC hyR (Or.inl ⟨congrArg Sum.inl heL, rfl⟩)
                                exact Finset.mem_union_left _ (Finset.mem_union_left _
                                  (Finset.mem_biUnion.mpr ⟨_, hyC, Finset.mem_union_right _ hpR⟩))
                          | inr _ => simp [tutteRel] at hrel
                      · cases b with
                        | inl vi =>
                          rcases vi with ⟨x' | y', i⟩ <;> simp only [tutteRel] at hrel
                          · rw [← hrel, heL]
                            exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_biUnion.mpr ⟨Sum.inl x, hvC,
                                Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))
                        | inr _ => simp [tutteRel] at hrel
                    · rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
                      rcases hadj with ⟨_, hrel | hrel⟩
                      · cases b with
                        | inl _ => simp [tutteRel] at hrel
                        | inr r => cases r with
                          | inl _ => simp [tutteRel] at hrel
                          | inr xk =>
                            rcases xk with ⟨x', k⟩; simp only [tutteRel] at hrel; obtain ⟨hx, _⟩ := hrel; subst x'
                            exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_biUnion.mpr ⟨Sum.inl x, hvC, Finset.mem_union_right _
                                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩))
                      · cases b with
                        | inl vi =>
                          rcases vi with ⟨x' | y', i⟩ <;> simp only [tutteRel] at hrel
                          · subst x'
                            exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_biUnion.mpr ⟨Sum.inl x, hvC,
                                Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))
                        | inr r => cases r with
                          | inl _ => simp [tutteRel] at hrel
                          | inr xk =>
                            rcases xk with ⟨x', k⟩; simp only [tutteRel] at hrel; obtain ⟨hx, _⟩ := hrel; subst x'
                            exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_biUnion.mpr ⟨Sum.inl x, hvC, Finset.mem_union_right _
                                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩))
                  · rcases Finset.mem_image.mp haP with ⟨e, he, rfl⟩
                    have heR := (Finset.mem_filter.mp he).2
                    rcases hadj with ⟨_, hrel | hrel⟩
                    · cases b <;> simp [tutteRel] at hrel
                    · cases b with
                      | inl vi =>
                        rcases vi with ⟨x' | y', i⟩ <;> simp only [tutteRel] at hrel
                        · rw [← hrel, heR]
                          exact Finset.mem_union_left _ (Finset.mem_union_left _
                            (Finset.mem_biUnion.mpr ⟨Sum.inr y, hvC,
                              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))
                      | inr r => cases r with
                        | inl eb =>
                          rcases eb with ⟨e', fl⟩; cases fl <;> simp only [tutteRel] at hrel
                          · subst e'
                            have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
                              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
                            have hxnS : Sum.inl (G.left e) ∉ S := hnotS_of_notW_P _ _ hpL hbnotW
                            by_cases hxT : Sum.inl (G.left e) ∈ T
                            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT, heR.symm ▸ hvC⟩, rfl⟩))
                            · have hxR : Sum.inl (G.left e) ∈ R_G :=
                                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxnS, hxT]⟩
                              have hxC : Sum.inl (G.left e) ∈ C :=
                                hmemC_step e hvC hxR (Or.inr ⟨rfl, congrArg Sum.inr heR⟩)
                              exact Finset.mem_union_left _ (Finset.mem_union_left _
                                (Finset.mem_biUnion.mpr ⟨_, hxC, Finset.mem_union_right _ hpL⟩))
                        | inr _ => simp [tutteRel] at hrel
              · -- a = (e, false) with left e ∈ T and right e ∈ C: only non-W neighbor is (e, true) ∈ P (right e).
                rcases Finset.mem_image.mp h1b with ⟨e, he, rfl⟩
                rcases (Finset.mem_filter.mp he).2 with ⟨hxT, hyC⟩
                rcases hadj with ⟨_, hrel | hrel⟩
                · cases b with
                  | inl _ => simp [tutteRel] at hrel
                  | inr r => cases r with
                    | inl eb =>
                      rcases eb with ⟨e', fl⟩; cases fl <;> simp only [tutteRel] at hrel
                      · subst e'
                        have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
                          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                        exact Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_biUnion.mpr ⟨_, hyC, Finset.mem_union_right _ hpR⟩))
                    | inr _ => simp [tutteRel] at hrel
                · cases b with
                  | inl vi =>
                    rcases vi with ⟨x' | y', i⟩ <;> simp only [tutteRel] at hrel
                    · exfalso; rw [← hrel] at hbnotW
                      exact hbnotW ((Finset.mem_filter.mp hxT).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                  | inr _ => simp [tutteRel] at hrel
            · -- a = (e, true) with left e ∈ C and right e ∈ T: only non-W neighbor is (e, false) ∈ P (left e).
              rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
              rcases (Finset.mem_filter.mp he).2 with ⟨hxC, hyT⟩
              rcases hadj with ⟨_, hrel | hrel⟩
              · cases b <;> simp [tutteRel] at hrel
              · cases b with
                | inl vi =>
                  rcases vi with ⟨x' | y', i⟩ <;> simp only [tutteRel] at hrel
                  · exfalso; rw [← hrel] at hbnotW
                    exact hbnotW ((Finset.mem_filter.mp hyT).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                | inr r => cases r with
                  | inl eb =>
                    rcases eb with ⟨e', fl⟩; cases fl <;> simp only [tutteRel] at hrel
                    · subst e'
                      have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
                        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
                      exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_biUnion.mpr ⟨_, hxC, Finset.mem_union_right _ hpL⟩))
                  | inr _ => simp [tutteRel] at hrel
          have hstart : Sum.inl (v₀, 0) ∈ liftedComp C :=
            Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨v₀, hv₀C, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))
          induction hreach with
          | refl => exact hstart
          | tail _ hstep ih => exact hclosed (ih hstep.1) (Finset.mem_sdiff.mp hstep.2.1).2 hstep.2.2
        · intro hz
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW z hz⟩, ?_⟩
          rcases Finset.mem_union.mp hz with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · rcases Finset.mem_biUnion.mp h1a with ⟨v, hvC, hzv⟩
              exact sgReach_trans _ _ (hC_reach_all v hvC)
                (hblock_conn v hvC (Sum.inl (v, 0)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) z hzv)
            · rcases Finset.mem_image.mp h1b with ⟨e, he, rfl⟩
              have hyC : Sum.inr (G.right e) ∈ C := (Finset.mem_filter.mp he).2.2
              have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
                Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              have hmemR : Sum.inr (Sum.inl (e, true)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨_, hyC, Finset.mem_union_right _ hpR⟩)))⟩
              have hmemL : Sum.inr (Sum.inl (e, false)) ∈ Finset.univ \ W :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ hz⟩
              exact Relation.ReflTransGen.tail
                (sgReach_trans _ _ (hC_reach_all _ hyC)
                  (hblock_conn _ hyC _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                    _ (Finset.mem_union_right _ hpR)))
                ⟨hmemR, hmemL, ⟨(fun h => (Ne.symm Bool.false_ne_true) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inr rfl⟩⟩
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
            have hxC : Sum.inl (G.left e) ∈ C := (Finset.mem_filter.mp he).2.1
            have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            have hmemL : Sum.inr (Sum.inl (e, false)) ∈ Finset.univ \ W :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨_, hxC, Finset.mem_union_right _ hpL⟩)))⟩
            have hmemR : Sum.inr (Sum.inl (e, true)) ∈ Finset.univ \ W :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlifted_notW _ hz⟩
            exact Relation.ReflTransGen.tail
              (sgReach_trans _ _ (hC_reach_all _ hxC)
                (hblock_conn _ hxC _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                  _ (Finset.mem_union_right _ hpL)))
              ⟨hmemL, hmemR, ⟨(fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inl rfl⟩⟩
      -- Show Odd (G.cutEdges C T) from Odd D.card and D = liftedComp C.
      have hcard_lifted : (liftedComp C).card = 8 * C.card + G.cutEdges C T := by
        let B0 := C.biUnion (fun v => I v ∪ P v)
        let B1 := (Finset.univ.filter (fun e : E => Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ C)).image
          (fun e => (Sum.inr (Sum.inl (e, false)) : TutteVert X Y E))
        let B2 := (Finset.univ.filter (fun e : E => Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ T)).image
          (fun e => (Sum.inr (Sum.inl (e, true)) : TutteVert X Y E))
        have hC_sub_RG : C ⊆ R_G := Finset.filter_subset _ _
        have hCT_disj : Disjoint C T := by
          rw [Finset.disjoint_left]; intro v hvC hvT
          exact (Finset.mem_sdiff.mp (hC_sub_RG hvC)).2 (Finset.mem_union_right _ hvT)
        have hB0_card : B0.card = 8 * C.card := by
          rw [Finset.card_biUnion]
          · have h8 : ∀ v ∈ C, (I v ∪ P v).card = 8 := fun v _ => by
              rw [Finset.card_union_of_disjoint]
              · rw [hI_card v, hP_card v]
              · rw [Finset.disjoint_left]; intro z h1 h2
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases v with x | y <;> dsimp only [P] at h2 <;> simp at h2
            rw [Finset.sum_congr rfl h8]; simp [mul_comm]
          · intro v₁ _ v₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro z h1 h2
            rcases Finset.mem_union.mp h1 with h1I | h1P <;>
            rcases Finset.mem_union.mp h2 with h2I | h2P
            · exact Finset.disjoint_left.mp (hI_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne) h1I h2I
            · rcases Finset.mem_image.mp h1I with ⟨_, _, rfl⟩
              rcases v₂ with x | y <;> dsimp only [P] at h2P <;> simp at h2P
            · rcases Finset.mem_image.mp h2I with ⟨_, _, rfl⟩
              rcases v₁ with x | y <;> dsimp only [P] at h1P <;> simp at h1P
            · exact Finset.disjoint_left.mp (hP_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne) h1P h2P
        have hdisj01 : Disjoint B0 B1 := by
          rw [Finset.disjoint_left]; intro z h0 h1
          rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
          have hxT := (Finset.mem_filter.mp he).2.1
          rcases Finset.mem_biUnion.mp h0 with ⟨v, hvC, hvz⟩
          rcases Finset.mem_union.mp hvz with hI | hP
          · simp [I] at hI
          · rcases v with x | y <;> dsimp only [P] at hP
            · rcases Finset.mem_union.mp hP with hE | hL
              · rcases Finset.mem_image.mp hE with ⟨e', he', hEq⟩
                have heq : e' = e := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
                subst heq
                exact Finset.disjoint_left.mp hCT_disj ((Finset.mem_filter.mp he').2 ▸ hvC) hxT
              · simp at hL
            · simp at hP
        have hdisj02 : Disjoint B0 B2 := by
          rw [Finset.disjoint_left]; intro z h0 h2
          rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          have hyT := (Finset.mem_filter.mp he).2.2
          rcases Finset.mem_biUnion.mp h0 with ⟨v, hvC, hvz⟩
          rcases Finset.mem_union.mp hvz with hI | hP
          · simp [I] at hI
          · rcases v with x | y <;> dsimp only [P] at hP
            · simp at hP
            · rcases Finset.mem_image.mp hP with ⟨e', he', hEq⟩
              have heq : e' = e := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
              subst heq
              exact Finset.disjoint_left.mp hCT_disj ((Finset.mem_filter.mp he').2 ▸ hvC) hyT
        have hdisj12 : Disjoint B1 B2 := by
          rw [Finset.disjoint_left]; intro z h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          simp [B2] at h2
        have hB12 : B1.card + B2.card = G.cutEdges C T := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1),
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)]
          rw [← Finset.card_union_of_disjoint]
          · unfold BipMultigraph.cutEdges; congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]; tauto
          · rw [Finset.disjoint_left]; intro e h1 h2
            exact Finset.disjoint_left.mp hCT_disj (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        change (B0 ∪ B1 ∪ B2).card = 8 * C.card + G.cutEdges C T
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
            Finset.card_union_of_disjoint hdisj01, hB0_card]
        omega
      have hoddCT : Odd (G.cutEdges C T) := by
        rw [hD_eq_lifted, hcard_lifted] at hDodd
        rcases hDodd with ⟨m, hm⟩
        exact ⟨m - 4 * C.card, by omega⟩
      exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hoddCT⟩, hD_eq_lifted.symm⟩
    -- A port on a T vertex has at most one surviving neighbor.
    have sole : ∀ {v p q}, v ∈ T → p ∈ P v → q ∉ I v → (tutteGraph G).Adj p q →
        ∀ z, (tutteGraph G).Adj p z → z ∈ W ∨ z = q := by
      intro v p q hv hp hq ha z hz
      obtain ⟨b, hb⟩ := hport_ext v p hp
      have hqb := (hb q ha).resolve_left hq
      exact (hb z hz).imp (fun h => (Finset.mem_filter.mp hv).2 h) (fun h => h.trans hqb.symm)
    have edgeAdj (e : E) : (tutteGraph G).Adj (Sum.inr (Sum.inl (e, false)))
        (Sum.inr (Sum.inl (e, true))) := ⟨by simp, Or.inl rfl⟩
    have hu₀D : u₀ ∈ D := by rw [← hDeq]; exact Finset.mem_filter.mpr ⟨hu₀R, sgReach_refl _ _ u₀⟩
    rcases u₀ with ⟨v, i⟩ | ⟨⟨e, b⟩ | ⟨x, j⟩⟩
    · -- Internal vertex u₀ = Sum.inl (v, i) ∉ W -> v ∉ T.
      have hvnotT : v ∉ T := fun hvT => hu₀notW ((Finset.mem_filter.mp hvT).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      by_cases hvS : v ∈ S
      · -- Type A: all neighbors of u₀ lie in P v ⊆ W.
        have hD1 : D = {Sum.inl (v, i)} := hiso (fun z hz =>
          (Finset.mem_filter.mp hvS).2 (hint_nbrs v _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) z hz))
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(v, i), Finset.mem_product.mpr ⟨hvS, Finset.mem_univ _⟩, hD1.symm⟩))
      · -- v ∈ R_G -> Type C.
        have hvRG : v ∈ R_G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvnotT]⟩
        exact Finset.mem_union_right _ (hRG_case v hvRG _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hu₀D)
    · -- Edge port u₀ = Sum.inr (Sum.inl (e, b)) ∉ W
      cases b
      · -- u₀ = (e, false) ∈ P (inl (left e)) -> inl (left e) ∉ S.
        have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        have hxnS : Sum.inl (G.left e) ∉ S := fun hxS => hu₀notW ((Finset.mem_filter.mp hxS).2 hpL)
        by_cases hxT : Sum.inl (G.left e) ∈ T
        · -- Check other endpoint y = inr (right e)
          have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          by_cases hyS : Sum.inr (G.right e) ∈ S
          · -- Type B: isolated port on edge between T and S.
            have hD1 : D = {Sum.inr (Sum.inl (e, false))} := by
              apply hiso
              intro z hz
              exact (sole hxT hpL (by simp [I]) (edgeAdj e) z hz).elim id
                (fun h => h.symm ▸ (Finset.mem_filter.mp hyS).2 hpR)
            refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxT, hyS⟩⟩, ?_⟩))
            simp only [hxT, ↓reduceIte, hD1]
          · by_cases hyT : Sum.inr (G.right e) ∈ T
            · -- Edge between T and T: forms an isolated K₂ of size 2 (EVEN), contradiction.
              exfalso
              have hyNotW : Sum.inr (Sum.inl (e, true)) ∉ W :=
                Finset.disjoint_left.mp (hstate_T _ (Finset.mem_filter.mp hyT).2) hpR
              apply hpair_even (Sum.inr (Sum.inl (e, true)))
                (fun h => (Ne.symm Bool.false_ne_true) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)
                hyNotW
                ⟨(fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inl rfl⟩
              · exact sole hxT hpL (by simp [I]) (edgeAdj e)
              · exact sole hyT hpR (by simp [I]) (edgeAdj e).symm
            · -- Other endpoint y ∈ R_G: (e, true) is adjacent to u₀ and lies in P y, so D ∈ FamC.
              have hyRG : Sum.inr (G.right e) ∈ R_G :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hyS, hyT]⟩
              have hyNotW : Sum.inr (Sum.inl (e, true)) ∉ W := by
                rcases hstate_SR (Sum.inr (G.right e)) (fun h => hyT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) with ⟨hPW, _⟩ | ⟨_, hdP⟩
                · exact False.elim (hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPW⟩))
                · exact Finset.disjoint_left.mp hdP hpR
              have hmemD : Sum.inr (Sum.inl (e, true)) ∈ D := by
                rw [← hDeq]
                refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotW⟩,
                  Relation.ReflTransGen.single ⟨hu₀R, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotW⟩,
                    ⟨(fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inl rfl⟩⟩⟩
              exact Finset.mem_union_right _ (hRG_case _ hyRG _ (Finset.mem_union_right _ hpR) hmemD)
        · -- inl (left e) ∈ R_G -> Type C.
          have hxRG : Sum.inl (G.left e) ∈ R_G :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxnS, hxT]⟩
          exact Finset.mem_union_right _ (hRG_case _ hxRG _ (Finset.mem_union_right _ hpL) hu₀D)
      · -- u₀ = (e, true) ∈ P (inr (right e)) -> inr (right e) ∉ S.
        have hpR : Sum.inr (Sum.inl (e, true)) ∈ P (Sum.inr (G.right e)) :=
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        have hynS : Sum.inr (G.right e) ∉ S := fun hyS => hu₀notW ((Finset.mem_filter.mp hyS).2 hpR)
        by_cases hyT : Sum.inr (G.right e) ∈ T
        · have hpL : Sum.inr (Sum.inl (e, false)) ∈ P (Sum.inl (G.left e)) :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          by_cases hxS : Sum.inl (G.left e) ∈ S
          · -- Type B: isolated port on edge between S and T.
            have hD1 : D = {Sum.inr (Sum.inl (e, true))} := by
              apply hiso
              intro z hz
              exact (sole hyT hpR (by simp [I]) (edgeAdj e).symm z hz).elim id
                (fun h => h.symm ▸ (Finset.mem_filter.mp hxS).2 hpL)
            have hxnT : Sum.inl (G.left e) ∉ T := Finset.disjoint_left.mp hST_disj hxS
            refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hxS, hyT⟩⟩, ?_⟩))
            simp only [hxnT, ↓reduceIte, hD1]
          · by_cases hxT : Sum.inl (G.left e) ∈ T
            · -- Edge between T and T: K₂ (EVEN), contradiction.
              exfalso
              have hxNotW : Sum.inr (Sum.inl (e, false)) ∉ W :=
                Finset.disjoint_left.mp (hstate_T _ (Finset.mem_filter.mp hxT).2) hpL
              apply hpair_even (Sum.inr (Sum.inl (e, false)))
                (fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)
                hxNotW
                ⟨(fun h => (Ne.symm Bool.false_ne_true) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inr rfl⟩
              · exact sole hyT hpR (by simp [I]) (edgeAdj e).symm
              · exact sole hxT hpL (by simp [I]) (edgeAdj e)
            · -- Other endpoint x ∈ R_G -> D ∈ FamC.
              have hxRG : Sum.inl (G.left e) ∈ R_G :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxS, hxT]⟩
              have hxNotW : Sum.inr (Sum.inl (e, false)) ∉ W := by
                rcases hstate_SR (Sum.inl (G.left e)) (fun h => hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) with ⟨hPW, _⟩ | ⟨_, hdP⟩
                · exact False.elim (hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPW⟩))
                · exact Finset.disjoint_left.mp hdP hpL
              have hmemD : Sum.inr (Sum.inl (e, false)) ∈ D := by
                rw [← hDeq]
                refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotW⟩,
                  Relation.ReflTransGen.single ⟨hu₀R, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotW⟩,
                    ⟨(fun h => (Ne.symm Bool.false_ne_true) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inr rfl⟩⟩⟩
              exact Finset.mem_union_right _ (hRG_case _ hxRG _ (Finset.mem_union_right _ hpL) hmemD)
        · have hyRG : Sum.inr (G.right e) ∈ R_G :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hynS, hyT]⟩
          exact Finset.mem_union_right _ (hRG_case _ hyRG _ (Finset.mem_union_right _ hpR) hu₀D)
    · -- Loop port u₀ = (x, j) ∈ P (inl x) -> inl x ∉ S.
      have hpL : Sum.inr (Sum.inr (x, j)) ∈ P (Sum.inl x) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hxnS : Sum.inl x ∉ S := fun hxS => hu₀notW ((Finset.mem_filter.mp hxS).2 hpL)
      by_cases hxT : Sum.inl x ∈ T
      · -- Loop at x ∈ T forms an isolated K₂ = {(x, j), (x, 1 - j)} (EVEN), contradiction.
        exfalso
        have hpL' : Sum.inr (Sum.inr (x, 1 - j)) ∈ P (Sum.inl x) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h1NotW : Sum.inr (Sum.inr (x, 1 - j)) ∉ W :=
          Finset.disjoint_left.mp (hstate_T _ (Finset.mem_filter.mp hxT).2) hpL'
        have hjne : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
        have ha : (tutteGraph G).Adj (Sum.inr (Sum.inr (x, j))) (Sum.inr (Sum.inr (x, 1 - j))) :=
          ⟨by simp [hjne.symm], Or.inl ⟨rfl, hjne.symm⟩⟩
        exact hpair_even _ ha.ne.symm h1NotW ha
          (sole hxT hpL (by simp [I]) ha) (sole hxT hpL' (by simp [I]) ha.symm)
      · have hxRG : Sum.inl x ∈ R_G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxnS, hxT]⟩
        exact Finset.mem_union_right _ (hRG_case _ hxRG _ (Finset.mem_union_right _ hpL) hu₀D)
  have hcard_A : FamA.card ≤ 3 * S.card := by
    calc FamA.card ≤ (S ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_image_le
      _ = S.card * 3 := by simp
      _ = 3 * S.card := mul_comm _ _
  have hcard_B : FamB.card ≤ G.cutEdges S T := Finset.card_image_le
  have hcard_C : FamC.card ≤ G.qOdd S T := Finset.card_image_le
  have hodd_le : (oddComps (tutteGraph G) W).card ≤ 3 * S.card + G.cutEdges S T + G.qOdd S T := by
    calc (oddComps (tutteGraph G) W).card
        ≤ (FamA ∪ FamB ∪ FamC).card := Finset.card_le_card hodd_sub
      _ ≤ (FamA ∪ FamB).card + FamC.card := Finset.card_union_le _ _
      _ ≤ FamA.card + FamB.card + FamC.card := by have := Finset.card_union_le FamA FamB; omega
      _ ≤ 3 * S.card + G.cutEdges S T + G.qOdd S T := by omega
  have hcutST := hcut S T hST_disj
  omega

end TutteGadget

end PaletteIndexBiregular
