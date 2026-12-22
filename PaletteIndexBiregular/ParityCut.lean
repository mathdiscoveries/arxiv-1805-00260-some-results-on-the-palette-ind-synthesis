/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Necessity of the parity cut inequality for a spanning factor -/

@[expose] public section

namespace PaletteIndexBiregular
open Classical

section TutteGadget

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- **Necessity of Lovász's parity cut condition `(iii) → (iv)` (elementary parity counting).** -/
theorem lovasz_cut_of_two_factor (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (h2f : G.HasSpanningRegularPlus 2) :
    ∀ S T : Finset (X ⊕ Y), Disjoint S T →
      G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card := by
  rcases h2f with ⟨F, L, hFY, hFX⟩
  intro S T hdisj
  -- For every vertex v ∈ X ⊕ Y, d_F(v) ≤ 2 and d_G(v) - d_F(v) ≤ 3 (since d_G(y)=5, d_F(y)=2 -> 3;
  -- d_G(x)=3, d_F(x) ∈ {0, 2} -> 3 or 1)!
  have hF_le2 : ∀ v : X ⊕ Y, G.toMultigraph.subDeg F v ≤ 2 := by
    rintro (x | y)
    · have : G.toMultigraph.subDeg F (Sum.inl x) = G.subDegL F x := by
        unfold Multigraph.subDeg BipMultigraph.subDegL; congr 1; ext e; simp [toMultigraph_isIncident_inl]
      rw [this]; have := hFX x; split_ifs at this <;> omega
    · have : G.toMultigraph.subDeg F (Sum.inr y) = G.subDegR F y := by
        unfold Multigraph.subDeg BipMultigraph.subDegR; congr 1; ext e; simp [toMultigraph_isIncident_inr]
      rw [this, hFY y]
  have hcomp_le3 : ∀ v : X ⊕ Y, G.toMultigraph.subDeg (Finset.univ \ F) v ≤ 3 := by
    rintro (x | y)
    · have h1 : G.toMultigraph.subDeg (Finset.univ \ F) (Sum.inl x) ≤ G.degL x := by
        have hEq : G.toMultigraph.subDeg (Finset.univ \ F) (Sum.inl x) = G.subDegL (Finset.univ \ F) x := by
          unfold Multigraph.subDeg BipMultigraph.subDegL; congr 1; ext e; simp [toMultigraph_isIncident_inl]
        rw [hEq]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have := hG.2.2.1 x; omega
    · have hsplit : G.degR y = G.subDegR F y + G.subDegR (Finset.univ \ F) y := by
        unfold BipMultigraph.degR BipMultigraph.subDegR
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hEq : G.toMultigraph.subDeg (Finset.univ \ F) (Sum.inr y) = G.subDegR (Finset.univ \ F) y := by
        unfold Multigraph.subDeg BipMultigraph.subDegR; congr 1; ext e; simp [toMultigraph_isIncident_inr]
      rw [hEq]; have := hG.2.2.2 y; have := hFY y; omega
  have hF_even : ∀ v : X ⊕ Y, Even (G.toMultigraph.subDeg F v) := by
    rintro (x | y)
    · have : G.toMultigraph.subDeg F (Sum.inl x) = G.subDegL F x := by
        unfold Multigraph.subDeg BipMultigraph.subDegL; congr 1; ext e; simp [toMultigraph_isIncident_inl]
      rw [this]; have := hFX x; split_ifs at this
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    · have : G.toMultigraph.subDeg F (Sum.inr y) = G.subDegR F y := by
        unfold Multigraph.subDeg BipMultigraph.subDegR; congr 1; ext e; simp [toMultigraph_isIncident_inr]
      rw [this, hFY y]; exact ⟨1, rfl⟩
  -- Define cut counts inside F and inside Fᶜ = univ \ F
  let cutIn : Finset E → Finset (X ⊕ Y) → Finset (X ⊕ Y) → ℕ := fun A U₁ U₂ =>
    (A.filter (fun e =>
      (Sum.inl (G.left e) ∈ U₁ ∧ Sum.inr (G.right e) ∈ U₂) ∨
      (Sum.inl (G.left e) ∈ U₂ ∧ Sum.inr (G.right e) ∈ U₁))).card
  -- For every component C of G - (S ∪ T), parity of ∑_{v ∈ C} d_F(v) is EVEN, and internal edges
  -- count twice, so `cutIn F C S + cutIn F C T` is EVEN!
  -- Hence if `cutEdges C T = cutIn F C T + cutIn Fᶜ C T` is ODD, then
  -- `cutIn F C S + cutIn Fᶜ C T` is ODD, hence ≥ 1!!
  have hC_ge1 : ∀ C ∈ G.remComponents S T, Odd (G.cutEdges C T) →
      1 ≤ cutIn F C S + cutIn (Finset.univ \ F) C T := by
    intro C hC hodd
    have hC_sub_R : C ⊆ Finset.univ \ (S ∪ T) := by
      rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
      exact Finset.filter_subset _ _
    have hC_closed : ∀ e : E,
        (Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ Finset.univ \ (S ∪ T) → Sum.inr (G.right e) ∈ C) ∧
        (Sum.inr (G.right e) ∈ C ∧ Sum.inl (G.left e) ∈ Finset.univ \ (S ∪ T) → Sum.inl (G.left e) ∈ C) := by
      rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
      intro e; constructor
      · rintro ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h1 with ⟨h1R, hreach⟩
        refine Finset.mem_filter.mpr ⟨h2, Relation.ReflTransGen.tail hreach ?_⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1R, h2⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h1 with ⟨h1R, hreach⟩
        refine Finset.mem_filter.mpr ⟨h2, Relation.ReflTransGen.tail hreach ?_⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1R⟩, Or.inr ⟨rfl, rfl⟩⟩
    -- Handshaking on C in F: ∑_{v ∈ C} subDeg F v = 2 * |internal edges in F| + cutIn F C S + cutIn F C T
    let Fint := F.filter (fun e => Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ C)
    let FcS := F.filter (fun e => (Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ S) ∨
      (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ C))
    let FcT := F.filter (fun e => (Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ T) ∨
      (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ C))
    have hshake : ∑ v ∈ C, G.toMultigraph.subDeg F v = 2 * Fint.card + FcS.card + FcT.card := by
      -- Sum of indicator (v = inl left e) + indicator (v = inr right e) over e ∈ F!
      have h1 : ∑ v ∈ C, G.toMultigraph.subDeg F v =
          ∑ e ∈ F, ((if Sum.inl (G.left e) ∈ C then 1 else 0) +
            (if Sum.inr (G.right e) ∈ C then 1 else 0)) := by
        calc ∑ v ∈ C, G.toMultigraph.subDeg F v
            = ∑ v ∈ C, ∑ e ∈ F, if G.toMultigraph.IsIncident e v then 1 else 0 := by
                apply Finset.sum_congr rfl; intro v _; rw [Multigraph.subDeg, Finset.card_filter]
          _ = ∑ e ∈ F, ∑ v ∈ C, if G.toMultigraph.IsIncident e v then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ F, ((if Sum.inl (G.left e) ∈ C then 1 else 0) +
              (if Sum.inr (G.right e) ∈ C then 1 else 0)) := by
                apply Finset.sum_congr rfl; intro e _
                have hsplit : ∑ v ∈ C, (if G.toMultigraph.IsIncident e v then 1 else 0) =
                    (∑ v ∈ C, if Sum.inl (G.left e) = v then 1 else 0) +
                    (∑ v ∈ C, if Sum.inr (G.right e) = v then 1 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro v _
                  unfold Multigraph.IsIncident BipMultigraph.toMultigraph; dsimp only
                  by_cases h1 : Sum.inl (G.left e) = v <;> by_cases h2 : Sum.inr (G.right e) = v
                  · exfalso; exact Sum.inl_ne_inr (h1.trans h2.symm)
                  · simp [h1, h2]
                  · simp [h1, h2]
                  · simp [h1, h2]
                rw [hsplit]
                simp [Finset.sum_ite_eq]
      rw [h1]
      have h2 : ∑ e ∈ F, ((if Sum.inl (G.left e) ∈ C then 1 else 0) +
            (if Sum.inr (G.right e) ∈ C then 1 else 0)) =
          ∑ e ∈ F, ((if e ∈ Fint then 2 else 0) + (if e ∈ FcS then 1 else 0) + (if e ∈ FcT then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro e heF
        have hdisjC : ∀ v ∈ C, v ∉ S ∧ v ∉ T := fun v hv => by
          have := (Finset.mem_sdiff.mp (hC_sub_R hv)).2
          simp only [Finset.mem_union, not_or] at this; exact this
        by_cases hL : Sum.inl (G.left e) ∈ C <;> by_cases hR : Sum.inr (G.right e) ∈ C
        · have ⟨hLnS, hLnT⟩ := hdisjC _ hL
          have ⟨hRnS, hRnT⟩ := hdisjC _ hR
          simp [Fint, FcS, FcT, heF, hL, hR, hLnS, hLnT, hRnS, hRnT]
        · have ⟨hLnS, hLnT⟩ := hdisjC _ hL
          have hR_in : Sum.inr (G.right e) ∈ S ∨ Sum.inr (G.right e) ∈ T := by
            by_contra hnot; push_neg at hnot
            exact hR ((hC_closed e).1 ⟨hL, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnot]⟩⟩)
          rcases hR_in with hRS | hRT
          · have hRnT : Sum.inr (G.right e) ∉ T := Finset.disjoint_left.mp hdisj hRS
            simp [Fint, FcS, FcT, heF, hL, hR, hLnS, hLnT, hRS, hRnT]
          · have hRnS : Sum.inr (G.right e) ∉ S := Finset.disjoint_right.mp hdisj hRT
            simp [Fint, FcS, FcT, heF, hL, hR, hLnS, hLnT, hRnS, hRT]
        · have ⟨hRnS, hRnT⟩ := hdisjC _ hR
          have hL_in : Sum.inl (G.left e) ∈ S ∨ Sum.inl (G.left e) ∈ T := by
            by_contra hnot; push_neg at hnot
            exact hL ((hC_closed e).2 ⟨hR, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnot]⟩⟩)
          rcases hL_in with hLS | hLT
          · have hLnT : Sum.inl (G.left e) ∉ T := Finset.disjoint_left.mp hdisj hLS
            simp [Fint, FcS, FcT, heF, hL, hR, hRnS, hRnT, hLS, hLnT]
          · have hLnS : Sum.inl (G.left e) ∉ S := Finset.disjoint_right.mp hdisj hLT
            simp [Fint, FcS, FcT, heF, hL, hR, hRnS, hRnT, hLnS, hLT]
        · simp [Fint, FcS, FcT, heF, hL, hR]
      rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsub1 : Fint ⊆ F := Finset.filter_subset _ _
      have hsub2 : FcS ⊆ F := Finset.filter_subset _ _
      have hsub3 : FcT ⊆ F := Finset.filter_subset _ _
      simp only [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub1,
        Finset.inter_eq_right.mpr hsub2, Finset.inter_eq_right.mpr hsub3,
        Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hsum_even : Even (∑ v ∈ C, G.toMultigraph.subDeg F v) :=
      by
        choose half hhalf using hF_even
        refine ⟨∑ v ∈ C, half v, ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hhalf v
    have hcut_split : G.cutEdges C T = cutIn F C T + cutIn (Finset.univ \ F) C T := by
      unfold BipMultigraph.cutEdges; dsimp only [cutIn]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hFcS : FcS.card = cutIn F C S := rfl
    have hFcT : FcT.card = cutIn F C T := rfl
    rcases hsum_even with ⟨a, ha⟩
    rcases hodd with ⟨b, hb⟩
    omega
  -- Sum hC_ge1 over all odd components C, and bound by ∑_{v ∈ S} d_F(v) + ∑_{v ∈ T} d_{Fᶜ}(v)!
  have hdisj_comps : Set.PairwiseDisjoint (↑(G.remComponents S T) : Set (Finset (X ⊕ Y))) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw₁ hw₂; apply hne
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    have hsymm : ∀ {D : Finset E} {a b},
        G.toMultigraph.ReachableIn D a b → G.toMultigraph.ReachableIn D b a := by
      intro D a b hr; induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, hor⟩
        exact Relation.ReflTransGen.head ⟨e, he, or_comm.mp hor⟩ ih
    have hv12 := Relation.ReflTransGen.trans h1 (hsymm h2)
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, hr⟩ => ⟨hu, Relation.ReflTransGen.trans (hsymm hv12) hr⟩,
           fun ⟨hu, hr⟩ => ⟨hu, Relation.ReflTransGen.trans hv12 hr⟩⟩
  -- Bound: cutIn F S T + ∑_{C ∈ odd} cutIn F C S ≤ ∑_{v ∈ S} subDeg F v ≤ 2|S|
  -- AND cutIn Fᶜ S T + ∑_{C ∈ odd} cutIn Fᶜ C T ≤ ∑_{v ∈ T} subDeg Fᶜ v ≤ 3|T|!
  have hS_bound : cutIn F S T + ∑ C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)),
      cutIn F C S ≤ 2 * S.card := by
    have hsub_sum : ∑ v ∈ S, G.toMultigraph.subDeg F v ≤ 2 * S.card := by
      calc ∑ v ∈ S, G.toMultigraph.subDeg F v ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum (fun v _ => hF_le2 v)
        _ = 2 * S.card := by simp [mul_comm]
    -- Count each edge of F incident with S at least once per distinct endpoint in S
    have hinc_count :
        cutIn F S T + ∑ C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)),
          cutIn F C S ≤ ∑ v ∈ S, G.toMultigraph.subDeg F v := by
      -- Disjoint subsets of F: edges between S and T, and for each odd C, edges between C and S!
      let EST := F.filter (fun e => (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ T) ∨
        (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ S))
      let ECS : Finset (X ⊕ Y) → Finset E := fun C =>
        F.filter (fun e => (Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ S) ∨
          (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ C))
      let Odds := (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T))
      have hdisj_CS : Set.PairwiseDisjoint (↑Odds : Set (Finset (X ⊕ Y))) ECS := by
        intro C₁ h1 C₂ h2 hne
        change Disjoint (ECS C₁) (ECS C₂)
        rw [Finset.disjoint_left]; intro e he1 he2
        have hd := hdisj_comps (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
        have h1R : C₁ ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        have h2R : C₂ ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        rcases (Finset.mem_filter.mp he1).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases (Finset.mem_filter.mp he2).2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Finset.disjoint_left.mp hd a1 a2
        · exact (Finset.mem_sdiff.mp (h1R a1)).2 (Finset.mem_union_left _ a2)
        · exact (Finset.mem_sdiff.mp (h2R a2)).2 (Finset.mem_union_left _ a1)
        · exact Finset.disjoint_left.mp hd b1 b2
      have hdisj_ST : Disjoint EST (Odds.biUnion ECS) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨C, hC, heC⟩
        have hCR : C ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        rcases (Finset.mem_filter.mp h1).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases (Finset.mem_filter.mp heC).2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact (Finset.mem_sdiff.mp (hCR a2)).2 (Finset.mem_union_left _ a1)
        · exact (Finset.mem_sdiff.mp (hCR b2)).2 (Finset.mem_union_right _ b1)
        · exact (Finset.mem_sdiff.mp (hCR a2)).2 (Finset.mem_union_right _ a1)
        · exact (Finset.mem_sdiff.mp (hCR b2)).2 (Finset.mem_union_left _ b1)
      have hcard_union : (EST ∪ Odds.biUnion ECS).card =
          cutIn F S T + ∑ C ∈ Odds, cutIn F C S := by
        rw [Finset.card_union_of_disjoint hdisj_ST, Finset.card_biUnion hdisj_CS]
      rw [← hcard_union]
      -- Every edge in EST ∪ Odds.biUnion ECS lies in F and has at least one endpoint in S!
      have hsub_inc : EST ∪ Odds.biUnion ECS ⊆ F.filter (fun e => ∃ v ∈ S, G.toMultigraph.IsIncident e v) := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨heF, ⟨hL, _⟩ | ⟨_, hR⟩⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hL, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hR, Or.inr rfl⟩
        · rcases Finset.mem_biUnion.mp h2 with ⟨C, _, heC⟩
          rcases Finset.mem_filter.mp heC with ⟨heF, ⟨_, hR⟩ | ⟨hL, _⟩⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hR, Or.inr rfl⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hL, Or.inl rfl⟩
      calc (EST ∪ Odds.biUnion ECS).card
          ≤ (F.filter (fun e => ∃ v ∈ S, G.toMultigraph.IsIncident e v)).card := Finset.card_le_card hsub_inc
        _ ≤ ∑ v ∈ S, (F.filter (fun e => G.toMultigraph.IsIncident e v)).card := by
            have hbi : F.filter (fun e => ∃ v ∈ S, G.toMultigraph.IsIncident e v) =
                S.biUnion (fun v => F.filter (fun e => G.toMultigraph.IsIncident e v)) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_biUnion]
              constructor
              · rintro ⟨he, v, hv, hi⟩
                exact ⟨v, hv, he, hi⟩
              · rintro ⟨v, hv, he, hi⟩
                exact ⟨he, v, hv, hi⟩
            rw [hbi]; exact Finset.card_biUnion_le
    exact le_trans hinc_count hsub_sum
  have hT_bound : cutIn (Finset.univ \ F) S T +
      ∑ C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)),
        cutIn (Finset.univ \ F) C T ≤ 3 * T.card := by
    have hsub_sum : ∑ v ∈ T, G.toMultigraph.subDeg (Finset.univ \ F) v ≤ 3 * T.card := by
      calc ∑ v ∈ T, G.toMultigraph.subDeg (Finset.univ \ F) v
          ≤ ∑ _v ∈ T, 3 := Finset.sum_le_sum (fun v _ => hcomp_le3 v)
        _ = 3 * T.card := by simp [mul_comm]
    have hinc_count :
        cutIn (Finset.univ \ F) S T +
        ∑ C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)),
          cutIn (Finset.univ \ F) C T ≤ ∑ v ∈ T, G.toMultigraph.subDeg (Finset.univ \ F) v := by
      let Fc := Finset.univ \ F
      let EST := Fc.filter (fun e => (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ T) ∨
        (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ S))
      let ECT : Finset (X ⊕ Y) → Finset E := fun C =>
        Fc.filter (fun e => (Sum.inl (G.left e) ∈ C ∧ Sum.inr (G.right e) ∈ T) ∨
          (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ C))
      let Odds := (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T))
      have hdisj_CT : Set.PairwiseDisjoint (↑Odds : Set (Finset (X ⊕ Y))) ECT := by
        intro C₁ h1 C₂ h2 hne
        change Disjoint (ECT C₁) (ECT C₂)
        rw [Finset.disjoint_left]; intro e he1 he2
        have hd := hdisj_comps (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
        have h1R : C₁ ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        have h2R : C₂ ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        rcases (Finset.mem_filter.mp he1).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases (Finset.mem_filter.mp he2).2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Finset.disjoint_left.mp hd a1 a2
        · exact (Finset.mem_sdiff.mp (h1R a1)).2 (Finset.mem_union_right _ a2)
        · exact (Finset.mem_sdiff.mp (h2R a2)).2 (Finset.mem_union_right _ a1)
        · exact Finset.disjoint_left.mp hd b1 b2
      have hdisj_ST : Disjoint EST (Odds.biUnion ECT) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨C, hC, heC⟩
        have hCR : C ⊆ Finset.univ \ (S ∪ T) := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
        rcases (Finset.mem_filter.mp h1).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases (Finset.mem_filter.mp heC).2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact (Finset.mem_sdiff.mp (hCR a2)).2 (Finset.mem_union_left _ a1)
        · exact (Finset.mem_sdiff.mp (hCR b2)).2 (Finset.mem_union_right _ b1)
        · exact (Finset.mem_sdiff.mp (hCR a2)).2 (Finset.mem_union_right _ a1)
        · exact (Finset.mem_sdiff.mp (hCR b2)).2 (Finset.mem_union_left _ b1)
      have hcard_union : (EST ∪ Odds.biUnion ECT).card =
          cutIn Fc S T + ∑ C ∈ Odds, cutIn Fc C T := by
        rw [Finset.card_union_of_disjoint hdisj_ST, Finset.card_biUnion hdisj_CT]
      rw [← hcard_union]
      have hsub_inc : EST ∪ Odds.biUnion ECT ⊆ Fc.filter (fun e => ∃ v ∈ T, G.toMultigraph.IsIncident e v) := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨heF, ⟨_, hR⟩ | ⟨hL, _⟩⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hR, Or.inr rfl⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hL, Or.inl rfl⟩
        · rcases Finset.mem_biUnion.mp h2 with ⟨C, _, heC⟩
          rcases Finset.mem_filter.mp heC with ⟨heF, ⟨_, hR⟩ | ⟨hL, _⟩⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hR, Or.inr rfl⟩
          · exact Finset.mem_filter.mpr ⟨heF, _, hL, Or.inl rfl⟩
      calc (EST ∪ Odds.biUnion ECT).card
          ≤ (Fc.filter (fun e => ∃ v ∈ T, G.toMultigraph.IsIncident e v)).card := Finset.card_le_card hsub_inc
        _ ≤ ∑ v ∈ T, (Fc.filter (fun e => G.toMultigraph.IsIncident e v)).card := by
            have hbi : Fc.filter (fun e => ∃ v ∈ T, G.toMultigraph.IsIncident e v) =
                T.biUnion (fun v => Fc.filter (fun e => G.toMultigraph.IsIncident e v)) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_biUnion]
              constructor
              · rintro ⟨he, v, hv, hi⟩
                exact ⟨v, hv, he, hi⟩
              · rintro ⟨v, hv, he, hi⟩
                exact ⟨he, v, hv, hi⟩
            rw [hbi]; exact Finset.card_biUnion_le
    exact le_trans hinc_count hsub_sum
  have hcut_ST : G.cutEdges S T = cutIn F S T + cutIn (Finset.univ \ F) S T := by
    unfold BipMultigraph.cutEdges; dsimp only [cutIn]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hqOdd_le : G.qOdd S T ≤
      ∑ C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)),
        (cutIn F C S + cutIn (Finset.univ \ F) C T) := by
    unfold BipMultigraph.qOdd
    calc ((G.remComponents S T).filter (fun C => Odd (G.cutEdges C T))).card
        = ∑ _C ∈ (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun C hC =>
          hC_ge1 C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2)
  rw [Finset.sum_add_distrib] at hqOdd_le
  omega

end TutteGadget

end PaletteIndexBiregular
