/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.TutteFactor
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.BridgeBlocks
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Simplicity and degrees in the five-bridge construction -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 2: Infinite `1`-Bridge-Per-Vertex Family with `š(G) = 6` (`C3`) -/

section InfiniteBridgeFamily

set_option maxHeartbeats 3000000 in
lemma familyGraph_degrees (t : ℕ) :
    (familyGraph t).IsSimple ∧ (familyGraph t).IsBiregular 3 5 := by
  let G := familyGraph t
  -- 1. Simplicity: distinct edges cannot share both left and right endpoints
  have hsimple : G.IsSimple := by
    let decX : DecidableEq (FamilyX t) := fun x y => propDecidable (x = y)
    let decY : DecidableEq (FamilyY t) := fun x y => propDecidable (x = y)
    intro x y
    unfold BipMultigraph.mult
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases (Finset.mem_filter.mp he₁).2 with ⟨hL1, hR1⟩
    rcases (Finset.mem_filter.mp he₂).2 with ⟨hL2, hR2⟩
    have hL : G.left e₁ = G.left e₂ := hL1.trans hL2.symm
    have hR : G.right e₁ = G.right e₂ := hR1.trans hR2.symm
    rcases e₁ with ⟨i1, j1, a1⟩ | ⟨i1, j1⟩ | ⟨i1, j1⟩ | ⟨j1, a1⟩ | j1 | ⟨s1, a1, b1⟩ <;>
    rcases e₂ with ⟨i2, j2, a2⟩ | ⟨i2, j2⟩ | ⟨i2, j2⟩ | ⟨j2, a2⟩ | j2 | ⟨s2, a2, b2⟩ <;>
      dsimp only [G, familyGraph] at hL hR
    all_goals try (simp at hL; done)
    all_goals try (simp at hR; done)
    · -- both in D_0
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hL
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hR
      rcases hL with ⟨rfl, rfl, hL'⟩
      rcases hR with ⟨_, _, hR'⟩
      have := d0Edges_inj (Prod.ext hL' hR'); subst this; rfl
    · -- both in D-hubS
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hL
      rcases hL with ⟨rfl, rfl, _⟩; rfl
    · -- both in D-hubT
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hL
      rcases hL with ⟨rfl, rfl, _⟩; rfl
    · -- both in C_0
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hL
      rcases hL with ⟨rfl, hL'⟩
      split_ifs at hR with h1 h2 h3
      · rcases h1 with ⟨_, rfl, _⟩; rcases h2 with ⟨_, rfl, _⟩; rfl
      · exact False.elim (by simp at hR)
      · exact False.elim (by simp at hR)
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hR
        have := c0Edges_inj (Prod.ext hL' hR.2); subst this; rfl
    · -- C_0 vs bridge
      split_ifs at hR <;> simp at hR
    · -- bridge vs C_0
      split_ifs at hR <;> simp at hR
    · -- both bridges
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hL
      rw [hL.1]
    · -- both in K_{3,5}
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hL
      rcases hL with ⟨rfl, rfl⟩
      split_ifs at hR <;>
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hR <;>
        simp only [Sum.inr.injEq, Prod.mk.injEq] <;> grind
  -- 2. (3, 5)-Biregularity
  have hbireg : G.IsBiregular 3 5 := by
    let decX : DecidableEq (FamilyX t) := fun x y => propDecidable (x = y)
    let decY : DecidableEq (FamilyY t) := fun x y => propDecidable (x = y)
    refine ⟨⟨Sum.inr (Sum.inl (0, 0))⟩, ⟨Sum.inl 0⟩, ?_, ?_⟩
    · rintro (⟨i, j, x⟩ | ⟨j, x⟩ | ⟨s, a⟩)
      · -- dX(i, j, x)
        unfold BipMultigraph.degL BipMultigraph.subDegL
        by_cases hx7 : x = 7
        · subst hx7
          have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inl (i, j, 7))) =
              ((Finset.univ.filter (fun e : Fin 25 => (d0Edges e).1 = 7)).image
                (fun e => Sum.inl (i, j, e))) ∪
              {Sum.inr (Sum.inl (i, j))} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Finset.mem_singleton]
            rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor
              · intro h; left; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, h7⟩; exact ⟨e', h7, rfl⟩
              · rintro (⟨e0, h7, hEq⟩ | h)
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl, rfl⟩; simp [h7]
                · simp at h
            · constructor
              · intro h; right; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, _⟩; rfl
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; rfl
            · constructor
              · intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                exact False.elim (by have := h.2.2; omega)
              · rintro (⟨_, _, h⟩ | h) <;> simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h) <;> simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h) <;> simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h) <;> simp at h
          rw [hEq, Finset.card_union_of_disjoint (by simp),
              Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
              Finset.card_singleton, d0Edges_degL 7]; rfl
        · by_cases hx8 : x = 8
          · subst hx8
            have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inl (i, j, 8))) =
                ((Finset.univ.filter (fun e : Fin 25 => (d0Edges e).1 = 8)).image
                  (fun e => Sum.inl (i, j, e))) ∪
                {Sum.inr (Sum.inr (Sum.inl (i, j)))} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, Finset.mem_singleton]
              rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
                dsimp [G, familyGraph]
              · constructor
                · intro h; left; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, h8⟩; exact ⟨e', h8, rfl⟩
                · rintro (⟨e0, h8, hEq⟩ | h)
                  · simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
                    rcases hEq with ⟨rfl, rfl, rfl⟩; simp [h8]
                  · simp at h
              · constructor
                · intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  exact False.elim (by have := h.2.2; omega)
                · rintro (⟨_, _, h⟩ | h) <;> simp at h
              · constructor
                · intro h; right; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, _⟩; rfl
                · rintro (⟨_, _, h⟩ | h)
                  · simp at h
                  · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩; rfl
              · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
              · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
              · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            rw [hEq, Finset.card_union_of_disjoint (by simp),
                Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
                Finset.card_singleton, d0Edges_degL 8]; rfl
          · have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inl (i, j, x))) =
                (Finset.univ.filter (fun e : Fin 25 => (d0Edges e).1 = x)).image
                  (fun e => Sum.inl (i, j, e)) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
                dsimp [G, familyGraph]
              · constructor
                · intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, hx⟩; exact ⟨e', hx, rfl⟩
                · rintro ⟨e0, hx, hEq⟩; simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl, rfl⟩; simp [hx]
              · constructor
                · intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  exact False.elim (hx7 h.2.2.symm)
                · rintro ⟨_, _, h⟩; simp at h
              · constructor
                · intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  exact False.elim (hx8 h.2.2.symm)
                · rintro ⟨_, _, h⟩; simp at h
              · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
              · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
              · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
                d0Edges_degL x, if_neg (fun h => by rcases h with rfl | rfl <;> contradiction)]
      · -- cX(j, x)
        unfold BipMultigraph.degL BipMultigraph.subDegL
        by_cases hx6 : x = 6
        · subst hx6
          have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inr (Sum.inl (j, 6)))) =
              ((Finset.univ.filter (fun e : Fin 20 => (c0Edges e).1 = 6)).image
                (fun e => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e)))))) ∪
              {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Finset.mem_singleton]
            rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor
              · intro h; left; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, h6⟩; exact ⟨e', h6, rfl⟩
              · rintro (⟨e0, h6, hEq⟩ | h)
                · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl⟩; simp [h6]
                · simp at h
            · constructor
              · intro h; right; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                rw [h.1]
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · simp only [Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
          rw [hEq, Finset.card_union_of_disjoint (by simp),
              Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
              Finset.card_singleton, c0Edges_degL 6]; rfl
        · have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inr (Sum.inl (j, x)))) =
              (Finset.univ.filter (fun e : Fin 20 => (c0Edges e).1 = x)).image
                (fun e => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e))))) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor
              · intro h; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, hx⟩; exact ⟨e', hx, rfl⟩
              · rintro ⟨e0, hx, hEq⟩; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨rfl, rfl⟩; simp [hx]
            · constructor
              · intro h; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                exact False.elim (hx6 h.2.symm)
              · rintro ⟨_, _, h⟩; simp at h
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
              c0Edges_degL x, if_neg hx6]
      · -- kX(s, a)
        unfold BipMultigraph.degL BipMultigraph.subDegL
        have hEq : (Finset.univ.filter (fun e : FamilyE t => G.left e = Sum.inr (Sum.inr (s, a)))) =
            (Finset.univ : Finset (Fin 3)).image
              (fun b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b)))))) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rcases e with ⟨i', j', e'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨j', e'⟩ | j' | ⟨s', a', b'⟩ <;>
            dsimp [G, familyGraph]
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor
            · intro h; simp only [Sum.inr.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; exact ⟨b', rfl⟩
            · rintro ⟨b0, hEq⟩; simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl⟩; rfl
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
        simp
    · rintro (i | j | ⟨i, j, y⟩ | ⟨j, y⟩ | ⟨s, b⟩)
      · -- hubS i: 5 edges from D_{i, j} (j ∈ Fin 5)
        unfold BipMultigraph.degR BipMultigraph.subDegR
        have hEq : (Finset.univ.filter (fun e : FamilyE t => G.right e = Sum.inl i)) =
            (Finset.univ : Finset (Fin 5)).image (fun j => Sum.inr (Sum.inl (i, j))) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rcases e with ⟨_, _, _⟩ | ⟨i', j'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _, _⟩ <;>
            dsimp [G, familyGraph]
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor
            · intro h; simp only [Sum.inl.injEq] at h; subst h; exact ⟨j', rfl⟩
            · rintro ⟨j0, hEq⟩; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
              rw [hEq.1]
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro ⟨_, h⟩; simp at h
          · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro ⟨_, h⟩; simp at h
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
        simp
      · -- hubT j: 4 edges from D_{i, j} + 1 bridge b_j = 5
        unfold BipMultigraph.degR BipMultigraph.subDegR
        have hEq : (Finset.univ.filter (fun e : FamilyE t => G.right e = Sum.inr (Sum.inl j))) =
            ((Finset.univ : Finset (Fin 4)).image (fun i => Sum.inr (Sum.inr (Sum.inl (i, j))))) ∪
            {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton]
          rcases e with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨i', j'⟩ | ⟨_, _⟩ | j' | ⟨_, _, _⟩ <;>
            dsimp [G, familyGraph]
          · constructor <;> [intro h; rintro (⟨_, h⟩ | h)] <;> simp at h
          · constructor <;> [intro h; rintro (⟨_, h⟩ | h)] <;> simp at h
          · constructor
            · intro h; left; simp only [Sum.inr.injEq, Sum.inl.injEq] at h; subst h; exact ⟨i', rfl⟩
            · rintro (⟨i0, hEq⟩ | h)
              · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq; rw [hEq.2]
              · simp at h
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro (⟨_, h⟩ | h) <;> simp at h
          · constructor
            · intro h; right; simp only [Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
            · rintro (⟨_, h⟩ | h)
              · simp at h
              · simp only [Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro (⟨_, h⟩ | h) <;> simp at h
        rw [hEq, Finset.card_union_of_disjoint (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
        simp
      · -- dY(i, j, y): 5 edges from d0Edges
        unfold BipMultigraph.degR BipMultigraph.subDegR
        have hEq : (Finset.univ.filter (fun e : FamilyE t =>
              G.right e = Sum.inr (Sum.inr (Sum.inl (i, j, y))))) =
            (Finset.univ.filter (fun e : Fin 25 => (d0Edges e).2 = y)).image
              (fun e => Sum.inl (i, j, e)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rcases e with ⟨i', j', e'⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _, _⟩ <;>
            dsimp [G, familyGraph]
          · constructor
            · intro h; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, hy⟩; exact ⟨e', hy, rfl⟩
            · rintro ⟨e0, hy, hEq⟩; simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, rfl⟩; simp [hy]
          · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
          · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro ⟨_, _, h⟩; simp at h
          · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
          · constructor
            · intro h; split_ifs at h <;> simp at h
            · rintro ⟨_, _, h⟩; simp at h
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), d0Edges_degR y]
      · -- cY(j, y): if j=0 ∧ y=1 ∧ t>0 then 4 from C_0 (e≠0) + 1 from K(t-1, 0, 0), else 5 from C_0!
        unfold BipMultigraph.degR BipMultigraph.subDegR
        by_cases hsp : j = 0 ∧ y = 1 ∧ 0 < t
        · rcases hsp with ⟨rfl, rfl, htpos⟩
          let slast : Fin t := ⟨t - 1, by omega⟩
          have hEq : (Finset.univ.filter (fun e : FamilyE t =>
                G.right e = Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1)))))) =
              (((Finset.univ.filter (fun e : Fin 20 => (c0Edges e).2 = 1)).erase 0).image
                (fun e => Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, e)))))) ∪
              {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (slast, 0, 0)))))} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
            rcases e with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j', e'⟩ | _ | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor
              · intro h; left
                by_cases h0 : j' = 0 ∧ e' = 0 ∧ 0 < t
                · rw [dite_eq_left h0] at h; simp at h
                · rw [dite_eq_right h0] at h
                  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, hy⟩
                  refine ⟨e', ⟨fun he0 => h0 ⟨rfl, he0, htpos⟩, hy⟩, rfl⟩
              · rintro (⟨e0, ⟨hne0, hy⟩, hEq⟩ | h)
                · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl⟩
                  rw [dite_eq_right (fun h => hne0 h.2.1)]; simp [hy]
                · simp at h
            · constructor <;> [intro h; rintro (⟨_, _, h⟩ | h)] <;> simp at h
            · constructor
              · intro h; right
                split_ifs at h with hab hlt
                · simp at h
                · rcases hab with ⟨rfl, rfl⟩
                  have hs : s' = slast := Fin.ext (by dsimp [slast]; omega)
                  rw [hs]
                · simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  have hnot : ¬ (slast.1 + 1 < t) := by dsimp [slast]; omega
                  simp [hnot]
          have h0mem : (0 : Fin 20) ∈ Finset.univ.filter (fun e : Fin 20 => (c0Edges e).2 = 1) := by
            decide
          rw [hEq, Finset.card_union_of_disjoint (by simp),
              Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
              Finset.card_singleton, Finset.card_erase_of_mem h0mem, c0Edges_degR 1]
        · have hEq : (Finset.univ.filter (fun e : FamilyE t =>
                G.right e = Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y)))))) =
              (Finset.univ.filter (fun e : Fin 20 => (c0Edges e).2 = y)).image
                (fun e => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e))))) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rcases e with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j', e'⟩ | _ | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor
              · intro h
                by_cases h0 : j' = 0 ∧ e' = 0 ∧ 0 < t
                · rw [dite_eq_left h0] at h; simp at h
                · rw [dite_eq_right h0] at h
                  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, hy⟩; exact ⟨e', hy, rfl⟩
              · rintro ⟨e0, hy, hEq⟩
                simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨rfl, rfl⟩
                have hnot : ¬ (j = 0 ∧ e0 = 0 ∧ 0 < t) := fun ⟨hj, he0, ht⟩ =>
                  hsp ⟨hj, by rw [← hy, he0]; rfl, ht⟩
                rw [dite_eq_right hnot]; simp [hy]
            · constructor <;> [intro h; rintro ⟨_, _, h⟩] <;> simp at h
            · constructor
              · intro h; split_ifs at h with hab hlt
                · simp at h
                · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact False.elim (hsp ⟨rfl, rfl, Nat.lt_of_le_of_lt (Nat.zero_le _) s'.2⟩)
                · simp at h
              · rintro ⟨_, _, h⟩; simp at h
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), c0Edges_degR y]
      · -- kY(s, b): if b = 0 then 4 from K(s, a≠0, 0) + 1 incoming splice edge, else 5 from K(s, a, b)!
        unfold BipMultigraph.degR BipMultigraph.subDegR
        by_cases hb0 : b = 0
        · subst hb0
          let incEdge : FamilyE t :=
            if h : s.1 = 0 then Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 0))))
            else Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨s.1 - 1, by omega⟩, 0, 0)))))
          have hEq : (Finset.univ.filter (fun e : FamilyE t =>
                G.right e = Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, 0)))))) =
              (((Finset.univ : Finset (Fin 5)).erase 0).image
                (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, 0))))))) ∪
              {incEdge} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
            rcases e with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j', e'⟩ | _ | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · dsimp [incEdge] at h; split_ifs at h <;> simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · dsimp [incEdge] at h; split_ifs at h <;> simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · dsimp [incEdge] at h; split_ifs at h <;> simp at h
            · constructor
              · intro h; right
                by_cases h0 : j' = 0 ∧ e' = 0 ∧ 0 < t
                · rw [dite_eq_left h0] at h
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  have hs0 : s.1 = 0 := by rw [← h.1]
                  simp [incEdge, hs0, h0.1, h0.2.1]
                · rw [dite_eq_right h0] at h; simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · dsimp [incEdge] at h; split_ifs at h with hs0
                  · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have htpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
                    rw [dite_eq_left ⟨rfl, rfl, htpos⟩]
                    simp only [Sum.inr.injEq, Prod.mk.injEq]; exact ⟨Fin.ext hs0.symm, trivial⟩
                  · simp at h
            · constructor
              · intro h; simp at h
              · rintro (⟨_, _, h⟩ | h)
                · simp at h
                · dsimp [incEdge] at h; split_ifs at h <;> simp at h
            · constructor
              · intro h
                split_ifs at h with hab hlt
                · right
                  rcases hab with ⟨rfl, rfl⟩
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  have hv := congrArg Fin.val h.1
                  dsimp at hv
                  have hs_ne0 : s.1 ≠ 0 := by omega
                  simp [incEdge, hs_ne0, Fin.ext_iff, ← hv]
                · simp at h
                · left
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ha0 : a' ≠ 0 := fun ha => hab ⟨ha, rfl⟩
                  exact ⟨a', ⟨ha0, trivial⟩, rfl⟩
              · rintro (⟨a0, ha0, hEq⟩ | h)
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl, rfl⟩
                  simp [ha0]
                · dsimp [incEdge] at h; split_ifs at h with hs0
                  · simp at h
                  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    have hlt : s.1 - 1 + 1 < t := by have := s.2; omega
                    simp only [and_self, ↓reduceIte, hlt]
                    rw [dite_eq_left trivial]
                    simp only [Sum.inr.injEq, Prod.mk.injEq]
                    exact ⟨Fin.ext (by dsimp; omega), trivial⟩
          have hdisj : Disjoint
              (((Finset.univ : Finset (Fin 5)).erase 0).image
                (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, 0)))))))
              {incEdge} := by
            rw [Finset.disjoint_singleton_right]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨a, ha0, hEq⟩
            dsimp [incEdge] at hEq; split_ifs at hEq with hs0
            · simp at hEq
            · simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
              exact Finset.ne_of_mem_erase ha0 hEq.2.1
          rw [hEq, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
              Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ 0)]
          simp
        · have hEq : (Finset.univ.filter (fun e : FamilyE t =>
                G.right e = Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b)))))) =
              (Finset.univ : Finset (Fin 5)).image
                (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b)))))) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rcases e with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨s', a', b'⟩ <;>
              dsimp [G, familyGraph]
            · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
            · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
            · constructor
              · intro h; split_ifs at h with h0
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact False.elim (hb0 h.2.symm)
                · simp at h
              · rintro ⟨_, h⟩; simp at h
            · constructor <;> [intro h; rintro ⟨_, h⟩] <;> simp at h
            · constructor
              · intro h; split_ifs at h with hab hlt
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact False.elim (hb0 h.2.symm)
                · simp at h
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; exact ⟨a', rfl⟩
              · rintro ⟨a0, hEq⟩
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨rfl, rfl, rfl⟩; simp [hb0]
          rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
          simp
  exact ⟨hsimple, hbireg⟩

end InfiniteBridgeFamily
end PaletteIndexBiregular
