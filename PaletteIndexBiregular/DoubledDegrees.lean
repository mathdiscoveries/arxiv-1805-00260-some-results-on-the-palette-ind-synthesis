/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FirstLayer
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]


/-- Two copies of the remaining graph, one joining edge at each deficient vertex,
and a loop in each copy where two units of degree are missing. -/
def doubled (G : BipMultigraph X Y E) (F : Finset E) (W R : Finset X) :
    LoopedMultigraph ((X ⊕ Y) × Bool) ((↥F × Bool) ⊕ ↥W ⊕ (↥R × Bool)) where
  end1
    | Sum.inl (e,b) => (Sum.inl (G.left e.val), b)
    | Sum.inr (Sum.inl x) => (Sum.inl x.val, false)
    | Sum.inr (Sum.inr (x,b)) => (Sum.inl x.val, b)
  end2
    | Sum.inl (e,b) => (Sum.inr (G.right e.val), b)
    | Sum.inr (Sum.inl x) => (Sum.inl x.val, true)
    | Sum.inr (Sum.inr (x,b)) => (Sum.inl x.val, b)

lemma sum_at_vertex {A : Type*} (S : Finset A) (P : ↥S → Prop)
    [DecidablePred P] (x : A) :
    (∑ w : ↥S, if P w ∧ w.val = x then 1 else 0 : ℕ) =
      if h : x ∈ S then (if P ⟨x,h⟩ then 1 else 0) else 0 := by
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single (⟨x,hx⟩ : ↥S)]
    · simp [hx]
    · intro w _ hn
      have hne : w.val ≠ x := fun he => hn (Subtype.ext he)
      simp [hne]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro w _
    have hne : w.val ≠ x := fun he => hx (he ▸ w.property)
    simp [hne]

lemma sum_copy_edges {A B : Type*} (F : Finset A) (P : ↥F → Prop)
    [DecidablePred P] (g : A → B) (x : B) :
    (∑ e : ↥F, if P e ∧ g e.val = x then 1 else 0 : ℕ) =
    ((F.filter (fun e => ∃ h : e ∈ F, P ⟨e,h⟩)).filter (fun e => g e = x)).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    obtain ⟨hp,hg⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨e.property,e.property,hp⟩,hg⟩
  · intro e he
    obtain ⟨hf,hg⟩ := Finset.mem_filter.mp he
    obtain ⟨h,hp⟩ := (Finset.mem_filter.mp hf).2
    exact ⟨⟨e,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp,hg⟩,rfl⟩

lemma incidence_sum {A B : Type*} [Fintype A] (S : Finset A) (f : A → B) (x : B) :
    (S.filter (fun e => f e = x)).card =
    ∑ e : A, if e ∈ S ∧ f e = x then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable (G : BipMultigraph X Y E) (F : Finset E) (W R : Finset X)
    (S : Finset ((↥F × Bool) ⊕ ↥W ⊕ (↥R × Bool)))

lemma doubled_right (y : Y) (b : Bool) :
    (doubled G F W R).subDeg S (Sum.inr y,b) =
    G.subDegR (F.filter (fun e => ∃ h : e ∈ F, Sum.inl (⟨e,h⟩,b) ∈ S)) y := by
  unfold LoopedMultigraph.subDeg BipMultigraph.subDegR
  rw [incidence_sum,incidence_sum]
  cases b <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, doubled,
      Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, and_true,
      ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] <;>
    exact sum_copy_edges F (fun e => Sum.inl (e,_) ∈ S) G.right y

lemma doubled_left (x : X) (b : Bool) :
    (doubled G F W R).subDeg S (Sum.inl x,b) =
    G.subDegL (F.filter (fun e => ∃ h : e ∈ F, Sum.inl (⟨e,h⟩,b) ∈ S)) x +
    (if h : x ∈ W then (if Sum.inr (Sum.inl ⟨x,h⟩) ∈ S then 1 else 0) else 0) +
    2 * (if h : x ∈ R then (if Sum.inr (Sum.inr (⟨x,h⟩,b)) ∈ S then 1 else 0) else 0) := by
  have hE := sum_copy_edges F (fun e => Sum.inl (e,b) ∈ S) G.left x
  have hW := sum_at_vertex W (fun w => Sum.inr (Sum.inl w) ∈ S) x
  have hR := sum_at_vertex R (fun w => Sum.inr (Sum.inr (w,b)) ∈ S) x
  unfold LoopedMultigraph.subDeg BipMultigraph.subDegL
  rw [incidence_sum,incidence_sum]
  cases b <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, doubled,
      Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, and_false, and_true,
      ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] <;>
    rw [hE,hW,hR] <;> omega

end PaletteIndexBiregular
