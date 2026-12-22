/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.TutteProjection
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Counting the perfect matchings over a fixed factor

The matching criterion is proved in TutteMatching using Mathlib's
SimpleGraph.tutte. Here the auxiliary graph represents looped factors by
perfect matchings. -/

@[expose] public section

namespace PaletteIndexBiregular
open Classical

/-! ## Section 3: Tutte Gadget `T(G⁺)` Vertex Count, `6^|V|` Fiber Count, and Barrier Cleaning -/

section TutteGadget

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Exact `6^(|X| + |Y|)` fiber cardinality of `tutteProject` over any `2`-factor `(F, L)` of `G⁺`. -/
theorem card_tutteProject_fiber (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    (F : Finset E) (L : Finset X)
    (hFY : ∀ y : Y, G.subDegR F y = 2)
    (hFX : ∀ x : X, G.subDegL F x + (if x ∈ L then 2 else 0) = 2) :
    ((perfectMatchings (tutteGraph G)).filter (fun f => tutteProject f = (F, L))).card =
      6 ^ (Fintype.card X + Fintype.card Y) := by
  -- For each v : X ⊕ Y, let Unm v be the 3 ports of v NOT used by (F, L).
  -- Each fiber element bijects with `Π v : X ⊕ Y, Fin 3 ≃ Unm v`, whose cardinality is ∏ v, 3! = 6^(|X|+|Y|)!
  let Unm : X ⊕ Y → Finset (TutteVert X Y E) := fun
    | Sum.inl x =>
        ((Finset.univ.filter (fun e : E => G.left e = x ∧ e ∉ F)).image
          (fun e => Sum.inr (Sum.inl (e, false)))) ∪
        (if x ∈ L then ∅ else (Finset.univ : Finset (Fin 2)).image
          (fun j => Sum.inr (Sum.inr (x, j))))
    | Sum.inr y =>
        (Finset.univ.filter (fun e : E => G.right e = y ∧ e ∉ F)).image
          (fun e => Sum.inr (Sum.inl (e, true)))
  have hUnm_card : ∀ v : X ⊕ Y, (Unm v).card = 3 := by
    rintro (x | y)
    · dsimp only [Unm]
      have hdisj : Disjoint
          ((Finset.univ.filter (fun e : E => G.left e = x ∧ e ∉ F)).image
            (fun e => Sum.inr (Sum.inl (e, false)) : E → TutteVert X Y E))
          (if x ∈ L then ∅ else (Finset.univ : Finset (Fin 2)).image
            (fun j => Sum.inr (Sum.inr (x, j)) : Fin 2 → TutteVert X Y E)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩
        split_ifs at h2 <;> simp at h2
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)]
      have hsplit : (Finset.univ.filter (fun e : E => G.left e = x)).card =
          G.subDegL F x + (Finset.univ.filter (fun e : E => G.left e = x ∧ e ∉ F)).card := by
        unfold BipMultigraph.subDegL
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.1
      have hx3 : (Finset.univ.filter (fun e : E => G.left e = x)).card = 3 := hG.2.2.1 x
      have hxF := hFX x
      split_ifs at hxF ⊢ with hxL
      · simp only [Finset.card_empty, add_zero]; omega
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]
        simp only [Finset.card_univ, Fintype.card_fin]; omega
    · dsimp only [Unm]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)]
      have hsplit : (Finset.univ.filter (fun e : E => G.right e = y)).card =
          G.subDegR F y + (Finset.univ.filter (fun e : E => G.right e = y ∧ e ∉ F)).card := by
        unfold BipMultigraph.subDegR
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.1
      have hy5 : (Finset.univ.filter (fun e : E => G.right e = y)).card = 5 := hG.2.2.2 y
      have hyF := hFY y
      omega
  -- For each v, fix a canonical equivalence `canon v : Fin 3 ≃ Unm v`
  have hcanon_ex : ∀ v : X ⊕ Y, Nonempty (Fin 3 ≃ { p : TutteVert X Y E // p ∈ Unm v }) := fun v =>
    Fintype.card_eq.mp (by simp [hUnm_card v])
  let canon : ∀ v : X ⊕ Y, Fin 3 ≃ { p : TutteVert X Y E // p ∈ Unm v } :=
    fun v => Classical.choice (hcanon_ex v)
  -- Biject `Π v : X ⊕ Y, Equiv.Perm (Fin 3)` with the fiber!
  have hcard_perms : Fintype.card (∀ _ : X ⊕ Y, Equiv.Perm (Fin 3)) =
      6 ^ (Fintype.card X + Fintype.card Y) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial, Finset.prod_const,
      Finset.card_univ, Fintype.card_sum]
  rw [← hcard_perms]
  -- Construct the bijection from `σ : Π v, Equiv.Perm (Fin 3)` to `f : TutteVert → TutteVert`
  let build : (∀ _ : X ⊕ Y, Equiv.Perm (Fin 3)) → (TutteVert X Y E → TutteVert X Y E) := fun σ =>
    fun
    | Sum.inl (v, i) => (canon v (σ v i)).1
    | Sum.inr (Sum.inl (e, false)) =>
        if h : e ∈ F then Sum.inr (Sum.inl (e, true))
        else
          have hmem : Sum.inr (Sum.inl (e, false)) ∈ Unm (Sum.inl (G.left e)) :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h⟩, rfl⟩)
          Sum.inl (Sum.inl (G.left e), (σ (Sum.inl (G.left e))).symm ((canon (Sum.inl (G.left e))).symm ⟨_, hmem⟩))
    | Sum.inr (Sum.inl (e, true)) =>
        if h : e ∈ F then Sum.inr (Sum.inl (e, false))
        else
          have hmem : Sum.inr (Sum.inl (e, true)) ∈ Unm (Sum.inr (G.right e)) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h⟩, rfl⟩
          Sum.inl (Sum.inr (G.right e), (σ (Sum.inr (G.right e))).symm ((canon (Sum.inr (G.right e))).symm ⟨_, hmem⟩))
    | Sum.inr (Sum.inr (x, j)) =>
        if h : x ∈ L then Sum.inr (Sum.inr (x, 1 - j))
        else
          have hmem : Sum.inr (Sum.inr (x, j)) ∈ Unm (Sum.inl x) :=
            Finset.mem_union_right _ (by rw [if_neg h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          Sum.inl (Sum.inl x, (σ (Sum.inl x)).symm ((canon (Sum.inl x)).symm ⟨_, hmem⟩))
  symm
  refine Finset.card_bij (fun σ _ => build σ) ?_ ?_ ?_
  · -- Maps into the fiber
    intro σ _
    refine Finset.mem_filter.mpr ⟨mem_perfectMatchings_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · -- involutive
      intro u
      rcases u with ⟨x | y, i⟩ | ⟨⟨e, b⟩ | ⟨x, j⟩⟩
      · have hp := (canon (Sum.inl x) (σ (Sum.inl x) i)).2
        dsimp only [build]
        rcases Finset.mem_union.mp hp with hE | hL
        · rcases Finset.mem_image.mp hE with ⟨e, he, hEq⟩
          rcases Finset.mem_filter.mp he with ⟨_, heL, heF⟩
          simp only [← hEq, dif_neg heF]
          congr 1; subst heL
          have hsub : (⟨Sum.inr (Sum.inl (e, false)), by rw [hEq]; exact Subtype.property _⟩ : { p // p ∈ Unm (Sum.inl (G.left e)) }) =
              canon (Sum.inl (G.left e)) (σ (Sum.inl (G.left e)) i) := Subtype.ext hEq
          simp [hsub]
        · split_ifs at hL with hxL
          · simp at hL
          · rcases Finset.mem_image.mp hL with ⟨j, _, hEq⟩
            simp only [← hEq, dif_neg hxL]
            congr 1
            have hsub : (⟨Sum.inr (Sum.inr (x, j)), by rw [hEq]; exact Subtype.property _⟩ : { p // p ∈ Unm (Sum.inl x) }) =
                canon (Sum.inl x) (σ (Sum.inl x) i) := Subtype.ext hEq
            simp [hsub]
      · have hp := (canon (Sum.inr y) (σ (Sum.inr y) i)).2
        dsimp only [build]
        rcases Finset.mem_image.mp hp with ⟨e, he, hEq⟩
        rcases Finset.mem_filter.mp he with ⟨_, heR, heF⟩
        simp only [← hEq, dif_neg heF]
        congr 1; subst heR
        have hsub : (⟨Sum.inr (Sum.inl (e, true)), by rw [hEq]; exact Subtype.property _⟩ : { p // p ∈ Unm (Sum.inr (G.right e)) }) =
            canon (Sum.inr (G.right e)) (σ (Sum.inr (G.right e)) i) := Subtype.ext hEq
        simp [hsub]
      · cases b
        · by_cases hF : e ∈ F <;> simp [build, hF]
        · by_cases hF : e ∈ F <;> simp [build, hF]
      · dsimp only [build]; split_ifs with hL
        · simp only [dif_pos hL]; congr 3; fin_cases j <;> rfl
        · simp
    · -- adjacent in tutteGraph G
      intro u
      rcases u with ⟨x | y, i⟩ | ⟨⟨e, b⟩ | ⟨x, j⟩⟩
      · have hp := (canon (Sum.inl x) (σ (Sum.inl x) i)).2
        dsimp only [build]
        rcases Finset.mem_union.mp hp with hE | hL
        · rcases Finset.mem_image.mp hE with ⟨e, he, hEq⟩
          rw [← hEq]
          exact ⟨(Sum.inl_ne_inr), Or.inl (Finset.mem_filter.mp he).2.1⟩
        · split_ifs at hL with hxL
          · simp at hL
          · rcases Finset.mem_image.mp hL with ⟨j, _, hEq⟩
            rw [← hEq]
            exact ⟨(Sum.inl_ne_inr), Or.inl rfl⟩
      · have hp := (canon (Sum.inr y) (σ (Sum.inr y) i)).2
        dsimp only [build]
        rcases Finset.mem_image.mp hp with ⟨e, he, hEq⟩
        rw [← hEq]
        exact ⟨(Sum.inl_ne_inr), Or.inl (Finset.mem_filter.mp he).2.1⟩
      · cases b
        · by_cases hF : e ∈ F <;> simp only [build, hF, ↓reduceDIte]
          · exact ⟨(fun h => Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inl rfl⟩
          · exact ⟨(Sum.inr_ne_inl), Or.inr rfl⟩
        · by_cases hF : e ∈ F <;> simp only [build, hF, ↓reduceDIte]
          · exact ⟨(fun h => Ne.symm Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), Or.inr rfl⟩
          · exact ⟨(Sum.inr_ne_inl), Or.inr rfl⟩
      · dsimp only [build]; split_ifs with hL
        · refine ⟨?_, Or.inl ⟨rfl, ?_⟩⟩
          · intro h; have := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2; fin_cases j <;> simp at this
          · fin_cases j <;> decide
        · exact ⟨(Sum.inr_ne_inl), Or.inr rfl⟩
    · -- tutteProject (build σ) = (F, L)
      ext e
      · simp only [tutteProject, Finset.mem_filter, Finset.mem_univ, true_and, build]
        by_cases hF : e ∈ F <;> simp [hF]
      · simp only [tutteProject, Finset.mem_filter, Finset.mem_univ, true_and, build]
        by_cases hL : e ∈ L <;> simp [hL]
  · -- Injective
    intro σ₁ _ σ₂ _ hEq
    funext v; ext i
    have h1 := congrFun hEq (Sum.inl (v, i))
    dsimp only [build] at h1
    have h2 : σ₁ v i = σ₂ v i := (canon v).injective (Subtype.ext h1)
    exact congrArg Fin.val h2
  · -- Surjective onto the fiber
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfPM, hfProj⟩
    rcases mem_perfectMatchings_iff.mp hfPM with ⟨hfinv, hfadj⟩
    have hF_iff : ∀ e : E, f (Sum.inr (Sum.inl (e, false))) = Sum.inr (Sum.inl (e, true)) ↔ e ∈ F := by
      intro e
      have := Finset.ext_iff.mp (congrArg Prod.fst hfProj) e
      simpa [tutteProject] using this
    have hL_iff : ∀ x : X, f (Sum.inr (Sum.inr (x, 0))) = Sum.inr (Sum.inr (x, 1)) ↔ x ∈ L := by
      intro x
      have := Finset.ext_iff.mp (congrArg Prod.snd hfProj) x
      simpa [tutteProject] using this
    -- For each v and i : Fin 3, f (Sum.inl (v, i)) ∈ Unm v!
    have hf_in_Unm : ∀ (v : X ⊕ Y) (i : Fin 3), f (Sum.inl (v, i)) ∈ Unm v := by
      intro v i
      have hadj := hfadj (Sum.inl (v, i))
      rcases v with x | y
      · rcases hadj with ⟨_, hrel | hrel⟩
        · cases hu : f (Sum.inl (Sum.inl x, i)) with
          | inl _ => simp [hu, tutteRel] at hrel
          | inr r =>
            cases r with
            | inl eb =>
              rcases eb with ⟨e, b⟩; cases b
              · simp only [hu, tutteRel] at hrel
                have heF : e ∉ F := by
                  intro hF
                  have hc := (hF_iff e).mpr hF
                  have h1 : f (Sum.inr (Sum.inl (e, false))) = Sum.inl (Sum.inl x, i) := by
                    rw [← hu, hfinv]
                  rw [hc] at h1; cases h1
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, heF⟩, rfl⟩)
              · simp [hu, tutteRel] at hrel
            | inr xj =>
              rcases xj with ⟨x', j⟩
              simp only [hu, tutteRel] at hrel; subst hrel
              have hxL : x ∉ L := by
                intro hL
                have hc0 := (hL_iff x).mpr hL
                have hc1 : f (Sum.inr (Sum.inr (x, 1))) = Sum.inr (Sum.inr (x, 0)) := by
                  rw [← hc0, hfinv]
                have h1 : f (Sum.inr (Sum.inr (x, j))) = Sum.inl (Sum.inl x, i) := by
                  rw [← hu, hfinv]
                have hj : j = 0 ∨ j = 1 := by omega
                rcases hj with rfl | rfl
                · rw [hc0] at h1; cases h1
                · rw [hc1] at h1; cases h1
              exact Finset.mem_union_right _ (by rw [if_neg hxL]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · cases hu : f (Sum.inl (Sum.inl x, i)) <;> simp [hu, tutteRel] at hrel
      · rcases hadj with ⟨_, hrel | hrel⟩
        · cases hu : f (Sum.inl (Sum.inr y, i)) with
          | inl _ => simp [hu, tutteRel] at hrel
          | inr r =>
            cases r with
            | inl eb =>
              rcases eb with ⟨e, b⟩; cases b
              · simp [hu, tutteRel] at hrel
              · simp only [hu, tutteRel] at hrel
                have heF : e ∉ F := by
                  intro hF
                  have hc : f (Sum.inr (Sum.inl (e, true))) = Sum.inr (Sum.inl (e, false)) := by
                    rw [← (hF_iff e).mpr hF, hfinv]
                  have h1 : f (Sum.inr (Sum.inl (e, true))) = Sum.inl (Sum.inr y, i) := by
                    rw [← hu, hfinv]
                  rw [hc] at h1; cases h1
                exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, heF⟩, rfl⟩
            | inr _ => simp [hu, tutteRel] at hrel
        · cases hu : f (Sum.inl (Sum.inr y, i)) <;> simp [hu, tutteRel] at hrel
    let σ_fn : ∀ v : X ⊕ Y, Fin 3 → Fin 3 := fun v i =>
      (canon v).symm ⟨f (Sum.inl (v, i)), hf_in_Unm v i⟩
    have hσ_inj : ∀ v : X ⊕ Y, Function.Injective (σ_fn v) := by
      intro v i₁ i₂ hEq
      have h1 := congrArg (canon v) hEq
      simp only [σ_fn, Equiv.apply_symm_apply, Subtype.mk.injEq] at h1
      have h2 := congrArg f h1
      rw [hfinv, hfinv] at h2
      exact (Prod.mk.inj (Sum.inl.inj h2)).2
    let σ : ∀ _ : X ⊕ Y, Equiv.Perm (Fin 3) := fun v =>
      Equiv.ofBijective (σ_fn v) ((Finite.injective_iff_bijective).mp (hσ_inj v))
    have recover (v : X ⊕ Y) (q : TutteVert X Y E) (hq : q ∈ Unm v) :
        Sum.inl (v, (σ v).symm ((canon v).symm ⟨q, hq⟩)) = f q := by
      let i := (σ v).symm ((canon v).symm ⟨q, hq⟩)
      have hi : (canon v).symm ⟨f (Sum.inl (v, i)), hf_in_Unm v i⟩ =
          (canon v).symm ⟨q, hq⟩ := (σ v).apply_symm_apply _
      have heq : f (Sum.inl (v, i)) = q := congrArg Subtype.val ((canon v).symm.injective hi)
      exact (hfinv _).symm.trans (congrArg f heq)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    funext u
    rcases u with ⟨v, i⟩ | ⟨⟨e, b⟩ | ⟨x, j⟩⟩
    · simp [build, σ, σ_fn]
    · cases b
      · by_cases hF : e ∈ F
        · simp [build, hF, (hF_iff e).mpr hF]
        · simp only [build, dif_neg hF]
          -- Show f (e, false) = Sum.inl (Sum.inl (G.left e), i₀)
          have hmem : Sum.inr (Sum.inl (e, false)) ∈ Unm (Sum.inl (G.left e)) :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hF⟩, rfl⟩)
          exact recover _ _ hmem
      · by_cases hF : e ∈ F
        · simp only [build, dif_pos hF]
          rw [← (hF_iff e).mpr hF, hfinv]
        · simp only [build, dif_neg hF]
          have hmem : Sum.inr (Sum.inl (e, true)) ∈ Unm (Sum.inr (G.right e)) :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hF⟩, rfl⟩
          exact recover _ _ hmem
    · by_cases hL : x ∈ L
      · simp only [build, dif_pos hL]
        fin_cases j
        · exact ((hL_iff x).mpr hL).symm
        · have hc0 := (hL_iff x).mpr hL
          have : f (Sum.inr (Sum.inr (x, 1))) = Sum.inr (Sum.inr (x, 0)) := by rw [← hc0, hfinv]
          exact this.symm
      · simp only [build, dif_neg hL]
        have hmem : Sum.inr (Sum.inr (x, j)) ∈ Unm (Sum.inl x) :=
          Finset.mem_union_right _ (by rw [if_neg hL]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact recover _ _ hmem

/-- Exact equivalence: `G⁺` has a `2`-factor iff `tutteGraph G` has a perfect matching. -/
theorem hasSpanningRegularPlus_two_iff_tutte (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    G.HasSpanningRegularPlus 2 ↔ (perfectMatchings (tutteGraph G)).Nonempty := by
  constructor
  · rintro ⟨F, L, hFY, hFX⟩
    have hcard := card_tutteProject_fiber G hG F L hFY hFX
    have hpos : 0 < ((perfectMatchings (tutteGraph G)).filter (fun f => tutteProject f = (F, L))).card := by
      rw [hcard]; positivity
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f, (Finset.mem_filter.mp hf).1⟩
  · rintro ⟨f, hf⟩
    exact ⟨(tutteProject f).1, (tutteProject f).2, tutteProject_is_two_factor G hG hf⟩

end TutteGadget

end PaletteIndexBiregular
