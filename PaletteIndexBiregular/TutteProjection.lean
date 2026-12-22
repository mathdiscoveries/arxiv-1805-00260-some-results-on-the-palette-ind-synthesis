/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.OddComponents
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Projecting a perfect matching of the Tutte gadget onto a spanning 2-factor -/

@[expose] public section

namespace PaletteIndexBiregular
open Classical

section TutteGadget

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

lemma mem_perfectMatchings_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {f : V → V} :
    f ∈ perfectMatchings H ↔ (∀ v, f (f v) = v) ∧ ∀ v, H.Adj v (f v) := by
  simp only [perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_tutteVert (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    Fintype.card (TutteVert X Y E) = 8 * (Fintype.card X + Fintype.card Y) := by
  have ⟨hE1, hE2⟩ := biregular_edge_count G hG
  simp only [TutteVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Every perfect matching of `tutteGraph G` projects onto a `2`-factor `(F, L)` of `G⁺`. -/
lemma tutteProject_is_two_factor (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {f : TutteVert X Y E → TutteVert X Y E} (hf : f ∈ perfectMatchings (tutteGraph G)) :
    let fl := tutteProject f
    (∀ y : Y, G.subDegR fl.1 y = 2) ∧
    (∀ x : X, G.subDegL fl.1 x + (if x ∈ fl.2 then 2 else 0) = 2) := by
  rcases mem_perfectMatchings_iff.mp hf with ⟨hfinv, hfadj⟩
  -- Helper: classify adjacencies of every vertex type in tutteGraph G
  have hY_ports : ∀ y : Y, ∀ i : Fin 3,
      ∃ e : E, G.right e = y ∧ f (Sum.inl (Sum.inr y, i)) = Sum.inr (Sum.inl (e, true)) := by
    intro y i
    have hadj := hfadj (Sum.inl (Sum.inr y, i))
    rcases hadj with ⟨_, hrel | hrel⟩
    · cases hv : f (Sum.inl (Sum.inr y, i)) with
      | inl _ => simp [hv, tutteRel] at hrel
      | inr r =>
        cases r with
        | inl eb =>
          rcases eb with ⟨e, b⟩
          cases b
          · simp [hv, tutteRel] at hrel
          · simp only [hv, tutteRel] at hrel
            exact ⟨e, hrel, rfl⟩
        | inr _ => simp [hv, tutteRel] at hrel
    · cases hv : f (Sum.inl (Sum.inr y, i)) <;> simp [hv, tutteRel] at hrel
  have hX_ports : ∀ x : X, ∀ i : Fin 3,
      (∃ e : E, G.left e = x ∧ f (Sum.inl (Sum.inl x, i)) = Sum.inr (Sum.inl (e, false))) ∨
      (∃ j : Fin 2, f (Sum.inl (Sum.inl x, i)) = Sum.inr (Sum.inr (x, j))) := by
    intro x i
    have hadj := hfadj (Sum.inl (Sum.inl x, i))
    rcases hadj with ⟨_, hrel | hrel⟩
    · cases hv : f (Sum.inl (Sum.inl x, i)) with
      | inl _ => simp [hv, tutteRel] at hrel
      | inr r =>
        cases r with
        | inl eb =>
          rcases eb with ⟨e, b⟩
          cases b
          · simp only [hv, tutteRel] at hrel
            exact Or.inl ⟨e, hrel, rfl⟩
          · simp [hv, tutteRel] at hrel
        | inr xj =>
          rcases xj with ⟨x', j⟩
          simp only [hv, tutteRel] at hrel
          subst hrel
          exact Or.inr ⟨j, rfl⟩
    · cases hv : f (Sum.inl (Sum.inl x, i)) <;> simp [hv, tutteRel] at hrel
  have hE_true : ∀ e : E,
      f (Sum.inr (Sum.inl (e, true))) = Sum.inr (Sum.inl (e, false)) ∨
      ∃ i : Fin 3, f (Sum.inr (Sum.inl (e, true))) = Sum.inl (Sum.inr (G.right e), i) := by
    intro e
    have hadj := hfadj (Sum.inr (Sum.inl (e, true)))
    rcases hadj with ⟨_, hrel | hrel⟩
    · cases hv : f (Sum.inr (Sum.inl (e, true))) <;> simp [hv, tutteRel] at hrel
    · cases hv : f (Sum.inr (Sum.inl (e, true))) with
      | inl vi =>
        rcases vi with ⟨x | y, i⟩
        · simp [hv, tutteRel] at hrel
        · simp only [hv, tutteRel] at hrel; right; exact ⟨i, by rw [hrel]⟩
      | inr r =>
        cases r with
        | inl eb =>
          rcases eb with ⟨e', b⟩; cases b
          · simp only [hv, tutteRel] at hrel; left; rw [hrel]
          · simp [hv, tutteRel] at hrel
        | inr _ => simp [hv, tutteRel] at hrel
  have hE_false : ∀ e : E,
      f (Sum.inr (Sum.inl (e, false))) = Sum.inr (Sum.inl (e, true)) ∨
      ∃ i : Fin 3, f (Sum.inr (Sum.inl (e, false))) = Sum.inl (Sum.inl (G.left e), i) := by
    intro e
    have hadj := hfadj (Sum.inr (Sum.inl (e, false)))
    rcases hadj with ⟨_, hrel | hrel⟩
    · cases hv : f (Sum.inr (Sum.inl (e, false))) with
      | inl _ => simp [hv, tutteRel] at hrel
      | inr r =>
        cases r with
        | inl eb =>
          rcases eb with ⟨e', b⟩; cases b
          · simp [hv, tutteRel] at hrel
          · simp only [hv, tutteRel] at hrel; left; rw [hrel]
        | inr _ => simp [hv, tutteRel] at hrel
    · cases hv : f (Sum.inr (Sum.inl (e, false))) with
      | inl vi =>
        rcases vi with ⟨x | y, i⟩
        · simp only [hv, tutteRel] at hrel; right; exact ⟨i, by rw [hrel]⟩
        · simp [hv, tutteRel] at hrel
      | inr _ => simp [hv, tutteRel] at hrel
  have hLoop : ∀ (x : X) (j : Fin 2),
      f (Sum.inr (Sum.inr (x, j))) = Sum.inr (Sum.inr (x, 1 - j)) ∨
      ∃ i : Fin 3, f (Sum.inr (Sum.inr (x, j))) = Sum.inl (Sum.inl x, i) := by
    intro x j
    have hadj := hfadj (Sum.inr (Sum.inr (x, j)))
    rcases hadj with ⟨_, hrel | hrel⟩
    · cases hv : f (Sum.inr (Sum.inr (x, j))) with
      | inl _ => simp [hv, tutteRel] at hrel
      | inr r =>
        cases r with
        | inl _ => simp [hv, tutteRel] at hrel
        | inr xk =>
          rcases xk with ⟨x', k⟩
          simp only [hv, tutteRel] at hrel
          rcases hrel with ⟨rfl, hne⟩
          left; congr 3; fin_cases j <;> fin_cases k <;> simp_all
    · cases hv : f (Sum.inr (Sum.inr (x, j))) with
      | inl vi =>
        rcases vi with ⟨x' | y, i⟩
        · simp only [hv, tutteRel] at hrel; right; exact ⟨i, by rw [hrel]⟩
        · simp [hv, tutteRel] at hrel
      | inr r =>
        cases r with
        | inl _ => simp [hv, tutteRel] at hrel
        | inr xk =>
          rcases xk with ⟨x', k⟩
          simp only [hv, tutteRel] at hrel
          rcases hrel with ⟨rfl, hne⟩
          left; congr 3; fin_cases j <;> fin_cases k <;> simp_all
  constructor
  · -- At each y : Y, 5 incident edges = 3 matched to internals + 2 matched across to (e, false)
    intro y
    let incY := Finset.univ.filter (fun e : E => G.right e = y)
    let intY := incY.filter (fun e : E => ∃ i : Fin 3, f (Sum.inr (Sum.inl (e, true))) = Sum.inl (Sum.inr y, i))
    let extY := incY.filter (fun e : E => f (Sum.inr (Sum.inl (e, false))) = Sum.inr (Sum.inl (e, true)))
    have hcard_inc : incY.card = 5 := hG.2.2.2 y
    have hcard_int : intY.card = 3 := by
      refine Eq.trans ?_ (Fintype.card_fin 3)
      symm
      refine Finset.card_bij (fun i _ => (hY_ports y i).choose) ?_ ?_ ?_
      · intro i _
        have hs := (hY_ports y i).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, i, ?_⟩
        rw [← hs.2, hfinv]
      · intro i₁ _ i₂ _ hEq
        have h1 := (hY_ports y i₁).choose_spec.2
        have h2 := (hY_ports y i₂).choose_spec.2
        rw [hEq] at h1
        have h3 := congrArg f (h1.trans h2.symm)
        rw [hfinv, hfinv] at h3
        exact (Prod.mk.inj (Sum.inl.inj h3)).2
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨_, i, hi⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        have h1 := (hY_ports y i).choose_spec.2
        have h2 : f (Sum.inl (Sum.inr y, i)) = Sum.inr (Sum.inl (e, true)) := by
          rw [← hi, hfinv]
        exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (h1.symm.trans h2)))).1
    have hpart : incY = intY ∪ extY := by
      ext e
      simp only [intY, extY, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases hE_true e with hcross | ⟨i, hi⟩
        · right; exact ⟨he, by rw [← hcross, hfinv]⟩
        · left; exact ⟨he, i, by rw [(Finset.mem_filter.mp he).2] at hi; exact hi⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint intY extY := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨i, hi⟩
      have hcross : f (Sum.inr (Sum.inl (e, true))) = Sum.inr (Sum.inl (e, false)) := by
        rw [← (Finset.mem_filter.mp h2).2, hfinv]
      rw [hi] at hcross; cases hcross
    have hEqExt : extY = (tutteProject f).1.filter (fun e => G.right e = y) := by
      ext e; simp [extY, incY, tutteProject]; tauto
    unfold BipMultigraph.subDegR
    rw [← hEqExt]
    have hsum : incY.card = intY.card + extY.card := by rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  · -- At each x : X, 5 ports (3 edges + 2 loop ports) = 3 matched to internals + 2 matched externally
    intro x
    let portsX : Finset (E ⊕ Fin 2) :=
      (Finset.univ.filter (fun e : E => G.left e = x)).image Sum.inl ∪
      (Finset.univ : Finset (Fin 2)).image Sum.inr
    have hcard_ports : portsX.card = 5 := by
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
        have hx3 : (Finset.univ.filter (fun e : E => G.left e = x)).card = 3 := hG.2.2.1 x
        simp [hx3]
      · rw [Finset.disjoint_left]; intro p h1 h2; cases p <;> simp at h1 h2
    let toV : E ⊕ Fin 2 → TutteVert X Y E := fun
      | Sum.inl e => Sum.inr (Sum.inl (e, false))
      | Sum.inr j => Sum.inr (Sum.inr (x, j))
    let intX := portsX.filter (fun p => ∃ i : Fin 3, f (toV p) = Sum.inl (Sum.inl x, i))
    let extX := portsX.filter (fun p => ¬ ∃ i : Fin 3, f (toV p) = Sum.inl (Sum.inl x, i))
    have hcard_int : intX.card = 3 := by
      refine Eq.trans ?_ (Fintype.card_fin 3)
      symm
      let toPort : Fin 3 → E ⊕ Fin 2 := fun i =>
        if h : ∃ e : E, G.left e = x ∧ f (Sum.inl (Sum.inl x, i)) = Sum.inr (Sum.inl (e, false))
        then Sum.inl h.choose
        else Sum.inr ((hX_ports x i).resolve_left h).choose
      have htoV : ∀ i : Fin 3, toV (toPort i) = f (Sum.inl (Sum.inl x, i)) := by
        intro i; dsimp only [toPort]; split_ifs with h
        · exact h.choose_spec.2.symm
        · exact ((hX_ports x i).resolve_left h).choose_spec.symm
      refine Finset.card_bij (fun i _ => toPort i) ?_ ?_ ?_
      · intro i _
        refine Finset.mem_filter.mpr ⟨?_, i, by rw [htoV i, hfinv]⟩
        dsimp only [toPort]; split_ifs with h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.choose,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.1⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · intro i₁ _ i₂ _ hEq
        have h1 := congrArg toV hEq
        rw [htoV i₁, htoV i₂] at h1
        have h2 := congrArg f h1
        rw [hfinv, hfinv] at h2
        exact (Prod.mk.inj (Sum.inl.inj h2)).2
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpMem, i, hi⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        have h1 : toV (toPort i) = toV p := by rw [htoV i, ← hi, hfinv]
        have hinj : Function.Injective toV := by
          intro a b heq
          cases a <;> cases b <;> simpa [toV] using heq
        exact hinj h1
    have hcard_ext : extX.card = 2 := by
      have hpart : portsX = intX ∪ extX := by
        ext p; simp only [intX, extX, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint intX extX := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsum : portsX.card = intX.card + extX.card := by rw [hpart, Finset.card_union_of_disjoint hdisj]
      omega
    -- Compute extX.card = subDegL F x + (if x ∈ L then 2 else 0)!
    have hloop_iff : (Sum.inr (0 : Fin 2) ∈ extX ↔ x ∈ (tutteProject f).2) ∧
        (Sum.inr (1 : Fin 2) ∈ extX ↔ x ∈ (tutteProject f).2) := by
      have h0mem : Sum.inr (0 : Fin 2) ∈ portsX :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h1mem : Sum.inr (1 : Fin 2) ∈ portsX :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      constructor
      · simp only [extX, Finset.mem_filter, h0mem, true_and, toV, tutteProject, Finset.mem_univ]
        constructor
        · intro hno
          rcases hLoop x 0 with h0 | ⟨i, hi⟩
          · exact h0
          · exact False.elim (hno ⟨i, hi⟩)
        · intro h0 ⟨i, hi⟩; rw [h0] at hi; cases hi
      · simp only [extX, Finset.mem_filter, h1mem, true_and, toV, tutteProject, Finset.mem_univ]
        constructor
        · intro hno
          rcases hLoop x 1 with h1 | ⟨i, hi⟩
          · have h1' : f (Sum.inr (Sum.inr (x, 1))) = Sum.inr (Sum.inr (x, 0)) := h1
            rw [← h1', hfinv]
          · exact False.elim (hno ⟨i, hi⟩)
        · intro h0 ⟨i, hi⟩
          have h1 : f (Sum.inr (Sum.inr (x, 1))) = Sum.inr (Sum.inr (x, 0)) := by rw [← h0, hfinv]
          rw [h1] at hi; cases hi
    have hext_eq : extX =
        ((tutteProject f).1.filter (fun e => G.left e = x)).image Sum.inl ∪
        (if x ∈ (tutteProject f).2 then (Finset.univ : Finset (Fin 2)).image Sum.inr else ∅) := by
      ext p
      rcases p with e | j
      · simp only [extX, portsX, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Sum.inl.injEq, reduceCtorEq, exists_false, or_false,
          exists_eq_right, toV, tutteProject]
        constructor
        · rintro ⟨heL, hno⟩
          refine Or.inl ⟨?_, heL⟩
          rcases hE_false e with hcross | ⟨i, hi⟩
          · exact hcross
          · exact False.elim (hno ⟨i, by rw [heL] at hi; exact hi⟩)
        · rintro (⟨hcross, heL⟩ | hbad)
          · exact ⟨heL, fun ⟨i, hi⟩ => by rw [hcross] at hi; cases hi⟩
          · split_ifs at hbad <;> simp at hbad
      · have hj : j = 0 ∨ j = 1 := by omega
        rcases hj with rfl | rfl
        · rw [hloop_iff.1]
          by_cases hL : x ∈ (tutteProject f).2 <;> simp [hL]
        · rw [hloop_iff.2]
          by_cases hL : x ∈ (tutteProject f).2 <;> simp [hL]
    have hdisj2 : Disjoint (((tutteProject f).1.filter (fun e => G.left e = x)).image Sum.inl)
        (if x ∈ (tutteProject f).2 then (Finset.univ : Finset (Fin 2)).image Sum.inr else ∅) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      split_ifs at h2 <;> cases p <;> simp at h1 h2
    rw [hext_eq, Finset.card_union_of_disjoint hdisj2,
        Finset.card_image_of_injective _ Sum.inl_injective] at hcard_ext
    split_ifs at hcard_ext with hL
    · rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard_ext
      simp only [Finset.card_univ, Fintype.card_fin] at hcard_ext
      simpa [BipMultigraph.subDegL, hL] using hcard_ext
    · simp only [Finset.card_empty, add_zero] at hcard_ext
      simpa [BipMultigraph.subDegL, hL] using hcard_ext

end TutteGadget

end PaletteIndexBiregular
