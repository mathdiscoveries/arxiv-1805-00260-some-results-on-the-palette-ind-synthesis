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
public import PaletteIndexBiregular.BridgeDegrees
public import PaletteIndexBiregular.BridgeConnectivity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 2: Exact `(3, 5)` Dichotomy, Infinite Bridge Family, and Tutte Reductions

Proves unconditionally in pure-kernel Lean 4:
1. **C2 (`theorem_2_exact_dichotomy`):** `š(G) ∈ {5, 6}`, `5`-color sufficiency, and full
   equivalence of `(i)` `š(G) = 5`, `(ii)` proper `5`-coloring with `5` palettes, `(iii-a)`
   spanning even cover, `(iii-b)` pairwise vertex-disjoint cycles covering `Y`, `(iii-c)` `2`-factor
   of `G⁺`, and `(iv)` Lovász's parity cut criterion `e_G(S, T) + q_odd(S, T) ≤ 2|S| + 3|T|`;
2. **C3 (`theorem_2_infinite_bridge_family`):** Infinite connected simple `(3, 5)`-biregular family
   `G^(t)` on `344 + 8t` vertices with exactly `5` pairwise vertex-disjoint bridges and `š(G^(t)) = 6`;
3. **C4 (`theorem_2_tutte_reduction_and_potential_bound`):** Tutte `8|V|`-vertex gadget,
   `6^|V|` fiber count over every `2`-factor of `G⁺`, and `Φ(M) ≤ 4|Y|`.
-/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 2: Infinite `1`-Bridge-Per-Vertex Family with `š(G) = 6` (`C3`) -/

section InfiniteBridgeFamily

set_option maxHeartbeats 3000000 in
/-- All properties of `familyGraph t` needed for C3 (`theorem_2_infinite_bridge_family`). -/
lemma familyGraph_properties (t : ℕ) :
    let G := familyGraph t
    G.IsSimple ∧ G.IsBiregular 3 5 ∧ G.toMultigraph.IsConnected ∧
    (∀ e : FamilyE t, G.toMultigraph.IsBridge e ↔
      ∃ j : Fin 5, e = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) ∧
    G.paletteIndex = 6 := by
  dsimp only
  let G := familyGraph t
  obtain ⟨hsimple,hbireg⟩ := familyGraph_degrees t
  obtain ⟨hconn,hbridges⟩ := familyGraph_connectivity t
  -- At least 25 odd components violate the Lovász bound of 23.
  have hpi6 : G.paletteIndex = 6 := by
    have hdich := theorem_2_exact_dichotomy_aux G hbireg
    rcases hdich.1 with h5 | h6
    · exfalso
      have hlov := hdich.2.2.2.2.2.2.mp h5
      let decX : DecidableEq (FamilyX t) := fun a b => propDecidable (a = b)
      let decY : DecidableEq (FamilyY t) := fun a b => propDecidable (a = b)
      let S : Finset (FamilyX t ⊕ FamilyY t) :=
        (Finset.univ : Finset (Fin 4)).image (fun i => Sum.inr (Sum.inl i))
      let T : Finset (FamilyX t ⊕ FamilyY t) :=
        (Finset.univ : Finset (Fin 5)).image (fun j => Sum.inr (Sum.inr (Sum.inl j)))
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩; simp at hEq
      have hScard : S.card = 4 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]; simp
      have hTcard : T.card = 5 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]; simp
      -- Each attachment to T labels a distinct component after removing both hub sets.
      let compOf : FamilyX t ⊕ FamilyY t → Option ((Fin 4 × Fin 5) ⊕ Fin 5)
        | Sum.inl (Sum.inl (i, j, _)) => some (Sum.inl (i, j))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, _)))) => some (Sum.inl (i, j))
        | Sum.inl (Sum.inr (Sum.inl (j, _))) => some (Sum.inr j)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, _))))) => some (Sum.inr j)
        | Sum.inl (Sum.inr (Sum.inr _)) => some (Sum.inr 0)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => some (Sum.inr 0)
        | _ => none
      let R := Finset.univ \ (S ∪ T)
      let remEdges : Finset (FamilyE t) := Finset.univ.filter (fun e =>
        Sum.inl (G.left e) ∈ R ∧ Sum.inr (G.right e) ∈ R)
      have hlabel (e : FamilyE t) (he : e ∈ remEdges) :
          compOf (G.toMultigraph.end1 e) = compOf (G.toMultigraph.end2 e) := by
        have hr := (Finset.mem_filter.mp he).2.2
        rcases e with ⟨i,j,a⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨j,a⟩ | j | ⟨s,a,b⟩
        · rfl
        · simp [R, S, G, familyGraph] at hr
        · simp [R, T, G, familyGraph] at hr
        · dsimp only [G, familyGraph, BipMultigraph.toMultigraph, compOf]
          split_ifs with h
          · exact congrArg (fun z : Fin 5 => some (Sum.inr z : (Fin 4 × Fin 5) ⊕ Fin 5)) h.1
          · rfl
        · simp [R, T, G, familyGraph] at hr
        · dsimp only [G, familyGraph, BipMultigraph.toMultigraph, compOf]
          split_ifs <;> rfl
      have hrem_pres : ∀ {u v}, G.toMultigraph.ReachableIn remEdges u v → compOf u = compOf v := by
        intro u v hr
        induction hr with
        | refl => rfl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ih.trans (hlabel e he)
          · exact ih.trans (hlabel e he).symm
      let attach : (Fin 4 × Fin 5) ⊕ Fin 5 → FamilyE t
        | Sum.inl (i,j) => Sum.inr (Sum.inr (Sum.inl (i,j)))
        | Sum.inr j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      let rep := fun k => (Sum.inl (G.left (attach k)) : FamilyX t ⊕ FamilyY t)
      have hrep : ∀ k, rep k ∈ R := by
        rintro (⟨i,j⟩ | j) <;> simp [rep, R, S, T]
      have htag : ∀ k, compOf (rep k) = some k := by
        rintro (⟨i,j⟩ | j) <;> rfl
      have hT : ∀ k, (Sum.inr (G.right (attach k)) : FamilyX t ⊕ FamilyY t) ∈ T := by
        rintro (⟨i,j⟩ | j) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have honly (e : FamilyE t) (he : (Sum.inr (G.right e) : FamilyX t ⊕ FamilyY t) ∈ T) :
          ∃ k, e = attach k := by
        rcases e with ⟨i,j,a⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨j,a⟩ | j | ⟨s,a,b⟩
        · simp [T,G,familyGraph] at he
        · simp [T,G,familyGraph] at he
        · exact ⟨Sum.inl (i,j), rfl⟩
        · dsimp only [G,familyGraph] at he; split_ifs at he <;> simp [T] at he
        · exact ⟨Sum.inr j, rfl⟩
        · dsimp only [G,familyGraph] at he; split_ifs at he <;> simp [T] at he
      let Ccomp := fun k => R.filter (fun u => G.toMultigraph.ReachableIn remEdges (rep k) u)
      have hroot : ∀ k, rep k ∈ Ccomp k := fun k =>
        Finset.mem_filter.mpr ⟨hrep k, Relation.ReflTransGen.refl⟩
      have hsep {k l} (h : rep l ∈ Ccomp k) : k = l := by
        have hkl := hrem_pres (Finset.mem_filter.mp h).2
        rw [htag, htag] at hkl
        exact Option.some.inj hkl
      have hC_inj : Function.Injective Ccomp := fun k l h => hsep (by rw [h]; exact hroot l)
      have hC_in_rem : ∀ k, Ccomp k ∈ G.remComponents S T := by
        intro k
        unfold BipMultigraph.remComponents
        exact Finset.mem_image.mpr ⟨rep k, hrep k, rfl⟩
      have hC_odd : ∀ k, Odd (G.cutEdges (Ccomp k) T) := by
        intro k
        suffices G.cutEdges (Ccomp k) T = 1 by rw [this]; exact ⟨0, rfl⟩
        unfold BipMultigraph.cutEdges
        apply Finset.card_eq_one.mpr
        refine ⟨attach k, ?_⟩
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (⟨hc,ht⟩ | ⟨ht,_⟩)
          · obtain ⟨l,rfl⟩ := honly e ht
            exact congrArg attach (hsep hc).symm
          · simp [T] at ht
        · rintro rfl
          exact Or.inl ⟨hroot k, hT k⟩
      have hq_ge25 : 25 ≤ G.qOdd S T := by
        unfold BipMultigraph.qOdd
        have hsub : (Finset.univ : Finset ((Fin 4 × Fin 5) ⊕ Fin 5)).image Ccomp ⊆
            (G.remComponents S T).filter (fun C => Odd (G.cutEdges C T)) := by
          intro C hC; rcases Finset.mem_image.mp hC with ⟨k, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨hC_in_rem k, hC_odd k⟩
        calc 25 = (Finset.univ : Finset ((Fin 4 × Fin 5) ⊕ Fin 5)).card := by simp
          _ = ((Finset.univ : Finset ((Fin 4 × Fin 5) ⊕ Fin 5)).image Ccomp).card :=
                (Finset.card_image_of_injective _ hC_inj).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hcut := hlov S T hdisj
      omega
    · exact h6
  exact ⟨hsimple, hbireg, hconn, hbridges, hpi6⟩

/-- **C3 (Theorem 2(3)):** Infinite connected simple `(3, 5)`-biregular family on `344 + 8t`
vertices with exactly `5` pairwise vertex-disjoint bridges and `š(G) = 6`. -/
theorem theorem_2_infinite_bridge_family_aux (t : ℕ) :
    ∃ G : BipMultigraph (Fin (215 + 5 * t)) (Fin (129 + 3 * t)) (Fin (645 + 15 * t)),
      G.IsSimple ∧ G.IsBiregular 3 5 ∧ G.toMultigraph.IsConnected ∧
      G.toMultigraph.bridges.card = 5 ∧
      (∀ e₁ ∈ G.toMultigraph.bridges, ∀ e₂ ∈ G.toMultigraph.bridges, e₁ ≠ e₂ →
        G.left e₁ ≠ G.left e₂ ∧ G.right e₁ ≠ G.right e₂) ∧
      G.paletteIndex = 6 := by
  have hXcard : Fintype.card (FamilyX t) = 215 + 5 * t := by
    simp only [FamilyX, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hYcard : Fintype.card (FamilyY t) = 129 + 3 * t := by
    simp only [FamilyY, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hEcard : Fintype.card (FamilyE t) = 645 + 15 * t := by
    simp only [FamilyE, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  let eX : FamilyX t ≃ Fin (215 + 5 * t) := Fintype.equivFinOfCardEq hXcard
  let eY : FamilyY t ≃ Fin (129 + 3 * t) := Fintype.equivFinOfCardEq hYcard
  let eE : FamilyE t ≃ Fin (645 + 15 * t) := Fintype.equivFinOfCardEq hEcard
  let G0 := familyGraph t
  let G' : BipMultigraph (Fin (215 + 5 * t)) (Fin (129 + 3 * t)) (Fin (645 + 15 * t)) :=
    ⟨fun e => eX (G0.left (eE.symm e)), fun e => eY (G0.right (eE.symm e))⟩
  obtain ⟨hsimp0, hbireg0, hconn0, hbr0, hpi0⟩ := familyGraph_properties t
  obtain ⟨htS, htB, htC, htP⟩ := transport_bip_properties G0 eX eY eE
  obtain ⟨htBr_iff, htBr_card⟩ := transport_bip_bridges G0 eX eY eE
  have hbr0_eq : G0.toMultigraph.bridges =
      (Finset.univ : Finset (Fin 5)).image (fun j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) := by
    ext e; simp only [Multigraph.bridges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change (familyGraph t).toMultigraph.IsBridge e ↔ _; rw [hbr0]; exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  have hbr0_card : G0.toMultigraph.bridges.card = 5 := by
    rw [hbr0_eq, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]; simp
  refine ⟨G', htS.mp hsimp0, (htB 3 5).mp hbireg0, htC.mp hconn0, htBr_card.trans hbr0_card, ?_,
    htP.symm.trans hpi0⟩
  intro e₁ he₁ e₂ he₂ hne
  have h1 : G0.toMultigraph.IsBridge (eE.symm e₁) :=
    (htBr_iff (eE.symm e₁)).mp (by simpa using (Finset.mem_filter.mp he₁).2)
  have h2 : G0.toMultigraph.IsBridge (eE.symm e₂) :=
    (htBr_iff (eE.symm e₂)).mp (by simpa using (Finset.mem_filter.mp he₂).2)
  rcases (hbr0 _).mp h1 with ⟨j₁, hj₁⟩
  rcases (hbr0 _).mp h2 with ⟨j₂, hj₂⟩
  have hjne : j₁ ≠ j₂ := fun h => hne (eE.symm.injective (hj₁.trans (h ▸ hj₂.symm)))
  constructor
  · intro hL
    have hL0 := eX.injective hL
    rw [hj₁, hj₂] at hL0
    simp only [G0, familyGraph, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hL0
    exact hjne hL0.1
  · intro hR
    have hR0 := eY.injective hR
    rw [hj₁, hj₂] at hR0
    simp only [G0, familyGraph, Sum.inr.injEq, Sum.inl.injEq] at hR0
    exact hjne hR0

end InfiniteBridgeFamily

end PaletteIndexBiregular
