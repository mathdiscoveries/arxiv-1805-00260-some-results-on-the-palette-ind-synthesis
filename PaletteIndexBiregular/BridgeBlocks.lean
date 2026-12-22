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
public import PaletteIndexBiregular.Dichotomy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Bridge blocks and connectivity after deleting an edge -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 2: Infinite `1`-Bridge-Per-Vertex Family with `š(G) = 6` (`C3`) -/

section InfiniteBridgeFamily

set_option maxHeartbeats 2400000

/-- Transport bridge properties along equivalences on `X`, `Y`, `E`. -/
lemma transport_bip_bridges {X₁ Y₁ E₁ X₂ Y₂ E₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype E₁] [Fintype X₂] [Fintype Y₂] [Fintype E₂]
    (G : BipMultigraph X₁ Y₁ E₁) (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eE : E₁ ≃ E₂) :
    let G' : BipMultigraph X₂ Y₂ E₂ :=
      ⟨fun e => eX (G.left (eE.symm e)), fun e => eY (G.right (eE.symm e))⟩
    (∀ e : E₁, G'.toMultigraph.IsBridge (eE e) ↔ G.toMultigraph.IsBridge e) ∧
    G'.toMultigraph.bridges.card = G.toMultigraph.bridges.card := by
  dsimp only
  let G' : BipMultigraph X₂ Y₂ E₂ :=
    ⟨fun e => eX (G.left (eE.symm e)), fun e => eY (G.right (eE.symm e))⟩
  let eV : X₁ ⊕ Y₁ ≃ X₂ ⊕ Y₂ := Equiv.sumCongr eX eY
  have hadj : ∀ (F : Finset E₁) (u v : X₁ ⊕ Y₁),
      G.toMultigraph.AdjIn F u v ↔ G'.toMultigraph.AdjIn (F.image eE) (eV u) (eV v) := by
    intro F u v; constructor
    · rintro ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨eE e, Finset.mem_image_of_mem eE heF,
          Or.inl ⟨by simp [G', eV, BipMultigraph.toMultigraph], by simp [G', eV, BipMultigraph.toMultigraph]⟩⟩
      · exact ⟨eE e, Finset.mem_image_of_mem eE heF,
          Or.inr ⟨by simp [G', eV, BipMultigraph.toMultigraph], by simp [G', eV, BipMultigraph.toMultigraph]⟩⟩
    · rintro ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rcases Finset.mem_image.mp he' with ⟨e, heF, rfl⟩
        refine ⟨e, heF, Or.inl ⟨eV.injective ?_, eV.injective ?_⟩⟩
        · simpa [G', eV, BipMultigraph.toMultigraph] using h1
        · simpa [G', eV, BipMultigraph.toMultigraph] using h2
      · rcases Finset.mem_image.mp he' with ⟨e, heF, rfl⟩
        refine ⟨e, heF, Or.inr ⟨eV.injective ?_, eV.injective ?_⟩⟩
        · simpa [G', eV, BipMultigraph.toMultigraph] using h1
        · simpa [G', eV, BipMultigraph.toMultigraph] using h2
  have hreach : ∀ (F : Finset E₁) (u v : X₁ ⊕ Y₁),
      G.toMultigraph.ReachableIn F u v ↔ G'.toMultigraph.ReachableIn (F.image eE) (eV u) (eV v) := by
    intro F u v; constructor
    · intro hr; induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj F _ _).mp hstep)
    · intro hr
      have hback : ∀ a b, G'.toMultigraph.ReachableIn (F.image eE) a b →
          G.toMultigraph.ReachableIn F (eV.symm a) (eV.symm b) := by
        intro a b h'; induction h' with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ((hadj F _ _).mpr ?_)
          simpa using hstep
      simpa using hback _ _ hr
  have hbr : ∀ e : E₁, G'.toMultigraph.IsBridge (eE e) ↔ G.toMultigraph.IsBridge e := by
    intro e
    unfold Multigraph.IsBridge
    have herase : (Finset.univ : Finset E₂).erase (eE e) =
        ((Finset.univ : Finset E₁).erase e).image eE := by
      ext e'; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      constructor
      · intro hne; exact ⟨eE.symm e', fun h => hne (by rw [← h, eE.apply_symm_apply]), eE.apply_symm_apply _⟩
      · rintro ⟨a, ha, rfl⟩; exact fun h => ha (eE.injective h)
    have h1 : G'.toMultigraph.end1 (eE e) = eV (G.toMultigraph.end1 e) := by
      simp [G', eV, BipMultigraph.toMultigraph]
    have h2 : G'.toMultigraph.end2 (eE e) = eV (G.toMultigraph.end2 e) := by
      simp [G', eV, BipMultigraph.toMultigraph]
    rw [herase, h1, h2, ← hreach]
  refine ⟨hbr, ?_⟩
  unfold Multigraph.bridges
  refine Finset.card_bij (fun e' _ => eE.symm e') ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
  · intro e' he'
    have h1 : G'.toMultigraph.IsBridge (eE (eE.symm e')) := by simpa using (Finset.mem_filter.mp he').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbr (eE.symm e')).mp h1⟩
  · intro e he
    exact ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbr e).mpr (Finset.mem_filter.mp he).2⟩, by simp⟩

/-- Concrete `20`-edge list for the `7 × 4` block `C_0` (first edge `(0, 1)` is the splice edge). -/
def c0Edges : Fin 20 → Fin 7 × Fin 4
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3)
  | 3  => (1, 0) | 4  => (1, 2) | 5  => (1, 3)
  | 6  => (2, 0) | 7  => (2, 1) | 8  => (2, 3)
  | 9  => (3, 0) | 10 => (3, 1) | 11 => (3, 3)
  | 12 => (4, 0) | 13 => (4, 1) | 14 => (4, 2)
  | 15 => (5, 0) | 16 => (5, 1) | 17 => (5, 2)
  | 18 => (6, 2) | _ => (6, 3)

/-- Concrete `25`-edge list for the `9 × 5` block `D_0`. -/
def d0Edges : Fin 25 → Fin 9 × Fin 5
  | 0  => (0, 2) | 1  => (0, 3) | 2  => (0, 4)
  | 3  => (1, 0) | 4  => (1, 1) | 5  => (1, 4)
  | 6  => (2, 1) | 7  => (2, 2) | 8  => (2, 3)
  | 9  => (3, 0) | 10 => (3, 3) | 11 => (3, 4)
  | 12 => (4, 0) | 13 => (4, 1) | 14 => (4, 2)
  | 15 => (5, 2) | 16 => (5, 3) | 17 => (5, 4)
  | 18 => (6, 0) | 19 => (6, 1) | 20 => (6, 4)
  | 21 => (7, 2) | 22 => (7, 3)
  | 23 => (8, 0) | _ => (8, 1)

lemma c0Edges_inj : Function.Injective c0Edges := by decide

lemma c0Edges_degL : ∀ x : Fin 7,
    (Finset.univ.filter (fun e : Fin 20 => (c0Edges e).1 = x)).card =
      if x = 6 then 2 else 3 := by decide

lemma c0Edges_degR : ∀ y : Fin 4,
    (Finset.univ.filter (fun e : Fin 20 => (c0Edges e).2 = y)).card = 5 := by decide

/-- Every pair of `Y`-vertices in `C_0` has `≥ 3` common neighbors in `X_0` (so `C_0` is
`2`-edge-connected, and even `C_0 - {e₀}` leaves `≥ 2` common neighbors for every pair!). -/
lemma c0_common_nbrs_ge3 : ∀ y₁ y₂ : Fin 4,
    3 ≤ (Finset.univ.filter (fun x : Fin 7 =>
      (∃ e₁ : Fin 20, c0Edges e₁ = (x, y₁)) ∧
      (∃ e₂ : Fin 20, c0Edges e₂ = (x, y₂)))).card := by decide

lemma d0Edges_inj : Function.Injective d0Edges := by decide

lemma d0Edges_degL : ∀ x : Fin 9,
    (Finset.univ.filter (fun e : Fin 25 => (d0Edges e).1 = x)).card =
      if x = 7 ∨ x = 8 then 2 else 3 := by decide

lemma d0Edges_degR : ∀ y : Fin 5,
    (Finset.univ.filter (fun e : Fin 25 => (d0Edges e).2 = y)).card = 5 := by decide

/-- Consecutive pairs `(y, y + 1 mod 5)` in `D_0` share `≥ 2` common neighbors in `X_D`. -/
lemma d0_cycle_common_nbrs_ge2 : ∀ y : Fin 5,
    2 ≤ (Finset.univ.filter (fun x : Fin 9 =>
      (∃ e₁ : Fin 25, d0Edges e₁ = (x, y)) ∧
      (∃ e₂ : Fin 25, d0Edges e₂ = (x, ⟨(y.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩)))).card := by
  decide

/-- Structured left-vertex type for `G^(t)`: `|X_t| = 180 + 35 + 5t = 215 + 5t`. -/
abbrev FamilyX (t : ℕ) := (Fin 4 × Fin 5 × Fin 9) ⊕ (Fin 5 × Fin 7) ⊕ (Fin t × Fin 5)

/-- Structured right-vertex type for `G^(t)`: `|Y_t| = 4 + 5 + 100 + 20 + 3t = 129 + 3t`. -/
abbrev FamilyY (t : ℕ) :=
  Fin 4 ⊕ Fin 5 ⊕ (Fin 4 × Fin 5 × Fin 5) ⊕ (Fin 5 × Fin 4) ⊕ (Fin t × Fin 3)

/-- Structured edge type for `G^(t)`: `|E_t| = 500 + 20 + 20 + 100 + 5 + 15t = 645 + 15t`. -/
abbrev FamilyE (t : ℕ) :=
  (Fin 4 × Fin 5 × Fin 25) ⊕
  (Fin 4 × Fin 5) ⊕
  (Fin 4 × Fin 5) ⊕
  (Fin 5 × Fin 20) ⊕
  Fin 5 ⊕
  (Fin t × Fin 5 × Fin 3)

/-- Explicit `(3, 5)`-biregular multigraph `G^(t)` on the structured types.
When `t = 0`, edge `c0(0, 0)` stays `(cX(0, 0), cY(0, 1))`; when `t ≥ 1`, edge `c0(0, 0)` goes to
`kY(0, 0)`, edge `k(s, 0, 0)` goes to `kY(s + 1, 0)` for `s + 1 < t`, and `k(t - 1, 0, 0)` goes to
`cY(0, 1)`. -/
def familyGraph (t : ℕ) : BipMultigraph (FamilyX t) (FamilyY t) (FamilyE t) where
  left
    | Sum.inl (i, j, e) => Sum.inl (i, j, (d0Edges e).1)
    | Sum.inr (Sum.inl (i, j)) => Sum.inl (i, j, 7)
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => Sum.inl (i, j, 8)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e)))) => Sum.inr (Sum.inl (j, (c0Edges e).1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => Sum.inr (Sum.inl (j, 6))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, _))))) => Sum.inr (Sum.inr (s, a))
  right
    | Sum.inl (i, j, e) => Sum.inr (Sum.inr (Sum.inl (i, j, (d0Edges e).2)))
    | Sum.inr (Sum.inl (i, _)) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inl (_, j))) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e)))) =>
        if h : j = 0 ∧ e = 0 ∧ 0 < t then
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨0, h.2.2⟩, 0))))
        else
          Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, (c0Edges e).2))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b))))) =>
        if a = 0 ∧ b = 0 then
          if h : s.1 + 1 < t then
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨s.1 + 1, h⟩, 0))))
          else
            Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1))))
        else
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b))))

/-- Helper: reachability in `G` via an explicit edge `e ∈ F`. -/
lemma reachableIn_of_edge {V E : Type*} (G : Multigraph V E) {F : Finset E} {e : E} (he : e ∈ F) :
    G.ReachableIn F (G.end1 e) (G.end2 e) ∧ G.ReachableIn F (G.end2 e) (G.end1 e) :=
  ⟨Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
   Relation.ReflTransGen.single ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Helper: symmetry of `ReachableIn`. -/
lemma reachableIn_symm {V E : Type*} (G : Multigraph V E) {F : Finset E} {u v : V}
    (h : G.ReachableIn F u v) : G.ReachableIn F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inr ⟨h1, h2⟩⟩ ih
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inl ⟨h1, h2⟩⟩ ih

/-- Every block `D_{i, j}` inside `familyGraph t` is `2`-edge-connected (deleting any single edge
`e_del` of `familyGraph t` leaves all vertices of `D_{i, j}` mutually reachable inside `D_{i, j}`). -/
lemma familyGraph_D_two_edge_conn (t : ℕ) (i : Fin 4) (j : Fin 5) (e_del : FamilyE t) :
    let F := (Finset.univ : Finset (FamilyE t)).erase e_del
    let G := (familyGraph t).toMultigraph
    (∀ y₁ y₂ : Fin 5,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y₁)))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y₂)))))) ∧
    (∀ x : Fin 9, ∃ y : Fin 5,
      G.ReachableIn F
        (Sum.inl (Sum.inl (i, j, x)))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y)))))) := by
  dsimp only
  let F := (Finset.univ : Finset (FamilyE t)).erase e_del
  let G := (familyGraph t).toMultigraph
  have hstep : ∀ y : Fin 5,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y)))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, ⟨(y.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩))))) := by
    intro y
    let y' : Fin 5 := ⟨(y.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let S := Finset.univ.filter (fun x : Fin 9 =>
      (∃ e₁ : Fin 25, d0Edges e₁ = (x, y)) ∧ (∃ e₂ : Fin 25, d0Edges e₂ = (x, y')))
    have hS2 : 2 ≤ S.card := d0_cycle_common_nbrs_ge2 y
    -- At most one x ∈ Fin 9 can be the left endpoint of e_del!
    let badX : Fin 9 := match e_del with
      | Sum.inl (_, _, e) => (d0Edges e).1
      | _ => 0
    obtain ⟨x, hxS, hxne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) badX
    rcases (Finset.mem_filter.mp hxS).2 with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    have he1_mem : (Sum.inl (i, j, e₁) : FamilyE t) ∈ F := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq; apply hxne; subst hEq; simp [badX, he₁]
    have he2_mem : (Sum.inl (i, j, e₂) : FamilyE t) ∈ F := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq; apply hxne; subst hEq; simp [badX, he₂]
    have hr1 : G.ReachableIn F (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y)))))
        (Sum.inl (Sum.inl (i, j, x))) := by
      have h := (reachableIn_of_edge G he1_mem).2
      simpa [G, familyGraph, BipMultigraph.toMultigraph, he₁] using h
    have hr2 : G.ReachableIn F (Sum.inl (Sum.inl (i, j, x)))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y'))))) := by
      have h := (reachableIn_of_edge G he2_mem).1
      simpa [G, familyGraph, BipMultigraph.toMultigraph, he₂] using h
    exact hr1.trans hr2
  have hY0 : ∀ y : Fin 5,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, 0)))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, y))))) := by
    intro y
    have hiter : ∀ k : ℕ, (hk : k < 5) →
        G.ReachableIn F
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, 0)))))
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, ⟨k, hk⟩))))) := by
      intro k; induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hlt
        have h1 := ih (by omega)
        have h2 := hstep ⟨k, by omega⟩
        have hmod : (⟨(k + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨k + 1, hlt⟩ := by
          ext; exact Nat.mod_eq_of_lt hlt
        rw [hmod] at h2
        exact h1.trans h2
    simpa using hiter y.1 y.2
  refine ⟨fun y₁ y₂ => (reachableIn_symm G (hY0 y₁)).trans (hY0 y₂), fun x => ?_⟩
  have hdeg2 : 1 < (Finset.univ.filter (fun e : Fin 25 => (d0Edges e).1 = x)).card := by
    have := d0Edges_degL x; split_ifs at this <;> omega
  let badE : Fin 25 := match e_del with
    | Sum.inl (_, _, e) => e
    | _ => 0
  obtain ⟨e, he, hene⟩ := Finset.exists_mem_ne hdeg2 badE
  have he_mem : (Sum.inl (i, j, e) : FamilyE t) ∈ F := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq; apply hene; subst hEq; rfl
  refine ⟨(d0Edges e).2, ?_⟩
  have h := (reachableIn_of_edge G he_mem).1
  have hxEq : (d0Edges e).1 = x := (Finset.mem_filter.mp he).2
  simpa [G, familyGraph, BipMultigraph.toMultigraph, hxEq] using h

/-- Every internal block `C_j` (`j ≠ 0`) or `C_1^(t)` (`j = 0`) is `2`-edge-connected. -/
lemma familyGraph_C_two_edge_conn (t : ℕ) (j : Fin 5) (e_del : FamilyE t) :
    let F := (Finset.univ : Finset (FamilyE t)).erase e_del
    let G := (familyGraph t).toMultigraph
    (∀ y₁ y₂ : Fin 4,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₁))))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₂))))))) ∧
    (∀ x : Fin 7, ∃ y : Fin 4,
      G.ReachableIn F
        (Sum.inl (Sum.inr (Sum.inl (j, x))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y))))))) ∧
    (j = 0 → ∀ (s : Fin t) (a : Fin 5),
      G.ReachableIn F
        (Sum.inl (Sum.inr (Sum.inr (s, a))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1))))))) ∧
    (j = 0 → ∀ (s : Fin t) (b : Fin 3),
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b))))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1))))))) := by
  dsimp only
  let F := (Finset.univ : Finset (FamilyE t)).erase e_del
  let G := (familyGraph t).toMultigraph
  -- Step 1: C_0 minus {e=0} and minus e_del still connects every y₁, y₂ ∈ Fin 4 (since ≥ 3 common nbrs,
  -- removing x=0 and at most 1 x from e_del leaves ≥ 1 common nbr!)
  have hYconn : ∀ y₁ y₂ : Fin 4,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₁))))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₂)))))) := by
    intro y₁ y₂
    let S := Finset.univ.filter (fun x : Fin 7 =>
      (∃ e₁ : Fin 20, c0Edges e₁ = (x, y₁)) ∧ (∃ e₂ : Fin 20, c0Edges e₂ = (x, y₂)))
    have hS3 : 3 ≤ S.card := c0_common_nbrs_ge3 y₁ y₂
    let badX : Fin 7 := match e_del with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, e)))) => (c0Edges e).1
      | _ => 0
    have hpos : 0 < ((S.erase 0).erase badX).card := by
      have h1 : S.card - 1 ≤ (S.erase 0).card := Finset.pred_card_le_card_erase
      have h2 : (S.erase 0).card - 1 ≤ ((S.erase 0).erase badX).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx_bad : x ≠ badX := Finset.ne_of_mem_erase hx
    have hx_0 : x ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    rcases (Finset.mem_filter.mp hxS).2 with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    have he1_ne0 : e₁ ≠ 0 := fun h => hx_0 (by subst h; exact (congrArg Prod.fst he₁).symm)
    have he2_ne0 : e₂ ≠ 0 := fun h => hx_0 (by subst h; exact (congrArg Prod.fst he₂).symm)
    have he1_mem : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e₁)))) : FamilyE t) ∈ F := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq; apply hx_bad; subst hEq; simp [badX, he₁]
    have he2_mem : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e₂)))) : FamilyE t) ∈ F := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq; apply hx_bad; subst hEq; simp [badX, he₂]
    have hr1 : G.ReachableIn F (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₁))))))
        (Sum.inl (Sum.inr (Sum.inl (j, x)))) := by
      have h := (reachableIn_of_edge G he1_mem).2
      simpa [G, familyGraph, BipMultigraph.toMultigraph, he₁, he1_ne0] using h
    have hr2 : G.ReachableIn F (Sum.inl (Sum.inr (Sum.inl (j, x))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y₂)))))) := by
      have h := (reachableIn_of_edge G he2_mem).1
      simpa [G, familyGraph, BipMultigraph.toMultigraph, he₂, he2_ne0] using h
    exact hr1.trans hr2
  -- Step 2: Every x ∈ Fin 7 reaches some y ∈ Fin 4 in C_j \ {e_del} (even avoiding e=0 when x=0,
  -- since x=0 has 3 edges in C_0: e=0,1,2 -> removing e=0 leaves 2 edges, removing e_del leaves ≥ 1!)
  have hXconn : ∀ x : Fin 7, ∃ y : Fin 4,
      G.ReachableIn F
        (Sum.inl (Sum.inr (Sum.inl (j, x))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y)))))) := by
    intro x
    let S := Finset.univ.filter (fun e : Fin 20 => (c0Edges e).1 = x)
    let badE : Fin 20 := match e_del with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, e)))) => e
      | _ => 19
    by_cases hx0 : x = 0
    · subst hx0
      have hS3 : S.card = 3 := by simpa [S] using c0Edges_degL 0
      have hpos : 0 < ((S.erase 0).erase badE).card := by
        have h1 : S.card - 1 ≤ (S.erase 0).card := Finset.pred_card_le_card_erase
        have h2 : (S.erase 0).card - 1 ≤ ((S.erase 0).erase badE).card := Finset.pred_card_le_card_erase
        omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      have he_bad : e ≠ badE := Finset.ne_of_mem_erase he
      have he_0 : e ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)
      have heS : (c0Edges e).1 = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))).2
      have he_mem : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e)))) : FamilyE t) ∈ F := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq; apply he_bad; subst hEq; rfl
      refine ⟨(c0Edges e).2, ?_⟩
      have h := (reachableIn_of_edge G he_mem).1
      simpa [G, familyGraph, BipMultigraph.toMultigraph, heS, he_0] using h
    · have hS2 : 2 ≤ S.card := by
        have := c0Edges_degL x; dsimp only [S]; split_ifs at this <;> omega
      obtain ⟨e, heS, he_bad⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) badE
      have heL : (c0Edges e).1 = x := (Finset.mem_filter.mp heS).2
      have he_0 : e ≠ 0 := fun h => hx0 (by subst h; exact heL.symm)
      have he_mem : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, e)))) : FamilyE t) ∈ F := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq; apply he_bad; subst hEq; rfl
      refine ⟨(c0Edges e).2, ?_⟩
      have h := (reachableIn_of_edge G he_mem).1
      simpa [G, familyGraph, BipMultigraph.toMultigraph, heL, he_0] using h
  -- Step 3: Inside each K_{3,5} copy s (removing (0,0) and e_del), all 8 vertices of copy s stay connected!
  have hK_internal : ∀ (s : Fin t),
      (∀ b₁ b₂ : Fin 3,
        G.ReachableIn F
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b₁))))))
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b₂))))))) ∧
      (∀ a : Fin 5, ∃ b : Fin 3,
        G.ReachableIn F
          (Sum.inl (Sum.inr (Sum.inr (s, a))))
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, b))))))) := by
    intro s
    let badA : Fin 5 := match e_del with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, a, _))))) => a
      | _ => 0
    constructor
    · intro b₁ b₂
      have hpos : 0 < (((Finset.univ : Finset (Fin 5)).erase 0).erase badA).card := by
        have h1 : (Finset.univ : Finset (Fin 5)).card - 1 ≤ ((Finset.univ : Finset (Fin 5)).erase 0).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((Finset.univ : Finset (Fin 5)).erase 0).card - 1 ≤
            (((Finset.univ : Finset (Fin 5)).erase 0).erase badA).card := Finset.pred_card_le_card_erase
        simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have ha_bad : a ≠ badA := Finset.ne_of_mem_erase ha
      have ha_0 : a ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
      have he1 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b₁))))) : FamilyE t) ∈ F := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq; apply ha_bad; subst hEq; rfl
      have he2 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b₂))))) : FamilyE t) ∈ F := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq; apply ha_bad; subst hEq; rfl
      have hr1 := (reachableIn_of_edge G he1).2
      have hr2 := (reachableIn_of_edge G he2).1
      simp only [G, familyGraph, BipMultigraph.toMultigraph, ha_0, false_and, ↓reduceIte] at hr1 hr2
      exact hr1.trans hr2
    · intro a
      let badB : Fin 3 := match e_del with
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, b))))) => b
        | _ => 0
      have hpos : 0 < (((Finset.univ : Finset (Fin 3)).erase 0).erase badB).card := by
        have h1 : (Finset.univ : Finset (Fin 3)).card - 1 ≤ ((Finset.univ : Finset (Fin 3)).erase 0).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((Finset.univ : Finset (Fin 3)).erase 0).card - 1 ≤
            (((Finset.univ : Finset (Fin 3)).erase 0).erase badB).card := Finset.pred_card_le_card_erase
        simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      have hb_bad : b ≠ badB := Finset.ne_of_mem_erase hb
      have hb_0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
      have he : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b))))) : FamilyE t) ∈ F := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq; apply hb_bad; subst hEq; rfl
      refine ⟨b, ?_⟩
      have hr := (reachableIn_of_edge G he).1
      simp only [G, familyGraph, BipMultigraph.toMultigraph, hb_0, and_false, ↓reduceIte] at hr
      exact hr
  -- Step 4: When j = 0, every K_{3,5} copy s connects to cY(0, 1) either forward along the chain
  -- (if e_del is not a forward splice edge ≥ s) or backward through cX(0, 0) ~ cY(0, 1)!
  have hK_to_cY : j = 0 → ∀ s : Fin t,
      G.ReachableIn F
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, 0))))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1)))))) := by
    intro hj0 s
    subst hj0
    -- Inside any copy r, kY(r, 0) reaches kX(r, 0)
    have hK_y0_x0 : ∀ r : Fin t,
        G.ReachableIn F
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, 0))))))
          (Sum.inl (Sum.inr (Sum.inr (r, 0)))) := fun r => by
      obtain ⟨b, hb⟩ := (hK_internal r).2 0
      exact ((hK_internal r).1 0 b).trans (reachableIn_symm G hb)
    -- Inside C_0, cX(0, 0) reaches cY(0, 1)
    have hcX0_to_cY1 : G.ReachableIn F
        (Sum.inl (Sum.inr (Sum.inl (0, 0))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1)))))) := by
      obtain ⟨y, hy⟩ := hXconn 0
      exact hy.trans (hYconn y 1)
    -- Splice edge leaving copy r: sp r = (r, 0, 0)
    let sp : Fin t → FamilyE t := fun r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, 0, 0)))))
    let sp0 : FamilyE t := Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 0))))
    by_cases hfwd : ∀ r : Fin t, s.1 ≤ r.1 → sp r ≠ e_del
    · -- Walk forward from s to t - 1 and into cY(0, 1)
      have hwalk : ∀ d : ℕ, ∀ r : Fin t, t - r.1 = d → s.1 ≤ r.1 →
          G.ReachableIn F
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, 0))))))
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1)))))) := by
        intro d; induction d with
        | zero => intro r hd _; omega
        | succ d ih =>
          intro r hd hsr
          have he_mem : sp r ∈ F := Finset.mem_erase.mpr ⟨hfwd r hsr, Finset.mem_univ _⟩
          have hr1 := hK_y0_x0 r
          have hr2 := (reachableIn_of_edge G he_mem).1
          by_cases hlt : r.1 + 1 < t
          · simp only [G, familyGraph, BipMultigraph.toMultigraph, sp, and_self, ↓reduceIte, hlt] at hr2
            exact hr1.trans (hr2.trans (ih ⟨r.1 + 1, hlt⟩ (by dsimp; omega) (by dsimp; omega)))
          · simp only [G, familyGraph, BipMultigraph.toMultigraph, sp, and_self, ↓reduceIte, hlt] at hr2
            exact hr1.trans hr2
      exact hwalk (t - s.1) s rfl le_rfl
    · -- e_del = sp r* for some r* ≥ s, so sp0 ≠ e_del and sp r ≠ e_del for all r < s! Walk backward!
      push Not at hfwd
      rcases hfwd with ⟨rstar, hrstar_ge, hrstar_eq⟩
      have hsp0_ne : sp0 ≠ e_del := by rw [← hrstar_eq]; simp [sp0, sp]
      have hsp_lt_ne : ∀ r : Fin t, r.1 < s.1 → sp r ≠ e_del := fun r hlt hEq => by
        rw [← hrstar_eq] at hEq
        simp only [sp, Sum.inr.injEq, Prod.mk.injEq] at hEq
        have := congrArg Fin.val hEq.1; omega
      have hwalk_back : ∀ k : ℕ, (hk : k ≤ s.1) →
          G.ReachableIn F
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨k, by omega⟩, 0))))))
            (Sum.inl (Sum.inr (Sum.inl (0, 0)))) := by
        intro k; induction k with
        | zero =>
          intro _
          have he_mem : sp0 ∈ F := Finset.mem_erase.mpr ⟨hsp0_ne, Finset.mem_univ _⟩
          have hr := (reachableIn_of_edge G he_mem).2
          have htpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
          have he : G.end2 sp0 =
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨0, htpos⟩, 0))))) := by
            dsimp only [G, familyGraph, BipMultigraph.toMultigraph, sp0]
            rw [dite_eq_left ⟨rfl, rfl, htpos⟩]
          rw [he] at hr
          exact hr
        | succ k ih =>
          intro hk
          let rprev : Fin t := ⟨k, by omega⟩
          have he_mem : sp rprev ∈ F := Finset.mem_erase.mpr ⟨hsp_lt_ne rprev (by dsimp [rprev]; omega), Finset.mem_univ _⟩
          have hr := (reachableIn_of_edge G he_mem).2
          have hlt : rprev.1 + 1 < t := by dsimp [rprev]; omega
          simp only [G, familyGraph, BipMultigraph.toMultigraph, sp, and_self, ↓reduceIte, hlt] at hr
          have hstep_back : G.ReachableIn F
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨k + 1, by omega⟩, 0))))))
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (rprev, 0)))))) :=
            hr.trans (reachableIn_symm G (hK_y0_x0 rprev))
          exact hstep_back.trans (ih (by omega))
      exact (hwalk_back s.1 le_rfl).trans hcX0_to_cY1
  refine ⟨hYconn, hXconn, fun hj0 s a => ?_, fun hj0 s b => ?_⟩
  · obtain ⟨b, hb⟩ := (hK_internal s).2 a
    exact hb.trans (((hK_internal s).1 b 0).trans (hK_to_cY hj0 s))
  · exact ((hK_internal s).1 b 0).trans (hK_to_cY hj0 s)

end InfiniteBridgeFamily

end PaletteIndexBiregular
