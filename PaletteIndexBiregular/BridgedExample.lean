/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Theorem2

/-! # A simple bridged (3,5)-biregular graph on 24 vertices -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1200000

/-- Concrete `24`-vertex connected simple `(3, 5)`-biregular bridged graph `G_{24}` (`|X| = 15`,
`|Y| = 9`, `|E| = 45`): `C_0` (`0..6 × 0..3`) + `B_Y` (`7..14 × 4..8`) + unique bridge `(6, 8)`. -/
def g24Edges : Fin 45 → Fin 15 × Fin 9
  -- C_0 (20 edges, X = 0..6, Y = 0..3)
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3)
  | 3  => (1, 0) | 4  => (1, 2) | 5  => (1, 3)
  | 6  => (2, 0) | 7  => (2, 1) | 8  => (2, 3)
  | 9  => (3, 0) | 10 => (3, 1) | 11 => (3, 3)
  | 12 => (4, 0) | 13 => (4, 1) | 14 => (4, 2)
  | 15 => (5, 0) | 16 => (5, 1) | 17 => (5, 2)
  | 18 => (6, 2) | 19 => (6, 3)
  -- B_Y (24 edges, X = 7..14, Y = 4..8)
  | 20 => (7, 4)  | 21 => (7, 5)  | 22 => (7, 6)
  | 23 => (8, 4)  | 24 => (8, 5)  | 25 => (8, 7)
  | 26 => (9, 4)  | 27 => (9, 6)  | 28 => (9, 7)
  | 29 => (10, 5) | 30 => (10, 7) | 31 => (10, 8)
  | 32 => (11, 4) | 33 => (11, 6) | 34 => (11, 8)
  | 35 => (12, 4) | 36 => (12, 5) | 37 => (12, 8)
  | 38 => (13, 5) | 39 => (13, 6) | 40 => (13, 7)
  | 41 => (14, 6) | 42 => (14, 7) | 43 => (14, 8)
  -- Unique bridge e* = 44: x_6 -- b_4
  | _ => (6, 8)

def g24 : BipMultigraph (Fin 15) (Fin 9) (Fin 45) where
  left e := (g24Edges e).1
  right e := (g24Edges e).2

/-- The `18` edges forming the four vertex-disjoint cycles covering all `9` `Y`-vertices of `G_{24}`:
`(y0,x1,y2,x4)`, `(y1,x0,y3,x2)`, `(b0,a0,b1,a1)`, `(b2,a2,b3,a3,b4,a4)`. -/
def g24EvenCover : Finset (Fin 45) :=
  {3, 4, 12, 14, 0, 2, 7, 8, 20, 21, 23, 24, 27, 28, 30, 31, 33, 34}

lemma g24Edges_inj : Function.Injective g24Edges := by unfold Function.Injective; decide

lemma g24Edges_degL : ∀ x : Fin 15,
    (Finset.univ.filter (fun e : Fin 45 => (g24Edges e).1 = x)).card = 3 := by decide

lemma g24Edges_degR : ∀ y : Fin 9,
    (Finset.univ.filter (fun e : Fin 45 => (g24Edges e).2 = y)).card = 5 := by decide

lemma g24EvenCover_degR : ∀ y : Fin 9,
    (g24EvenCover.filter (fun e : Fin 45 => (g24Edges e).2 = y)).card = 2 := by decide

lemma g24EvenCover_degL : ∀ x : Fin 15,
    (g24EvenCover.filter (fun e : Fin 45 => (g24Edges e).1 = x)).card = 0 ∨
    (g24EvenCover.filter (fun e : Fin 45 => (g24Edges e).1 = x)).card = 2 := by decide

/-- Three other edges on a square containing each non-bridge. Entry 44 is unused. -/
def g24Bypass : Fin 45 → Fin 45 × Fin 45 × Fin 45
  | 0 => (1, 14, 13)   | 1 => (0, 13, 14)   | 2 => (0, 7, 8)
  | 3 => (4, 14, 12)   | 4 => (3, 12, 14)   | 5 => (3, 6, 8)
  | 6 => (7, 10, 9)   | 7 => (6, 9, 10)   | 8 => (6, 3, 5)
  | 9 => (10, 7, 6)   | 10 => (9, 6, 7)   | 11 => (9, 3, 5)
  | 12 => (13, 7, 6)   | 13 => (12, 6, 7)   | 14 => (12, 3, 4)
  | 15 => (16, 7, 6)   | 16 => (15, 6, 7)   | 17 => (15, 3, 4)
  | 18 => (19, 2, 1)   | 19 => (18, 1, 2)   | 20 => (21, 24, 23)
  | 21 => (20, 23, 24)   | 22 => (20, 26, 27)   | 23 => (24, 21, 20)
  | 24 => (23, 20, 21)   | 25 => (23, 26, 28)   | 26 => (27, 22, 20)
  | 27 => (26, 20, 22)   | 28 => (26, 23, 25)   | 29 => (30, 25, 24)
  | 30 => (29, 24, 25)   | 31 => (29, 36, 37)   | 32 => (33, 22, 20)
  | 33 => (32, 20, 22)   | 34 => (32, 35, 37)   | 35 => (36, 21, 20)
  | 36 => (35, 20, 21)   | 37 => (35, 32, 34)   | 38 => (39, 22, 21)
  | 39 => (38, 21, 22)   | 40 => (38, 24, 25)   | 41 => (42, 28, 27)
  | 42 => (41, 27, 28)   | 43 => (41, 33, 34)   | _ => (0, 0, 0)

lemma g24_bypass_valid : ∀ e : Fin 45, e ≠ 44 →
    let (i,j,k) := g24Bypass e
    i ≠ e ∧ j ≠ e ∧ k ≠ e ∧
    (g24Edges i).1 = (g24Edges e).1 ∧ (g24Edges i).2 = (g24Edges j).2 ∧
    (g24Edges j).1 = (g24Edges k).1 ∧ (g24Edges k).2 = (g24Edges e).2 := by
  decide

lemma g24_connected : g24.toMultigraph.IsConnected := by
  let R := g24.toMultigraph.ReachableIn Finset.univ
  have edge (e : Fin 45) : R (Sum.inl (g24Edges e).1) (Sum.inr (g24Edges e).2) :=
    (reachableIn_of_edge g24.toMultigraph (Finset.mem_univ e)).1
  -- All right vertices on each side share a neighbor with the right root of that side.
  have hroot : ∀ y : Fin 9, ∃ i j : Fin 45, (g24Edges i).2 = y ∧
      (g24Edges j).2 = (if y.val < 4 then 2 else 8) ∧ (g24Edges i).1 = (g24Edges j).1 := by
    decide
  have hc : R (Sum.inr 2) (Sum.inr 8) :=
    (reachableIn_symm g24.toMultigraph (edge 18)).trans (edge 44)
  have hy (y : Fin 9) : R (Sum.inr y) (Sum.inr 8) := by
    obtain ⟨i,j,hi,hj,hx⟩ := hroot y
    have ri := edge i
    have rj := edge j
    rw [hi,hx] at ri
    rw [hj] at rj
    have r := (reachableIn_symm g24.toMultigraph ri).trans rj
    split at r
    · exact r.trans hc
    · exact r
  have hall (v : Fin 15 ⊕ Fin 9) : R v (Sum.inr 8) := by
    rcases v with x | y
    · obtain ⟨i,hi⟩ := (by decide : ∀ x : Fin 15, ∃ i : Fin 45, (g24Edges i).1 = x) x
      rw [← hi]
      exact (edge i).trans (hy _)
    · exact hy y
  exact ⟨⟨Sum.inr 8⟩, fun u v => (hall u).trans (reachableIn_symm g24.toMultigraph (hall v))⟩

lemma g24_bridges : g24.toMultigraph.bridges = {44} := by
  ext e
  simp only [Multigraph.bridges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hbridge : g24.toMultigraph.IsBridge e ↔
      ¬ g24.toMultigraph.ReachableIn (Finset.univ.erase e)
        (g24.toMultigraph.end1 e) (g24.toMultigraph.end2 e) := by
    unfold Multigraph.IsBridge
    have heq : @Finset.erase (Fin 45) (fun a b => Classical.propDecidable (a = b)) Finset.univ e =
        Finset.univ.erase e := by ext f; simp
    rw [heq]
  rw [hbridge]
  constructor
  · intro hb
    by_contra he
    apply hb
    have cert := g24_bypass_valid e he
    generalize g24Bypass e = p at cert
    obtain ⟨i,j,k⟩ := p
    have edge (f : Fin 45) (hf : f ≠ e) :
        g24.toMultigraph.ReachableIn (Finset.univ.erase e)
          (Sum.inl (g24Edges f).1) (Sum.inr (g24Edges f).2) :=
      (reachableIn_of_edge g24.toMultigraph (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩)).1
    obtain ⟨hi,hj,hk,h1,h2,h3,h4⟩ := cert
    have r1 := edge i hi
    have r2 := edge j hj
    have r3 := edge k hk
    rw [h1,h2] at r1
    rw [h3] at r2
    rw [h4] at r3
    exact r1.trans ((reachableIn_symm g24.toMultigraph r2).trans r3)
  · rintro rfl
    let inLeft : Fin 15 ⊕ Fin 9 → Prop
      | Sum.inl x => x.1 < 7
      | Sum.inr y => y.1 < 4
    have hstep_pres : ∀ f : Fin 45, f ≠ 44 →
        ((g24Edges f).1.1 < 7 ↔ (g24Edges f).2.1 < 4) := by decide
    have hpres : ∀ {u v}, g24.toMultigraph.ReachableIn (Finset.univ.erase 44) u v →
        inLeft u → inLeft v := by
      intro u v hr; induction hr with
      | refl => exact id
      | tail _ hstep ih =>
        intro hu; have hb := ih hu
        rcases hstep with ⟨e', he', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hstep_pres e' (Finset.ne_of_mem_erase he')).mp hb
        · exact (hstep_pres e' (Finset.ne_of_mem_erase he')).mpr hb
    intro hr
    have h := hpres hr (by change 6 < (7 : ℕ); decide : inLeft (Sum.inl 6))
    exact absurd h (by change ¬ (8 < (4 : ℕ)); decide)

/-- Proof of existence of the `24`-vertex bridged simple `(3, 5)`-biregular graph with `š = 5`. -/
lemma exists_g24_bridged_five :
    ∃ G : BipMultigraph (Fin 15) (Fin 9) (Fin 45),
      G.IsSimple ∧ G.IsBiregular 3 5 ∧ G.toMultigraph.IsConnected ∧
      G.toMultigraph.bridges.card = 1 ∧ G.paletteIndex = 5 := by
  have hsimp : g24.IsSimple := by
    intro x y; unfold BipMultigraph.mult
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    obtain ⟨hL1, hR1⟩ := he₁
    obtain ⟨hL2, hR2⟩ := he₂
    exact g24Edges_inj (Prod.ext (hL1.trans hL2.symm) (hR1.trans hR2.symm))
  have filter_eq (F : Finset (Fin 45)) (P : Fin 45 → Prop) (d d' : DecidablePred P) :
      (@Finset.filter _ P d F).card = (@Finset.filter _ P d' F).card := by
    rw [Subsingleton.elim d d']
  have hL (F : Finset (Fin 45)) (x : Fin 15) : g24.subDegL F x =
      (F.filter (fun e => (g24Edges e).1 = x)).card := by
    exact filter_eq F _ _ _
  have hR (F : Finset (Fin 45)) (y : Fin 9) : g24.subDegR F y =
      (F.filter (fun e => (g24Edges e).2 = y)).card := by
    exact filter_eq F _ _ _
  have hbireg : g24.IsBiregular 3 5 :=
    ⟨⟨0⟩, ⟨0⟩, fun x => (hL _ x).trans (g24Edges_degL x),
      fun y => (hR _ y).trans (g24Edges_degR y)⟩
  have hpi5 : g24.paletteIndex = 5 :=
    (theorem_2_exact_dichotomy_aux g24 hbireg).2.2.2.1.mpr
      ⟨g24EvenCover, fun y => (hR _ y).trans (g24EvenCover_degR y),
        fun x => by rw [hL]; exact g24EvenCover_degL x⟩
  exact ⟨g24, hsimp, hbireg, g24_connected, by rw [g24_bridges, Finset.card_singleton], hpi5⟩

end PaletteIndexBiregular
