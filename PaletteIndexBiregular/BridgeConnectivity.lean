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

/-! # Global connectivity and the five bridges -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 2: Infinite `1`-Bridge-Per-Vertex Family with `š(G) = 6` (`C3`) -/

section InfiniteBridgeFamily

set_option maxHeartbeats 1800000 in
lemma familyGraph_connectivity (t : ℕ) :
    let G := familyGraph t
    G.toMultigraph.IsConnected ∧
    (∀ e : FamilyE t, G.toMultigraph.IsBridge e ↔
      ∃ j : Fin 5, e = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) := by
  dsimp only
  let G := familyGraph t
  -- 3. Every hubS i and hubT j stay mutually reachable even after deleting ANY single edge e_del!
  have hhubs_2ec : ∀ (e_del : FamilyE t),
      let F := (Finset.univ : Finset (FamilyE t)).erase e_del
      ∀ (i : Fin 4) (j : Fin 5),
        G.toMultigraph.ReachableIn F (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (Sum.inl j))) := by
    intro e_del F i j
    -- D_{i', j'} links hubS i' to hubT j' whenever neither attachment edge of (i', j') is e_del
    have hlink : ∀ (i' : Fin 4) (j' : Fin 5),
        (Sum.inr (Sum.inl (i', j')) : FamilyE t) ≠ e_del →
        (Sum.inr (Sum.inr (Sum.inl (i', j'))) : FamilyE t) ≠ e_del →
        G.toMultigraph.ReachableIn F (Sum.inr (Sum.inl i')) (Sum.inr (Sum.inr (Sum.inl j'))) := by
      intro i' j' h1 h2
      have hm1 : (Sum.inr (Sum.inl (i', j')) : FamilyE t) ∈ F := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
      have hm2 : (Sum.inr (Sum.inr (Sum.inl (i', j'))) : FamilyE t) ∈ F := Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩
      have hr1 : G.toMultigraph.ReachableIn F (Sum.inr (Sum.inl i')) (Sum.inl (Sum.inl (i', j', 7))) :=
        (reachableIn_of_edge G.toMultigraph hm1).2
      have hr2 : G.toMultigraph.ReachableIn F (Sum.inl (Sum.inl (i', j', 8))) (Sum.inr (Sum.inr (Sum.inl j'))) :=
        (reachableIn_of_edge G.toMultigraph hm2).1
      obtain ⟨hY, hX⟩ := familyGraph_D_two_edge_conn t i' j' e_del
      obtain ⟨y7, hy7⟩ := hX 7
      obtain ⟨y8, hy8⟩ := hX 8
      exact hr1.trans (hy7.trans ((hY y7 y8).trans ((reachableIn_symm G.toMultigraph hy8).trans hr2)))
    by_cases hdirect : (Sum.inr (Sum.inl (i, j)) : FamilyE t) ≠ e_del ∧
        (Sum.inr (Sum.inr (Sum.inl (i, j))) : FamilyE t) ≠ e_del
    · exact hlink i j hdirect.1 hdirect.2
    · -- Pick i' ≠ i and j' ≠ j -> none of (i, j'), (i', j'), (i', j) equals (i, j)!
      obtain ⟨i', _, hi'⟩ := Finset.exists_mem_ne (by simp : 1 < (Finset.univ : Finset (Fin 4)).card) i
      obtain ⟨j', _, hj'⟩ := Finset.exists_mem_ne (by simp : 1 < (Finset.univ : Finset (Fin 5)).card) j
      have hbad : e_del = Sum.inr (Sum.inl (i, j)) ∨ e_del = Sum.inr (Sum.inr (Sum.inl (i, j))) := by
        tauto
      have hne_pair : ∀ a b, (a ≠ i ∨ b ≠ j) →
          (Sum.inr (Sum.inl (a, b)) : FamilyE t) ≠ e_del ∧
          (Sum.inr (Sum.inr (Sum.inl (a, b))) : FamilyE t) ≠ e_del := fun a b hab => by
        rcases hbad with rfl | rfl <;> simp <;> grind
      have p1 := hlink i j' (hne_pair i j' (Or.inr hj')).1 (hne_pair i j' (Or.inr hj')).2
      have p2 := hlink i' j' (hne_pair i' j' (Or.inl hi')).1 (hne_pair i' j' (Or.inl hi')).2
      have p3 := hlink i' j (hne_pair i' j (Or.inl hi')).1 (hne_pair i' j (Or.inl hi')).2
      exact p1.trans ((reachableIn_symm G.toMultigraph p2).trans p3)
  -- 4. Connectedness of G
  have hconn : G.toMultigraph.IsConnected := by
    refine ⟨⟨Sum.inr (Sum.inl 0)⟩, fun u v => ?_⟩
    have hto0 : ∀ w : FamilyX t ⊕ FamilyY t,
        G.toMultigraph.ReachableIn Finset.univ w (Sum.inr (Sum.inl 0)) := by
      have hsub : ∀ {e_del : FamilyE t} {a b},
          G.toMultigraph.ReachableIn (Finset.univ.erase e_del) a b →
          G.toMultigraph.ReachableIn Finset.univ a b := by
        intro e_del a b hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih =>
          obtain ⟨e, _, h⟩ := h
          exact ih.tail ⟨e, Finset.mem_univ _, h⟩
      have hhubT0 : ∀ j : Fin 5,
          G.toMultigraph.ReachableIn Finset.univ (Sum.inr (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inl 0)) :=
        fun j => reachableIn_symm G.toMultigraph (hsub (hhubs_2ec (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) 0 j))
      have hhubS0 : ∀ i : Fin 4,
          G.toMultigraph.ReachableIn Finset.univ (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl 0)) :=
        fun i => (hsub (hhubs_2ec (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) i 0)).trans (hhubT0 0)
      have hcY0 : ∀ j : Fin 5, ∀ y : Fin 4,
          G.toMultigraph.ReachableIn Finset.univ
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, y))))))
            (Sum.inr (Sum.inl 0)) := fun j y => by
        obtain ⟨hYC, hXC, _, _⟩ := familyGraph_C_two_edge_conn t j (Sum.inr (Sum.inl (0, 0)))
        obtain ⟨y6, hy6⟩ := hXC 6
        have hbr := (reachableIn_of_edge G.toMultigraph
          (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) : FamilyE t))).1
        exact (hsub (hYC y y6)).trans ((reachableIn_symm G.toMultigraph (hsub hy6)).trans (hbr.trans (hhubT0 j)))
      rintro ((⟨i, j, x⟩ | ⟨j, x⟩ | ⟨s, a⟩) | (i | j | ⟨i, j, y⟩ | ⟨j, y⟩ | ⟨s, b⟩))
      · obtain ⟨hYD, hXD⟩ := familyGraph_D_two_edge_conn t i j (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
        obtain ⟨yx, hyx⟩ := hXD x
        obtain ⟨y7, hy7⟩ := hXD 7
        have h7 := (reachableIn_of_edge G.toMultigraph
          (Finset.mem_univ (Sum.inr (Sum.inl (i, j)) : FamilyE t))).1
        exact (hsub hyx).trans ((hsub (hYD yx y7)).trans
          ((reachableIn_symm G.toMultigraph (hsub hy7)).trans (h7.trans (hhubS0 i))))
      · obtain ⟨_, hXC, _, _⟩ := familyGraph_C_two_edge_conn t j (Sum.inr (Sum.inl (0, 0)))
        obtain ⟨yx, hyx⟩ := hXC x
        exact (hsub hyx).trans (hcY0 j yx)
      · obtain ⟨_, _, hKX, _⟩ := familyGraph_C_two_edge_conn t 0 (Sum.inr (Sum.inl (0, 0)))
        exact (hsub (hKX rfl s a)).trans (hcY0 0 1)
      · exact hhubS0 i
      · exact hhubT0 j
      · obtain ⟨hYD, hXD⟩ := familyGraph_D_two_edge_conn t i j (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
        obtain ⟨y7, hy7⟩ := hXD 7
        have h7 := (reachableIn_of_edge G.toMultigraph
          (Finset.mem_univ (Sum.inr (Sum.inl (i, j)) : FamilyE t))).1
        exact (hsub (hYD y y7)).trans ((reachableIn_symm G.toMultigraph (hsub hy7)).trans (h7.trans (hhubS0 i)))
      · exact hcY0 j y
      · obtain ⟨_, _, _, hKY⟩ := familyGraph_C_two_edge_conn t 0 (Sum.inr (Sum.inl (0, 0)))
        exact (hsub (hKY rfl s b)).trans (hcY0 0 1)
    exact (hto0 u).trans (reachableIn_symm G.toMultigraph (hto0 v))
  -- 5. Exact bridge characterization: bridges are precisely the 5 edges b_j!
  have hbridges : ∀ e : FamilyE t, G.toMultigraph.IsBridge e ↔
      ∃ j : Fin 5, e = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) := by
    intro e
    have erase_eq : @Finset.erase (FamilyE t) (fun a b => propDecidable (a = b)) Finset.univ e =
        Finset.univ.erase e := by
      ext z; simp only [Finset.mem_erase]
    unfold Multigraph.IsBridge
    rw [erase_eq]
    constructor
    · intro hbr
      rcases e with ⟨i, j, a⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨j, a⟩ | j | ⟨s, a, b⟩
      · exfalso; apply hbr
        obtain ⟨hYD, hXD⟩ := familyGraph_D_two_edge_conn t i j (Sum.inl (i, j, a))
        obtain ⟨y, hy⟩ := hXD (d0Edges a).1
        exact hy.trans (hYD y (d0Edges a).2)
      · exfalso; apply hbr
        have hhub := hhubs_2ec (Sum.inr (Sum.inl (i, j))) i j
        have hm2 : (Sum.inr (Sum.inr (Sum.inl (i, j))) : FamilyE t) ∈
            (Finset.univ : Finset (FamilyE t)).erase (Sum.inr (Sum.inl (i, j))) := by simp
        obtain ⟨hYD, hXD⟩ := familyGraph_D_two_edge_conn t i j (Sum.inr (Sum.inl (i, j)))
        obtain ⟨y7, hy7⟩ := hXD 7
        obtain ⟨y8, hy8⟩ := hXD 8
        have hr8 := (reachableIn_of_edge G.toMultigraph hm2).1
        exact hy7.trans ((hYD y7 y8).trans ((reachableIn_symm G.toMultigraph hy8).trans
          (hr8.trans (reachableIn_symm G.toMultigraph hhub))))
      · exfalso; apply hbr
        have hhub := hhubs_2ec (Sum.inr (Sum.inr (Sum.inl (i, j)))) i j
        have hm1 : (Sum.inr (Sum.inl (i, j)) : FamilyE t) ∈
            (Finset.univ : Finset (FamilyE t)).erase (Sum.inr (Sum.inr (Sum.inl (i, j)))) := by simp
        obtain ⟨hYD, hXD⟩ := familyGraph_D_two_edge_conn t i j (Sum.inr (Sum.inr (Sum.inl (i, j))))
        obtain ⟨y7, hy7⟩ := hXD 7
        obtain ⟨y8, hy8⟩ := hXD 8
        have hr7 := (reachableIn_of_edge G.toMultigraph hm1).1
        exact hy8.trans ((hYD y8 y7).trans ((reachableIn_symm G.toMultigraph hy7).trans
          (hr7.trans hhub)))
      · exfalso; apply hbr
        obtain ⟨hYC, hXC, _, hKY⟩ := familyGraph_C_two_edge_conn t j (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a)))))
        obtain ⟨y, hy⟩ := hXC (c0Edges a).1
        dsimp only [G, familyGraph, BipMultigraph.toMultigraph]
        split_ifs with h0
        · rcases h0 with ⟨rfl, rfl, htpos⟩
          exact hy.trans ((hYC y 1).trans (reachableIn_symm G.toMultigraph (hKY rfl ⟨0, htpos⟩ 0)))
        · exact hy.trans (hYC y (c0Edges a).2)
      · exact ⟨j, rfl⟩
      · exfalso; apply hbr
        obtain ⟨hYC, _, hKX, hKY⟩ := familyGraph_C_two_edge_conn t 0
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a, b))))))
        dsimp only [G, familyGraph, BipMultigraph.toMultigraph]
        split_ifs with hab hlt
        · exact (hKX rfl s a).trans (reachableIn_symm G.toMultigraph (hKY rfl ⟨s.1 + 1, hlt⟩ 0))
        · exact hKX rfl s a
        · exact (hKX rfl s a).trans (reachableIn_symm G.toMultigraph (hKY rfl s b))
    · rintro ⟨j, rfl⟩
      -- Cut separating block C_j (plus K_{3,5} copies if j = 0) from the rest of G: only b_j crosses!
      let inSide : FamilyX t ⊕ FamilyY t → Prop
        | Sum.inl (Sum.inr (Sum.inl (j', _))) => j' = j
        | Sum.inl (Sum.inr (Sum.inr _)) => j = 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j', _))))) => j' = j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => j = 0
        | _ => False
      have hpres : ∀ {u v}, G.toMultigraph.ReachableIn
            (Finset.univ.erase (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) u v →
          inSide u → inSide v := by
        intro u v hr; induction hr with
        | refl => exact id
        | tail _ hstep ih =>
          intro hu; have hb := ih hu
          rcases hstep with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hne : e' ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) :=
              Finset.ne_of_mem_erase he'
            rw [← h1] at hb; rw [← h2]
            rcases e' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j', a'⟩ | j' | ⟨s', a', b'⟩ <;>
              dsimp only [G, familyGraph, BipMultigraph.toMultigraph, inSide] at hb ⊢
            · split_ifs with h0
              · exact hb.symm.trans h0.1
              · exact hb
            · exact False.elim (hne (by rw [hb]))
            · split_ifs <;> first | exact hb | exact Eq.symm hb
          · have hne : e' ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) :=
              Finset.ne_of_mem_erase he'
            rw [← h2] at hb; rw [← h1]
            rcases e' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j', a'⟩ | j' | ⟨s', a', b'⟩ <;>
              dsimp only [G, familyGraph, BipMultigraph.toMultigraph, inSide] at hb ⊢
            · split_ifs at hb with h0
              · exact h0.1.trans hb.symm
              · exact hb
            · split_ifs at hb <;> first | exact hb | exact Eq.symm hb
      intro hr
      exact hpres hr rfl
  exact ⟨hconn,hbridges⟩

end InfiniteBridgeFamily
end PaletteIndexBiregular
