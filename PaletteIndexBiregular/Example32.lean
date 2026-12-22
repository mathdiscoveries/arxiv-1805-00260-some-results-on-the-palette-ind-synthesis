/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.BridgeBlocks

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Explicit `32`-vertex `(7, 9)`-biregular graph edge-and-color table (`126` edges) from
Theorem 3(3c): `M_0..M_3` (16 edges), `M_4..M_5` (20 edges), `M_6..M_{10}` (70 edges),
`M_{11}` (10 edges), `M_{12}` (10 edges). -/
def g32Data (e : Fin 126) : Fin 18 × Fin 14 × Fin 13 :=
  if h1 : e.1 < 16 then
    -- Colors 0..3: c = e / 4, i = e % 4, x = 6 + i, y = 10 + (i + c) % 4
    let c := e.1 / 4; let i := e.1 % 4
    (⟨6 + i, by omega⟩, ⟨10 + (i + c) % 4, by have := Nat.mod_lt (i + c) (by omega : 0 < 4); omega⟩, ⟨c, by omega⟩)
  else if h2 : e.1 < 36 then
    -- Colors 4..5: k = e - 16, s = k / 10, i = k % 10, x = i, y = (i + s) % 10
    let k := e.1 - 16; let s := k / 10; let i := k % 10
    (⟨i, by omega⟩, ⟨(i + s) % 10, by have := Nat.mod_lt (i + s) (by omega : 0 < 10); omega⟩, ⟨4 + s, by omega⟩)
  else if h3 : e.1 < 106 then
    -- Colors 6..10: k = e - 36, s = k / 14, i = k % 14, x = u_i, y = (i + s + 2) % 14
    let k := e.1 - 36; let s := k / 14; let i := k % 14
    let u := if i < 6 then i else i + 4
    (⟨u, by unfold u; split <;> omega⟩, ⟨(i + s + 2) % 14, by have := Nat.mod_lt (i + s + 2) (by omega : 0 < 14); omega⟩, ⟨6 + s, by omega⟩)
  else if h4 : e.1 < 116 then
    -- Color 11: k = e - 106 (0..9): (6,8),(7,9),(10,0),...,(17,7)
    let k := e.1 - 106
    if hk : k < 2 then (⟨6 + k, by omega⟩, ⟨8 + k, by omega⟩, ⟨11, by omega⟩)
    else (⟨8 + k, by omega⟩, ⟨k - 2, by omega⟩, ⟨11, by omega⟩)
  else
    -- Color 12: k = e - 116 (0..9): (8,7),(9,8),(10,1),...,(15,6),(16,9),(17,0)
    let k := e.1 - 116
    let x := 8 + k
    let y := if k = 0 then 7 else if k = 1 then 8 else if k < 8 then k - 1 else if k = 8 then 9 else 0
    (⟨x, by omega⟩, ⟨y, by unfold y; split_ifs <;> omega⟩, ⟨12, by omega⟩)

def g32 : BipMultigraph (Fin 18) (Fin 14) (Fin 126) where
  left e := (g32Data e).1
  right e := (g32Data e).2.1

def g32Col (e : Fin 126) : Fin 13 := (g32Data e).2.2

lemma g32_simple_L : ∀ x : Fin 18,
    ((Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)).image (fun e => (g32Data e).2.1)).card = 7 := by
  decide

lemma g32_degL : ∀ x : Fin 18,
    (Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)).card = 7 := by decide

lemma g32_degR : ∀ y : Fin 14,
    (Finset.univ.filter (fun e : Fin 126 => (g32Data e).2.1 = y)).card = 9 := by decide

lemma g32_col_L : ∀ x : Fin 18,
    ((Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)).image (fun e => (g32Data e).2.2)).card = 7 := by
  decide

lemma g32_col_R : ∀ y : Fin 14,
    ((Finset.univ.filter (fun e : Fin 126 => (g32Data e).2.1 = y)).image (fun e => (g32Data e).2.2)).card = 9 := by
  decide

lemma g32_palettes_card :
    ((Finset.univ.image (fun x : Fin 18 =>
        (Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)).image (fun e => (g32Data e).2.2))) ∪
     (Finset.univ.image (fun y : Fin 14 =>
        (Finset.univ.filter (fun e : Fin 126 => (g32Data e).2.1 = y)).image (fun e => (g32Data e).2.2)))).card = 6 := by
  decide

/-- All right vertices share a neighbor with right vertex zero.
These edge pairs exhibit the length-two paths. -/
def g32Paths : Fin 14 → Fin 126 × Fin 126 :=
  ![(16,16), (26,16), (36,16), (50,16), (64,16), (78,16), (92,16), (115,125), (42,108), (25,35), (7,35), (11,35), (15,35), (3,35)]

lemma g32_connected : g32.toMultigraph.IsConnected := by
  let R := g32.toMultigraph.ReachableIn Finset.univ
  have edge (e : Fin 126) : R (Sum.inl (g32Data e).1) (Sum.inr (g32Data e).2.1) :=
    (reachableIn_of_edge g32.toMultigraph (Finset.mem_univ e)).1
  have paths : ∀ y : Fin 14,
      (g32Data (g32Paths y).1).2.1 = y ∧ (g32Data (g32Paths y).2).2.1 = 0 ∧
        (g32Data (g32Paths y).1).1 = (g32Data (g32Paths y).2).1 := by decide
  have hy (y : Fin 14) : R (Sum.inr y) (Sum.inr 0) := by
    obtain ⟨hi,hj,hx⟩ := paths y
    have ri := edge (g32Paths y).1
    have rj := edge (g32Paths y).2
    rw [hi,hx] at ri
    rw [hj] at rj
    exact (reachableIn_symm g32.toMultigraph ri).trans rj
  have hall (v : Fin 18 ⊕ Fin 14) : R v (Sum.inr 0) := by
    rcases v with x | y
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 <
          (Finset.univ.filter (fun e : Fin 126 => (g32Data e).1 = x)).card by rw [g32_degL]; decide)
      rw [← (Finset.mem_filter.mp hi).2]
      exact (edge i).trans (hy _)
    · exact hy y
  exact ⟨⟨Sum.inr 0⟩, fun u v => (hall u).trans (reachableIn_symm g32.toMultigraph (hall v))⟩

end PaletteIndexBiregular
