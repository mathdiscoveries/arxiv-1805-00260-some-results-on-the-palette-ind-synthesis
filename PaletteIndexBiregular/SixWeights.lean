/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.FiveWeights
public import PaletteIndexBiregular.Theorem4
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The five-edge support of missing color pairs -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical


set_option maxHeartbeats 1300000 in
/-- Five supported pairs form a uniform five-cycle. -/
lemma five_pair_weights (w : Fin 5 → Fin 5 → ℕ) (q : ℕ) (hq_pos : 0 < q)
    (hw_symm : ∀ c d, w c d = w d c)
    (hsum_pair : ∀ c, ∑ d ∈ Finset.univ.erase c, w c d = 2*q)
    (hsum : ∑ c : Fin 5, (Finset.univ.filter (fun d => c ≠ d ∧ 0 < w c d)).card = 10) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
      w (σ i) (σ j) = if @isOddCycleEdge 2 0 i j then q else 0 := by
      obtain ⟨hdeg_pos,hiso⟩ := isolated_weight w q hq_pos hw_symm hsum_pair
      let adj : Fin 5 → Fin 5 → Prop := fun c d => c ≠ d ∧ 0 < w c d
      let degL : Fin 5 → ℕ := fun c => (Finset.univ.filter (fun d => adj c d)).card
      have hsum10 : ∑ c : Fin 5, degL c = 10 := hsum
      have hno1 : ∀ c : Fin 5, degL c ≠ 1 := by
        intro c hc1
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < degL c)
        obtain ⟨_, hd1, hisocd⟩ := hiso c d hc1 (Finset.mem_filter.mp hd).2
        have hle2 : ∀ u : Fin 5, u ≠ c → u ≠ d → degL u ≤ 2 := by
          intro u huc hud
          have hsub : Finset.univ.filter (fun z => adj u z) ⊆
              (((Finset.univ : Finset (Fin 5)).erase u).erase c).erase d := by
            intro z hz
            rcases (Finset.mem_filter.mp hz).2 with ⟨huz, hpos⟩
            refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_,
              Finset.mem_erase.mpr ⟨huz.symm, Finset.mem_univ z⟩⟩⟩
            · subst h; rw [hw_symm] at hpos; have := (hisocd u huc hud).2; omega
            · subst h; rw [hw_symm] at hpos; have := (hisocd u huc hud).1; omega
          have hcard2 : ((((Finset.univ : Finset (Fin 5)).erase u).erase c).erase d).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2.1.symm,
                  Finset.mem_erase.mpr ⟨hud.symm, Finset.mem_univ d⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huc.symm, Finset.mem_univ c⟩),
                Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          calc degL u ≤ _ := Finset.card_le_card hsub
            _ = 2 := hcard2
        have hsum_le8 : ∑ u : Fin 5, degL u ≤ 8 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2.1.symm, Finset.mem_univ d⟩)]
          have hrem : ∑ u ∈ (Finset.univ.erase c).erase d, degL u ≤ 6 := by
            calc ∑ u ∈ (Finset.univ.erase c).erase d, degL u
                ≤ ∑ _u ∈ (Finset.univ.erase c).erase d, 2 := Finset.sum_le_sum (fun u hu =>
                    hle2 u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu))
              _ = 6 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem
                    (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2.1.symm, Finset.mem_univ d⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
                  rfl
          change degL d = 1 at hd1
          omega
        omega
      have hall2 : ∀ c : Fin 5, degL c = 2 := by
        have hge2 : ∀ c : Fin 5, 2 ≤ degL c := fun c => by have hpos : 1 ≤ degL c := hdeg_pos c; have := hno1 c; omega
        intro c
        by_contra hne
        have hgt2 : 2 < degL c := lt_of_le_of_ne (hge2 c) (Ne.symm hne)
        have hgt10 : 10 < ∑ u : Fin 5, degL u := by
          calc 10 = ∑ _u : Fin 5, 2 := by decide
            _ < _ := Finset.sum_lt_sum (fun u _ => hge2 u) ⟨c, Finset.mem_univ _, hgt2⟩
        omega
      -- Every vertex has exact degree 2 in L on Fin 5 -> trace the unique 5-cycle a₀ - a₁ - a₂ - a₃ - a₄ - a₀!
      have hex_other : ∀ x y : Fin 5, adj x y → ∃ z : Fin 5, adj x z ∧ z ≠ y := fun x y _ => by
        have hgt1 : 1 < (Finset.univ.filter (fun z => adj x z)).card := by change 1 < degL x; rw [hall2 x]; omega
        obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hgt1 y
        exact ⟨z, (Finset.mem_filter.mp hz).2, hzy⟩
      have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨hne, hpos⟩ =>
        ⟨(Ne.symm hne), by rw [hw_symm]; exact hpos⟩
      have huniq_two : ∀ x y z : Fin 5, adj x y → adj x z → y ≠ z →
          ∀ t : Fin 5, adj x t → t = y ∨ t = z := by
        intro x y z hxy hxz hyz t hxt
        have hEq : Finset.univ.filter (fun u => adj x u) = {y, z} :=
          (Finset.eq_of_subset_of_card_le (by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
            · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
            (by rw [Finset.card_pair hyz]; exact (hall2 x).le)).symm
        have ht : t ∈ ({y, z} : Finset (Fin 5)) := by
          rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩
        simpa using ht
      let a₀ : Fin 5 := 0
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by rw [hall2 a₀]; omega : 0 < degL a₀)
      have h01_adj : adj a₀ a₁ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨a₂, h12_adj, h20_ne⟩ := hex_other a₁ a₀ (hadj_symm _ _ h01_adj)
      obtain ⟨a₃, h23_adj, h31_ne⟩ := hex_other a₂ a₁ (hadj_symm _ _ h12_adj)
      -- a₃ ≠ a₀: if a₃ = a₀, then {a₀, a₁, a₂} is a closed triangle (all 3 have deg 2 inside it),
      -- so the remaining 2 vertices have max deg 1, contradicting hall2!
      have h30_ne : a₃ ≠ a₀ := by
        intro hEq; subst hEq
        let Rem2 : Finset (Fin 5) := ((Finset.univ.erase a₀).erase a₁).erase a₂
        have hRem2 : Rem2.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12_adj.1.symm, Finset.mem_erase.mpr ⟨h20_ne, Finset.mem_univ a₂⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01_adj.1.symm, Finset.mem_univ a₁⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Rem2.card)
        have hu2 : u ≠ a₂ := Finset.ne_of_mem_erase hu
        have hu1 : u ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        have hu0 : u ≠ a₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
        have hsub : Finset.univ.filter (fun z => adj u z) ⊆ Rem2.erase u := by
          intro z hz
          have huz : adj u z := (Finset.mem_filter.mp hz).2
          have hz0 : z ≠ a₀ := fun h => by
            subst z
            rcases huniq_two a₀ a₁ a₂ h01_adj (hadj_symm _ _ h23_adj) h12_adj.1 u (hadj_symm _ _ huz) with rfl | rfl <;>
              contradiction
          have hz1 : z ≠ a₁ := fun h => by
            subst z
            rcases huniq_two a₁ a₀ a₂ (hadj_symm _ _ h01_adj) h12_adj h20_ne.symm u (hadj_symm _ _ huz) with rfl | rfl <;>
              contradiction
          have hz2 : z ≠ a₂ := fun h => by
            subst z
            rcases huniq_two a₂ a₁ a₀ (hadj_symm _ _ h12_adj) h23_adj h01_adj.1.symm u (hadj_symm _ _ huz) with rfl | rfl <;>
              contradiction
          exact Finset.mem_erase.mpr ⟨huz.1.symm, Finset.mem_erase.mpr ⟨hz2,
            Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩⟩⟩⟩
        have hle1 : degL u ≤ 1 := by
          calc degL u ≤ (Rem2.erase u).card := Finset.card_le_card hsub
            _ = 1 := by rw [Finset.card_erase_of_mem hu, hRem2]
        have := hall2 u; omega
      obtain ⟨a₄, h34_adj, h42_ne⟩ := hex_other a₃ a₂ (hadj_symm _ _ h23_adj)
      have h41_ne : a₄ ≠ a₁ := fun h => by
        subst a₄
        rcases huniq_two a₁ a₀ a₂ (hadj_symm _ _ h01_adj) h12_adj h20_ne.symm a₃ (hadj_symm _ _ h34_adj) with h1 | h2
        · exact h30_ne h1
        · exact h23_adj.1.symm h2
      have h40_ne : a₄ ≠ a₀ := fun h => by
        subst a₄
        -- Then {a₀, a₁, a₂, a₃} is a 4-cycle (all 4 have deg 2 inside it), leaving the 5th vertex with deg 0!
        let Rem1 : Finset (Fin 5) := (((Finset.univ.erase a₀).erase a₁).erase a₂).erase a₃
        have hRem1 : Rem1.card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23_adj.1.symm, Finset.mem_erase.mpr ⟨h31_ne, Finset.mem_erase.mpr ⟨h30_ne, Finset.mem_univ a₃⟩⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12_adj.1.symm, Finset.mem_erase.mpr ⟨h20_ne, Finset.mem_univ a₂⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01_adj.1.symm, Finset.mem_univ a₁⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Rem1.card)
        have hu3 : u ≠ a₃ := Finset.ne_of_mem_erase hu
        have hu2 : u ≠ a₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        have hu1 : u ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
        have hu0 : u ≠ a₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hall2 u]; omega : 0 < degL u)
        have huz : adj u z := (Finset.mem_filter.mp hz).2
        have hz_in : z ∈ ({a₀, a₁, a₂, a₃, u} : Finset (Fin 5)) := by
          have hEq5 : ({a₀, a₁, a₂, a₃, u} : Finset (Fin 5)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by
              rw [Finset.card_insert_of_notMem (by simp [h01_adj.1, h20_ne.symm, h30_ne.symm, hu0.symm]),
                  Finset.card_insert_of_notMem (by simp [h12_adj.1, h31_ne.symm, hu1.symm]),
                  Finset.card_insert_of_notMem (by simp [h23_adj.1, hu2.symm]),
                  Finset.card_pair hu3.symm, Fintype.card_fin])
          rw [hEq5]; exact Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
        rcases hz_in with h | h | h | h | h <;> subst z
        · rcases huniq_two a₀ a₁ a₃ h01_adj (hadj_symm _ _ h34_adj) h31_ne.symm u (hadj_symm _ _ huz) with rfl | rfl <;> contradiction
        · rcases huniq_two a₁ a₀ a₂ (hadj_symm _ _ h01_adj) h12_adj h20_ne.symm u (hadj_symm _ _ huz) with rfl | rfl <;> contradiction
        · rcases huniq_two a₂ a₁ a₃ (hadj_symm _ _ h12_adj) h23_adj h31_ne.symm u (hadj_symm _ _ huz) with rfl | rfl <;> contradiction
        · rcases huniq_two a₃ a₂ a₀ (hadj_symm _ _ h23_adj) h34_adj h20_ne u (hadj_symm _ _ huz) with rfl | rfl <;> contradiction
        · exact huz.1 rfl
      -- a₄ must have a second neighbor besides a₃; since a₁, a₂, a₃ already have their 2 neighbors, it MUST be a₀!
      obtain ⟨b, h4b_adj, hb3⟩ := hex_other a₄ a₃ (hadj_symm _ _ h34_adj)
      have h40_adj : adj a₄ a₀ := by
        have hb_eq : b = a₀ := by
          have hb_in : b ∈ ({a₀, a₁, a₂, a₃, a₄} : Finset (Fin 5)) := by
            have hEq5 : ({a₀, a₁, a₂, a₃, a₄} : Finset (Fin 5)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by
                rw [Finset.card_insert_of_notMem (by simp [h01_adj.1, h20_ne.symm, h30_ne.symm, h40_ne.symm]),
                    Finset.card_insert_of_notMem (by simp [h12_adj.1, h31_ne.symm, h41_ne.symm]),
                    Finset.card_insert_of_notMem (by simp [h23_adj.1, h42_ne.symm]),
                    Finset.card_pair h34_adj.1, Fintype.card_fin])
            rw [hEq5]; exact Finset.mem_univ b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with h | h | h | h | h <;> subst b
          · rfl
          · exfalso; rcases huniq_two a₁ a₀ a₂ (hadj_symm _ _ h01_adj) h12_adj h20_ne.symm a₄ (hadj_symm _ _ h4b_adj) with h | h <;>
              [exact h40_ne h; exact h42_ne h]
          · exfalso; rcases huniq_two a₂ a₁ a₃ (hadj_symm _ _ h12_adj) h23_adj h31_ne.symm a₄ (hadj_symm _ _ h4b_adj) with h | h <;>
              [exact h41_ne h; exact h34_adj.1.symm h]
          · exact False.elim (hb3 rfl)
          · exact False.elim (h4b_adj.1 rfl)
        rwa [← hb_eq]
      obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4⟩ :=
        exists_perm5_of_distinct a₀ a₁ a₂ a₃ a₄ h01_adj.1 h20_ne.symm h30_ne.symm h40_ne.symm
          h12_adj.1 h31_ne.symm h41_ne.symm h23_adj.1 h42_ne.symm h34_adj.1
      -- Every non-cycle pair has weight 0 (since each vertex already has its 2 neighbors on the 5-cycle!)
      have hcycle_adj : ∀ i : Fin 5, adj (σ i) (σ ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
        intro i; fin_cases i <;> simp [hσ0, hσ1, hσ2, hσ3, hσ4, h01_adj, h12_adj, h23_adj, h34_adj, h40_adj]
      have hnon_zero : ∀ i j : Fin 5, i ≠ j → ¬ @isOddCycleEdge 2 0 i j → w (σ i) (σ j) = 0 := by
        intro i j hij hnot
        by_contra hpos
        have hadj_ij : adj (σ i) (σ j) := ⟨fun h => hij (σ.injective h), by omega⟩
        let i_next : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
        let i_prev : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
        have h1 : adj (σ i) (σ i_next) := hcycle_adj i
        have h2 : adj (σ i) (σ i_prev) := by
          have := hcycle_adj i_prev
          have hEq : (⟨(i_prev.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
            apply Fin.ext; dsimp [i_prev]; omega
          rw [hEq] at this; exact hadj_symm _ _ this
        have hne_np : σ i_next ≠ σ i_prev := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [i_next, i_prev] at this; omega
        rcases huniq_two (σ i) (σ i_next) (σ i_prev) h1 h2 hne_np (σ j) hadj_ij with hEq | hEq
        · have hj := σ.injective hEq
          apply hnot; refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ?_⟩
          simp [hj, i_next]
        · have hj := σ.injective hEq
          apply hnot; refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inr ?_⟩
          rw [hj]; dsimp [i_prev]; omega
      -- The 5 consecutive equations w01 + w12 = 2q, ..., w40 + w01 = 2q uniquely force all 5 = q!
      have hcyc_eq : ∀ i : Fin 5,
          w (σ i) (σ ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) +
          w (σ i) (σ ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩) = 2 * q := by
        intro i
        have hs := hsum_pair (σ i)
        have hsum_perm : ∑ d ∈ Finset.univ.erase (σ i), w (σ i) d =
            ∑ j ∈ Finset.univ.erase i, w (σ i) (σ j) := by
          refine Finset.sum_bij (fun d _ => σ.symm d) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_ (fun d _ => by simp)
          · intro d hd; exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hd) (by rw [← h, σ.apply_symm_apply]), Finset.mem_univ _⟩
          · intro j hj; exact ⟨σ j, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (σ.injective h), Finset.mem_univ _⟩, by simp⟩
        rw [hsum_perm] at hs
        let i_next : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
        let i_prev : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
        have hne1 : i_next ≠ i := by intro h; have he := congrArg Fin.val h; dsimp [i_prev, i_next] at he; omega
        have hne2 : i_prev ≠ i := by intro h; have he := congrArg Fin.val h; dsimp [i_prev, i_next] at he; omega
        have hne12 : i_prev ≠ i_next := by intro h; have he := congrArg Fin.val h; dsimp [i_prev, i_next] at he; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ i_next⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ i_prev⟩⟩)] at hs
        have hrest0 : ∑ j ∈ ((Finset.univ.erase i).erase i_next).erase i_prev, w (σ i) (σ j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjp : j ≠ i_prev := Finset.ne_of_mem_erase hj
          have hjn : j ≠ i_next := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
          apply hnon_zero i j hji.symm
          intro ho
          rcases ho.2.2 with ho | ho
          · exact hjn (Fin.ext (by simpa [i_next] using ho))
          · apply hjp
            apply Fin.ext
            dsimp [i_prev]
            omega
        rw [hrest0, add_zero] at hs
        exact hs
      have e0 := hcyc_eq 0; have e1 := hcyc_eq 1; have e2 := hcyc_eq 2
      have e3 := hcyc_eq 3; have e4 := hcyc_eq 4
      change w (σ 0) (σ 1) + w (σ 0) (σ 4) = 2*q at e0
      change w (σ 1) (σ 2) + w (σ 1) (σ 0) = 2*q at e1
      change w (σ 2) (σ 3) + w (σ 2) (σ 1) = 2*q at e2
      change w (σ 3) (σ 4) + w (σ 3) (σ 2) = 2*q at e3
      change w (σ 4) (σ 0) + w (σ 4) (σ 3) = 2*q at e4
      have s01 := hw_symm (σ 1) (σ 0); have s12 := hw_symm (σ 2) (σ 1)
      have s23 := hw_symm (σ 3) (σ 2); have s34 := hw_symm (σ 4) (σ 3)
      have s40 := hw_symm (σ 0) (σ 4)
      have hw01 : w (σ 0) (σ 1) = q := by omega
      have hw12 : w (σ 1) (σ 2) = q := by omega
      have hw23 : w (σ 2) (σ 3) = q := by omega
      have hw34 : w (σ 3) (σ 4) = q := by omega
      have hw40 : w (σ 4) (σ 0) = q := by omega
      refine ⟨σ, fun i j hij => ?_⟩
      by_cases hO : @isOddCycleEdge 2 0 i j
      · rw [ite_eq_left hO]
        have cases5 : ∀ u v : Fin 5, @isOddCycleEdge 2 0 u v →
            (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
            (u = 4 ∧ v = 0) ∨ (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨
            (v = 3 ∧ u = 4) ∨ (v = 4 ∧ u = 0) := by
          unfold isOddCycleEdge
          decide
        rcases cases5 i j hO with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          first | assumption | rw [hw_symm]; assumption
      · rw [ite_eq_right hO]
        exact hnon_zero i j hij hO

end PaletteIndexBiregular
