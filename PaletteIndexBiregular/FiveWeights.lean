/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.Support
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

/-! # The four-edge support of missing color pairs -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical


/-- In the support graph of omitted pairs, degree one forces an isolated edge. -/
lemma isolated_weight {n : ℕ} (w : Fin n → Fin n → ℕ) (q : ℕ) (hq_pos : 0 < q)
    (hw_symm : ∀ c d, w c d = w d c)
    (hsum_pair : ∀ c, ∑ d ∈ Finset.univ.erase c, w c d = 2*q) :
    let adj := fun c d => c ≠ d ∧ 0 < w c d
    let degL := fun c => (Finset.univ.filter (fun d => adj c d)).card
    (∀ c, 1 ≤ degL c) ∧ (∀ c d, degL c = 1 → adj c d →
      w c d = 2*q ∧ degL d = 1 ∧ ∀ u, u ≠ c → u ≠ d → w c u = 0 ∧ w d u = 0) := by
    dsimp only
    let adj : Fin n → Fin n → Prop := fun c d => c ≠ d ∧ 0 < w c d
    let degL : Fin n → ℕ := fun c => (Finset.univ.filter (fun d => adj c d)).card
    have hdeg_pos : ∀ c : Fin n, 1 ≤ degL c := by
      intro c
      by_contra hlt
      have h0 : Finset.univ.filter (fun d => adj c d) = ∅ := Finset.card_eq_zero.mp (by change degL c = 0; omega)
      have hs := hsum_pair c
      have hsum0 : ∑ d ∈ Finset.univ.erase c, w c d = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        by_contra hpos
        have hmem : d ∈ Finset.univ.filter (fun d => adj c d) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.ne_of_mem_erase hd).symm, by omega⟩
        rw [h0] at hmem; simp at hmem
      omega
    -- Key isolated-K₂ lemma: if degL c = 1 with neighbor d, then w c d = 2q, degL d = 1,
    -- and every other vertex in univ \ {c, d} has no edges to {c, d}
    have hiso : ∀ c d : Fin n, degL c = 1 → adj c d →
        w c d = 2 * q ∧ degL d = 1 ∧ ∀ u : Fin n, u ≠ c → u ≠ d → w c u = 0 ∧ w d u = 0 := by
      intro c d hdeg1 hadj
      have hfilt : Finset.univ.filter (fun z => adj c z) = {d} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
          fun z hz => Finset.card_le_one.mp hdeg1.le _ hz _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
      have hwc0 : ∀ u : Fin n, u ≠ c → u ≠ d → w c u = 0 := by
        intro u huc hud; by_contra hpos
        have hmem : u ∈ Finset.univ.filter (fun z => adj c z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc.symm, by omega⟩
        rw [hfilt, Finset.mem_singleton] at hmem; exact hud hmem
      have hwcd : w c d = 2 * q := by
        have hs := hsum_pair c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ d⟩)] at hs
        have hrest : ∑ z ∈ (Finset.univ.erase c).erase d, w c z = 0 :=
          Finset.sum_eq_zero (fun z hz => hwc0 z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
            (Finset.ne_of_mem_erase hz))
        omega
      have hwd0 : ∀ u : Fin n, u ≠ c → u ≠ d → w d u = 0 := by
        intro u huc hud
        have hs := hsum_pair d
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.1, Finset.mem_univ c⟩),
            hw_symm d c, hwcd] at hs
        have hle : w d u ≤ ∑ z ∈ (Finset.univ.erase d).erase c, w d z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨huc, Finset.mem_erase.mpr ⟨hud, Finset.mem_univ u⟩⟩)
        omega
      have hdegd : degL d = 1 := by
        have hEq : Finset.univ.filter (fun z => adj d z) = {c} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hdz, hpos⟩
            by_contra hzc
            have := hwd0 z hzc hdz.symm; omega
          · rintro rfl; exact ⟨hadj.1.symm, by rw [hw_symm]; exact hadj.2⟩
        dsimp only [degL]; rw [hEq, Finset.card_singleton]
      exact ⟨hwcd, hdegd, fun u huc hud => ⟨hwc0 u huc hud, hwd0 u huc hud⟩⟩
    exact ⟨hdeg_pos, hiso⟩

set_option maxHeartbeats 1100000 in
/-- Four supported pairs form an isolated edge and a triangle. -/
lemma four_pair_weights (w : Fin 5 → Fin 5 → ℕ) (q : ℕ) (hq_pos : 0 < q)
    (hw_symm : ∀ c d, w c d = w d c)
    (hsum_pair : ∀ c, ∑ d ∈ Finset.univ.erase c, w c d = 2*q)
    (hsum : ∑ c : Fin 5, (Finset.univ.filter (fun d => c ≠ d ∧ 0 < w c d)).card = 8) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
      w (σ i) (σ j) = if @isK2Edge 2 1 i j then 2*q
          else if @isOddCycleEdge 2 1 i j then q else 0 := by
      obtain ⟨hdeg_pos,hiso⟩ := isolated_weight w q hq_pos hw_symm hsum_pair
      let adj : Fin 5 → Fin 5 → Prop := fun c d => c ≠ d ∧ 0 < w c d
      let degL : Fin 5 → ℕ := fun c => (Finset.univ.filter (fun d => adj c d)).card
      have hsum8 : ∑ c : Fin 5, degL c = 8 := hsum
      have hex1 : ∃ c₀ : Fin 5, degL c₀ = 1 := by
        by_contra hno; push Not at hno
        have hge2 : ∀ c : Fin 5, 2 ≤ degL c := fun c => by have hpos : 1 ≤ degL c := hdeg_pos c; have := hno c; omega
        have : 10 ≤ ∑ c : Fin 5, degL c := by
          calc 10 = ∑ _c : Fin 5, 2 := by decide
            _ ≤ _ := Finset.sum_le_sum (fun c _ => hge2 c)
        omega
      rcases hex1 with ⟨a₀, ha₀1⟩
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < degL a₀)
      have ha01_adj : adj a₀ a₁ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨hw01, ha₁1, hiso01⟩ := hiso a₀ a₁ ha₀1 ha01_adj
      -- The remaining 3 vertices {a₂, a₃, a₄} form K₃!
      let Rem : Finset (Fin 5) := (Finset.univ.erase a₀).erase a₁
      have hRem3 : Rem.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01_adj.1.symm, Finset.mem_univ a₁⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
      obtain ⟨a₂, a₃, a₄, h23, h24, h34, hRem_eq⟩ := Finset.card_eq_three.mp hRem3
      have hmemR : ∀ z ∈ ({a₂, a₃, a₄} : Finset (Fin 5)), z ≠ a₀ ∧ z ≠ a₁ := fun z hz => by
        rw [← hRem_eq] at hz
        exact ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
      have ⟨h20, h21⟩ := hmemR a₂ (by simp)
      have ⟨h30, h31⟩ := hmemR a₃ (by simp)
      have ⟨h40, h41⟩ := hmemR a₄ (by simp)
      -- Solve the 3 equations on {a₂, a₃, a₄}: w23 + w24 = 2q, w23 + w34 = 2q, w24 + w34 = 2q -> all = q!
      have heq_tri : ∀ u v z : Fin 5, u ∈ Rem → v ∈ Rem → z ∈ Rem →
          u ≠ v → u ≠ z → v ≠ z → w u v + w u z = 2 * q := by
        intro u v z hu hv hz huv huz hvz
        have hpart : Finset.univ.erase u = {a₀, a₁, v, z} := by
          ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_singleton]
          have h1 : t = a₀ ∨ t = a₁ ∨ t ∈ Rem := by
            by_cases hta0 : t = a₀
            · left; exact hta0
            · by_cases hta1 : t = a₁
              · right; left; exact hta1
              · right; right; exact Finset.mem_erase.mpr ⟨hta1, Finset.mem_erase.mpr ⟨hta0, Finset.mem_univ t⟩⟩
          have hRem3' : ∀ t ∈ Rem, t = u ∨ t = v ∨ t = z := by
            intro t ht
            have hsub : ({u, v, z} : Finset (Fin 5)) ⊆ Rem := by
              intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hu
              · rcases Finset.mem_insert.mp hr' with rfl | hr''
                · exact hv
                · rw [Finset.mem_singleton.mp hr'']; exact hz
            have hEqR : ({u, v, z} : Finset (Fin 5)) = Rem :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_insert_of_notMem (by simp [huv, huz]), Finset.card_pair hvz, hRem3])
            rw [← hEqR] at ht; simpa using ht
          constructor
          · intro htu
            rcases h1 with rfl | rfl | htR
            · left; rfl
            · right; left; rfl
            · rcases hRem3' t htR with rfl | rfl | rfl
              · exact False.elim (htu rfl)
              · right; right; left; rfl
              · right; right; right; rfl
          · rintro (rfl | rfl | rfl | rfl)
            · exact (hmemR u (hRem_eq ▸ hu)).1.symm
            · exact (hmemR u (hRem_eq ▸ hu)).2.symm
            · exact huv.symm
            · exact huz.symm
        have hs := hsum_pair u
        have ⟨hu0, hu1⟩ := hmemR u (hRem_eq ▸ hu)
        have ⟨hv0, hv1⟩ := hmemR v (hRem_eq ▸ hv)
        have ⟨hz0, hz1⟩ := hmemR z (hRem_eq ▸ hz)
        rw [hpart, Finset.sum_insert (by simp [ha01_adj.1, hv0.symm, hz0.symm]),
            Finset.sum_insert (by simp [hv1.symm, hz1.symm]), Finset.sum_pair hvz] at hs
        have h0a : w u a₀ = 0 := by rw [hw_symm]; exact (hiso01 u hu0 hu1).1
        have h0b : w u a₁ = 0 := by rw [hw_symm]; exact (hiso01 u hu0 hu1).2
        omega
      have ha2R : a₂ ∈ Rem := by rw [hRem_eq]; simp
      have ha3R : a₃ ∈ Rem := by rw [hRem_eq]; simp
      have ha4R : a₄ ∈ Rem := by rw [hRem_eq]; simp
      have e234 : w a₂ a₃ + w a₂ a₄ = 2 * q := heq_tri a₂ a₃ a₄ ha2R ha3R ha4R h23 h24 h34
      have e324 : w a₃ a₂ + w a₃ a₄ = 2 * q := heq_tri a₃ a₂ a₄ ha3R ha2R ha4R h23.symm h34 h24
      have e423 : w a₄ a₂ + w a₄ a₃ = 2 * q := heq_tri a₄ a₂ a₃ ha4R ha2R ha3R h24.symm h34.symm h23
      rw [hw_symm a₃ a₂] at e324
      rw [hw_symm a₄ a₂, hw_symm a₄ a₃] at e423
      have hw23 : w a₂ a₃ = q := by omega
      have hw24 : w a₂ a₄ = q := by omega
      have hw34 : w a₃ a₄ = q := by omega
      obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4⟩ :=
        exists_perm5_of_distinct a₀ a₁ a₂ a₃ a₄ ha01_adj.1 h20.symm h30.symm h40.symm
          h21.symm h31.symm h41.symm h23 h24 h34
      refine ⟨σ, fun i j hij => ?_⟩
      have hK (u v : Fin 5) : @isK2Edge 2 1 u v ↔
          ((u.val = 0 ∧ v.val = 1) ∨ (v.val = 0 ∧ u.val = 1)) := by
        simp [isK2Edge, Nat.lt_one_iff]
      have hO (u v : Fin 5) : @isOddCycleEdge 2 1 u v ↔
          2 ≤ u.val ∧ 2 ≤ v.val ∧ u ≠ v := by
        unfold isOddCycleEdge
        dsimp
        omega
      obtain ⟨z02,z12⟩ := hiso01 a₂ h20 h21
      obtain ⟨z03,z13⟩ := hiso01 a₃ h30 h31
      obtain ⟨z04,z14⟩ := hiso01 a₄ h40 h41
      fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
      all_goals
        simp [hK,hO,hσ0,hσ1,hσ2,hσ3,hσ4]
        first | assumption | rw [hw_symm]; assumption

end PaletteIndexBiregular
