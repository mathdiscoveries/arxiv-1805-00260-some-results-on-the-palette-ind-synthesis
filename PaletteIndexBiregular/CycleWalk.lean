/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FactorSupport

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {n : ℕ} (adj : Fin n → Fin n → Prop) (Rem : Finset (Fin n))

/-- Two specified distinct neighbors account for the entire degree. -/
lemma two_neighbors {v u w z : Fin n} (hdeg : (Finset.univ.filter (adj v)).card = 2)
    (hu : adj v u) (hw : adj v w) (hne : u ≠ w) (hz : adj v z) : z = u ∨ z = w := by
  have hEq : ({u,w} : Finset (Fin n)) = Finset.univ.filter (adj v) := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair hne,hdeg])
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hz' : z ∈ ({u,w} : Finset (Fin n)) := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  simpa using hz'

/-- Walk without immediate reversal in a two-regular component. -/
lemma no_backtrack_walk (hpos : 0 < Rem.card)
    (hNonIso_eq2 : ∀ v ∈ Rem, (Finset.univ.filter (adj v)).card = 2)
    (hRem_closed : ∀ c ∈ Rem, ∀ d, adj c d → d ∈ Rem) :
    ∃ cyc : ℕ → Fin n, (∀ i, cyc i ∈ Rem) ∧ (∀ i, adj (cyc i) (cyc (i+1))) ∧
      ∀ i, cyc (i+2) ≠ cyc i := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (adj v₀)).card by
    rw [hNonIso_eq2 v₀ hv₀]; decide)
  have h01_adj : adj v₀ v₁ := (Finset.mem_filter.mp hv₁).2
  have hnext : ∀ u v : Fin n, v ∈ Rem → adj u v → ∃ w, adj v w ∧ w ≠ u := by
    intro u v hv _
    obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.filter (adj v)).card by
      rw [hNonIso_eq2 v hv]; decide) u
    exact ⟨w, (Finset.mem_filter.mp hw).2, hwu⟩
  let stepPair : (Fin n × Fin n) → (Fin n × Fin n) := fun p =>
    if h : ∃ w, adj p.2 w ∧ w ≠ p.1 then (p.2, h.choose) else p
  let cycP : ℕ → Fin n × Fin n := fun k => stepPair^[k] (v₀, v₁)
  let cyc : ℕ → Fin n := fun k => (cycP k).1
  have hcyc_inv : ∀ k : ℕ, (cycP k).1 ∈ Rem ∧ (cycP k).2 ∈ Rem ∧ adj (cycP k).1 (cycP k).2 := by
    intro k; induction k with
    | zero => exact ⟨hv₀, hRem_closed v₀ hv₀ v₁ h01_adj, h01_adj⟩
    | succ k ih =>
      rcases ih with ⟨h1, h2, hadj⟩
      rw [show cycP (k + 1) = stepPair (cycP k) from Function.iterate_succ_apply' _ _ _]
      obtain ⟨w, hw⟩ := hnext (cycP k).1 (cycP k).2 h2 hadj
      have hex : ∃ w, adj (cycP k).2 w ∧ w ≠ (cycP k).1 := ⟨w, hw⟩
      simp only [stepPair, dif_pos hex]
      exact ⟨h2, hRem_closed _ h2 _ hex.choose_spec.1, hex.choose_spec.1⟩
  have step (k : ℕ) : cyc (k+1) = (cycP k).2 ∧ (cycP (k+1)).2 ≠ cyc k := by
    obtain ⟨_, hv, ha⟩ := hcyc_inv k
    have hex := hnext _ _ hv ha
    unfold cyc
    rw [show cycP (k + 1) = stepPair (cycP k) from Function.iterate_succ_apply' _ _ _]
    simp only [stepPair, dite_eq_left hex]
    exact ⟨trivial, hex.choose_spec.2⟩
  refine ⟨cyc, fun i => (hcyc_inv i).1, fun i => ?_, fun i => ?_⟩
  · rw [(step i).1]; exact (hcyc_inv i).2.2
  · rw [(step (i+1)).1]; exact (step i).2


/-- Before the first repetition a walk is injective. The repetition must close
the path at its start because an interior vertex already has both neighbors. -/
lemma trace_cycle (hpos : 0 < Rem.card)
    (hdeg : ∀ v ∈ Rem, (Finset.univ.filter (adj v)).card = 2)
    (hcl : ∀ c ∈ Rem, ∀ d, adj c d → d ∈ Rem)
    (hsymm : ∀ c d, adj c d → adj d c) (hne : ∀ c d, adj c d → c ≠ d)
    (hconn : ∀ c ∈ Rem, ∀ d ∈ Rem, Relation.ReflTransGen adj c d) :
    ∃ cyc : ℕ → Fin n, (∀ i, cyc i ∈ Rem) ∧ (∀ i, adj (cyc i) (cyc (i+1))) ∧
      cyc Rem.card = cyc 0 ∧ ∀ i j, i < Rem.card → j < Rem.card → cyc i = cyc j → i = j := by
  obtain ⟨cyc,hm,ha,hb⟩ := no_backtrack_walk adj Rem hpos hdeg hcl
  have rep : ∃ p : ℕ, ∃ i < p, cyc p = cyc i := by
    by_contra! hn
    have hi : Function.Injective (fun i : Fin (n+1) => cyc i.val) := by
      intro i j hij
      change cyc i.val = cyc j.val at hij
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hn _ _ h hij.symm).elim
      · exact Fin.ext h
      · exact (hn _ _ h hij).elim
    have := Fintype.card_le_of_injective _ hi
    simp at this
  let p := Nat.find rep
  obtain ⟨i,hip,he⟩ := Nat.find_spec rep
  change i < p at hip
  change cyc p = cyc i at he
  have hi : ∀ a b, a < p → b < p → cyc a = cyc b → a = b := by
    intro a b hap hbp hab
    rcases lt_trichotomy a b with h | h | h
    · exact (Nat.find_min rep hbp ⟨a,h,hab.symm⟩).elim
    · exact h
    · exact (Nat.find_min rep hap ⟨b,h,hab⟩).elim
  have hp : i + 3 ≤ p := by
    have h1 : p ≠ i+1 := fun h => hne _ _ (ha i) (by rw [← h]; exact he.symm)
    have h2 : p ≠ i+2 := fun h => hb i (by rw [← h]; exact he)
    omega
  have hi0 : i = 0 := by
    by_contra hn
    have hl : adj (cyc i) (cyc (i-1)) := by
      have := ha (i-1)
      rw [show i-1+1 = i by omega] at this
      exact hsymm _ _ this
    have hd : cyc (i-1) ≠ cyc (i+1) := fun eq => by
      have := hi _ _ (by omega) (by omega) eq
      omega
    have hc := ha (p-1)
    rw [show p-1+1 = p by omega,he] at hc
    rcases two_neighbors adj (hdeg _ (hm i)) hl (ha i) hd (hsymm _ _ hc) with h | h
    · have := hi _ _ (by omega) (by omega) h; omega
    · have := hi _ _ (by omega) (by omega) h; omega
  subst i
  let C := (Finset.range p).image cyc
  have hmem (k) (hk : k < p) : cyc k ∈ C :=
    Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  have closed : ∀ u ∈ C, ∀ v, adj u v → v ∈ C := by
    intro u hu v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    have hk' := Finset.mem_range.mp hk
    let l := if k = 0 then p-1 else k-1
    let r := if k+1 = p then 0 else k+1
    have hl : l < p := by unfold l; split <;> omega
    have hr : r < p := by unfold r; split <;> omega
    have hd : cyc l ≠ cyc r := fun eq => by
      have h := hi _ _ hl hr eq
      unfold l r at h
      split_ifs at h <;> omega
    have hL : adj (cyc k) (cyc l) := by
      apply hsymm
      have h := ha l
      suffices cyc (l+1) = cyc k by rwa [this] at h
      unfold l; split
      · rw [show p-1+1 = p by omega, he, show k = 0 by assumption]
      · rw [show k-1+1 = k by omega]
    have hR : adj (cyc k) (cyc r) := by
      have h := ha k
      unfold r; split
      · rwa [show k+1 = p by assumption, he] at h
      · exact h
    rcases two_neighbors adj (hdeg _ (hm k)) hL hR hd hv with rfl | rfl
    · exact hmem _ hl
    · exact hmem _ hr
  have hC : C = Rem := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
      exact hm _
    · intro u hu
      have ht := hconn _ (hm 0) u hu
      clear hu
      induction ht with
      | refl => exact hmem 0 hip
      | tail _ hstep ih => exact closed _ ih _ hstep
  have hcard : Rem.card = p := by
    rw [← hC, show C = (Finset.range p).image cyc from rfl, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha' b hb'
    exact hi a b (Finset.mem_range.mp ha') (Finset.mem_range.mp hb')
  rw [hcard]
  exact ⟨cyc,hm,ha,he,hi⟩

end PaletteIndexBiregular
