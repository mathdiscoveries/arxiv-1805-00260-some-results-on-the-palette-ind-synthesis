/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.CycleWalk

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-- On an odd cycle, a constant sum of adjacent edge weights forces
both weights at each vertex to be equal. -/
lemma odd_weights (m q : ℕ) (hm : 3 ≤ m) (ho : Odd m) (cw : ℕ → ℕ)
    (hs : ∀ i, i+1 < m → cw i + cw (i+1) = 2*q)
    (h0 : cw (m-1) + cw 0 = 2*q) : ∀ i, i < m → cw i = q := by
  have even : ∀ k, 2*k < m → cw (2*k) = cw 0 := by
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      have := hs (2*k) (by omega)
      have := hs (2*k+1) (by omega)
      have := ih (by omega)
      omega
  obtain ⟨k,hk⟩ := ho
  have he := even k (by omega)
  rw [show m-1 = 2*k by omega] at h0
  intro i
  induction i with
  | zero => intro; omega
  | succ i ih =>
    intro h
    have := hs i h
    have := ih (by omega)
    omega

lemma cycle_weights {n m q : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (w : Fin n → Fin n → ℕ) (hw : ∀ x y, w x y = w y x)
    (hs : ∀ x, ∑ y ∈ Finset.univ.erase x, w x y = 2*q)
    (cyc : ℕ → Fin n)
    (ha : ∀ i, cyc i ≠ cyc (i+1) ∧ 0 < w (cyc i) (cyc (i+1)))
    (hdeg : ∀ i, (Finset.univ.filter (fun d => cyc i ≠ d ∧ 0 < w (cyc i) d)).card = 2)
    (he : cyc m = cyc 0)
    (hi : ∀ i j, i < m → j < m → cyc i = cyc j → i = j) :
    (∀ i, i < m → w (cyc i) (cyc ((i+1)%m)) = q) ∧
    (∀ i j, i < m → j < m → i ≠ j → j ≠ (i+1)%m → i ≠ (j+1)%m →
      w (cyc i) (cyc j) = 0) := by
  let nxt := fun i : ℕ => (i+1)%m
  let prev := fun i : ℕ => if i = 0 then m-1 else i-1
  let adj := fun x y => x ≠ y ∧ 0 < w x y
  have hn (i) : nxt i < m := Nat.mod_lt _ (by omega)
  have hp (i) (h : i < m) : prev i < m := by unfold prev; split <;> omega
  have wrap (i) (h : i < m) : nxt i = if i+1 = m then 0 else i+1 := by
    unfold nxt; split
    · rw [show i+1 = m by assumption, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hnp (i) (h : i < m) : nxt (prev i) = i := by
    rw [wrap _ (hp _ h)]; unfold prev; split_ifs <;> omega
  have hr (i) (h : i < m) : adj (cyc i) (cyc (nxt i)) := by
    rw [wrap i h]; split
    · have := ha i
      rwa [show i+1 = m by assumption, he] at this
    · exact ha i
  have hl (i) (h : i < m) : adj (cyc i) (cyc (prev i)) := by
    have := hr _ (hp _ h)
    rw [hnp _ h] at this
    exact ⟨this.1.symm,by rw [hw]; exact this.2⟩
  have hd (i) (h : i < m) : cyc (prev i) ≠ cyc (nxt i) := by
    intro e
    have := hi _ _ (hp _ h) (hn _) e
    rw [wrap _ h] at this
    unfold prev at this
    split_ifs at this <;> omega
  have hz (i) (h : i < m) (u) (h1 : u ≠ cyc i) (h2 : u ≠ cyc (prev i))
      (h3 : u ≠ cyc (nxt i)) : w (cyc i) u = 0 := by
    by_contra! hpos
    have aux : ∀ v, v = cyc i → adj v u → u = cyc (prev i) ∨ u = cyc (nxt i) := by
      intro v hv0 hv; subst v
      refine two_neighbors adj ?_ (hl i h) (hr i h) (hd i h) hv
      refine Eq.trans ?_ (hdeg i)
      apply congrArg Finset.card
      ext; simp only [Finset.mem_filter,adj]
    exact (aux _ rfl ⟨h1.symm,by omega⟩).elim h2 h3
  let cw := fun i => w (cyc i) (cyc (nxt i))
  have pair (i) (h : i < m) : cw (prev i) + cw i = 2*q := by
    have sum := hs (cyc i)
    have hlm := Finset.mem_erase.mpr ⟨(hl i h).1.symm, Finset.mem_univ _⟩
    have hrm := Finset.mem_erase.mpr ⟨(hd i h).symm, Finset.mem_erase.mpr
      ⟨(hr i h).1.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hlm, ← Finset.add_sum_erase _ _ hrm] at sum
    have zero : ∑ u ∈ ((Finset.univ.erase (cyc i)).erase (cyc (prev i))).erase (cyc (nxt i)),
        w (cyc i) u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_erase] at hu
      exact hz i h u hu.2.2.1 hu.2.1 hu.1
    rw [zero,add_zero] at sum
    unfold cw
    rw [hnp i h,hw (cyc (prev i))]
    exact sum
  constructor
  · apply odd_weights m q hm ho cw
    · intro i h
      have := pair (i+1) h
      simpa [prev] using this
    · simpa [prev] using pair 0 (by omega)
  · intro i j h g ne nr nl
    apply hz i h
    · exact fun e => ne (hi _ _ h g e.symm)
    · intro e
      have eq := hi _ _ g (hp i h) e
      apply nl
      rw [eq]; exact (hnp i h).symm
    · exact fun e => nr (hi _ _ g (hn i) e)

end PaletteIndexBiregular
