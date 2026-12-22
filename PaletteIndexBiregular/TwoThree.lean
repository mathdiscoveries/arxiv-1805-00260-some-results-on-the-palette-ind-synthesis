/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FiveObstruction

@[expose] public section

namespace PaletteIndexBiregular

open Classical

lemma palette_difference {C : Type*} {A B : Finset C} (hne : A ≠ B)
    (hle : B.card ≤ A.card) : ∃ c ∈ A, c ∉ B := by
  by_contra! h
  exact hne (Finset.eq_of_subset_of_card_le h hle)

set_option maxHeartbeats 3000000

/-- With two palettes on one side and three on the other, the witnesses
to noncontainment have incompatible color frequencies. -/
lemma forbid_two_three {C : Type*} [DecidableEq C]
    (A B : Finset (Finset C)) (f g : Finset C → ℕ) (a b : ℕ)
    (hac : A.card = 2) (hbc : B.card = 3)
    (ha : ∀ S ∈ A, S.card = a) (hb : ∀ S ∈ B, S.card = b)
    (hf : ∀ S ∈ A, 0 < f S) (hg : ∀ S ∈ B, 0 < g S)
    (hfreq : ∀ c : C, ∑ S ∈ A.filter (fun S => c ∈ S), f S =
                       ∑ S ∈ B.filter (fun S => c ∈ S), g S)
    (hbal : a * (∑ S ∈ A, f S) = b * (∑ S ∈ B, g S))
    (hd : (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 9) ∨
          (a = 7 ∧ b = 5) ∨ (a = 9 ∧ b = 7)) : False := by
  obtain ⟨U,V,huv,rfl⟩ := Finset.card_eq_two.mp hac
  obtain ⟨X,Y,Z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hbc
  have hxn : X ∉ ({Y,Z} : Finset (Finset C)) := by simp [hxy,hxz]
  have hu : 0 < f U := hf U (by simp)
  have hv : 0 < f V := hf V (by simp)
  have hx : 0 < g X := hg X (by simp)
  have hy : 0 < g Y := hg Y (by simp)
  have hz : 0 < g Z := hg Z (by simp)
  have hU := ha U (by simp)
  have hV := ha V (by simp)
  have hX := hb X (by simp)
  have hY := hb Y (by simp)
  have hZ := hb Z (by simp)
  simp only [Finset.sum_filter, Finset.sum_insert (Finset.notMem_singleton.mpr huv),
    Finset.sum_insert hxn, Finset.sum_insert (Finset.notMem_singleton.mpr hyz),
    Finset.sum_singleton] at hfreq hbal
  rw [← add_assoc (g X)] at hbal
  have diff {P Q : Finset C} (hp : Q.card < P.card) : ∃ c ∈ P, c ∉ Q :=
    palette_difference (fun he => by subst P; omega) hp.le
  have dXZ : distinguishes (g X) (g Z) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hxy (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  have dXY : distinguishes (g X) (g Y) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hxz (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  have dYX : distinguishes (g Y) (g X) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hyz (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  have dYZ : distinguishes (g Y) (g Z) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hxy.symm (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  have dZY : distinguishes (g Z) (g Y) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hxz.symm (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  have dZX : distinguishes (g Z) (g X) (f U) (f V) := by
    obtain ⟨c,h1,h2⟩ := palette_difference hyz.symm (by omega)
    have h := hfreq c
    simp only [ite_eq_left h1, ite_eq_right h2] at h
    unfold distinguishes
    split_ifs at h <;> omega
  by_cases hlt : a < b
  · have balance : 5*(f U+f V) = 7*(g X+g Y+g Z) ∨ 7*(f U+f V) = 9*(g X+g Y+g Z) := by
      rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    refine smaller_two _ _ _ _ _ hu hv hx hy hz balance dXY dXZ dYZ dYX dZX dZY ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨c,h1,h2⟩ := diff (show V.card < X.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show U.card < X.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show V.card < Y.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show U.card < Y.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show V.card < Z.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show U.card < Z.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursIn
      split_ifs at h <;> omega
  · have balance : 7*(f U+f V) = 5*(g X+g Y+g Z) ∨ 9*(f U+f V) = 7*(g X+g Y+g Z) := by
      rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    refine larger_two _ _ _ _ _ hu hv hx hy hz balance dXY dXZ dYZ dYX dZX dZY ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨c,h1,h2⟩ := diff (show X.card < U.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show X.card < V.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show Y.card < U.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show Y.card < V.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show Z.card < U.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega
    · obtain ⟨c,h1,h2⟩ := diff (show Z.card < V.card by omega)
      have h := hfreq c
      simp only [ite_eq_left h1, ite_eq_right h2] at h
      unfold occursOutside
      split_ifs at h <;> omega

end PaletteIndexBiregular
