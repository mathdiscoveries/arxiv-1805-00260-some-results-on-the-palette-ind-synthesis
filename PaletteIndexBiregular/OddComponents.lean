/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.TutteMatching

/-! # Odd components after restoring one vertex -/

public section
namespace PaletteIndexBiregular
open Classical

variable {V : Type*} [Fintype V]

/-- Deleting a vertex set leaves components whose odd count has the
same parity as the number of remaining vertices. -/
lemma oddComps_parity (H : SimpleGraph V) (S : Finset V) :
    (oddComps H S).card % 2 = (Finset.univ \ S).card % 2 := by
  have cover : (sgComps H S).biUnion id = Finset.univ \ S := by
    ext v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, hC, hv⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC
      exact (Finset.mem_filter.mp hv).1
    · intro hv
      exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
        Finset.mem_filter.mpr ⟨hv, sgReach_refl H _ v⟩⟩
  have total := Finset.card_biUnion (sgComps_pairwiseDisjoint H S)
  rw [cover] at total
  rw [total]
  simp only [id]
  unfold oddComps
  generalize sgComps H S = D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert C D hC ih =>
    rw [Finset.sum_insert hC, Finset.filter_insert]
    have hnot : C ∉ D.filter (fun A => Odd A.card) :=
      fun h => hC (Finset.mem_filter.mp h).1
    by_cases h : Odd C.card
    · rw [if_pos h, Finset.card_insert_of_notMem hnot]
      rcases h with ⟨n, hn⟩
      omega
    · rw [if_neg h]
      have hEven := Nat.not_odd_iff_even.mp h
      rcases hEven with ⟨n, hn⟩
      omega

/-- Restoring a vertex that touches at most two components decreases the
odd component count by at most one. Untouched components persist, and
parity rules out a decrease of exactly two. -/
lemma oddComps_erase_diff_le_one (H : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∈ S)
    (hdeg : ((sgComps H S).filter (fun C => ∃ u ∈ C, H.Adj v u)).card ≤ 2) :
    (oddComps H S).card ≤ (oddComps H (S.erase v)).card + 1 := by
  let T := (sgComps H S).filter (fun C => ∃ u ∈ C, H.Adj v u)
  let R := Finset.univ \ S
  let R' := Finset.univ \ S.erase v
  have sub : R ⊆ R' := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hxS => (Finset.mem_sdiff.mp hx).2 (Finset.mem_of_mem_erase hxS)⟩
  have persist : oddComps H S \ T ⊆ oddComps H (S.erase v) := by
    intro C hC
    obtain ⟨hodd, hout⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨hcomp, hpar⟩ := Finset.mem_filter.mp hodd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcomp
    have stay {x : V} (hx : sgReach H R' a x) : x ∈ R ∧ sgReach H R a x := by
      induction hx with
      | refl => exact ⟨ha, .refl⟩
      | @tail b c _ step ih =>
        have hne : c ≠ v := by
          rintro rfl
          exact hout (Finset.mem_filter.mpr ⟨hcomp, b,
            Finset.mem_filter.mpr ih, step.2.2.symm⟩)
        have hc : c ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hcS => (Finset.mem_sdiff.mp step.2.1).2 (Finset.mem_erase.mpr ⟨hne, hcS⟩)⟩
        exact ⟨hc, Relation.ReflTransGen.tail ih.2 ⟨ih.1, hc, step.2.2⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, sub ha, ?_⟩, hpar⟩
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => stay h.2
    · rintro ⟨hx, path⟩
      refine ⟨sub hx, ?_⟩
      clear hx
      induction path with
      | refl => exact .refl
      | tail _ step ih =>
        exact Relation.ReflTransGen.tail ih ⟨sub step.1, sub step.2.1, step.2.2⟩
  have bound : (oddComps H S).card ≤ (oddComps H (S.erase v)).card + T.card := by
    have cover : oddComps H S ⊆ oddComps H (S.erase v) ∪ T := by
      intro C hC
      by_cases h : C ∈ T
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (persist (Finset.mem_sdiff.mpr ⟨hC, h⟩))
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hT : T.card ≤ 2 := hdeg
  have hp := oddComps_parity H S
  have hq := oddComps_parity H (S.erase v)
  have he : Finset.univ \ S.erase v = insert v (Finset.univ \ S) := by
    ext w
    by_cases h : w = v <;> simp [h]
  rw [he, Finset.card_insert_of_notMem (by simp [hv])] at hq
  omega

end PaletteIndexBiregular
