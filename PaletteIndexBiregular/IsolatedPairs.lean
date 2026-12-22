/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FiveWeights

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-- Enumerate the isolated edges of a closed set of degree-one colors. -/
lemma enumerate_pairs {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hsymm : ∀ c d, adj c d → adj d c)
    (hne : ∀ c d, adj c d → c ≠ d)
    (S : Finset (Fin n)) (h1 : ∀ c ∈ S, (Finset.univ.filter (adj c)).card = 1)
    (hScl : ∀ c ∈ S, ∀ d, adj c d → d ∈ S) :
    ∃ k : ℕ, S.card = 2*k ∧ ∃ f : Fin (2 * k) → Fin n,
      Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ m : Fin k, adj (f ⟨2 * m.1, by omega⟩) (f ⟨2 * m.1 + 1, by omega⟩) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨c, hc⟩ := hs
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (adj c)).card by rw [h1 c hc]; decide)
      have hadj_cd : adj c d := (Finset.mem_filter.mp hd).2
      have hcd := hne c d hadj_cd
      have hdS : d ∈ S := hScl c hc d hadj_cd
      let S' := (S.erase c).erase d
      have hS'_card : S'.card + 2 = S.card := by
        have h₁ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hcd.symm, hdS⟩)
        have h₂ := Finset.card_erase_add_one hc
        dsimp [S']; omega
      have hsub : S' ⊆ S := fun _ hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
      have unique (x y z : Fin n) (hx : x ∈ S) (hy : adj x y) (hz : adj x z) : y = z :=
        Finset.card_le_one.mp (h1 x hx).le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
          _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hS'_cl : ∀ u ∈ S', ∀ v, adj u v → v ∈ S' := by
        intro u hu v huv
        have hud := Finset.ne_of_mem_erase hu
        have huc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hScl u (hsub hu) v huv⟩⟩
        · rintro rfl
          exact huc (unique _ _ _ hdS (hsymm _ _ huv) (hsymm _ _ hadj_cd))
        · rintro rfl
          exact hud (unique _ _ _ hc (hsymm _ _ huv) hadj_cd)
      obtain ⟨k,hk,f',hf'_inj,hf'_mem,hf'_adj⟩ :=
        ih S' (show S' ⊂ S from ⟨hsub,fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (h hc)) rfl⟩)
          (fun x hx => h1 x (hsub hx)) hS'_cl
      refine ⟨k+1,by omega,?_⟩
      let f : Fin (2 * (k + 1)) → Fin n := fun i =>
        if h0 : i.1 < 2 * k then f' ⟨i.1, h0⟩
        else if i.1 = 2 * k then c else d
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i₁ i₂ hEq
        dsimp only [f] at hEq
        split_ifs at hEq
        · exact Fin.ext (congrArg (@Fin.val (2*k)) (hf'_inj hEq))
        · exfalso; have := hf'_mem ⟨i₁.1, by assumption⟩; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase this) hEq
        · exfalso; have := hf'_mem ⟨i₁.1, by assumption⟩; exact Finset.ne_of_mem_erase this hEq
        · exfalso; have := hf'_mem ⟨i₂.1, by assumption⟩; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase this) hEq.symm
        · exact Fin.ext (by omega)
        · exact False.elim (hcd hEq)
        · exfalso; have := hf'_mem ⟨i₂.1, by assumption⟩; exact Finset.ne_of_mem_erase this hEq.symm
        · exact False.elim (hcd hEq.symm)
        · exact Fin.ext (by have := i₁.2; have := i₂.2; omega)
      · intro i; dsimp only [f]; split_ifs with h1 h2
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hf'_mem ⟨i.1, h1⟩))
        · exact hc
        · exact hdS
      · intro m; by_cases hm : m.1 < k
        · have h1 : 2 * m.1 < 2 * k := by omega
          have h2 : 2 * m.1 + 1 < 2 * k := by omega
          simp only [f, dif_pos h1, dif_pos h2]; exact hf'_adj ⟨m.1, hm⟩
        · have hmeq : m.1 = k := by have := m.2; omega
          have h1 : ¬ (2 * m.1 < 2 * k) := by omega
          have h2 : ¬ (2 * m.1 + 1 < 2 * k) := by omega
          have h3 : 2 * m.1 = 2 * k := by omega
          have h4 : 2 * m.1 + 1 ≠ 2 * k := by omega
          simp only [f, dif_neg h1, dif_neg h2, if_pos h3, if_neg h4]; exact hadj_cd
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      exact ⟨0, by simp [hs], Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun m => Fin.elim0 m⟩

end PaletteIndexBiregular
