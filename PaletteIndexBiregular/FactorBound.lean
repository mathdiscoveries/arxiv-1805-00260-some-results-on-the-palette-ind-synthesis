/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.FactorShape
public import PaletteIndexBiregular.CycleWeights

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 2500000

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- **Theorem 3(3a):** Fixed-budget `(2r + 1)`-color factor lower bound `2r + 2 - h ≥ r + 3`
and exact `h K₂ ⊔ C_{2r + 1 - 2h}` support classification at equality. -/
theorem theorem_3_factor_lower_bound (r : ℕ) (hr : 2 ≤ r)
    (G : BipMultigraph X Y E) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    let h := G.maxEvenHalfFactor r
    h ≤ r - 1 ∧
    ∀ φ : E → Fin (2 * r + 1), G.IsProperColoring φ →
      2 * r + 2 - h ≤ (G.palettes φ).card ∧
      r + 3 ≤ (G.palettes φ).card ∧
      ((G.palettes φ).card = 2 * r + 2 - h →
        (2 * r - 1) ∣ Fintype.card Y ∧
        ∃ σ : Equiv.Perm (Fin (2 * r + 1)),
          (∀ i j : Fin (2 * r + 1), i ≠ j →
            G.missingPairCount φ (σ i) (σ j) =
              if @isK2Edge r h i j then 2 * (Fintype.card Y / (2 * r - 1))
              else if @isOddCycleEdge r h i j then Fintype.card Y / (2 * r - 1)
              else 0) ∧
          (h = 0 →
            G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod (2 * r + 1))))) := by
  dsimp only
  set h := G.maxEvenHalfFactor r
  have h_le_r1 : h ≤ r - 1 := factor_max_lt r hr G hG
  refine ⟨h_le_r1,fun φ hφ => ?_⟩
  obtain ⟨hlo,hlo',heq⟩ := factor_shape r hr G hG φ hφ
  obtain ⟨hdvd,_,hmiss2,_,hsum⟩ := factor_pairs r hr G hG φ hφ
  refine ⟨hlo,hlo',fun he => ⟨hdvd,?_⟩⟩
  let q := Fintype.card Y / (2*r-1)
  have hq_pos : 0 < q := (factor_sizes r hr G hG).2.2.2
  let w : Fin (2 * r + 1) → Fin (2 * r + 1) → ℕ := fun c d => G.missingPairCount φ c d
  have hw_symm : ∀ c d, w c d = w d c := fun c d => by
    unfold w BipMultigraph.missingPairCount; congr 1; ext x; simp only [Finset.mem_filter,and_comm]
  let adj : Fin (2 * r + 1) → Fin (2 * r + 1) → Prop := fun c d => c ≠ d ∧ 0 < w c d
  let degL : Fin (2 * r + 1) → ℕ := fun c => (Finset.univ.filter (fun d => adj c d)).card
  let Iso : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun c => degL c = 1)
  let Rem := Finset.univ \ Iso
  have hadj_symm : ∀ c d, adj c d → adj d c := fun c d ⟨hne, hpos⟩ => ⟨hne.symm, by rw [hw_symm]; exact hpos⟩
  have hsum_pair : ∀ c, ∑ d ∈ Finset.univ.erase c, w c d = 2*q := hsum
  obtain ⟨_,hiso⟩ := isolated_weight w q hq_pos hw_symm hsum_pair
  obtain ⟨⟨fIso,hfIso_inj,hfIso_mem,hfIso_adj⟩,hcard,hdeg,hcl,hconn⟩ := heq he
  let m := 2*r+1-2*h
  have hm_ge3 : 3 ≤ m := by omega
  have hm_odd : Odd m := ⟨r-h,by omega⟩
  have hRem_card : Rem.card = m := hcard
  obtain ⟨cyc,hmem,ha,hend,hinj⟩ := trace_cycle adj Rem (by omega) (by
    intro v hv
    refine Eq.trans ?_ (hdeg v hv)
    apply congrArg Finset.card
    ext; simp only [Finset.mem_filter,adj,w]) hcl hadj_symm
    (fun _ _ h => h.1) hconn
  rw [hRem_card] at hend hinj
  obtain ⟨hcw_all,hcyc_nonedge⟩ := cycle_weights hm_ge3 hm_odd w hw_symm hsum_pair cyc ha
    (fun i => hdeg _ (hmem i)) hend hinj
  -- Assemble σ : Equiv.Perm (Fin (2 * r + 1)) from fIso on [0, 2h) and cyc on [2h, 2r]!
  let fPerm : Fin (2 * r + 1) → Fin (2 * r + 1) := fun i =>
    if hlt : i.1 < 2 * h then fIso ⟨i.1, hlt⟩ else cyc (i.1 - 2 * h)
  have hfPerm_inj : Function.Injective fPerm := by
    intro i₁ i₂ hEq
    dsimp only [fPerm] at hEq
    split_ifs at hEq
    · exact Fin.ext (congrArg (@Fin.val (2*h)) (hfIso_inj hEq))
    · have hv : cyc (i₂.val - 2*h) ∈ Iso := hEq ▸ hfIso_mem ⟨i₁.val,by assumption⟩
      exact ((Finset.mem_sdiff.mp (hmem _)).2 hv).elim
    · have hv : cyc (i₁.val - 2*h) ∈ Iso := hEq.symm ▸ hfIso_mem ⟨i₂.val,by assumption⟩
      exact ((Finset.mem_sdiff.mp (hmem _)).2 hv).elim
    · have eq := hinj (i₁.val - 2*h) (i₂.val - 2*h) (by omega) (by omega) hEq
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (2 * r + 1)) := Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
  -- Verify weights along K₂ edges (= 2q), odd cycle edges (= q), and non-edges (= 0)!
  have hK2_w : ∀ (k : ℕ) (_hk : k < h),
      w (σ ⟨2 * k, by omega⟩) (σ ⟨2 * k + 1, by omega⟩) = 2 * q ∧
      ∀ u : Fin (2 * r + 1), u ≠ σ ⟨2 * k, by omega⟩ → u ≠ σ ⟨2 * k + 1, by omega⟩ →
        w (σ ⟨2 * k, by omega⟩) u = 0 ∧ w (σ ⟨2 * k + 1, by omega⟩) u = 0 := by
    intro k hk
    have h1 : σ ⟨2 * k, by omega⟩ = fIso ⟨2 * k, by omega⟩ := by
      show fPerm ⟨2 * k, by omega⟩ = _; simp [fPerm, show 2 * k < 2 * h by omega]
    have h2 : σ ⟨2 * k + 1, by omega⟩ = fIso ⟨2 * k + 1, by omega⟩ := by
      show fPerm ⟨2 * k + 1, by omega⟩ = _; simp [fPerm, show 2 * k + 1 < 2 * h by omega]
    rw [h1, h2]
    have hdeg1 : degL (fIso ⟨2 * k, by omega⟩) = 1 := (Finset.mem_filter.mp (hfIso_mem ⟨2 * k, by omega⟩)).2
    have hadj := hfIso_adj ⟨k, hk⟩
    obtain ⟨hw, _, h0⟩ := hiso _ _ hdeg1 hadj
    exact ⟨hw, h0⟩
  have hweights : ∀ i j : Fin (2 * r + 1), i ≠ j →
      G.missingPairCount φ (σ i) (σ j) =
        if @isK2Edge r h i j then 2 * q
        else if @isOddCycleEdge r h i j then q
        else 0 := by
    intro i j hij
    change w (σ i) (σ j) = _
    by_cases hK : @isK2Edge r h i j
    · rw [if_pos hK]
      rcases hK with ⟨k, hk, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
      · have hi' : i = ⟨2 * k, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2 * k + 1, by omega⟩ := Fin.ext hj
        rw [hi', hj']; exact (hK2_w k hk).1
      · have hj' : j = ⟨2 * k, by omega⟩ := Fin.ext hj
        have hi' : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hi
        rw [hj', hi', hw_symm]; exact (hK2_w k hk).1
    · rw [if_neg hK]
      by_cases hO : @isOddCycleEdge r h i j
      · rw [if_pos hO]
        rcases hO with ⟨hi_ge, hj_ge, hstep | hstep⟩
        · have hi_eq : σ i = cyc (i.1 - 2 * h) := by
            show fPerm i = _; simp [fPerm, show ¬ (i.1 < 2 * h) by omega]
          have hj_eq : σ j = cyc (j.1 - 2 * h) := by
            show fPerm j = _; simp [fPerm, show ¬ (j.1 < 2 * h) by omega]
          rw [hi_eq, hj_eq, hstep]
          have h1 := hcw_all (i.1 - 2 * h) (by have := i.2; omega)
          exact h1
        · have hi_eq : σ i = cyc (i.1 - 2 * h) := by
            show fPerm i = _; simp [fPerm, show ¬ (i.1 < 2 * h) by omega]
          have hj_eq : σ j = cyc (j.1 - 2 * h) := by
            show fPerm j = _; simp [fPerm, show ¬ (j.1 < 2 * h) by omega]
          rw [hi_eq, hj_eq, hstep, hw_symm]
          have h1 := hcw_all (j.1 - 2 * h) (by have := j.2; omega)
          exact h1
      · rw [if_neg hO]
        by_cases hi : i.1 < 2 * h
        · let k := i.1 / 2
          have hk : k < h := by omega
          rcases Nat.even_or_odd i.1 with ⟨k', hk'⟩ | ⟨k', hk'⟩
          · have hk_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
            have hj_ne1 : σ j ≠ σ ⟨2 * k, by omega⟩ := fun hEq => hij (hk_eq.trans (σ.injective hEq).symm)
            have hj_ne2 : σ j ≠ σ ⟨2 * k + 1, by omega⟩ := fun hEq => hK ⟨k, hk, Or.inl ⟨by omega, congrArg Fin.val (σ.injective hEq)⟩⟩
            rw [hk_eq]; exact ((hK2_w k hk).2 (σ j) hj_ne1 hj_ne2).1
          · have hk_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
            have hj_ne1 : σ j ≠ σ ⟨2 * k, by omega⟩ := fun hEq => hK ⟨k, hk, Or.inr ⟨congrArg Fin.val (σ.injective hEq), by omega⟩⟩
            have hj_ne2 : σ j ≠ σ ⟨2 * k + 1, by omega⟩ := fun hEq => hij (hk_eq.trans (σ.injective hEq).symm)
            rw [hk_eq]; exact ((hK2_w k hk).2 (σ j) hj_ne1 hj_ne2).2
        · by_cases hj : j.1 < 2 * h
          · let k := j.1 / 2
            have hk : k < h := by omega
            rcases Nat.even_or_odd j.1 with ⟨k', hk'⟩ | ⟨k', hk'⟩
            · have hk_eq : j = ⟨2 * k, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
              have hi_ne1 : σ i ≠ σ ⟨2 * k, by omega⟩ := fun hEq => hij ((σ.injective hEq).trans hk_eq.symm)
              have hi_ne2 : σ i ≠ σ ⟨2 * k + 1, by omega⟩ := fun hEq => hK ⟨k, hk, Or.inr ⟨by omega, congrArg Fin.val (σ.injective hEq)⟩⟩
              rw [hk_eq, hw_symm]; exact ((hK2_w k hk).2 (σ i) hi_ne1 hi_ne2).1
            · have hk_eq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
              have hi_ne1 : σ i ≠ σ ⟨2 * k, by omega⟩ := fun hEq => hK ⟨k, hk, Or.inl ⟨congrArg Fin.val (σ.injective hEq), by omega⟩⟩
              have hi_ne2 : σ i ≠ σ ⟨2 * k + 1, by omega⟩ := fun hEq => hij ((σ.injective hEq).trans hk_eq.symm)
              rw [hk_eq, hw_symm]; exact ((hK2_w k hk).2 (σ i) hi_ne1 hi_ne2).2
          · have hi_eq : σ i = cyc (i.1 - 2 * h) := by show fPerm i = _; simp [fPerm, hi]
            have hj_eq : σ j = cyc (j.1 - 2 * h) := by show fPerm j = _; simp [fPerm, hj]
            rw [hi_eq, hj_eq]
            apply hcyc_nonedge (i.1 - 2 * h) (j.1 - 2 * h) (by have := i.2; omega) (by have := j.2; omega)
              (fun hEq => hij (Fin.ext (by omega)))
              (fun h1 => hO ⟨by omega, by omega, Or.inl h1⟩)
              (fun h2 => hO ⟨by omega, by omega, Or.inr h2⟩)
  refine ⟨σ, hweights, fun hh0 => ?_⟩
  -- When h = 0, σ.symm ∘ φ cast to ZMod (2r + 1) is a cyclic interval (2r + 1)-coloring!
  let ψ : E → ZMod (2 * r + 1) := fun e => ((σ.symm (φ e)).1 : ZMod (2 * r + 1))
  have hψ_inj : Function.Injective (fun c : Fin (2 * r + 1) => ((σ.symm c).1 : ZMod (2 * r + 1))) := by
    intro c₁ c₂ hEq
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (σ.symm c₁).2, ZMod.val_natCast_of_lt (σ.symm c₂).2] at hv
    exact σ.symm.injective (Fin.ext hv)
  refine ⟨isProperColoring_comp_inj G hφ hψ_inj, ?_⟩
  rintro (x | y)
  · rw [toMultigraph_palette_inl]
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by rw [hmiss2 x]; omega : 0 < (Finset.univ \ G.paletteL φ x).card)
    obtain ⟨c₂, hc₂, hc21⟩ := Finset.exists_mem_ne (by rw [hmiss2 x]; omega : 1 < (Finset.univ \ G.paletteL φ x).card) c₁
    let i₁ := σ.symm c₁; let i₂ := σ.symm c₂
    have hi12 : i₁ ≠ i₂ := fun hEq => hc21 (by rw [← σ.apply_symm_apply c₁, ← σ.apply_symm_apply c₂]; exact congrArg σ hEq.symm)
    have hpos : 0 < G.missingPairCount φ (σ i₁) (σ i₂) := by
      dsimp only [i₁,i₂]; rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp hc₁).2, (Finset.mem_sdiff.mp hc₂).2⟩⟩
    have hO : @isOddCycleEdge r h i₁ i₂ := by
      by_contra hnot
      have hKnot : ¬ @isK2Edge r h i₁ i₂ := by rintro ⟨k, hk, _⟩; omega
      have := hweights i₁ i₂ hi12; rw [if_neg hKnot, if_neg hnot] at this; omega
    have hpal_ψ : G.paletteL ψ x =
        Finset.univ \ ({(i₁.1 : ZMod (2 * r + 1)), (i₂.1 : ZMod (2 * r + 1))} : Finset (ZMod (2 * r + 1))) := by
      have hne : (i₁.val : ZMod (2*r+1)) ≠ (i₂.val : ZMod (2*r+1)) := by
        intro heq'
        have hv := congrArg ZMod.val heq'
        rw [ZMod.val_natCast_of_lt i₁.isLt,ZMod.val_natCast_of_lt i₂.isLt] at hv
        exact hi12 (Fin.ext hv)
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨e,hel,rfl⟩ := hz
        have hmem' : φ e ∈ G.paletteL φ x := by
          simp only [BipMultigraph.paletteL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e,hel,rfl⟩
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h1 | h2)
        · have eq : φ e = c₁ := hψ_inj h1
          exact (Finset.mem_sdiff.mp hc₁).2 (eq ▸ hmem')
        · have eq : φ e = c₂ := hψ_inj h2
          exact (Finset.mem_sdiff.mp hc₂).2 (eq ▸ hmem')
      · have hcard' : (G.paletteL ψ x).card = 2*r-1 :=
          (card_paletteL_of_proper G (isProperColoring_comp_inj G hφ hψ_inj) x).trans (hG.2.2.1 x)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
          Finset.card_pair hne, hcard']
        omega
    rw [hpal_ψ]
    rcases hO.2.2 with h12 | h21
    · have hsucc : (i₂.1 : ZMod (2 * r + 1)) = (i₁.1 : ZMod (2 * r + 1)) + 1 := by
        simp only [hh0, mul_zero, Nat.sub_zero] at h12
        rw [h12]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (show (((i₁.val + 1) % (2*r+1) : ℕ) : ZMod (2*r+1)) = ((i₁.val + 1 : ℕ) : ZMod (2*r+1)) by
            apply ZMod.val_injective
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast])
      rw [hsucc]; exact isCyclicInterval_compl_pair r hr (i₁.1 : ZMod (2 * r + 1))
    · have hsucc : (i₁.1 : ZMod (2 * r + 1)) = (i₂.1 : ZMod (2 * r + 1)) + 1 := by
        simp only [hh0, mul_zero, Nat.sub_zero] at h21
        rw [h21]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (show (((i₂.val + 1) % (2*r+1) : ℕ) : ZMod (2*r+1)) = ((i₂.val + 1 : ℕ) : ZMod (2*r+1)) by
            apply ZMod.val_injective
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast])
      rw [hsucc, Finset.pair_comm]; exact isCyclicInterval_compl_pair r hr (i₂.1 : ZMod (2 * r + 1))
  · rw [toMultigraph_palette_inr]
    have hcard : (G.paletteR ψ y).card = 2 * r + 1 :=
      (card_paletteR_of_proper G (isProperColoring_comp_inj G hφ hψ_inj) y).trans (hG.2.2.2 y)
    have hEq : G.paletteR ψ y = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard, ZMod.card])
    rw [hEq]
    refine ⟨0, 2 * r + 1, le_rfl, ?_⟩
    ext z; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact ⟨z.val, ZMod.val_lt z, by simp⟩

end PaletteIndexBiregular
