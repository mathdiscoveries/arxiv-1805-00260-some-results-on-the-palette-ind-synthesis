/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.BridgeForest
public import PaletteIndexBiregular.BridgedExample

/-! # Local cycle covers after deleting bridges and separation of the two paired colors -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1200000

section Corollary22

lemma cyclic_transport {V E : Type*} (G : Multigraph V E) {t : ℕ} [NeZero t]
    (φ : E → ZMod t) {a b : Fintype E}
    (h : @Multigraph.IsCyclicIntervalColoring V E a t _ G φ) :
    @Multigraph.IsCyclicIntervalColoring V E b t _ G φ := by
  rw [Subsingleton.elim b a]
  exact h

lemma cycle_vert_mem {V E : Type*} {G : Multigraph V E} {F : Finset E}
    (C : G.CycleIn F) (i : Fin C.len) : C.verts i ∈ C.vertSet :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma cycle_vert_index {V E : Type*} {G : Multigraph V E} {F : Finset E}
    (C : G.CycleIn F) {v : V} (hv : v ∈ C.vertSet) : ∃ i, C.verts i = v := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  exact ⟨i,hi⟩


/-- **C6 (Corollary 2.2):** Bridge-deletion localization (Local Test A), `24`-vertex bridged
`š = 5` witness, general cyclic interval bridge-forest assembly (Local Test B), and separation. -/
theorem corollary_2_2_bridge_localization_and_assembly_aux :
    (∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
      (G : BipMultigraph X Y E), G.IsBiregular 3 5 →
      (G.paletteIndex = 5 ↔
        ∀ v₀ : X ⊕ Y,
          G.toMultigraph.HasDisjointCyclesCovering
            (G.toMultigraph.nonBridges.filter (fun e =>
              G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp v₀))
            ((G.toMultigraph.bridgeDelComp v₀).filter (fun v => v.isRight = true))) ∧
      (∀ y : Y, (∀ e : E, G.right e = y → G.toMultigraph.IsBridge e) →
        ¬ G.toMultigraph.HasDisjointCyclesCovering
            (G.toMultigraph.nonBridges.filter (fun e =>
              G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp (Sum.inr y)))
            ((G.toMultigraph.bridgeDelComp (Sum.inr y)).filter (fun v => v.isRight = true)) ∧
        G.paletteIndex = 6 ∧
        ∃ ψ : G.toMultigraph.StubEdge (Sum.inr y) → ZMod 5,
          (G.toMultigraph.stubAugmented (Sum.inr y)).IsCyclicIntervalColoring ψ) ∧
      (∀ v₀ : X ⊕ Y,
        ∃ ψ : G.toMultigraph.StubEdge v₀ → ZMod 5,
          (G.toMultigraph.stubAugmented v₀).IsCyclicIntervalColoring ψ) ∧
      (∀ (φ : E → Fin 5) (c₁ c₂ : Fin 5),
        G.IsProperColoring φ → (G.palettes φ).card = 5 → c₁ ≠ c₂ →
        G.missingPairCount φ c₁ c₂ = 2 * (Fintype.card Y / 3) →
        ∀ e ∈ G.toMultigraph.bridges, φ e ≠ c₁ ∧ φ e ≠ c₂)) ∧
    (∃ G : BipMultigraph (Fin 15) (Fin 9) (Fin 45),
      G.IsSimple ∧ G.IsBiregular 3 5 ∧ G.toMultigraph.IsConnected ∧
      G.toMultigraph.bridges.card = 1 ∧ G.paletteIndex = 5) ∧
    (∀ {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
      (G : Multigraph V E) (t : ℕ) [NeZero t],
      max 1 G.maxDeg ≤ t →
      ((∃ φ : E → ZMod t, G.IsCyclicIntervalColoring φ) ↔
        ∀ v₀ : V, ∃ ψ : G.StubEdge v₀ → ZMod t,
          (G.stubAugmented v₀).IsCyclicIntervalColoring ψ)) := by
  refine ⟨?_, exists_g24_bridged_five, fun G t _ ht => local_test_B_general G t ht⟩
  intro X Y E _ _ _ G hG
  have hdich := theorem_2_exact_dichotomy_aux G hG
  -- Helper: Local Test B at (3, 5) passes for every v₀ via Theorem 1 + local_test_B_general
  have hTestB : ∀ v₀ : X ⊕ Y,
      ∃ ψ : G.toMultigraph.StubEdge v₀ → ZMod 5,
        (G.toMultigraph.stubAugmented v₀).IsCyclicIntervalColoring ψ := by
    haveI : Nonempty (X ⊕ Y) := ⟨Sum.inl hG.1.some⟩
    have hmax5 : max 1 G.toMultigraph.maxDeg ≤ 5 := by
      rw [max_le_iff]; refine ⟨by omega, ?_⟩
      unfold Multigraph.maxDeg
      apply Finset.sup_le
      rintro (x | y) _
      · change G.toMultigraph.subDeg Finset.univ (Sum.inl x) ≤ 5
        rw [toMultigraph_subDeg_inl]; change G.degL x ≤ 5; rw [hG.2.2.1 x]; omega
      · change G.toMultigraph.subDeg Finset.univ (Sum.inr y) ≤ 5
        rw [toMultigraph_subDeg_inr]; change G.degR y ≤ 5; rw [hG.2.2.2 y]
    obtain ⟨M, B, hMB⟩ := exists_mf_subgraph_35 G hG
    obtain ⟨φ, hφ⟩ := cyclic_interval_5_coloring_of_mf G hG hMB
    intro v₀
    obtain ⟨ψ, hψ⟩ := (local_test_B_general G.toMultigraph 5 hmax5).mp ⟨φ, hφ⟩ v₀
    exact ⟨ψ, cyclic_transport (G.toMultigraph.stubAugmented v₀) ψ hψ⟩
  -- Helper: Local Test A
  have hTestA : G.paletteIndex = 5 ↔
      ∀ v₀ : X ⊕ Y,
        G.toMultigraph.HasDisjointCyclesCovering
          (G.toMultigraph.nonBridges.filter (fun e =>
            G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp v₀))
          ((G.toMultigraph.bridgeDelComp v₀).filter (fun v => v.isRight = true)) := by
    rw [hdich.2.2.2.2.1]
    -- Every cycle C in G uses ONLY non-bridge edges, hence lies wholly inside one bridgeDelComp!
    have hC_comp : ∀ (C : G.toMultigraph.CycleIn Finset.univ) (i j : Fin C.len),
        G.toMultigraph.bridgeDelComp (C.verts i) = G.toMultigraph.bridgeDelComp (C.verts j) := by
      intro C
      have hnb : ∀ k : Fin C.len, C.edges k ∈ G.toMultigraph.nonBridges := fun k =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          cycle_edges_not_bridge G.toMultigraph C k (Finset.mem_filter.mp h).2⟩
      have hstep : ∀ k : Fin C.len,
          G.toMultigraph.bridgeDelComp (C.verts k) =
          G.toMultigraph.bridgeDelComp
            (C.verts ⟨(k.1 + 1) % C.len, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two C.two_le)⟩) := by
        intro k
        have hsame := nonBridge_endpoints_same_comp G.toMultigraph (hnb k)
        rcases C.inc k with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hsame
        · rw [← h1, ← h2]; exact hsame.symm
      have h0 : ∀ m : ℕ, (hm : m < C.len) →
          G.toMultigraph.bridgeDelComp (C.verts ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two C.two_le⟩) =
          G.toMultigraph.bridgeDelComp (C.verts ⟨m, hm⟩) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have h1 := ih (by omega)
          have h2 := hstep ⟨m, by omega⟩
          have hmod : (m + 1) % C.len = m + 1 := Nat.mod_eq_of_lt hm
          simp only [hmod] at h2
          exact h1.trans h2
      intro i j
      exact (h0 i.1 i.2).symm.trans (h0 j.1 j.2)
    constructor
    · rintro ⟨k, cs, hdisj, hcov⟩ v₀
      let goodIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k =>
        (cs i).verts ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (cs i).two_le⟩ ∈
          G.toMultigraph.bridgeDelComp v₀)
      let eIdx : Fin goodIdx.card ≃ { i : Fin k // i ∈ goodIdx } :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      let restC : ∀ i : { i : Fin k // i ∈ goodIdx },
          G.toMultigraph.CycleIn
            (G.toMultigraph.nonBridges.filter (fun e =>
              G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp v₀)) := fun i => {
        len := (cs i.1).len
        two_le := (cs i.1).two_le
        verts := (cs i.1).verts
        edges := (cs i.1).edges
        verts_inj := (cs i.1).verts_inj
        edges_inj := (cs i.1).edges_inj
        edges_mem := fun m => by
          have hnb : (cs i.1).edges m ∈ G.toMultigraph.nonBridges :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              cycle_edges_not_bridge G.toMultigraph (cs i.1) m (Finset.mem_filter.mp h).2⟩
          refine Finset.mem_filter.mpr ⟨hnb, ?_⟩
          have h0in := (Finset.mem_filter.mp i.2).2
          have hcomp0 := bridgeDelComp_eq_of_mem G.toMultigraph h0in
          rcases (cs i.1).inc m with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1, ← hcomp0, hC_comp (cs i.1) ⟨0, _⟩ m]; exact bridgeDelComp_self _ _
          · rw [h1, ← hcomp0, hC_comp (cs i.1) ⟨0, _⟩ _]; exact bridgeDelComp_self _ _
        inc := (cs i.1).inc
      }
      refine ⟨goodIdx.card, fun j => restC (eIdx j), ?_, ?_⟩
      · intro j₁ j₂ hne
        exact hdisj (eIdx j₁).1 (eIdx j₂).1 (fun h => hne (eIdx.injective (Subtype.ext h)))
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvcomp, hright⟩
        cases v with
        | inl x => simp at hright
        | inr y =>
          obtain ⟨i, hi⟩ := hcov (Sum.inr y) (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ y))
          rcases cycle_vert_index _ hi with ⟨m, hm⟩
          have h0in : (cs i).verts ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (cs i).two_le⟩ ∈
              G.toMultigraph.bridgeDelComp v₀ := by
            have h1 := hC_comp (cs i) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (cs i).two_le⟩ m
            rw [hm] at h1
            rw [← bridgeDelComp_eq_of_mem G.toMultigraph hvcomp, ← h1]
            exact bridgeDelComp_self _ _
          have hi_good : i ∈ goodIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0in⟩
          refine ⟨eIdx.symm ⟨i, hi_good⟩, ?_⟩
          dsimp only
          rw [Equiv.apply_symm_apply]
          exact hi
    · -- (←): assemble local cycle covers across distinct bridgeDelComps!
      intro hlocal
      let allComps : Finset (Finset (X ⊕ Y)) := Finset.univ.image G.toMultigraph.bridgeDelComp
      have hex_rep : ∀ K ∈ allComps, ∃ v₀ : X ⊕ Y, G.toMultigraph.bridgeDelComp v₀ = K := fun K hK => by
        rcases Finset.mem_image.mp hK with ⟨v₀, _, rfl⟩; exact ⟨v₀, rfl⟩
      choose rep hrep using fun K (hK : K ∈ allComps) => hex_rep K hK
      choose kC csC hdisjC hcovC using fun K (hK : K ∈ allComps) => hlocal (rep K hK)
      let IdxType := Σ K : { K // K ∈ allComps }, Fin (kC K.1 K.2)
      let eIdx : Fin (Fintype.card IdxType) ≃ IdxType := (Fintype.equivFin IdxType).symm
      let liftC : ∀ p : IdxType, G.toMultigraph.CycleIn Finset.univ := fun ⟨K, i⟩ => {
        len := (csC K.1 K.2 i).len
        two_le := (csC K.1 K.2 i).two_le
        verts := (csC K.1 K.2 i).verts
        edges := (csC K.1 K.2 i).edges
        verts_inj := (csC K.1 K.2 i).verts_inj
        edges_inj := (csC K.1 K.2 i).edges_inj
        edges_mem := fun _ => Finset.mem_univ _
        inc := (csC K.1 K.2 i).inc
      }
      have hvert_in_K : ∀ (K : { K // K ∈ allComps }) (i : Fin (kC K.1 K.2)) (v : X ⊕ Y),
          v ∈ (csC K.1 K.2 i).vertSet → v ∈ K.1 := by
        intro K i v hv
        rcases cycle_vert_index _ hv with ⟨m, rfl⟩
        have he := (csC K.1 K.2 i).edges_mem m
        rcases Finset.mem_filter.mp he with ⟨henb, he1in⟩
        have hsame := nonBridge_endpoints_same_comp G.toMultigraph henb
        suffices h : (csC K.1 K.2 i).verts m ∈ G.toMultigraph.bridgeDelComp (rep K.1 K.2) by
          exact (show G.toMultigraph.bridgeDelComp (rep K.1 K.2) ⊆ K.1 from
            (hrep K.1 K.2).le) h
        rcases (csC K.1 K.2 i).inc m with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ he1in
        · rw [← h2]
          have transfer {u v w : X ⊕ Y} (hu : u ∈ G.toMultigraph.bridgeDelComp w)
              (huv : G.toMultigraph.bridgeDelComp u = G.toMultigraph.bridgeDelComp v) :
              v ∈ G.toMultigraph.bridgeDelComp w := by
            rw [← bridgeDelComp_eq_of_mem G.toMultigraph hu, huv]
            exact bridgeDelComp_self _ _
          exact transfer he1in hsame
      refine ⟨Fintype.card IdxType, fun j => liftC (eIdx j), ?_, ?_⟩
      · intro j₁ j₂ hne
        dsimp only
        have hne' : eIdx j₁ ≠ eIdx j₂ := fun h => hne (eIdx.injective h)
        rcases h1 : eIdx j₁ with ⟨K₁, i₁⟩
        rcases h2 : eIdx j₂ with ⟨K₂, i₂⟩
        by_cases hK : K₁ = K₂
        · subst hK
          have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h1, h2, h])
          exact hdisjC K₁.1 K₁.2 i₁ i₂ hi
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1in : v ∈ K₁.1 := hvert_in_K K₁ i₁ v hv1
          have h2in : v ∈ K₂.1 := hvert_in_K K₂ i₂ v hv2
          rw [← hrep K₁.1 K₁.2] at h1in; rw [← hrep K₂.1 K₂.2] at h2in
          exact hK (Subtype.ext ((hrep K₁.1 K₁.2).symm.trans
            ((bridgeDelComp_eq_of_mem G.toMultigraph h1in).symm.trans
              ((bridgeDelComp_eq_of_mem G.toMultigraph h2in).trans (hrep K₂.1 K₂.2)))))
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
        let K : { K // K ∈ allComps } := ⟨G.toMultigraph.bridgeDelComp (Sum.inr y),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have hy_in : Sum.inr y ∈ G.toMultigraph.bridgeDelComp (rep K.1 K.2) := by
          rw [hrep K.1 K.2]; exact bridgeDelComp_self _ _
        obtain ⟨i, hi⟩ := hcovC K.1 K.2 (Sum.inr y) (Finset.mem_filter.mpr ⟨hy_in, rfl⟩)
        refine ⟨eIdx.symm ⟨K, i⟩, ?_⟩
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact hi
  -- Isolated high fails Local Test A -> paletteIndex = 6
  have hiso_high : ∀ y : Y, (∀ e : E, G.right e = y → G.toMultigraph.IsBridge e) →
      ¬ G.toMultigraph.HasDisjointCyclesCovering
          (G.toMultigraph.nonBridges.filter (fun e =>
            G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp (Sum.inr y)))
          ((G.toMultigraph.bridgeDelComp (Sum.inr y)).filter (fun v => v.isRight = true)) ∧
      G.paletteIndex = 6 ∧
      ∃ ψ : G.toMultigraph.StubEdge (Sum.inr y) → ZMod 5,
        (G.toMultigraph.stubAugmented (Sum.inr y)).IsCyclicIntervalColoring ψ := by
    intro y hall_br
    have hfail : ¬ G.toMultigraph.HasDisjointCyclesCovering
        (G.toMultigraph.nonBridges.filter (fun e =>
          G.toMultigraph.end1 e ∈ G.toMultigraph.bridgeDelComp (Sum.inr y)))
        ((G.toMultigraph.bridgeDelComp (Sum.inr y)).filter (fun v => v.isRight = true)) := by
      rintro ⟨k, cs, _, hcov⟩
      obtain ⟨i, hi⟩ := hcov (Sum.inr y) (Finset.mem_filter.mpr ⟨bridgeDelComp_self _ _, rfl⟩)
      rcases cycle_vert_index _ hi with ⟨m, hm⟩
      have he := (cs i).edges_mem m
      have henb : (cs i).edges m ∈ G.toMultigraph.nonBridges := (Finset.mem_filter.mp he).1
      rcases (cs i).inc m with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hm] at h1; simp [BipMultigraph.toMultigraph] at h1
      · rw [hm] at h2; simp only [BipMultigraph.toMultigraph, Sum.inr.injEq] at h2
        exact (Finset.mem_sdiff.mp henb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_br _ h2⟩)
    refine ⟨hfail, ?_, hTestB (Sum.inr y)⟩
    rcases hdich.1 with h5 | h6
    · exact False.elim (hfail ((hTestA.mp h5) (Sum.inr y)))
    · exact h6
  -- Separation: no bridge receives color c₁ or c₂ of the K₂ pair in a 5-palette 5-coloring!
  have hsep : ∀ (φ : E → Fin 5) (c₁ c₂ : Fin 5),
      G.IsProperColoring φ → (G.palettes φ).card = 5 → c₁ ≠ c₂ →
      G.missingPairCount φ c₁ c₂ = 2 * (Fintype.card Y / 3) →
      ∀ e ∈ G.toMultigraph.bridges, φ e ≠ c₁ ∧ φ e ≠ c₂ := by
    intro φ c₁ c₂ hφ _ hne hcnt e hebr
    obtain ⟨_, hallY, _, hmiss_c, _⟩ := palette5_basic G hG φ hφ
    -- Every x missing c₁ also misses c₂, and every x missing c₂ also misses c₁!
    have hX_iff : ∀ x : X, c₁ ∈ G.paletteL φ x ↔ c₂ ∈ G.paletteL φ x := by
      have hsub1 : Finset.univ.filter (fun x : X => c₁ ∉ G.paletteL φ x ∧ c₂ ∉ G.paletteL φ x) ⊆
          Finset.univ.filter (fun x : X => c₁ ∉ G.paletteL φ x) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      have hsub2 : Finset.univ.filter (fun x : X => c₁ ∉ G.paletteL φ x ∧ c₂ ∉ G.paletteL φ x) ⊆
          Finset.univ.filter (fun x : X => c₂ ∉ G.paletteL φ x) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
      have hEq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hmiss_c c₁]; exact hcnt.ge)
      have hEq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hmiss_c c₂]; exact hcnt.ge)
      intro x
      have h1 : c₁ ∉ G.paletteL φ x ↔ c₁ ∉ G.paletteL φ x ∧ c₂ ∉ G.paletteL φ x := by
        have := Finset.ext_iff.mp hEq1 x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.symm
      have h2 : c₂ ∉ G.paletteL φ x ↔ c₁ ∉ G.paletteL φ x ∧ c₂ ∉ G.paletteL φ x := by
        have := Finset.ext_iff.mp hEq2 x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.symm
      exact not_iff_not.mp (h1.trans h2.symm)
    obtain ⟨F, hF, hR, hL⟩ := paired_color_cover G hφ hne
      (fun y => by rw [hallY y]; exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hX_iff
    have hdegF : ∀ v : X ⊕ Y, G.toMultigraph.subDeg F v = 0 ∨ G.toMultigraph.subDeg F v = 2 := by
      rintro (x | y)
      · rw [toMultigraph_subDeg_inl]
        exact hL x
      · rw [toMultigraph_subDeg_inr]
        exact Or.inr (hR y)
    -- Every edge in F lies on a cycle in F (by induction peeling cycles from F), hence is NOT a bridge!
    have hnot_in_F : e ∉ F := by
      have hall_cyc : ∀ (n : ℕ) (S : Finset E), S.card ≤ n →
          (∀ v : X ⊕ Y, G.toMultigraph.subDeg S v = 0 ∨ G.toMultigraph.subDeg S v = 2) →
          ∀ e' ∈ S, ¬ G.toMultigraph.IsBridge e' := by
        intro n; induction n with
        | zero =>
          intro S hS _ e' he'
          have hE : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
          subst hE; simp at he'
        | succ n ih =>
          intro S hS hdegS e' he'
          obtain ⟨C, hCne, hCclosed⟩ := exists_cycle_of_deg_zero_or_two G.toMultigraph S ⟨e', he'⟩ hdegS
          let EC := Finset.univ.image C.edges
          by_cases heC : e' ∈ EC
          · rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
            exact cycle_edges_not_bridge G.toMultigraph C i
          · have hECsub : EC ⊆ S := fun a ha => by
              rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact C.edges_mem i
            have hcard_lt : (S \ EC).card ≤ n := by
              have := Finset.card_sdiff_of_subset hECsub
              have hpos : 0 < EC.card := Finset.card_pos.mpr hCne; omega
            have hdeg' : ∀ v : X ⊕ Y, G.toMultigraph.subDeg (S \ EC) v = 0 ∨
                G.toMultigraph.subDeg (S \ EC) v = 2 := by
              intro v
              by_cases hv : v ∈ C.vertSet
              · left; unfold Multigraph.subDeg
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro a ha hinc
                rcases Finset.mem_sdiff.mp ha with ⟨haS, hanEC⟩
                exact hanEC (hCclosed a haS (by rcases hinc with rfl | rfl <;> [exact Or.inl hv; exact Or.inr hv]))
              · have hEq : G.toMultigraph.subDeg (S \ EC) v = G.toMultigraph.subDeg S v := by
                  unfold Multigraph.subDeg; congr 1; ext a
                  simp only [Finset.mem_filter, Finset.mem_sdiff]
                  constructor
                  · rintro ⟨⟨haS, _⟩, hinc⟩; exact ⟨haS, hinc⟩
                  · rintro ⟨haS, hinc⟩
                    refine ⟨⟨haS, fun haEC => hv ?_⟩, hinc⟩
                    rcases Finset.mem_image.mp haEC with ⟨i, _, rfl⟩
                    rcases hinc with h1 | h2 <;> rcases C.inc i with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · rw [← h1, ha]; exact cycle_vert_mem C _
                    · rw [← h1, ha]; exact cycle_vert_mem C _
                    · rw [← h2, hb]; exact cycle_vert_mem C _
                    · rw [← h2, hb]; exact cycle_vert_mem C _
                rw [hEq]; exact hdegS v
            exact ih (S \ EC) hcard_lt hdeg' e' (Finset.mem_sdiff.mpr ⟨he', heC⟩)
      intro heF
      exact hall_cyc F.card F le_rfl hdegF e heF (Finset.mem_filter.mp hebr).2
    rw [hF, not_or] at hnot_in_F
    exact hnot_in_F
  exact ⟨hTestA, hiso_high, hTestB, hsep⟩

end Corollary22

end PaletteIndexBiregular
