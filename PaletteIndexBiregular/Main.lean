/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Corollaries
public import PaletteIndexBiregular.Theorem3

/-! # The nine palette-index statements -/

public section

namespace PaletteIndexBiregular

open Classical

/-- **C1 (Theorem 1 — Unconditional Resolution of Conjectures 1.3 and 1.4 at `(3, 5)`):**
Every finite nonempty `(3, 5)`-biregular bipartite loopless multigraph `G = (X, Y)` admits an
MF-subgraph `(M, B)` and a cyclic interval `5`-coloring; consequently `5 ≤ š(G) ≤ 6`. -/
theorem theorem_1_cyclic_interval_5_coloring_and_mf_subgraph
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (∃ M B : Finset E, G.IsMFSubgraph M B) ∧
    (∃ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ) ∧
    5 ≤ G.paletteIndex ∧ G.paletteIndex ≤ 6 := by
  obtain ⟨M, B, hMB⟩ := exists_mf_subgraph_35 G hG
  exact ⟨⟨M, B, hMB⟩, cyclic_interval_5_coloring_of_mf G hG hMB,
    paletteIndex_ge_five_of_35 G hG, paletteIndex_le_six_of_35 G hG⟩

/-- **C2 (Theorem 2(1)–(2) — Exact Unrestricted Dichotomy, 5-Color Sufficiency, and Lovász Criterion):**
For every finite nonempty `(3, 5)`-biregular bipartite loopless multigraph `G = (X, Y)`,
`š(G) ∈ {5, 6}`, some proper `5`-edge-coloring attains `š(G)` palettes, and the six conditions
`(i)` `š(G) = 5`, `(ii)` proper `5`-coloring with `5` palettes, `(iii-a)` spanning even cover,
`(iii-b)` pairwise vertex-disjoint cycles covering `Y`, `(iii-c)` `2`-factor of `G⁺`, and
`(iv)` Lovász's parity cut condition `2|S| + 3|T| ≥ e_G(S, T) + q_odd(S, T)` are all equivalent. -/
theorem theorem_2_exact_dichotomy
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (G.paletteIndex = 5 ∨ G.paletteIndex = 6) ∧
    (∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = G.paletteIndex) ∧
    (G.paletteIndex = 5 ↔
      ∃ φ : E → Fin 5, G.IsProperColoring φ ∧ (G.palettes φ).card = 5) ∧
    (G.paletteIndex = 5 ↔ G.HasSpanningEvenCover) ∧
    (G.paletteIndex = 5 ↔ G.HasDisjointCycleCoverOfY) ∧
    (G.paletteIndex = 5 ↔ G.HasSpanningRegularPlus 2) ∧
    (G.paletteIndex = 5 ↔
      ∀ S T : Finset (X ⊕ Y), Disjoint S T →
        G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card) := theorem_2_exact_dichotomy_aux G hG

/-- **C3 (Theorem 2(3) — Infinite `1`-Bridge-Per-Vertex Family with `š(G) = 6`):**
For every `t : ℕ`, there exists a connected simple `(3, 5)`-biregular graph on `344 + 8t`
vertices (`|X| = 215 + 5t`, `|Y| = 129 + 3t`, `|E| = 645 + 15t`) having exactly `5` bridges,
pairwise vertex-disjoint (hence at most one bridge per vertex), with `š(G) = 6`. -/
theorem theorem_2_infinite_bridge_family (t : ℕ) :
    ∃ G : BipMultigraph (Fin (215 + 5 * t)) (Fin (129 + 3 * t)) (Fin (645 + 15 * t)),
      G.IsSimple ∧ G.IsBiregular 3 5 ∧ G.toMultigraph.IsConnected ∧
      G.toMultigraph.bridges.card = 5 ∧
      (∀ e₁ ∈ G.toMultigraph.bridges, ∀ e₂ ∈ G.toMultigraph.bridges, e₁ ≠ e₂ →
        G.left e₁ ≠ G.left e₂ ∧ G.right e₁ ≠ G.right e₂) ∧
      G.paletteIndex = 6 := theorem_2_infinite_bridge_family_aux t

/-- **C4 (Theorem 2(4) Core Reductions — Tutte `8|V|`-Vertex Gadget, `6^|V|` Fiber Count, and `4|Y|` Potential Bound):**
For every finite nonempty `(3, 5)`-biregular bipartite loopless multigraph `G`, Tutte's simple
gadget `T(G⁺)` has exact vertex count `8(|X| + |Y|)`, admits a perfect matching iff `š(G) = 5`,
surjects onto `2`-factors of `G⁺` with exact fiber cardinality `6^(|X| + |Y|)` over every
`2`-factor `(F, L)`, and every admissible matching `M` has `Φ(M) ≤ 4|Y|`. Polynomial running time
(`T2.4`) is outside Lean and not asserted here. -/
theorem theorem_2_tutte_reduction_and_potential_bound
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    Fintype.card (TutteVert X Y E) = 8 * (Fintype.card X + Fintype.card Y) ∧
    (G.paletteIndex = 5 ↔ (perfectMatchings (tutteGraph G)).Nonempty) ∧
    (∀ f ∈ perfectMatchings (tutteGraph G),
      (∀ y : Y, G.subDegR (tutteProject f).1 y = 2) ∧
      (∀ x : X, G.subDegL (tutteProject f).1 x +
        (if x ∈ (tutteProject f).2 then 2 else 0) = 2)) ∧
    (∀ (F : Finset E) (L : Finset X),
      (∀ y : Y, G.subDegR F y = 2) →
      (∀ x : X, G.subDegL F x + (if x ∈ L then 2 else 0) = 2) →
      ((perfectMatchings (tutteGraph G)).filter (fun f => tutteProject f = (F, L))).card =
        6 ^ (Fintype.card X + Fintype.card Y)) ∧
    (∀ M : Finset E, G.IsAdmissibleMatching35 M → G.potential35 M ≤ 4 * Fintype.card Y) := by
  obtain ⟨size, match_iff, fibers, bound⟩ :=
    theorem_2_tutte_reduction_and_potential_bound_aux G hG
  exact ⟨size, match_iff, fun _ hf => tutteProject_is_two_factor G hG hf, fibers, bound⟩

/-- **C5 (Corollary 2.1 — Exact `5`-Color Missing-Pair Support Classification and Cyclic Optimality):**
For every finite nonempty `(3, 5)`-biregular bipartite loopless multigraph `G`:
(1) any proper `5`-edge-coloring `φ` with `p ≤ 6` palettes has `3 ∣ |Y|`, `p ∈ {5, 6}`, support
`K₂ ⊔ K₃` with multiplicities `(2|Y|/3, |Y|/3, |Y|/3, |Y|/3)` when `p = 5`, and support `C₅`
with multiplicities `|Y|/3` (cyclic interval up to color permutation) when `p = 6`;
(2) every cyclic interval `5`-coloring produces exactly `6` palettes (each cyclic-arc `X`-palette
at `|Y|/3` vertices);
(3) a cyclic interval `5`-coloring attains `š(G)` iff `G` has no disjoint cycle cover of `Y`. -/
theorem corollary_2_1_support_classification_and_cyclic_optimality
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (∀ φ : E → Fin 5, G.IsProperColoring φ → (G.palettes φ).card ≤ 6 →
      3 ∣ Fintype.card Y ∧
      ((G.palettes φ).card = 5 ∨ (G.palettes φ).card = 6) ∧
      ((G.palettes φ).card = 5 →
        ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
          G.missingPairCount φ (σ i) (σ j) =
            if @isK2Edge 2 1 i j then 2 * (Fintype.card Y / 3)
            else if @isOddCycleEdge 2 1 i j then Fintype.card Y / 3
            else 0) ∧
      ((G.palettes φ).card = 6 →
        ∃ σ : Equiv.Perm (Fin 5),
          (∀ i j : Fin 5, i ≠ j →
            G.missingPairCount φ (σ i) (σ j) =
              if @isOddCycleEdge 2 0 i j then Fintype.card Y / 3 else 0) ∧
          G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod 5)))) ∧
    (∀ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ →
      (G.palettes φ).card = 6 ∧
      ∀ a : ZMod 5,
        (Finset.univ.filter (fun x : X => a ∉ G.paletteL φ x ∧ a + 1 ∉ G.paletteL φ x)).card =
          Fintype.card Y / 3) ∧
    (∀ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ →
      ((G.palettes φ).card = G.paletteIndex ↔ ¬ G.HasDisjointCycleCoverOfY)) := corollary_2_1_support_classification_and_cyclic_optimality_aux G hG

/-- **C6 (Corollary 2.2 — Bridge-Deletion Localization, Forest Rotation Assembly, and Separation):**
(1) Local Test A: for any `(3, 5)`-biregular `G`, `š(G) = 5` iff every component of `G - B(G)`
has pairwise vertex-disjoint cycles covering its `Y`-vertices; isolated highs force `š(G) = 6`,
while a `24`-vertex connected simple bridged `(3, 5)`-biregular graph attains `š(G) = 5`.
(2) Local Test B: for any finite nonempty loopless multigraph `G` and `t ≥ max(1, Δ(G))`, `G`
admits a cyclic interval `t`-coloring iff every stub-augmented component `Ĥ` of `G - B(G)` does;
at `(3, 5)` and `t = 5`, every `Ĥ` passes unconditionally.
(3) Separation: an isolated high fails Local Test A while its stub star passes Local Test B, and
in any `5`-palette proper `5`-coloring of `G` no bridge can receive either color of the `K₂` pair. -/
theorem corollary_2_2_bridge_localization_and_assembly :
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
          (G.stubAugmented v₀).IsCyclicIntervalColoring ψ)) := corollary_2_2_bridge_localization_and_assembly_aux

/-- **C7 (Theorem 3(1)–(2) — Multi-Layer Characterization for `(2r - 1, 2r + 1)` and `š(G) ≤ 3r` for `r ∈ {3, 4}`):**
(1) For every `r ≥ 2`, a finite nonempty `(2r - 1, 2r + 1)`-biregular multigraph admits a cyclic
interval `(2r + 1)`-coloring iff it admits the multi-layer decomposition `HasMultiLayerDecomp r`.
(2) For `r ∈ {3, 4}`, every finite nonempty simple `(2r - 1, 2r + 1)`-biregular graph admits a
`Y`-saturating matching `M` and spanning subgraph `H₁ ⊆ G - M` with `d_{H₁}(y) = 2`,
`d_{H₁}(x) = 1` on `X \ V(M)`, and `d_{H₁}(x) ∈ {1, 2}` on `X ∩ V(M)`, giving `š(G) ≤ 3r`. -/
theorem theorem_3_multilayer_and_first_layer_3r_bound :
    (∀ (r : ℕ), 2 ≤ r →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular (2 * r - 1) (2 * r + 1) →
        ((∃ φ : E → ZMod (2 * r + 1), G.IsCyclicIntervalColoring φ) ↔
          G.HasMultiLayerDecomp r)) ∧
    (∀ (r : ℕ), (r = 3 ∨ r = 4) →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsSimple → G.IsBiregular (2 * r - 1) (2 * r + 1) →
        (∃ M H₁ : Finset E,
          G.IsMatching M ∧ G.SaturatesY M ∧ Disjoint M H₁ ∧
          (∀ y : Y, G.subDegR H₁ y = 2) ∧
          (∀ x : X, ¬ G.CoversLeft M x → G.subDegL H₁ x = 1) ∧
          (∀ x : X, G.CoversLeft M x → G.subDegL H₁ x = 1 ∨ G.subDegL H₁ x = 2)) ∧
        G.paletteIndex ≤ 3 * r) := by
  constructor
  · intro r hr X Y E _ _ _ G hG
    exact theorem_3_multilayer_iff r hr G hG
  · intro r hr X Y E _ _ _ G hs hG
    exact theorem_3_first_layer_and_3r_bound r hr G hs hG

/-- **C8 (Theorem 3(3) — Factor Lower Bound for `(2r + 1)`-Colorings, Unrestricted Lower Bounds, and `r = 4` Separation):**
(a) For every `r ≥ 2` and `(2r - 1, 2r + 1)`-biregular multigraph `G`, `h := maxEvenHalfFactor G r ≤ r - 1`
with `h = 0 ↔ ¬ G.HasDisjointCycleCoverOfY`, every proper `(2r + 1)`-edge-coloring has at least
`2r + 2 - h ≥ r + 3` palettes, and equality forces `(2r - 1) ∣ |Y|` and missing-pair support
`h K₂ ⊔ C_{2r + 1 - 2h}` with exact weights (and for `h = 0`, a cyclic interval `(2r + 1)`-coloring
up to color permutation).
(b) Unrestricted lower bounds: `š(G) ≥ 5` at `(3, 5)` and `š(G) ≥ 6` at `(5, 7)` and `(7, 9)`.
(c) At `r = 4` (`(7, 9)`), a `32`-vertex connected simple graph admits a proper `13`-edge-coloring
with `6` palettes and hence has `š(G) = 6 < 7`. -/
theorem theorem_3_factor_lower_bound_and_r4_separation :
    (∀ (r : ℕ), 2 ≤ r →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular (2 * r - 1) (2 * r + 1) →
        let h := G.maxEvenHalfFactor r
        h ≤ r - 1 ∧
        (h = 0 ↔ ¬ G.HasDisjointCycleCoverOfY) ∧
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
                G.IsCyclicIntervalColoring (fun e => ((σ.symm (φ e)).1 : ZMod (2 * r + 1)))))) ∧
    (∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
      (G : BipMultigraph X Y E),
      (G.IsBiregular 3 5 → 5 ≤ G.paletteIndex) ∧
      (G.IsBiregular 5 7 → 6 ≤ G.paletteIndex) ∧
      (G.IsBiregular 7 9 → 6 ≤ G.paletteIndex)) ∧
    (∃ G : BipMultigraph (Fin 18) (Fin 14) (Fin 126),
      G.IsSimple ∧ G.IsBiregular 7 9 ∧ G.toMultigraph.IsConnected ∧
      (∃ φ : Fin 126 → Fin 13, G.IsProperColoring φ ∧ (G.palettes φ).card = 6) ∧
      G.paletteIndex = 6) := theorem_3_factor_lower_bound_and_r4_separation_aux

/-- **C9 (Theorem 4 — Universal Palette-Index Gap and Half-Integral Threshold Classification):**
(1) Integral ratio `b = k * a` (`1 ≤ a`, `2 ≤ k`): `š(G) ≠ k + 2`, `š(G) = k + 1 ↔ HasRegularKPartition a k`,
otherwise `š(G) ≥ k + 3`; for every odd `t ≥ 1`, a connected simple `(3t, 6t)`-biregular graph on
`18t` vertices attains `š(G) = 5 = k + 3`.
(2) Non-integral ratio `1 ≤ a < b`, `¬ (a ∣ b)`, `k = (b + a - 1) / a`: `š(G) ≥ k + 2`; if `¬ (a ∣ 2b)`
then `š(G) ≥ k + 3`; if `a = 2s, b = (2k - 1)s` (`s ≥ 1, k ≥ 2`) then `š(G) = k + 2 ↔ HasHalfIntegralStructure s k`,
and `K_{2s, (2k - 1)s}` realizes both `(H1)` and `(H2)` with `š = k + 2`. -/
theorem theorem_4_universal_palette_index_gap_and_classification :
    (∀ (a k : ℕ), 1 ≤ a → 2 ≤ k →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular a (k * a) →
        G.paletteIndex ≠ k + 2 ∧
        (G.paletteIndex = k + 1 ↔ G.HasRegularKPartition a k) ∧
        (¬ G.HasRegularKPartition a k → k + 3 ≤ G.paletteIndex)) ∧
    (∀ (t : ℕ), 1 ≤ t → Odd t →
      ∃ G : BipMultigraph (Fin (12 * t)) (Fin (6 * t)) (Fin (36 * t * t)),
        G.IsSimple ∧ G.IsBiregular (3 * t) (6 * t) ∧ G.toMultigraph.IsConnected ∧
        G.paletteIndex = 5) ∧
    (∀ (a b : ℕ), 1 ≤ a → a < b → ¬ (a ∣ b) →
      let k := (b + a - 1) / a
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular a b →
        k + 2 ≤ G.paletteIndex ∧
        (¬ (a ∣ 2 * b) → k + 3 ≤ G.paletteIndex)) ∧
    (∀ (s k : ℕ), 1 ≤ s → 2 ≤ k →
      ∀ {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
        (G : BipMultigraph X Y E), G.IsBiregular (2 * s) ((2 * k - 1) * s) →
        (G.paletteIndex = k + 2 ↔ G.HasHalfIntegralStructure s k)) ∧
    (∀ (s k : ℕ), 1 ≤ s → 2 ≤ k →
      let K := completeBipartite ((2 * k - 1) * s) (2 * s)
      (∃ Xpart : Fin (k - 2) → Finset (Fin ((2 * k - 1) * s)),
        (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
        (∀ i, K.IsRegularSubPart (2 * s) (Xpart i)) ∧
        K.HasStructureH1 s (Finset.univ \ (Finset.univ.biUnion Xpart))) ∧
      (∃ Xpart : Fin (k - 2) → Finset (Fin ((2 * k - 1) * s)),
        (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
        (∀ i, K.IsRegularSubPart (2 * s) (Xpart i)) ∧
        K.HasStructureH2 s (Finset.univ \ (Finset.univ.biUnion Xpart))) ∧
      K.paletteIndex = k + 2) := by
  refine ⟨?_, theorem_4_sharpness_3t_6t, ?_, ?_, theorem_4_complete_bipartite_half_integral⟩
  · intro a k ha hk X Y E _ _ _ G hG
    exact theorem_4_integral_ratio a k ha hk G hG
  · intro a b ha hab hndiv
    dsimp only
    intro X Y E _ _ _ G hG
    exact theorem_4_nonintegral_lower_bounds a b ha hab hndiv G hG
  · intro s k hs hk X Y E _ _ _ G hG
    exact theorem_4_half_integral_iff s k hs hk G hG

end PaletteIndexBiregular
