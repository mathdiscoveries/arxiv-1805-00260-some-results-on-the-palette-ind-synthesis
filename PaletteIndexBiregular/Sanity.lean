/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular
public import Mathlib.Data.Fintype.BigOperators

/-! # Concrete checks on the palette-index model

The complete bipartite graphs below witness the graph and degree hypotheses.
The degree checks test only outer binders when a statement imposes further
conditions. Additional examples exercise the definitions, sometimes using
proved existence results to supply their positive witnesses.
-/

@[expose] public section

namespace PaletteIndexBiregular.Sanity

open Classical

-- Equality on the endpoint types is classical in the generic degree
-- definitions but computable on Fin. Infer the filter's own decision procedure.
private lemma memFilter {α : Type*} {p : α → Prop} {d : DecidablePred p}
    {s : Finset α} {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter _ _ _ _ _

theorem complete_degrees (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (completeBipartite m n).IsBiregular n m := by
  refine ⟨⟨⟨0, hm⟩⟩, ⟨⟨0, hn⟩⟩, ?_, ?_⟩
  · intro x
    have h : (Finset.univ.filter (fun e : Fin m × Fin n => e.1 = x)) =
        (Finset.univ : Finset (Fin n)).image (fun y => (x, y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    have heq : (completeBipartite m n).degL x =
        (Finset.univ.filter (fun e : Fin m × Fin n => e.1 = x)).card := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      apply congrArg Finset.card
      exact Finset.filter_congr_decidable Finset.univ
        (fun e : Fin m × Fin n => e.1 = x) _
    rw [heq]
    rw [h, Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)]
    simp
  · intro y
    have h : (Finset.univ.filter (fun e : Fin m × Fin n => e.2 = y)) =
        (Finset.univ : Finset (Fin m)).image (fun x => (x, y)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    have heq : (completeBipartite m n).degR y =
        (Finset.univ.filter (fun e : Fin m × Fin n => e.2 = y)).card := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      apply congrArg Finset.card
      exact Finset.filter_congr_decidable Finset.univ
        (fun e : Fin m × Fin n => e.2 = y) _
    rw [heq]
    rw [h, Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1)]
    simp

theorem complete_simple (m n : ℕ) : (completeBipartite m n).IsSimple := by
  intro x y
  have h : (Finset.univ.filter (fun e : Fin m × Fin n => e.1 = x ∧ e.2 = y)) =
      {(x, y)} := by
    ext ⟨a, b⟩
    simp
  have heq : (completeBipartite m n).mult x y =
      (Finset.univ.filter (fun e : Fin m × Fin n => e.1 = x ∧ e.2 = y)).card := by
    unfold BipMultigraph.mult
    apply congrArg Finset.card
    exact Finset.filter_congr_decidable Finset.univ
      (fun e : Fin m × Fin n => e.1 = x ∧ e.2 = y) _
  rw [heq]
  rw [h, Finset.card_singleton]

-- C1, C2, C4, C5, C6 and the r = 2 case of C7 and C8.
theorem biregular35 : (completeBipartite 5 3).IsBiregular 3 5 := complete_degrees 5 3 (by decide) (by decide)
theorem degrees_not_swapped : ¬ (completeBipartite 5 3).IsBiregular 5 3 := by
  intro h
  have h3 := (complete_degrees 5 3 (by decide) (by decide)).2.2.1 0
  have h5 := h.2.2.1 0
  exact (by decide : (3 : ℕ) ≠ 5) (h3.symm.trans h5)

-- C3 at t = 0. Group edge indices in threes on the left and fives on the
-- right. This tests the dimensions and degrees only. It does not witness
-- simplicity, connectivity, the bridge count or the palette index.
theorem base_dimensions : ∃ G : BipMultigraph (Fin 215) (Fin 129) (Fin 645),
    G.IsBiregular 3 5 := by
  let G : BipMultigraph (Fin 215) (Fin 129) (Fin 645) :=
    ⟨fun e => ⟨e.val / 3, by omega⟩, fun e => ⟨e.val / 5, by omega⟩⟩
  refine ⟨G, ⟨0⟩, ⟨0⟩, ?_, ?_⟩
  · intro x
    let f : Fin 3 → Fin 645 := fun i => ⟨3 * x.val + i.val, by omega⟩
    have heq : G.degL x = (Finset.univ.image f).card := by
      unfold BipMultigraph.degL BipMultigraph.subDegL
      apply congrArg Finset.card
      ext e
      simp only [memFilter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        have he := congrArg Fin.val h
        change e.val / 3 = x.val at he
        exact ⟨⟨e.val % 3, by omega⟩, Fin.ext (by simp only [f]; omega)⟩
      · rintro ⟨i, rfl⟩
        apply Fin.ext
        change (3 * x.val + i.val) / 3 = x.val
        omega
    apply heq.trans
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      have := congrArg Fin.val hij
      simp only [f] at this
      exact Fin.ext (by omega))]
    simp
  · intro y
    let f : Fin 5 → Fin 645 := fun i => ⟨5 * y.val + i.val, by omega⟩
    have heq : G.degR y = (Finset.univ.image f).card := by
      unfold BipMultigraph.degR BipMultigraph.subDegR
      apply congrArg Finset.card
      ext e
      simp only [memFilter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        have he := congrArg Fin.val h
        change e.val / 5 = y.val at he
        exact ⟨⟨e.val % 5, by omega⟩, Fin.ext (by simp only [f]; omega)⟩
      · rintro ⟨i, rfl⟩
        apply Fin.ext
        change (5 * y.val + i.val) / 5 = y.val
        omega
    apply heq.trans
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      have := congrArg Fin.val hij
      simp only [f] at this
      exact Fin.ext (by omega))]
    simp

-- C7 and C8, including both simple-graph cases of the first-layer result.
theorem simple57 : (completeBipartite 7 5).IsSimple ∧ (completeBipartite 7 5).IsBiregular 5 7 :=
  ⟨complete_simple 7 5, complete_degrees 7 5 (by decide) (by decide)⟩
theorem simple79 : (completeBipartite 9 7).IsSimple ∧ (completeBipartite 9 7).IsBiregular 7 9 :=
  ⟨complete_simple 9 7, complete_degrees 9 7 (by decide) (by decide)⟩

-- C9, integral, half-integral and neither.
theorem integral_ratio : (completeBipartite 6 3).IsBiregular 3 (2 * 3) := complete_degrees 6 3 (by decide) (by decide)
theorem half_integral_ratio : (completeBipartite 3 2).IsBiregular 2 3 := complete_degrees 3 2 (by decide) (by decide)
theorem other_ratio : (completeBipartite 5 3).IsBiregular 3 5 ∧ ¬ (3 ∣ 5) ∧ ¬ (3 ∣ 2 * 5) :=
  ⟨complete_degrees 5 3 (by decide) (by decide), by decide⟩

-- The empty bipartition cannot satisfy the nonemptiness requirement.
theorem empty_not_biregular : ¬ (completeBipartite 0 0).IsBiregular 3 5 := by
  rintro ⟨⟨x⟩, _⟩
  exact Fin.elim0 x

-- Parallel edges count separately and cannot share a color.
def parallel : BipMultigraph Unit Unit (Fin 2) where
  left := fun _ => ()
  right := fun _ => ()

theorem parallel_not_simple : ¬ BipMultigraph.IsSimple parallel := by
  intro h
  have h' := h () ()
  simp [BipMultigraph.mult, parallel] at h'

theorem constant_not_proper : ¬ BipMultigraph.IsProperColoring parallel (fun _ => (0 : Fin 5)) := by
  intro h
  exact h 0 1 (by decide) ⟨Sum.inl (), Or.inl rfl, Or.inl rfl⟩ rfl

theorem distinct_proper : BipMultigraph.IsProperColoring parallel (fun e => e) := fun _ _ h _ => h
theorem singleton_matching : BipMultigraph.IsMatching parallel {0} := by
  simp [BipMultigraph.IsMatching]
theorem both_not_matching : ¬ BipMultigraph.IsMatching parallel {0, 1} := by
  intro h
  exact (h 0 (by simp) 1 (by simp) (by decide)).1 rfl

theorem k2_pair : @isK2Edge 2 1 0 1 := ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
theorem no_pair : ¬ @isK2Edge 2 0 0 1 := by simp [isK2Edge]
theorem cycle_wrap : @isOddCycleEdge 2 1 4 2 := by unfold isOddCycleEdge; decide
theorem outside_cycle : ¬ @isOddCycleEdge 2 1 0 1 := by unfold isOddCycleEdge; decide


/-! Direct checks on two parallel edges, a singleton edge and a triple edge.
These are local definition tests. They do not assert all graph premises. -/

def single : BipMultigraph Unit Unit Unit := ⟨fun _ => (), fun _ => ()⟩
def triple : BipMultigraph Unit Unit (Fin 3) := ⟨fun _ => (), fun _ => ()⟩
def isolated : BipMultigraph Unit Unit Empty := ⟨Empty.elim, Empty.elim⟩

theorem loopless_example : Nonempty (Multigraph (Unit ⊕ Unit) (Fin 2)) :=
  ⟨parallel.toMultigraph⟩
theorem no_loop_graph : ¬ Nonempty (Multigraph Unit Unit) := by
  rintro ⟨G⟩
  exact G.loopless () (Subsingleton.elim _ _)

theorem left_endpoint : (BipMultigraph.toMultigraph parallel).end1 0 = Sum.inl () := rfl
theorem not_right_endpoint : (BipMultigraph.toMultigraph parallel).end1 0 ≠ Sum.inr () := Sum.inl_ne_inr
theorem incident_left : (BipMultigraph.toMultigraph parallel).IsIncident 0 (.inl ()) := Or.inl rfl
theorem nonincident : ¬ (completeBipartite 2 1).toMultigraph.IsIncident (0,0) (.inl 1) := by
  simp [Multigraph.IsIncident,BipMultigraph.toMultigraph,completeBipartite]

theorem colored_edges : (BipMultigraph.toMultigraph parallel).IsProperColoring (fun e => e) := distinct_proper
theorem repeated_color : ¬ (BipMultigraph.toMultigraph parallel).IsProperColoring (fun _ => (0 : Fin 5)) :=
  constant_not_proper
theorem matching_covers : BipMultigraph.CoversLeft parallel {0} () := ⟨0,by simp,rfl⟩
theorem empty_uncovered : ¬ BipMultigraph.CoversLeft parallel ∅ () := by simp [BipMultigraph.CoversLeft]
theorem covers_right : BipMultigraph.SaturatesY parallel {0} := fun _ => ⟨0,by simp,rfl⟩
theorem misses_right : ¬ BipMultigraph.SaturatesY parallel ∅ := by simp [BipMultigraph.SaturatesY]
theorem admissible : BipMultigraph.IsAdmissibleMatching35 parallel {0} := by
  refine ⟨singleton_matching,covers_right,?_⟩
  simp [BipMultigraph.mult,parallel]
theorem inadmissible : ¬ BipMultigraph.IsAdmissibleMatching35 parallel ∅ := fun h => misses_right h.2.1
theorem fixed_high : BipMultigraph.IsFixedHigh triple () := by
  refine ⟨(),?_⟩; simp [BipMultigraph.mult,triple]
theorem not_fixed : ¬ BipMultigraph.IsFixedHigh parallel () := by
  simp [BipMultigraph.IsFixedHigh,BipMultigraph.mult,parallel]
theorem mf_exists : ∃ M B, (completeBipartite 5 3).IsMFSubgraph M B :=
  exists_mf_subgraph_35 _ biregular35
theorem no_empty_mf : ¬ BipMultigraph.IsMFSubgraph parallel ∅ ∅ := fun h => misses_right h.2.1

theorem multiplicity : BipMultigraph.mult parallel () () = 2 := by
  simp [BipMultigraph.mult,parallel]
theorem multiplicity_ne : BipMultigraph.mult parallel () () ≠ 1 := by
  rw [multiplicity]; decide

theorem left_degree : BipMultigraph.degL parallel () = 2 := by
  simp [BipMultigraph.degL,BipMultigraph.subDegL,parallel]
theorem left_degree_ne : BipMultigraph.degL parallel () ≠ 1 := by
  rw [left_degree]; decide

theorem right_degree : BipMultigraph.degR parallel () = 2 := by
  simp [BipMultigraph.degR,BipMultigraph.subDegR,parallel]
theorem right_degree_ne : BipMultigraph.degR parallel () ≠ 1 := by
  rw [right_degree]; decide

theorem left_subset : BipMultigraph.subDegL parallel {0} () = 1 := by
  simp [BipMultigraph.subDegL,parallel]
theorem left_subset_ne : BipMultigraph.subDegL parallel {0} () ≠ 2 := by
  rw [left_subset]; decide

theorem right_subset : BipMultigraph.subDegR parallel {0} () = 1 := by
  simp [BipMultigraph.subDegR,parallel]
theorem right_subset_ne : BipMultigraph.subDegR parallel {0} () ≠ 2 := by
  rw [right_subset]; decide

theorem incident_count : (BipMultigraph.toMultigraph parallel).subDeg {0} (.inl ()) = 1 := by
  simp [Multigraph.subDeg,Multigraph.IsIncident,BipMultigraph.toMultigraph,parallel]
theorem incident_count_ne : (BipMultigraph.toMultigraph parallel).subDeg {0} (.inl ()) ≠ 2 := by
  rw [incident_count]; decide

theorem degree : (BipMultigraph.toMultigraph parallel).deg (.inl ()) = 2 := by
  simp [Multigraph.deg,Multigraph.subDeg,Multigraph.IsIncident,BipMultigraph.toMultigraph,parallel]
theorem degree_ne : (BipMultigraph.toMultigraph parallel).deg (.inl ()) ≠ 1 := by
  rw [degree]; decide

theorem unmatched : BipMultigraph.unmatchedDeg parallel ∅ () = 2 := by
  simp [BipMultigraph.unmatchedDeg,BipMultigraph.CoversLeft,parallel]
theorem unmatched_ne : BipMultigraph.unmatchedDeg parallel ∅ () ≠ 0 := by
  rw [unmatched]; decide

theorem local_potential : BipMultigraph.potentialAt35 parallel () 2 = 1 := by
  simp [BipMultigraph.potentialAt35]; exact ⟨(),multiplicity⟩
theorem local_potential_ne : BipMultigraph.potentialAt35 parallel () 2 ≠ 0 := by
  rw [local_potential]; decide

theorem total_potential : BipMultigraph.potential35 parallel ∅ = 1 := by
  have hf : ∀ x, ¬ BipMultigraph.IsFixedHigh parallel x := fun _ => not_fixed
  simp [BipMultigraph.potential35,hf]
  change BipMultigraph.potentialAt35 parallel () (BipMultigraph.unmatchedDeg parallel ∅ ()) = 1
  rw [unmatched,local_potential]
theorem total_potential_ne : BipMultigraph.potential35 parallel ∅ ≠ 0 := by
  rw [total_potential]; decide

theorem cut_size : BipMultigraph.cutEdges parallel {.inl ()} {.inr ()} = 2 := by
  simp [BipMultigraph.cutEdges,parallel]
theorem cut_size_ne : BipMultigraph.cutEdges parallel {.inl ()} {.inr ()} ≠ 1 := by
  rw [cut_size]; decide

theorem left_colors : (BipMultigraph.paletteL parallel (fun e => e) ()).card = 2 := by
  simp [BipMultigraph.paletteL,parallel]
theorem left_colors_ne : (BipMultigraph.paletteL parallel (fun e => e) ()).card ≠ 1 := by
  rw [left_colors]; decide

theorem right_colors : (BipMultigraph.paletteR parallel (fun e => e) ()).card = 2 := by
  simp [BipMultigraph.paletteR,parallel]
theorem right_colors_ne : (BipMultigraph.paletteR parallel (fun e => e) ()).card ≠ 1 := by
  rw [right_colors]; decide

theorem vertex_colors : ((BipMultigraph.toMultigraph parallel).palette (fun e => e) (.inl ())).card = 2 := by
  rw [toMultigraph_palette_inl]; exact left_colors
theorem vertex_colors_ne : ((BipMultigraph.toMultigraph parallel).palette (fun e => e) (.inl ())).card ≠ 1 := by
  rw [vertex_colors]; decide

theorem missing_pair : BipMultigraph.missingPairCount parallel (fun e => (⟨e.val,by omega⟩ : Fin 4)) 2 3 = 1 := by
  simp [BipMultigraph.missingPairCount,BipMultigraph.paletteL,parallel]
theorem missing_pair_ne : BipMultigraph.missingPairCount parallel (fun e => (⟨e.val,by omega⟩ : Fin 4)) 2 3 ≠ 0 := by
  rw [missing_pair]; decide


theorem one_palette : (BipMultigraph.palettes parallel (fun e => e)).card = 1 := by
  rw [palettes_eq_union]
  simp [BipMultigraph.paletteL,BipMultigraph.paletteR,parallel]
theorem not_two_palettes : (BipMultigraph.palettes parallel (fun e => e)).card ≠ 2 := by
  rw [one_palette]; decide
theorem one_underlying : ((BipMultigraph.toMultigraph parallel).palettes (fun e => e)).card = 1 := one_palette
theorem underlying_not_two : ((BipMultigraph.toMultigraph parallel).palettes (fun e => e)).card ≠ 2 :=
  not_two_palettes
theorem index_one : BipMultigraph.paletteIndex parallel = 1 := by
  refine le_antisymm ((paletteIndex_le parallel distinct_proper).trans one_palette.le) ?_
  obtain ⟨n,φ,_,h⟩ := exists_coloring_paletteIndex parallel
  rw [← h, palettes_eq_union]
  apply Finset.card_pos.mpr
  simp only [Finset.union_nonempty, Finset.image_nonempty]
  exact Or.inl Finset.univ_nonempty
theorem index_not_two : BipMultigraph.paletteIndex parallel ≠ 2 := by rw [index_one]; decide

theorem even_cover : BipMultigraph.HasSpanningEvenCover parallel :=
  ⟨Finset.univ,fun _ => right_degree,fun _ => Or.inr left_degree⟩
theorem no_even_cover : ¬ BipMultigraph.HasSpanningEvenCover isolated := by
  rintro ⟨F,h,_⟩
  have := h ()
  simp [BipMultigraph.subDegR,show F = ∅ from Finset.eq_empty_of_forall_notMem (fun e => Empty.elim e)] at this
theorem regular_plus : BipMultigraph.HasSpanningRegularPlus parallel 2 :=
  ⟨Finset.univ,∅,fun _ => right_degree,fun _ => by simp; exact left_degree⟩
theorem no_regular_plus : ¬ BipMultigraph.HasSpanningRegularPlus isolated 2 := by
  rintro ⟨F,_,h,_⟩
  have := h ()
  simp [BipMultigraph.subDegR,show F = ∅ from Finset.eq_empty_of_forall_notMem (fun e => Empty.elim e)] at this
theorem half_factor : BipMultigraph.maxEvenHalfFactor parallel 1 = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i h
    have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    exact Nat.le_of_lt_succ this
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (show 1 < 1+1 by decide), regular_plus⟩)
theorem half_factor_nonzero : BipMultigraph.maxEvenHalfFactor parallel 1 ≠ 0 := by
  rw [half_factor]; decide


theorem max_degree : 2 ≤ (BipMultigraph.toMultigraph parallel).maxDeg :=
  degree.ge.trans (Finset.le_sup (f := (BipMultigraph.toMultigraph parallel).deg) (Finset.mem_univ _))
theorem max_degree_ne : (BipMultigraph.toMultigraph parallel).maxDeg ≠ 1 := by
  have := max_degree; omega

theorem wrap_interval : IsCyclicInterval ({4,0} : Finset (ZMod 5)) :=
  ⟨4,2,by decide,by decide⟩
theorem gap_not_interval : ¬ IsCyclicInterval ({0,2} : Finset (ZMod 5)) := by
  rintro ⟨a,n,hn,h⟩
  have hn' : ¬ ∃ b : ZMod 5, ∃ m : Fin 6,
      ({0,2} : Finset (ZMod 5)) = (Finset.range m.val).image
        (fun i : ℕ => b + (i : ZMod 5)) := by decide
  exact hn' ⟨a,⟨n,by omega⟩,h⟩
theorem cyclic : ∃ φ : Fin 5 × Fin 3 → ZMod 5,
    (completeBipartite 5 3).IsCyclicIntervalColoring φ :=
  (theorem_1_cyclic_interval_5_coloring_and_mf_subgraph _ biregular35).2.1
theorem cyclic_underlying : ∃ φ : Fin 5 × Fin 3 → ZMod 5,
    (completeBipartite 5 3).toMultigraph.IsCyclicIntervalColoring φ := cyclic
theorem not_cyclic : ¬ BipMultigraph.IsCyclicIntervalColoring parallel (fun _ => (0 : ZMod 5)) :=
  fun h => h.1 0 1 (by decide) ⟨Sum.inl (), Or.inl rfl, Or.inl rfl⟩ rfl
theorem not_cyclic_underlying :
    ¬ (BipMultigraph.toMultigraph parallel).IsCyclicIntervalColoring (fun _ => (0 : ZMod 5)) := not_cyclic

theorem layered : (completeBipartite 5 3).HasMultiLayerDecomp 2 :=
  (theorem_3_multilayer_iff 2 le_rfl _ biregular35).mp cyclic
theorem not_layered : ¬ BipMultigraph.HasMultiLayerDecomp isolated 2 := by
  rintro ⟨_,_,_,_,h,_⟩
  obtain ⟨e,_⟩ := h ()
  exact Empty.elim e

theorem no_components : BipMultigraph.remComponents single Finset.univ ∅ = ∅ := by
  simp [BipMultigraph.remComponents]
theorem no_remaining_vertex : BipMultigraph.remComponents single Finset.univ ∅ ≠ {Finset.univ} := by
  rw [no_components]; simp
theorem no_odd_component : BipMultigraph.qOdd single Finset.univ ∅ = 0 := by
  simp [BipMultigraph.qOdd,no_components]
theorem odd_count_ne : BipMultigraph.qOdd single Finset.univ ∅ ≠ 1 := by rw [no_odd_component]; decide

def port (b : Bool) : TutteVert Unit Unit Unit := .inr (.inl ((),b))
theorem port_relation : tutteRel single (port false) (port true) := rfl
theorem port_reverse : ¬ tutteRel single (port true) (port false) := by
  simp [port,tutteRel]
theorem port_edge : (tutteGraph single).Adj (port false) (port true) :=
  ⟨by simp [port],Or.inl port_relation⟩
theorem port_nonedge : ¬ (tutteGraph single).Adj (port false) (port false) :=
  fun h => h.ne rfl
theorem project_id : tutteProject (id : TutteVert Unit Unit Unit → _) = (∅,∅) := by
  simp [tutteProject]
theorem project_ne : tutteProject (id : TutteVert Unit Unit Unit → _) ≠ ({()},∅) := by
  rw [project_id]; simp
theorem involution : Bool.not ∈ perfectMatchings (⊤ : SimpleGraph Bool) := by
  unfold perfectMatchings
  rw [memFilter]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun b => by cases b <;> rfl,fun b => by cases b <;> simp⟩
theorem fixed_point : id ∉ perfectMatchings (⊤ : SimpleGraph Bool) := by
  unfold perfectMatchings
  rw [memFilter]
  exact fun h => (h.2.2 false).ne rfl


theorem adjacent : (BipMultigraph.toMultigraph single).AdjIn Finset.univ (.inl ()) (.inr ()) :=
  ⟨(), Finset.mem_univ _, Or.inl ⟨rfl,rfl⟩⟩
theorem nonadjacent : ¬ (BipMultigraph.toMultigraph single).AdjIn ∅ (.inl ()) (.inr ()) := by
  simp [Multigraph.AdjIn]
theorem reachable : (BipMultigraph.toMultigraph single).ReachableIn Finset.univ (.inl ()) (.inr ()) :=
  Relation.ReflTransGen.single adjacent

private lemma empty_path {E : Type} (G : BipMultigraph Unit Unit E) (F : Finset E)
    (hF : ∀ e, e ∉ F) : ¬ G.toMultigraph.ReachableIn F (.inl ()) (.inr ()) := by
  have h : ∀ v, G.toMultigraph.ReachableIn F (.inl ()) v → v = Sum.inl () := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ ha _ =>
      obtain ⟨e,he,_⟩ := ha
      exact (hF e he).elim
  exact fun hp => Sum.inr_ne_inl (h _ hp)

theorem unreachable : ¬ (BipMultigraph.toMultigraph single).ReachableIn ∅ (.inl ()) (.inr ()) :=
  empty_path single _ (by simp)
theorem connected : (BipMultigraph.toMultigraph single).IsConnected := by
  refine ⟨⟨.inl ()⟩,?_⟩
  rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩)
  · exact Relation.ReflTransGen.refl
  · exact reachable
  · exact reachableIn_symm _ reachable
  · exact Relation.ReflTransGen.refl
theorem disconnected : ¬ (BipMultigraph.toMultigraph isolated).IsConnected :=
  fun h => empty_path isolated _ (fun e => Empty.elim e) (h.2 _ _)
theorem bridge : (BipMultigraph.toMultigraph single).IsBridge () :=
  empty_path single _ (by simp)
theorem redundant : ¬ (BipMultigraph.toMultigraph parallel).IsBridge 0 := by
  intro h
  apply h
  exact Relation.ReflTransGen.single ⟨1, by simp, Or.inl ⟨rfl,rfl⟩⟩
theorem bridge_mem : () ∈ (BipMultigraph.toMultigraph single).bridges :=
  memFilter.mpr ⟨Finset.mem_univ _,bridge⟩
theorem redundant_not_mem : 0 ∉ (BipMultigraph.toMultigraph parallel).bridges :=
  fun h => redundant (memFilter.mp h).2
theorem internal_mem : 0 ∈ (BipMultigraph.toMultigraph parallel).nonBridges := by
  simp [Multigraph.nonBridges,redundant_not_mem]
theorem bridge_not_internal : () ∉ (BipMultigraph.toMultigraph single).nonBridges := by
  simp [Multigraph.nonBridges,bridge_mem]
theorem own_component : Sum.inl () ∈ (BipMultigraph.toMultigraph single).bridgeDelComp (.inl ()) :=
  memFilter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
theorem different_component : Sum.inr () ∉ (BipMultigraph.toMultigraph single).bridgeDelComp (.inl ()) :=
  fun h => empty_path single _ (fun _ => bridge_not_internal) (memFilter.mp h).2

noncomputable def stub : (BipMultigraph.toMultigraph single).StubEdge (.inl ()) :=
  .inr ⟨((),true),bridge_mem,own_component⟩
theorem stub_start : ((BipMultigraph.toMultigraph single).stubAugmented (.inl ())).end1 stub =
    .inl ⟨.inl (),own_component⟩ := rfl
theorem stub_end : ((BipMultigraph.toMultigraph single).stubAugmented (.inl ())).end2 stub ≠
    .inl ⟨.inl (),own_component⟩ := Sum.inr_ne_inl

def twoCycle : (BipMultigraph.toMultigraph parallel).CycleIn Finset.univ where
  len := 2
  two_le := le_rfl
  verts := fun i => if i = 0 then .inl () else .inr ()
  edges := id
  verts_inj := by intro i j; fin_cases i <;> fin_cases j <;> decide
  edges_inj := Function.injective_id
  edges_mem := fun _ => Finset.mem_univ _
  inc := by intro i; fin_cases i <;> decide

theorem has_cycle : Nonempty ((BipMultigraph.toMultigraph parallel).CycleIn Finset.univ) := ⟨twoCycle⟩
theorem no_cycle : ¬ Nonempty ((BipMultigraph.toMultigraph isolated).CycleIn Finset.univ) := by
  rintro ⟨c⟩
  exact Empty.elim (c.edges ⟨0,by have := c.two_le; omega⟩)
theorem cycle_size : (Multigraph.CycleIn.vertSet twoCycle).card = 2 := by
  letI : DecidableEq (Unit ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
  rw [Multigraph.CycleIn.vertSet,Finset.card_image_of_injective _ twoCycle.verts_inj]
  exact (Finset.card_univ.trans (Fintype.card_fin twoCycle.len))
theorem cycle_ne : (Multigraph.CycleIn.vertSet twoCycle).card ≠ 1 := by rw [cycle_size]; decide
theorem cycle_cover : (BipMultigraph.toMultigraph parallel).HasDisjointCyclesCovering
    Finset.univ (Finset.univ.image Sum.inr) := by
  refine ⟨1,fun _ => twoCycle,fun i j h => (h (Subsingleton.elim i j)).elim,?_⟩
  intro v hv
  obtain ⟨⟨⟩,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨0,?_⟩
  simp only [Multigraph.CycleIn.vertSet,Finset.mem_image]
  exact ⟨(1 : Fin 2),Finset.mem_univ _,rfl⟩
theorem no_cycle_cover : ¬ (BipMultigraph.toMultigraph isolated).HasDisjointCyclesCovering
    Finset.univ (Finset.univ.image Sum.inr) := by
  rintro ⟨k,c,_,h⟩
  obtain ⟨i,_⟩ := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ ()))
  exact no_cycle ⟨c i⟩
theorem covers_y : BipMultigraph.HasDisjointCycleCoverOfY parallel := cycle_cover
theorem fails_y : ¬ BipMultigraph.HasDisjointCycleCoverOfY isolated := no_cycle_cover


theorem regular_part : BipMultigraph.IsRegularSubPart parallel 2 Finset.univ := by
  intro y
  simp [parallel]
theorem no_regular_part (S : Finset Unit) : ¬ BipMultigraph.IsRegularSubPart isolated 2 S := by
  intro h
  have := h ()
  simp at this
theorem partition : BipMultigraph.HasRegularKPartition parallel 2 1 :=
  ⟨fun _ => Finset.univ,fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => ⟨0,Finset.mem_univ _⟩,fun _ => regular_part⟩
theorem no_partition : ¬ BipMultigraph.HasRegularKPartition isolated 2 1 := by
  rintro ⟨_,_,_,h⟩
  exact no_regular_part _ (h 0)

-- At k = 2 there are no regular parts to remove. Test the full residual.
theorem h1_example : (completeBipartite 3 2).HasStructureH1 1 Finset.univ := by
  obtain ⟨P,_,_,h⟩ := (theorem_4_complete_bipartite_half_integral 1 2 le_rfl le_rfl).1
  have he : (Finset.univ : Finset (Fin (2 - 2))) = ∅ := by ext i; exact Fin.elim0 i
  rw [he] at h
  simpa using h
theorem h2_example : (completeBipartite 3 2).HasStructureH2 1 Finset.univ := by
  obtain ⟨P,_,_,h⟩ := (theorem_4_complete_bipartite_half_integral 1 2 le_rfl le_rfl).2.1
  have he : (Finset.univ : Finset (Fin (2 - 2))) = ∅ := by ext i; exact Fin.elim0 i
  rw [he] at h
  simpa using h
theorem no_h1 (S : Finset Unit) : ¬ BipMultigraph.HasStructureH1 isolated 1 S := by
  rintro ⟨_,_,_,_,h,_⟩
  exact no_regular_part _ h
theorem no_h2 (S : Finset Unit) : ¬ BipMultigraph.HasStructureH2 isolated 1 S := by
  rintro ⟨_,E,_,_,_,_,_,_,h⟩
  have := h 0 ()
  simp [BipMultigraph.subDegR,show E 0 = ∅ from
    Finset.eq_empty_of_forall_notMem (fun e => Empty.elim e)] at this
theorem half_integral : (completeBipartite 3 2).HasHalfIntegralStructure 1 2 := by
  obtain ⟨P,hd,hr,h⟩ := (theorem_4_complete_bipartite_half_integral 1 2 le_rfl le_rfl).1
  exact ⟨P,hd,hr,Or.inl h⟩
theorem not_half_integral : ¬ BipMultigraph.HasHalfIntegralStructure isolated 1 2 := by
  rintro ⟨_,_,_,h⟩
  exact h.elim (no_h1 _) (no_h2 _)


-- C1, C2, C4 and C5 share exactly these outer hypotheses.
theorem biregular35_nonvacuous :
    ∃ (X Y E : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype E)
      (G : BipMultigraph X Y E) (_ : G.IsBiregular 3 5), True :=
  ⟨Fin 5, Fin 3, Fin 5 × Fin 3, inferInstance, inferInstance, inferInstance,
    completeBipartite 5 3, biregular35, trivial⟩

end PaletteIndexBiregular.Sanity
