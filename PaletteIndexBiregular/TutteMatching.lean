/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # Tutte matching criterion for finite sets of vertices -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Section 1: Connected Components and Odd Components of `H - S` -/

section OddComps

variable {V : Type*} [Fintype V]

/-- Reachability inside `R ⊆ V` along edges of simple graph `H`. -/
def sgReach (H : SimpleGraph V) (R : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => u ∈ R ∧ v ∈ R ∧ H.Adj u v)

lemma sgReach_refl (H : SimpleGraph V) (R : Finset V) (u : V) : sgReach H R u u :=
  Relation.ReflTransGen.refl

lemma sgReach_symm (H : SimpleGraph V) (R : Finset V) {u v : V} (h : sgReach H R u v) :
    sgReach H R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

lemma sgReach_trans (H : SimpleGraph V) (R : Finset V) {u v w : V}
    (h1 : sgReach H R u v) (h2 : sgReach H R v w) : sgReach H R u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Connected components of `H` induced on `R = V \ S`. -/
noncomputable def sgComps (H : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  let R := Finset.univ \ S
  R.image (fun v => R.filter (fun u => sgReach H R v u))

/-- Odd-order connected components of `H - S`. -/
noncomputable def oddComps (H : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (sgComps H S).filter (fun C => Odd C.card)

lemma sgComp_eq_of_mem {H : SimpleGraph V} {S : Finset V} {v u : V}
    (h : sgReach H (Finset.univ \ S) v u) :
    (Finset.univ \ S).filter (fun w => sgReach H (Finset.univ \ S) v w) =
    (Finset.univ \ S).filter (fun w => sgReach H (Finset.univ \ S) u w) := by
  ext w
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hw, hvw⟩ => ⟨hw, sgReach_trans H _ (sgReach_symm H _ h) hvw⟩,
         fun ⟨hw, huw⟩ => ⟨hw, sgReach_trans H _ h huw⟩⟩

lemma sgComps_pairwiseDisjoint (H : SimpleGraph V) (S : Finset V) :
    Set.PairwiseDisjoint (↑(sgComps H S) : Set (Finset V)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v₂, hv₂, rfl⟩
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  have h1 := (Finset.mem_filter.mp hw₁).2
  have h2 := (Finset.mem_filter.mp hw₂).2
  exact sgComp_eq_of_mem (sgReach_trans H _ h1 (sgReach_symm H _ h2))

/-- Each odd component of Mathlib's vertex-deleted graph determines a
distinct odd component in the finset model. -/
lemma oddComponents_le_finset (H : SimpleGraph V) (U : Set V) :
    ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
      (oddComps H U.toFinset).card := by
  let W := (⊤ : H.Subgraph).deleteVerts U
  let R := Finset.univ \ U.toFinset
  have memR (v : V) : v ∈ R ↔ v ∈ W.verts := by
    simp [R, W, SimpleGraph.Subgraph.deleteVerts_verts]
  let proj : W.coe.ConnectedComponent → Finset V := fun c =>
    (Subtype.val '' c.supp).toFinset
  have memProj (c : W.coe.ConnectedComponent) (v : V) :
      v ∈ proj c ↔ ∃ w ∈ c.supp, w.val = v := by
    simp only [proj, Set.mem_toFinset, Set.mem_image]
  have reach {a b : W.verts} (h : W.coe.Reachable a b) :
      sgReach H R a.val b.val := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨(memR _).mpr u.property, (memR _).mpr v.property, W.coe_adj_sub u v huv⟩
  have inComps (c : W.coe.ConnectedComponent) : proj c ∈ sgComps H U.toFinset := by
    obtain ⟨a, ha⟩ := c.nonempty_supp
    refine Finset.mem_image.mpr ⟨a.val, (memR _).mpr a.property, ?_⟩
    ext v
    rw [Finset.mem_filter, memProj]
    constructor
    · rintro ⟨_, hpath⟩
      induction hpath with
      | refl => exact ⟨a, ha, rfl⟩
      | @tail u v _ step ih =>
        obtain ⟨u', hu', rfl⟩ := ih step.1
        let v' : W.verts := ⟨v, (memR _).mp step.2.1⟩
        have hadj : W.coe.Adj u' v' := by
          change ((⊤ : H.Subgraph).deleteVerts U).Adj u'.val v'.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          exact ⟨u'.property.1, u'.property.2, v'.property.1, v'.property.2, step.2.2⟩
        exact ⟨v', c.mem_supp_of_adj_mem_supp hu' hadj, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(memR _).mpr w.property, reach (c.reachable_of_mem_supp ha hw)⟩
  have hinj : Function.Injective proj := by
    intro c d he
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hmem := (memProj c v.val).mpr ⟨v, hv, rfl⟩
    rw [he, memProj] at hmem
    obtain ⟨w, hw, h⟩ := hmem
    have hwv : w = v := Subtype.ext h
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hv (hwv ▸ hw)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn proj ?_ hinj.injOn
  intro c hc
  change Odd c.supp.ncard at hc
  have hcard : (proj c).card = c.supp.ncard := by
    unfold proj
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Finset.mem_filter.mpr ⟨inComps c, hcard.symm ▸ hc⟩

/-- The finset odd-component inequalities suffice to construct an adjacent
involution. The graph-theoretic result used here is Mathlib's SimpleGraph.tutte. -/
theorem tutte_one_factor_theorem (H : SimpleGraph V)
    (hTutte : ∀ S : Finset V, (oddComps H S).card ≤ S.card) :
    (perfectMatchings H).Nonempty := by
  have h : ∀ U : Set V, ¬ H.IsTutteViolator U := by
    intro U
    apply Nat.not_lt.mpr
    exact (oddComponents_le_finset H U).trans
      ((hTutte U.toFinset).trans_eq (Set.ncard_eq_toFinset_card' U).symm)
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr h
  have unique := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : V → V := fun v => (unique v).choose
  have adj (v : V) : M.Adj v (f v) := (unique v).choose_spec.1
  refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun v => M.adj_sub (adj v)⟩⟩
  intro v
  exact (unique (f v)).unique (adj (f v)) (adj v).symm

end OddComps

end PaletteIndexBiregular
