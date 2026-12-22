/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
public import PaletteIndexBiregular.Classification
public import PaletteIndexBiregular.Theorem4
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Cyclic interval colorings on bridge-deleted components -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1200000

/-- No cycle `C : G.CycleIn F` in a loopless multigraph contains any bridge of `G`. -/
lemma cycle_edges_not_bridge {V E : Type*} [Fintype E] (G : Multigraph V E) {F : Finset E}
    (C : G.CycleIn F) (i : Fin C.len) : ¬ G.IsBridge (C.edges i) := by
  intro hbr
  apply hbr
  have hlen2 : 2 ≤ C.len := C.two_le
  have hlen_pos : 0 < C.len := by omega
  let stepV : ℕ → V := fun k => C.verts ⟨(i.1 + 1 + k) % C.len, Nat.mod_lt _ hlen_pos⟩
  have hwalk : ∀ d : ℕ, d ≤ C.len - 1 →
      G.ReachableIn (Finset.univ.erase (C.edges i)) (stepV 0) (stepV d) := by
    intro d; induction d with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro hd
      let idx : Fin C.len := ⟨(i.1 + 1 + d) % C.len, Nat.mod_lt _ hlen_pos⟩
      have hidx_ne : idx ≠ i := by
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp [idx] at hval
        have hi := i.2
        by_cases hlt : i.1 + 1 + d < C.len
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : i.1 + 1 + d = (i.1 + 1 + d - C.len) + C.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      have he_mem : C.edges idx ∈ Finset.univ.erase (C.edges i) :=
        Finset.mem_erase.mpr ⟨fun h => hidx_ne (C.edges_inj h), Finset.mem_univ _⟩
      have hnext_eq : (⟨(idx.1 + 1) % C.len, Nat.mod_lt _ hlen_pos⟩ : Fin C.len) =
          ⟨(i.1 + 1 + (d + 1)) % C.len, Nat.mod_lt _ hlen_pos⟩ := by
        ext; dsimp [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      have hst := C.inc idx
      dsimp only at hst
      rw [hnext_eq] at hst
      have hstep : G.AdjIn (Finset.univ.erase (C.edges i)) (stepV d) (stepV (d + 1)) :=
        ⟨C.edges idx, he_mem, hst⟩
      exact Relation.ReflTransGen.tail (ih (by omega)) hstep
  have hr := hwalk (C.len - 1) le_rfl
  have hstart : stepV 0 = C.verts ⟨(i.1 + 1) % C.len, Nat.mod_lt _ hlen_pos⟩ := by
    dsimp [stepV]
  have hend : stepV (C.len - 1) = C.verts i := by
    dsimp [stepV]
    congr 1; ext
    have : i.1 + 1 + (C.len - 1) = i.1 + C.len := by omega
    change (i.1 + 1 + (C.len - 1)) % C.len = i.1
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  rw [hstart, hend] at hr
  rcases C.inc i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact reachableIn_symm G hr
  · rw [h1, h2]; exact hr

/-- Bridge-deleted components form a partition of `V` into equivalence classes. -/
lemma bridgeDelComp_self {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (v : V) :
    v ∈ G.bridgeDelComp v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

lemma bridgeDelComp_eq_of_mem {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)
    {u v : V} (h : u ∈ G.bridgeDelComp v) : G.bridgeDelComp u = G.bridgeDelComp v := by
  have hvu : G.ReachableIn G.nonBridges v u := (Finset.mem_filter.mp h).2
  ext w; simp only [Multigraph.bridgeDelComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun huw => hvu.trans huw, fun hvw => (reachableIn_symm G hvu).trans hvw⟩

lemma bridgeDelComp_disjoint_of_ne {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)
    {u v : V} (hne : G.bridgeDelComp u ≠ G.bridgeDelComp v) :
    Disjoint (G.bridgeDelComp u) (G.bridgeDelComp v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((bridgeDelComp_eq_of_mem G hwu).symm.trans (bridgeDelComp_eq_of_mem G hwv))

/-- Every bridge has its two endpoints in DISTINCT `bridgeDelComp`s. -/
lemma bridge_endpoints_diff_comp {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)
    {e : E} (he : G.IsBridge e) :
    G.bridgeDelComp (G.end1 e) ≠ G.bridgeDelComp (G.end2 e) := by
  intro hEq
  apply he
  have hmem : G.end2 e ∈ G.bridgeDelComp (G.end1 e) := by rw [hEq]; exact bridgeDelComp_self G _
  have hr : G.ReachableIn G.nonBridges (G.end1 e) (G.end2 e) := (Finset.mem_filter.mp hmem).2
  generalize G.end2 e = v at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨e', he', hinc⟩ := h
    have hne : e' ≠ e := by
      intro heq
      subst e'
      exact (Finset.mem_sdiff.mp he').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    exact Relation.ReflTransGen.tail ih
      ⟨e', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hinc⟩

/-- Every non-bridge has both endpoints in the SAME `bridgeDelComp`. -/
lemma nonBridge_endpoints_same_comp {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)
    {e : E} (he : e ∈ G.nonBridges) :
    G.bridgeDelComp (G.end1 e) = G.bridgeDelComp (G.end2 e) := by
  apply bridgeDelComp_eq_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reachableIn_of_edge G he).2⟩

/-- Helper: cyclic shift `c ↦ c + δ` preserves `IsCyclicInterval`. -/
lemma isCyclicInterval_add {t : ℕ} [NeZero t] {S : Finset (ZMod t)}
    (hS : IsCyclicInterval S) (δ : ZMod t) :
    IsCyclicInterval (S.image (· + δ)) := by
  rcases hS with ⟨a, len, hlen, rfl⟩
  refine ⟨a + δ, len, hlen, ?_⟩
  rw [Finset.image_image]
  congr 1; funext k; dsimp only [Function.comp]; ring

/-- **Local Test B (General Bridge-Forest Cyclic Interval Assembly):**
For any finite nonempty loopless multigraph `G` and `t ≥ max(1, Δ(G))`, `G` admits a cyclic
interval `t`-coloring iff every stub-augmented component `Ĥ` of `G - B(G)` does. -/
theorem local_test_B_general {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
    (G : Multigraph V E) (t : ℕ) [NeZero t] (_ht : max 1 G.maxDeg ≤ t) :
    (∃ φ : E → ZMod t, G.IsCyclicIntervalColoring φ) ↔
    ∀ v₀ : V, ∃ ψ : G.StubEdge v₀ → ZMod t,
      (G.stubAugmented v₀).IsCyclicIntervalColoring ψ := by
  constructor
  · -- (→): restrict φ to each stubAugmented v₀
    rintro ⟨φ, hφ_prop, hφ_int⟩ v₀

    -- Underlying edge map: rawEdge : StubEdge v₀ → E is injective!
    let rawEdge : G.StubEdge v₀ → E := fun
      | Sum.inl e => e.1
      | Sum.inr p => p.1.1
    let ψ : G.StubEdge v₀ → ZMod t := φ ∘ rawEdge
    have hraw_inj : Function.Injective rawEdge := by
      rintro (⟨e₁, he1nb, _, _⟩ | ⟨⟨e₁, b₁⟩, he1br, h1in⟩)
             (⟨e₂, he2nb, _, _⟩ | ⟨⟨e₂, b₂⟩, he2br, h2in⟩) hEq
      · dsimp [rawEdge] at hEq; exact congrArg Sum.inl (Subtype.ext hEq)
      · dsimp [rawEdge] at hEq; subst hEq
        exact False.elim ((Finset.mem_sdiff.mp he1nb).2 he2br)
      · dsimp [rawEdge] at hEq; subst hEq
        exact False.elim ((Finset.mem_sdiff.mp he2nb).2 he1br)
      · dsimp [rawEdge] at hEq; subst hEq
        have hb : b₁ = b₂ := by
          by_contra hne
          have hbr : G.IsBridge e₁ := (Finset.mem_filter.mp he1br).2
          cases b₁ <;> cases b₂ <;> simp_all only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
          · exact bridge_endpoints_diff_comp G hbr
              ((bridgeDelComp_eq_of_mem G h2in).trans (bridgeDelComp_eq_of_mem G h1in).symm)
          · exact bridge_endpoints_diff_comp G hbr
              ((bridgeDelComp_eq_of_mem G h1in).trans (bridgeDelComp_eq_of_mem G h2in).symm)
        subst hb; rfl
    have hinc_orig : ∀ (e' : G.StubEdge v₀) (v : { v : V // v ∈ G.bridgeDelComp v₀ }),
        (G.stubAugmented v₀).IsIncident e' (Sum.inl v) ↔ G.IsIncident (rawEdge e') v.1 := by
      intro e' v
      rcases e' with ⟨e, henb, h1, h2⟩ | ⟨⟨e, b⟩, hebr, hin⟩
      · simp only [Multigraph.IsIncident, Multigraph.stubAugmented, rawEdge, Sum.inl.injEq, Subtype.ext_iff]
      · simp only [Multigraph.IsIncident, Multigraph.stubAugmented, rawEdge, Sum.inl.injEq,
          Subtype.ext_iff, reduceCtorEq, or_false]
        have hbr : G.IsBridge e := (Finset.mem_filter.mp hebr).2
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin ⊢
          constructor
          · intro h; exact Or.inr h
          · rintro (h1 | h2)
            · exfalso
              exact bridge_endpoints_diff_comp G hbr
                ((bridgeDelComp_eq_of_mem G (h1.symm ▸ v.2)).trans (bridgeDelComp_eq_of_mem G hin).symm)
            · exact h2
        · simp only [↓reduceIte] at hin ⊢
          constructor
          · intro h; exact Or.inl h
          · rintro (h1 | h2)
            · exact h1
            · exfalso
              exact bridge_endpoints_diff_comp G hbr
                ((bridgeDelComp_eq_of_mem G hin).trans (bridgeDelComp_eq_of_mem G (h2.symm ▸ v.2)).symm)
    refine ⟨ψ, ?_, ?_⟩
    · intro e₁ e₂ hne ⟨w, hw1, hw2⟩
      cases w with
      | inl v =>
        rw [hinc_orig] at hw1 hw2
        exact hφ_prop (rawEdge e₁) (rawEdge e₂) (fun h => hne (hraw_inj h)) ⟨v.1, hw1, hw2⟩
      | inr p =>
        -- Pendant vertex p is only incident with Sum.inr p!
        rcases e₁ with _ | p₁ <;> rcases e₂ with _ | p₂ <;>
          simp only [Multigraph.IsIncident, Multigraph.stubAugmented, reduceCtorEq, Sum.inr.injEq,
            false_or, or_false] at hw1 hw2
        subst hw1; subst hw2; exact False.elim (hne rfl)
    · rintro (v | p)
      · -- palette at orig v equals G.palette φ v.1!
        have hEq : (G.stubAugmented v₀).palette ψ (Sum.inl v) = G.palette φ v.1 := by
          ext c; simp only [Multigraph.palette, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', rfl⟩
            exact ⟨rawEdge e', (hinc_orig e' v).mp he', by rcases e' with _ | _ <;> rfl⟩
          · rintro ⟨e, he, rfl⟩
            by_cases hbr : e ∈ G.bridges
            · rcases he with h1 | h2
              · refine ⟨Sum.inr ⟨(e, true), hbr, by simpa [h1] using v.2⟩, ?_, rfl⟩
                rw [hinc_orig]; exact Or.inl h1
              · refine ⟨Sum.inr ⟨(e, false), hbr, by simpa [h2] using v.2⟩, ?_, rfl⟩
                rw [hinc_orig]; exact Or.inr h2
            · have henb : e ∈ G.nonBridges := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbr⟩
              have hsame := nonBridge_endpoints_same_comp G henb
              have h1in : G.end1 e ∈ G.bridgeDelComp v₀ := by
                rcases he with h1 | h2
                · exact h1.symm ▸ v.2
                · have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := h2.symm ▸ v.2
                  rw [← bridgeDelComp_eq_of_mem G h2in, ← hsame]; exact bridgeDelComp_self G _
              have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := by
                rcases he with h1 | h2
                · have h1in' : G.end1 e ∈ G.bridgeDelComp v₀ := h1.symm ▸ v.2
                  rw [← bridgeDelComp_eq_of_mem G h1in', hsame]; exact bridgeDelComp_self G _
                · exact h2.symm ▸ v.2
              exact ⟨Sum.inl ⟨e, henb, h1in, h2in⟩, (hinc_orig _ v).mpr he, rfl⟩
        rw [hEq]; exact hφ_int v.1
      · -- Pendant vertex p has singleton palette {ψ (Sum.inr p)}!
        have hEq : (G.stubAugmented v₀).palette ψ (Sum.inr p) = {ψ (Sum.inr p)} := by
          ext c; simp only [Multigraph.palette, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨e', he', rfl⟩
            rcases e' with _ | p' <;>
              simp only [Multigraph.IsIncident, Multigraph.stubAugmented, reduceCtorEq,
                Sum.inr.injEq, false_or, or_false] at he'
            subst he'; rfl
          · rintro rfl
            exact ⟨Sum.inr p, Or.inr rfl, rfl⟩
        rw [hEq]
        refine ⟨ψ (Sum.inr p), 1, by have := NeZero.pos t; omega, ?_⟩
        ext c; simp [Finset.range_one]
  · intro hloc
    -- Extend each local coloring arbitrarily outside its component.
    have hsingle : ∀ v₀ : V, ∃ φ : E → ZMod t,
        (∀ v ∈ G.bridgeDelComp v₀,
          (∀ e₁ e₂ : E, e₁ ≠ e₂ → G.IsIncident e₁ v → G.IsIncident e₂ v → φ e₁ ≠ φ e₂) ∧
          IsCyclicInterval (G.palette φ v)) := by
      intro v₀
      obtain ⟨ψ, hψ_prop, hψ_int⟩ := hloc v₀
      let φ : E → ZMod t := fun e =>
        if hnb : e ∈ G.nonBridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ ∧ G.end2 e ∈ G.bridgeDelComp v₀ then
          ψ (Sum.inl ⟨e, hnb⟩)
        else if hb1 : e ∈ G.bridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ then
          ψ (Sum.inr ⟨(e, true), hb1.1, by simpa using hb1.2⟩)
        else if hb2 : e ∈ G.bridges ∧ G.end2 e ∈ G.bridgeDelComp v₀ then
          ψ (Sum.inr ⟨(e, false), hb2.1, by simpa using hb2.2⟩)
        else 0
      -- Map every edge incident with v ∈ bridgeDelComp v₀ to its corresponding StubEdge v₀!
      have hlift : ∀ (v : V) (hv : v ∈ G.bridgeDelComp v₀) (e : E), G.IsIncident e v →
          ∃ e' : G.StubEdge v₀,
            (G.stubAugmented v₀).IsIncident e' (Sum.inl ⟨v, hv⟩) ∧
            φ e = ψ e' ∧
            (match e' with | Sum.inl a => a.1 | Sum.inr p => p.1.1) = e := by
        intro v hv e hinc
        by_cases hbr : e ∈ G.bridges
        · have hnotnb : ¬ (e ∈ G.nonBridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ ∧ G.end2 e ∈ G.bridgeDelComp v₀) :=
            fun h => (Finset.mem_sdiff.mp h.1).2 hbr
          have hbrP : G.IsBridge e := (Finset.mem_filter.mp hbr).2
          rcases hinc with h1 | h2
          · have h1in : G.end1 e ∈ G.bridgeDelComp v₀ := h1.symm ▸ hv
            refine ⟨Sum.inr ⟨(e, true), hbr, by simpa using h1in⟩, Or.inl (by simp [Multigraph.stubAugmented, h1]), ?_, rfl⟩
            simp only [φ, dif_neg hnotnb, dif_pos (And.intro hbr h1in)]
          · have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := h2.symm ▸ hv
            have h1out : G.end1 e ∉ G.bridgeDelComp v₀ := fun h1in =>
              bridge_endpoints_diff_comp G hbrP
                ((bridgeDelComp_eq_of_mem G h1in).trans (bridgeDelComp_eq_of_mem G h2in).symm)
            refine ⟨Sum.inr ⟨(e, false), hbr, by simpa using h2in⟩, Or.inl (by simp [Multigraph.stubAugmented, h2]), ?_, rfl⟩
            simp only [φ, dif_neg hnotnb, dif_neg (fun h : e ∈ G.bridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ => h1out h.2),
              dif_pos (And.intro hbr h2in)]
        · have henb : e ∈ G.nonBridges := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbr⟩
          have hsame := nonBridge_endpoints_same_comp G henb
          have h1in : G.end1 e ∈ G.bridgeDelComp v₀ := by
            rcases hinc with h1 | h2
            · exact h1.symm ▸ hv
            · have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := h2.symm ▸ hv
              rw [← bridgeDelComp_eq_of_mem G h2in, ← hsame]; exact bridgeDelComp_self G _
          have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := by
            rcases hinc with h1 | h2
            · have h1in' : G.end1 e ∈ G.bridgeDelComp v₀ := h1.symm ▸ hv
              rw [← bridgeDelComp_eq_of_mem G h1in', hsame]; exact bridgeDelComp_self G _
            · exact h2.symm ▸ hv
          refine ⟨Sum.inl ⟨e, henb, h1in, h2in⟩, ?_, ?_, rfl⟩
          · rcases hinc with h1 | h2
            · exact Or.inl (by simp [Multigraph.stubAugmented, h1])
            · exact Or.inr (by simp [Multigraph.stubAugmented, h2])
          · simp only [φ, dif_pos (And.intro henb (And.intro h1in h2in))]
      refine ⟨φ, fun v hv => ⟨?_, ?_⟩⟩
      · intro e₁ e₂ hne h1 h2
        obtain ⟨e₁', hi₁, hc₁, hr₁⟩ := hlift v hv e₁ h1
        obtain ⟨e₂', hi₂, hc₂, hr₂⟩ := hlift v hv e₂ h2
        have hne' : e₁' ≠ e₂' := fun h => hne (by rw [← hr₁, ← hr₂, h])
        rw [hc₁, hc₂]
        exact hψ_prop e₁' e₂' hne' ⟨Sum.inl ⟨v, hv⟩, hi₁, hi₂⟩
      · have hEq : G.palette φ v = (G.stubAugmented v₀).palette ψ (Sum.inl ⟨v, hv⟩) := by
          ext c; simp only [Multigraph.palette, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨e', hi', hc', _⟩ := hlift v hv e he
            exact ⟨e', hi', hc'.symm⟩
          · rintro ⟨e', hi', rfl⟩
            rcases e' with ⟨e, henb, h1in, h2in⟩ | ⟨⟨e, b⟩, hebr, hin⟩
            · have hinc : G.IsIncident e v := by
                rcases hi' with h1 | h2
                · exact Or.inl (congrArg Subtype.val (Sum.inl.inj h1))
                · exact Or.inr (congrArg Subtype.val (Sum.inl.inj h2))
              refine ⟨e, hinc, ?_⟩
              simp only [φ, dif_pos (And.intro henb (And.intro h1in h2in))]
            · have hnotnb : ¬ (e ∈ G.nonBridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ ∧ G.end2 e ∈ G.bridgeDelComp v₀) :=
                fun h => (Finset.mem_sdiff.mp h.1).2 hebr
              have hbrP : G.IsBridge e := (Finset.mem_filter.mp hebr).2
              cases b
              · simp only [Multigraph.IsIncident, Multigraph.stubAugmented, Bool.false_eq_true,
                  ↓reduceIte, Sum.inl.injEq, Subtype.ext_iff, reduceCtorEq, or_false] at hi'
                have h2in : G.end2 e ∈ G.bridgeDelComp v₀ := hi'.symm ▸ hv
                have h1out : G.end1 e ∉ G.bridgeDelComp v₀ := fun h1in =>
                  bridge_endpoints_diff_comp G hbrP
                    ((bridgeDelComp_eq_of_mem G h1in).trans (bridgeDelComp_eq_of_mem G h2in).symm)
                refine ⟨e, Or.inr hi', ?_⟩
                simp only [φ, dif_neg hnotnb, dif_neg (fun h : e ∈ G.bridges ∧ G.end1 e ∈ G.bridgeDelComp v₀ => h1out h.2),
                  dif_pos (And.intro hebr h2in)]
              · simp only [Multigraph.IsIncident, Multigraph.stubAugmented, ↓reduceIte,
                  Sum.inl.injEq, Subtype.ext_iff, reduceCtorEq, or_false] at hi'
                have h1in : G.end1 e ∈ G.bridgeDelComp v₀ := hi'.symm ▸ hv
                refine ⟨e, Or.inl hi', ?_⟩
                simp only [φ, dif_neg hnotnb, dif_pos (And.intro hebr h1in)]
        rw [hEq]; exact hψ_int (Sum.inl ⟨v, hv⟩)
    choose localColor hlocal using hsingle
    -- Use a single representative (and hence a single coloring) on each component.
    let rep : Finset V → V := fun K =>
      if h : K.Nonempty then h.choose else Classical.choice (inferInstance : Nonempty V)
    let col : V → E → ZMod t := fun v => localColor (rep (G.bridgeDelComp v))
    have hgood (v : V) :
        (∀ e f, e ≠ f → G.IsIncident e v → G.IsIncident f v → col v e ≠ col v f) ∧
        IsCyclicInterval (G.palette (col v) v) := by
      apply hlocal
      have hn : (G.bridgeDelComp v).Nonempty := ⟨v, bridgeDelComp_self G v⟩
      have hm : rep (G.bridgeDelComp v) ∈ G.bridgeDelComp v := by
        simp only [rep, dif_pos hn]
        exact hn.choose_spec
      rw [bridgeDelComp_eq_of_mem G hm]
      exact bridgeDelComp_self G v
    -- A shift on one side of a bridge changes agreement only at that bridge.
    have align (B : Finset E) (hB : B ⊆ G.bridges) :
        ∃ δ : V → ZMod t, ∀ f, f ∈ G.nonBridges ∨ f ∈ B →
          col (G.end1 f) f + δ (G.end1 f) = col (G.end2 f) f + δ (G.end2 f) := by
      induction B using Finset.induction_on with
      | empty =>
        refine ⟨fun _ => 0, fun f hf => ?_⟩
        have hn : f ∈ G.nonBridges := hf.resolve_right (Finset.notMem_empty f)
        simp only [col, nonBridge_endpoints_same_comp G hn]
      | @insert e B he ih =>
        have hb : G.IsBridge e := (Finset.mem_filter.mp (hB (Finset.mem_insert_self e B))).2
        obtain ⟨δ, hδ⟩ := ih (fun f hf => hB (Finset.mem_insert_of_mem hf))
        let side := G.ReachableIn (Finset.univ.erase e) (G.end1 e)
        let d := (col (G.end2 e) e + δ (G.end2 e)) - (col (G.end1 e) e + δ (G.end1 e))
        refine ⟨fun v => δ v + if side v then d else 0, fun f hf => ?_⟩
        by_cases hfe : f = e
        · subst f
          have h1 : side (G.end1 e) := Relation.ReflTransGen.refl
          have h2 : ¬ side (G.end2 e) := hb
          simp only [if_pos h1, if_neg h2]
          unfold d
          ring
        · have hr := reachableIn_of_edge G
            (Finset.mem_erase.mpr ⟨hfe, Finset.mem_univ f⟩)
          have hs : side (G.end1 f) ↔ side (G.end2 f) :=
            ⟨fun h => h.trans hr.1, fun h => h.trans hr.2⟩
          have hprev := hδ f (hf.imp_right (fun h => (Finset.mem_insert.mp h).resolve_left hfe))
          rw [← add_assoc, ← add_assoc, hprev, propext hs]
    obtain ⟨δ, hδ⟩ := align G.bridges subset_rfl
    let φ := fun e => col (G.end1 e) e + δ (G.end1 e)
    have agree (v : V) (e : E) (h : G.IsIncident e v) : φ e = col v e + δ v := by
      rcases h with rfl | rfl
      · rfl
      · apply hδ
        by_cases he : e ∈ G.bridges
        · exact Or.inr he
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩)
    refine ⟨φ, ?_, ?_⟩
    · rintro e f hne ⟨v, he, hf⟩ heq
      rw [agree v e he, agree v f hf] at heq
      exact (hgood v).1 e f hne he hf (add_right_cancel heq)
    · intro v
      have hp : G.palette φ v = (G.palette (col v) v).image (· + δ v) := by
        ext c
        simp only [Multigraph.palette, Finset.image_image, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, (agree v e he).symm.trans h⟩,
          fun ⟨e, he, h⟩ => ⟨e, he, (agree v e he).trans h⟩⟩
      rw [hp]
      exact isCyclicInterval_add (hgood v).2 _

end PaletteIndexBiregular
