/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

/-! # Challenge: Cyclic Interval 5-Colorings and Exact Palette-Index Dichotomy for (3,5)-Biregular Multigraphs -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-! ## Core Multigraph and Bipartite Multigraph Definitions -/

/-- A finite loopless undirected multigraph on vertex type `V` with edge index type `E`. -/
structure Multigraph (V E : Type*) where
  end1 : E → V
  end2 : E → V
  loopless : ∀ e, end1 e ≠ end2 e

/-- Edge `e` is incident with vertex `v` in multigraph `G`. -/
def Multigraph.IsIncident {V E : Type*} (G : Multigraph V E) (e : E) (v : V) : Prop :=
  G.end1 e = v ∨ G.end2 e = v

/-- Degree of vertex `v` in the spanning edge subset `F ⊆ E` of `G` (counting parallel edges). -/
noncomputable def Multigraph.subDeg {V E : Type*} (G : Multigraph V E)
    (F : Finset E) (v : V) : ℕ :=
  (F.filter (fun e => G.IsIncident e v)).card

/-- Degree `d_G(v)` of vertex `v` in `G`. -/
noncomputable def Multigraph.deg {V E : Type*} [Fintype E] (G : Multigraph V E) (v : V) : ℕ :=
  G.subDeg Finset.univ v

/-- Maximum degree `Δ(G)` of a finite multigraph `G`. -/
noncomputable def Multigraph.maxDeg {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) : ℕ :=
  Finset.univ.sup G.deg

/-- Proper edge coloring `φ : E → C`: distinct incident edges receive distinct colors. -/
def Multigraph.IsProperColoring {V E C : Type*} (G : Multigraph V E) (φ : E → C) : Prop :=
  ∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v : V, G.IsIncident e₁ v ∧ G.IsIncident e₂ v) → φ e₁ ≠ φ e₂

/-- Palette `S_G(v, φ)` of vertex `v`: the finite set of colors appearing on edges incident with `v`. -/
noncomputable def Multigraph.palette {V E C : Type*} [Fintype E]
    (G : Multigraph V E) (φ : E → C) (v : V) : Finset C :=
  (Finset.univ.filter (fun e => G.IsIncident e v)).image φ

/-- The set of all distinct vertex palettes produced by `φ` on `G`. -/
noncomputable def Multigraph.palettes {V E C : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (φ : E → C) : Finset (Finset C) :=
  Finset.univ.image (G.palette φ)

/-- A subset `S ⊆ ℤ/tℤ` is a cyclic interval if it consists of `len ≤ t` consecutive residues
modulo `t` (including `∅` and the full set `ℤ/tℤ`). -/
def IsCyclicInterval {t : ℕ} [NeZero t] (S : Finset (ZMod t)) : Prop :=
  ∃ (a : ZMod t) (len : ℕ), len ≤ t ∧
    S = (Finset.range len).image (fun i : ℕ => a + (i : ZMod t))

/-- A cyclic interval `t`-coloring of `G`: a proper coloring `φ : E → ℤ/tℤ` whose vertex palettes
are all cyclic intervals in `ℤ/tℤ`. -/
def Multigraph.IsCyclicIntervalColoring {V E : Type*} [Fintype E] {t : ℕ} [NeZero t]
    (G : Multigraph V E) (φ : E → ZMod t) : Prop :=
  G.IsProperColoring φ ∧ ∀ v : V, IsCyclicInterval (G.palette φ v)

/-- Adjacency between vertices `u` and `v` using an edge of `F`. -/
def Multigraph.AdjIn {V E : Type*} (G : Multigraph V E) (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, (G.end1 e = u ∧ G.end2 e = v) ∨ (G.end1 e = v ∧ G.end2 e = u)

/-- Reachability between `u` and `v` in the spanning subgraph `(V, F)`. -/
def Multigraph.ReachableIn {V E : Type*} (G : Multigraph V E) (F : Finset E) :
    V → V → Prop :=
  Relation.ReflTransGen (G.AdjIn F)

/-- A multigraph `G` is connected if its vertex set is nonempty and all pairs are reachable. -/
def Multigraph.IsConnected {V E : Type*} [Fintype E] (G : Multigraph V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, G.ReachableIn Finset.univ u v

/-- An edge `e` is a bridge (cut-edge) of `G` if deleting `e` disconnects its two endpoints. -/
def Multigraph.IsBridge {V E : Type*} [Fintype E] (G : Multigraph V E) (e : E) : Prop :=
  ¬ G.ReachableIn (Finset.univ.erase e) (G.end1 e) (G.end2 e)

/-- The set `B(G)` of all bridges of `G`. -/
noncomputable def Multigraph.bridges {V E : Type*} [Fintype E]
    (G : Multigraph V E) : Finset E :=
  Finset.univ.filter G.IsBridge

/-- The set `E(G) \ B(G)` of non-bridge edges of `G`. -/
noncomputable def Multigraph.nonBridges {V E : Type*} [Fintype E]
    (G : Multigraph V E) : Finset E :=
  Finset.univ \ G.bridges

/-- Connected component of `v₀` in the bridge-deleted multigraph `G - B(G)`. -/
noncomputable def Multigraph.bridgeDelComp {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (v₀ : V) : Finset V :=
  Finset.univ.filter (fun u => G.ReachableIn G.nonBridges v₀ u)

/-- An explicit cycle of length `len ≥ 2` (allowing parallel-edge `2`-cycles) inside edge subset `F`. -/
structure Multigraph.CycleIn {V E : Type*} (G : Multigraph V E) (F : Finset E) where
  len : ℕ
  two_le : 2 ≤ len
  verts : Fin len → V
  edges : Fin len → E
  verts_inj : Function.Injective verts
  edges_inj : Function.Injective edges
  edges_mem : ∀ i, edges i ∈ F
  inc : ∀ i : Fin len,
    let j : Fin len := ⟨(i.1 + 1) % len, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two two_le)⟩
    (G.end1 (edges i) = verts i ∧ G.end2 (edges i) = verts j) ∨
    (G.end1 (edges i) = verts j ∧ G.end2 (edges i) = verts i)

/-- The finite set of vertices visited by cycle `C`. -/
noncomputable def Multigraph.CycleIn.vertSet {V E : Type*} {G : Multigraph V E} {F : Finset E}
    (C : G.CycleIn F) : Finset V :=
  Finset.univ.image C.verts

/-- Existence of pairwise vertex-disjoint cycles in `(V, F)` (allowing `2`-cycles) covering `S`. -/
def Multigraph.HasDisjointCyclesCovering {V E : Type*} (G : Multigraph V E)
    (F : Finset E) (S : Finset V) : Prop :=
  ∃ (k : ℕ) (cs : Fin k → G.CycleIn F),
    (∀ i j, i ≠ j → Disjoint (cs i).vertSet (cs j).vertSet) ∧
    ∀ v ∈ S, ∃ i, v ∈ (cs i).vertSet

/-- Vertex type of the stub-augmented multigraph `Ĥ` of the `G - B(G)` component containing `v₀`:
original vertices in the component plus one fresh pendant vertex per incident bridge end. -/
abbrev Multigraph.StubVert {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (v₀ : V) : Type _ :=
  { v : V // v ∈ G.bridgeDelComp v₀ } ⊕
  { p : E × Bool // p.1 ∈ G.bridges ∧
    (if p.2 then G.end1 p.1 else G.end2 p.1) ∈ G.bridgeDelComp v₀ }

/-- Edge type of the stub-augmented multigraph `Ĥ` of the `G - B(G)` component containing `v₀`:
internal non-bridge edges plus one pendant stub edge per incident bridge end. -/
abbrev Multigraph.StubEdge {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (v₀ : V) : Type _ :=
  { e : E // e ∈ G.nonBridges ∧
    G.end1 e ∈ G.bridgeDelComp v₀ ∧ G.end2 e ∈ G.bridgeDelComp v₀ } ⊕
  { p : E × Bool // p.1 ∈ G.bridges ∧
    (if p.2 then G.end1 p.1 else G.end2 p.1) ∈ G.bridgeDelComp v₀ }

/-- The stub-augmented multigraph `Ĥ` attached to the `G - B(G)` component of `v₀`. -/
noncomputable def Multigraph.stubAugmented {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (v₀ : V) : Multigraph (G.StubVert v₀) (G.StubEdge v₀) where
  end1
    | Sum.inl e => Sum.inl ⟨G.end1 e.1, e.2.2.1⟩
    | Sum.inr p => Sum.inl ⟨if p.1.2 then G.end1 p.1.1 else G.end2 p.1.1, p.2.2⟩
  end2
    | Sum.inl e => Sum.inl ⟨G.end2 e.1, e.2.2.2⟩
    | Sum.inr p => Sum.inr p
  loopless
    | Sum.inl e => fun h => G.loopless e.1 (congrArg Subtype.val (Sum.inl.inj h))
    | Sum.inr _ => Sum.inl_ne_inr

/-! ## Bipartite Multigraphs, Palette Index, and Structural Predicates -/

/-- A finite loopless bipartite multigraph with bipartition `(X, Y)` and edge index `E`. -/
structure BipMultigraph (X Y E : Type*) where
  left : E → X
  right : E → Y

/-- Underlying loopless undirected multigraph on vertex sum `X ⊕ Y`. -/
def BipMultigraph.toMultigraph {X Y E : Type*} (G : BipMultigraph X Y E) :
    Multigraph (X ⊕ Y) E where
  end1 e := Sum.inl (G.left e)
  end2 e := Sum.inr (G.right e)
  loopless _ := Sum.inl_ne_inr

/-- Degree of `x ∈ X` inside edge subset `F ⊆ E`. -/
noncomputable def BipMultigraph.subDegL {X Y E : Type*} (G : BipMultigraph X Y E)
    (F : Finset E) (x : X) : ℕ :=
  (F.filter (fun e => G.left e = x)).card

/-- Degree of `y ∈ Y` inside edge subset `F ⊆ E`. -/
noncomputable def BipMultigraph.subDegR {X Y E : Type*} (G : BipMultigraph X Y E)
    (F : Finset E) (y : Y) : ℕ :=
  (F.filter (fun e => G.right e = y)).card

/-- Degree `d_G(x)` of `x ∈ X`. -/
noncomputable def BipMultigraph.degL {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (x : X) : ℕ :=
  G.subDegL Finset.univ x

/-- Degree `d_G(y)` of `y ∈ Y`. -/
noncomputable def BipMultigraph.degR {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (y : Y) : ℕ :=
  G.subDegR Finset.univ y

/-- Edge multiplicity `μ_G(x, y)` between `x ∈ X` and `y ∈ Y`. -/
noncomputable def BipMultigraph.mult {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (x : X) (y : Y) : ℕ :=
  (Finset.univ.filter (fun e => G.left e = x ∧ G.right e = y)).card

/-- A bipartite multigraph is simple if every pair `(x, y)` has multiplicity at most `1`. -/
def BipMultigraph.IsSimple {X Y E : Type*} [Fintype E] (G : BipMultigraph X Y E) : Prop :=
  ∀ x y, G.mult x y ≤ 1

/-- Nonempty `(a, b)`-biregularity: `X ≠ ∅`, `Y ≠ ∅`, `d_G(x) = a` on `X`, `d_G(y) = b` on `Y`. -/
def BipMultigraph.IsBiregular {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (a b : ℕ) : Prop :=
  Nonempty X ∧ Nonempty Y ∧ (∀ x : X, G.degL x = a) ∧ (∀ y : Y, G.degR y = b)

/-- Proper edge coloring of a bipartite multigraph. -/
def BipMultigraph.IsProperColoring {X Y E C : Type*}
    (G : BipMultigraph X Y E) (φ : E → C) : Prop :=
  G.toMultigraph.IsProperColoring φ

/-- Palette of `x ∈ X` under `φ`. -/
noncomputable def BipMultigraph.paletteL {X Y E C : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (φ : E → C) (x : X) : Finset C :=
  (Finset.univ.filter (fun e => G.left e = x)).image φ

/-- Palette of `y ∈ Y` under `φ`. -/
noncomputable def BipMultigraph.paletteR {X Y E C : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (φ : E → C) (y : Y) : Finset C :=
  (Finset.univ.filter (fun e => G.right e = y)).image φ

/-- Set of all distinct vertex palettes of `G` under `φ`. -/
noncomputable def BipMultigraph.palettes {X Y E C : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (φ : E → C) : Finset (Finset C) :=
  G.toMultigraph.palettes φ

/-- Unrestricted palette index `š(G)`: minimum number of distinct vertex palettes over all proper
edge colorings `φ : E → Fin n` with any finite color budget `n`. -/
noncomputable def BipMultigraph.paletteIndex {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) : ℕ :=
  sInf { p : ℕ | ∃ (n : ℕ) (φ : E → Fin n), G.IsProperColoring φ ∧ (G.palettes φ).card = p }

/-- Cyclic interval `t`-coloring of a bipartite multigraph. -/
def BipMultigraph.IsCyclicIntervalColoring {X Y E : Type*} [Fintype E] {t : ℕ} [NeZero t]
    (G : BipMultigraph X Y E) (φ : E → ZMod t) : Prop :=
  G.toMultigraph.IsCyclicIntervalColoring φ

/-- `M ⊆ E` is a matching edge set (pairwise vertex-disjoint edges). -/
def BipMultigraph.IsMatching {X Y E : Type*} (G : BipMultigraph X Y E) (M : Finset E) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → G.left e₁ ≠ G.left e₂ ∧ G.right e₁ ≠ G.right e₂

/-- Vertex `x ∈ X` is covered by matching `M`. -/
def BipMultigraph.CoversLeft {X Y E : Type*} (G : BipMultigraph X Y E)
    (M : Finset E) (x : X) : Prop :=
  ∃ e ∈ M, G.left e = x

/-- Matching `M` saturates `Y`. -/
def BipMultigraph.SaturatesY {X Y E : Type*} (G : BipMultigraph X Y E) (M : Finset E) : Prop :=
  ∀ y : Y, ∃ e ∈ M, G.right e = y

/-- An MF-subgraph `(M, B)` of a `(3, 5)`-biregular multigraph `G`. -/
def BipMultigraph.IsMFSubgraph {X Y E : Type*} (G : BipMultigraph X Y E)
    (M B : Finset E) : Prop :=
  G.IsMatching M ∧ G.SaturatesY M ∧ Disjoint M B ∧
  (∀ y : Y, G.subDegR B y = 2) ∧
  (∀ x : X, ¬ G.CoversLeft M x → G.subDegL B x = 2) ∧
  (∀ x : X, G.CoversLeft M x → G.subDegL B x ≤ 1)

/-- Existence of a spanning even subgraph `F` with `d_F(y) = 2` on `Y` and `d_F(x) ∈ {0, 2}` on `X`. -/
def BipMultigraph.HasSpanningEvenCover {X Y E : Type*} (G : BipMultigraph X Y E) : Prop :=
  ∃ F : Finset E, (∀ y : Y, G.subDegR F y = 2) ∧
    (∀ x : X, G.subDegL F x = 0 ∨ G.subDegL F x = 2)

/-- Existence of pairwise vertex-disjoint cycles (allowing `2`-cycles) covering all of `Y`. -/
def BipMultigraph.HasDisjointCycleCoverOfY {X Y E : Type*} [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) : Prop :=
  G.toMultigraph.HasDisjointCyclesCovering Finset.univ (Finset.univ.image Sum.inr)

/-- Existence of a spanning `k`-regular subgraph `(F, L)` in the looped multigraph `G⁺`
obtained by adding one loop (contributing `2` to degree) at each `x ∈ X`. -/
def BipMultigraph.HasSpanningRegularPlus {X Y E : Type*}
    (G : BipMultigraph X Y E) (k : ℕ) : Prop :=
  ∃ (F : Finset E) (L : Finset X),
    (∀ y : Y, G.subDegR F y = k) ∧
    (∀ x : X, G.subDegL F x + (if x ∈ L then 2 else 0) = k)

/-- Cut edge count `e_G(S, T)` between subsets `S, T ⊆ X ⊕ Y` (counting multiplicity). -/
noncomputable def BipMultigraph.cutEdges {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (S T : Finset (X ⊕ Y)) : ℕ :=
  (Finset.univ.filter (fun e =>
    (Sum.inl (G.left e) ∈ S ∧ Sum.inr (G.right e) ∈ T) ∨
    (Sum.inl (G.left e) ∈ T ∧ Sum.inr (G.right e) ∈ S))).card

/-- Connected components of `G - (S ∪ T)` as vertex subsets of `(X ⊕ Y) \ (S ∪ T)`. -/
noncomputable def BipMultigraph.remComponents {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (S T : Finset (X ⊕ Y)) : Finset (Finset (X ⊕ Y)) :=
  let R := Finset.univ \ (S ∪ T)
  let F_R := Finset.univ.filter (fun e => Sum.inl (G.left e) ∈ R ∧ Sum.inr (G.right e) ∈ R)
  R.image (fun v => R.filter (fun u => G.toMultigraph.ReachableIn F_R v u))

/-- Number `q_odd(S, T)` of connected components `C` of `G - (S ∪ T)` with `e_G(C, T)` odd. -/
noncomputable def BipMultigraph.qOdd {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (S T : Finset (X ⊕ Y)) : ℕ :=
  ((G.remComponents S T).filter (fun C => Odd (G.cutEdges C T))).card

/-! ## Tutte 2-Factor Gadget `T(G⁺)` and Theorem 1 Potential -/

/-- Vertex type of Tutte's `8|V|`-vertex gadget graph `T(G⁺)`: `3` internal vertices per `v ∈ X ⊕ Y`,
`2` edge ports per edge `e ∈ E`, and `2` loop ports per `x ∈ X`. -/
abbrev TutteVert (X Y E : Type*) : Type _ :=
  ((X ⊕ Y) × Fin 3) ⊕ (E × Bool) ⊕ (X × Fin 2)

/-- Underlying incidence relation of Tutte's gadget `T(G⁺)`. -/
def tutteRel {X Y E : Type*} (G : BipMultigraph X Y E) :
    TutteVert X Y E → TutteVert X Y E → Prop
  | Sum.inl (Sum.inl x, _), Sum.inr (Sum.inl (e, false)) => G.left e = x
  | Sum.inl (Sum.inl x, _), Sum.inr (Sum.inr (x', _)) => x = x'
  | Sum.inl (Sum.inr y, _), Sum.inr (Sum.inl (e, true)) => G.right e = y
  | Sum.inr (Sum.inl (e₁, false)), Sum.inr (Sum.inl (e₂, true)) => e₁ = e₂
  | Sum.inr (Sum.inr (x₁, i₁)), Sum.inr (Sum.inr (x₂, i₂)) => x₁ = x₂ ∧ i₁ ≠ i₂
  | _, _ => False

/-- Tutte's simple gadget graph `T(G⁺)` on `8|V(G)|` vertices. -/
def tutteGraph {X Y E : Type*} (G : BipMultigraph X Y E) : SimpleGraph (TutteVert X Y E) :=
  SimpleGraph.fromRel (tutteRel G)

/-- Perfect matchings of a finite simple graph `H`, represented canonically as fixed-point-free
adjacent involutions `f : V → V`. -/
noncomputable def perfectMatchings {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Finset (V → V) :=
  Finset.univ.filter (fun f : V → V => (∀ v, f (f v) = v) ∧ ∀ v, H.Adj v (f v))

/-- Canonical projection of a perfect matching of `T(G⁺)` onto real edges `F ⊆ E` and loops `L ⊆ X`. -/
noncomputable def tutteProject {X Y E : Type*} [Fintype X] [Fintype E]
    (f : TutteVert X Y E → TutteVert X Y E) :
    Finset E × Finset X :=
  (Finset.univ.filter (fun e : E =>
      f (Sum.inr (Sum.inl (e, false))) = Sum.inr (Sum.inl (e, true))),
   Finset.univ.filter (fun x : X =>
      f (Sum.inr (Sum.inr (x, 0))) = Sum.inr (Sum.inr (x, 1))))

/-- Vertex `y ∈ Y` lies in `Y_fix` if it meets some `x ∈ X` with edge multiplicity `3`. -/
def BipMultigraph.IsFixedHigh {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (y : Y) : Prop :=
  ∃ x : X, G.mult x y = 3

/-- An admissible matching edge set `M` for a `(3, 5)`-biregular multigraph fixes one triple edge
at every `y ∈ Y_fix`. -/
def BipMultigraph.IsAdmissibleMatching35 {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (M : Finset E) : Prop :=
  G.IsMatching M ∧ G.SaturatesY M ∧
    ∀ y : Y, ∀ x : X, G.mult x y = 3 → ∃ e ∈ M, G.left e = x ∧ G.right e = y

/-- Number of edges incident with `y` whose `X`-endpoint is uncovered by `M`. -/
noncomputable def BipMultigraph.unmatchedDeg {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (M : Finset E) (y : Y) : ℕ :=
  (Finset.univ.filter (fun e => G.right e = y ∧ ¬ G.CoversLeft M (G.left e))).card

/-- Profile-dependent convex potential `f_y(d)` used in Theorem 1 Step 2. -/
noncomputable def BipMultigraph.potentialAt35 {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (y : Y) (d : ℕ) : ℕ :=
  if ∃ x : X, G.mult x y = 2 then
    match d with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 4
  else
    match d with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | _ => 3

/-- Nonnegative integer potential `Φ(M) = ∑_{y ∈ Y'} f_y(d_U(y))`. -/
noncomputable def BipMultigraph.potential35 {X Y E : Type*} [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (M : Finset E) : ℕ :=
  ∑ y ∈ Finset.univ.filter (fun y => ¬ G.IsFixedHigh y),
    G.potentialAt35 y (G.unmatchedDeg M y)

/-! ## Missing-Pair Support Graphs, Multi-Layer Decompositions, and Theorem 4 Structures -/

/-- Number of vertices `x ∈ X` whose palette under `φ : E → Fin t` misses both `c₁` and `c₂`. -/
noncomputable def BipMultigraph.missingPairCount {X Y E : Type*} {t : ℕ} [Fintype X] [Fintype E]
    (G : BipMultigraph X Y E) (φ : E → Fin t) (c₁ c₂ : Fin t) : ℕ :=
  (Finset.univ.filter (fun x : X => c₁ ∉ G.paletteL φ x ∧ c₂ ∉ G.paletteL φ x)).card

/-- Edge predicate of the `h` isolated `K₂` components on `{0, ..., 2h - 1}` inside `Fin (2r + 1)`. -/
def isK2Edge {r : ℕ} (h : ℕ) (i j : Fin (2 * r + 1)) : Prop :=
  ∃ k : ℕ, k < h ∧ ((i.1 = 2 * k ∧ j.1 = 2 * k + 1) ∨ (j.1 = 2 * k ∧ i.1 = 2 * k + 1))

/-- Edge predicate of the odd cycle `C_{2r + 1 - 2h}` on `{2h, ..., 2r}` inside `Fin (2r + 1)`. -/
def isOddCycleEdge {r : ℕ} (h : ℕ) (i j : Fin (2 * r + 1)) : Prop :=
  let m := 2 * r + 1 - 2 * h
  2 * h ≤ i.1 ∧ 2 * h ≤ j.1 ∧
    (j.1 - 2 * h = (i.1 - 2 * h + 1) % m ∨ i.1 - 2 * h = (j.1 - 2 * h + 1) % m)

/-- Largest integer `h ≤ r` for which `G⁺` contains a spanning `2h`-regular subgraph. -/
noncomputable def BipMultigraph.maxEvenHalfFactor {X Y E : Type*} [Fintype X] [Fintype Y]
    [Fintype E] (G : BipMultigraph X Y E) (r : ℕ) : ℕ :=
  ((Finset.range (r + 1)).filter (fun h => G.HasSpanningRegularPlus (2 * h))).sup id

/-- Multi-layer edge/vertex decomposition characterizing cyclic interval `(2r + 1)`-colorings
in Theorem 3(1). -/
def BipMultigraph.HasMultiLayerDecomp {X Y E : Type*} (G : BipMultigraph X Y E) (r : ℕ) : Prop :=
  ∃ (M : Finset E) (H : Fin r → Finset E) (W : Fin (r + 1) → Finset X),
    G.IsMatching M ∧ G.SaturatesY M ∧
    (∀ j, Disjoint M (H j)) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (H j₁) (H j₂)) ∧
    (∀ e : E, e ∈ M ∨ ∃ j, e ∈ H j) ∧
    (∀ x : X, x ∈ W 0 ↔ ¬ G.CoversLeft M x) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (W j₁) (W j₂)) ∧
    (∀ x : X, ∃ j, x ∈ W j) ∧
    (∀ j y, G.subDegR (H j) y = 2) ∧
    (∀ (j : Fin r) (x : X),
      if j.1 + 1 < r then
        G.subDegL (H j) x =
          if x ∈ W ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∨ x ∈ W ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          then 1 else 2
      else
        G.subDegL (H j) x =
          if x ∈ W ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then 1
          else if x ∈ W ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ then 0 else 2)

/-- Subset `S ⊆ X` sends exactly `a` edges to every `y ∈ Y` (inducing an `a`-regular subgraph
with `Y` in an `(a, b)`-biregular multigraph). -/
def BipMultigraph.IsRegularSubPart {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (a : ℕ) (S : Finset X) : Prop :=
  ∀ y : Y, (Finset.univ.filter (fun e => G.left e ∈ S ∧ G.right e = y)).card = a

/-- Partition of `X` into `k` pairwise disjoint subsets each inducing an `a`-regular bipartite
multigraph with `Y`. -/
def BipMultigraph.HasRegularKPartition {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (a k : ℕ) : Prop :=
  ∃ Xpart : Fin k → Finset X,
    (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
    (∀ x : X, ∃ i, x ∈ Xpart i) ∧
    (∀ i, G.IsRegularSubPart a (Xpart i))

/-- Structure `(H1)` on residual vertex set `X' ⊆ X` for a `(2s, 3s)`-biregular residual graph. -/
def BipMultigraph.HasStructureH1 {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (s : ℕ) (X' : Finset X) : Prop :=
  ∃ (Xlast : Finset X) (Y₁ Y₂ : Finset Y),
    Xlast ⊆ X' ∧ G.IsRegularSubPart (2 * s) Xlast ∧
    Disjoint Y₁ Y₂ ∧ (∀ y : Y, y ∈ Y₁ ∨ y ∈ Y₂) ∧
    ∀ x ∈ X' \ Xlast,
      (Finset.univ.filter (fun e => G.left e = x ∧ G.right e ∈ Y₁)).card = s ∧
      (Finset.univ.filter (fun e => G.left e = x ∧ G.right e ∈ Y₂)).card = s

/-- Structure `(H2)` on residual vertex set `X' ⊆ X` for a `(2s, 3s)`-biregular residual graph
(`E_omit m` denotes the subgraph `E_{ij}` on the two parts `A_i, A_j` with `i, j ≠ m`). -/
def BipMultigraph.HasStructureH2 {X Y E : Type*} [Fintype E]
    (G : BipMultigraph X Y E) (s : ℕ) (X' : Finset X) : Prop :=
  ∃ (A : Fin 3 → Finset X) (E_omit : Fin 3 → Finset E),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ x : X, x ∈ X' ↔ ∃ i, x ∈ A i) ∧
    (∀ i j, i ≠ j → Disjoint (E_omit i) (E_omit j)) ∧
    (∀ e : E, G.left e ∈ X' ↔ ∃ m, e ∈ E_omit m) ∧
    (∀ m e, e ∈ E_omit m → G.left e ∉ A m) ∧
    (∀ m x, x ∈ X' → x ∉ A m → G.subDegL (E_omit m) x = s) ∧
    (∀ m y, G.subDegR (E_omit m) y = s)

/-- Half-integral threshold decomposition (`k - 2` full `2s`-regular parts plus `(H1)` or `(H2)`
on the residual `(2s, 3s)`-biregular subgraph). -/
def BipMultigraph.HasHalfIntegralStructure {X Y E : Type*} [Fintype X] [Fintype E]
    (G : BipMultigraph X Y E) (s k : ℕ) : Prop :=
  ∃ Xpart : Fin (k - 2) → Finset X,
    (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j)) ∧
    (∀ i, G.IsRegularSubPart (2 * s) (Xpart i)) ∧
    let X' := Finset.univ \ (Finset.univ.biUnion Xpart)
    G.HasStructureH1 s X' ∨ G.HasStructureH2 s X'

/-- The complete bipartite simple graph `K_{m, n}` with `|X| = m`, `|Y| = n`. -/
def completeBipartite (m n : ℕ) : BipMultigraph (Fin m) (Fin n) (Fin m × Fin n) where
  left e := e.1
  right e := e.2

/-! ## Compared Theorems (`C1`–`C9`, all core) -/

/-- **C1 (Theorem 1 — Unconditional Resolution of Conjectures 1.3 and 1.4 at `(3, 5)`):**
Every finite nonempty `(3, 5)`-biregular bipartite loopless multigraph `G = (X, Y)` admits an
MF-subgraph `(M, B)` and a cyclic interval `5`-coloring; consequently `5 ≤ š(G) ≤ 6`. -/
theorem theorem_1_cyclic_interval_5_coloring_and_mf_subgraph
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5) :
    (∃ M B : Finset E, G.IsMFSubgraph M B) ∧
    (∃ φ : E → ZMod 5, G.IsCyclicIntervalColoring φ) ∧
    5 ≤ G.paletteIndex ∧ G.paletteIndex ≤ 6 := by
  sorry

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
        G.cutEdges S T + G.qOdd S T ≤ 2 * S.card + 3 * T.card) := by
  sorry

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
      G.paletteIndex = 6 := by
  sorry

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
  sorry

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
      ((G.palettes φ).card = G.paletteIndex ↔ ¬ G.HasDisjointCycleCoverOfY)) := by
  sorry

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
          (G.stubAugmented v₀).IsCyclicIntervalColoring ψ)) := by
  sorry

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
  sorry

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
      G.paletteIndex = 6) := by
  sorry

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
  sorry

end PaletteIndexBiregular
