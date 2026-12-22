/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.LayerPotential

/-! # Stopping conditions and bounds on the number of improving exchanges -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- A sequence of single moves, each strictly decreasing a natural potential. -/
inductive ExchangeRun {α : Type*} (step : α → α → Prop) (φ : α → ℕ) :
    α → α → ℕ → Prop where
  | done (a) : ExchangeRun step φ a a 0
  | next {a b c n} : step a b → φ b < φ a → ExchangeRun step φ b c n →
      ExchangeRun step φ a c (n + 1)

theorem ExchangeRun.bound {α : Type*} {step : α → α → Prop} {φ : α → ℕ}
    {a b : α} {n : ℕ} (run : ExchangeRun step φ a b n) : n + φ b ≤ φ a := by
  induction run with
  | done => simp
  | next _ _ _ ih => omega

/-- From any valid start, single improving moves reach a local minimum. -/
theorem terminal_exchange {α : Type*} (valid : α → Prop) (step : α → α → Prop)
    (φ : α → ℕ) (pres : ∀ a b, step a b → valid b) (a : α) (ha : valid a) :
    ∃ b n, ExchangeRun step φ a b n ∧ valid b ∧ ∀ c, step b c → φ b ≤ φ c := by
  by_cases h : ∃ b, step a b ∧ φ b < φ a
  · obtain ⟨b, hab, hlt⟩ := h
    obtain ⟨c, n, hrun, hc, hstop⟩ := terminal_exchange valid step φ pres b (pres a b hab)
    exact ⟨c, n + 1, .next hab hlt hrun, hc, hstop⟩
  · exact ⟨a, 0, .done a, ha, fun b hab => le_of_not_gt (fun hlt => h ⟨b, hab, hlt⟩)⟩
termination_by φ a

/-- A single exchange in the reduced graph. Threshold zero allows all
uncovered starts and threshold four gives the restricted rule of Claim 1.2.
Paths may have any length and cannot repeat an edge. -/
def Exchange35 (G : BipMultigraph X Y E) (threshold : ℕ) (M N : Finset E) : Prop :=
  G.IsAdmissibleMatching35 N ∧
  ∃ u z : X,
  let U := Finset.univ.filter (fun x => ¬ G.CoversLeft M x)
  let Y' := Finset.univ.filter (fun y => ¬ G.IsFixedHigh y)
  let X' := Finset.univ.filter (fun x => ¬ ∃ y : Y, G.mult x y = 3)
  let E' := {e : E // G.left e ∈ X' ∧ G.right e ∈ Y'}
  let G' : BipMultigraph {x : X // x ∈ X'} {y : Y // y ∈ Y'} E' :=
    ⟨fun e => ⟨G.left e.1, e.2.1⟩, fun e => ⟨G.right e.1, e.2.2⟩⟩
  let M' : Finset E' := Finset.univ.filter (fun e : E' => e.1 ∈ M)
  ∃ (hu : u ∈ X') (hz : z ∈ X') (es : List E'),
    u ∈ U ∧ G.CoversLeft M z ∧
    threshold ≤ ∑ y ∈ Y', (G.potentialAt35 y (∑ x ∈ U, G.mult x y) -
      G.potentialAt35 y ((∑ x ∈ U, G.mult x y) - G.mult u y)) ∧
    ResPath G' M' (.inl ⟨u,hu⟩) (.inl ⟨z,hz⟩) es ∧
    es.Nodup ∧
    N = symmDiff M ((@List.toFinset E' (fun a b => Classical.propDecidable (a = b)) es).image Subtype.val)

/-- Full local stopping in Claim 1.2. This includes all alternating
exchanges (threshold zero) and the gain-restricted stopping rule. -/
theorem claim_1_2_of_no_exchange (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M : Finset E} (hMadm : G.IsAdmissibleMatching35 M)
    {threshold : ℕ} (ht : threshold ≤ 4)
    (hstop : ∀ N, Exchange35 G threshold M N → G.potential35 M ≤ G.potential35 N) :
    ∀ T : Finset X, (∀ x ∈ T, ¬ G.CoversLeft M x) →
      2 * T.card ≤ ∑ y : Y, min 2 (∑ x ∈ T, G.mult x y) := by
  obtain ⟨pick, hs⟩ := exists_samples35 G M
  apply claim_1_2_of_no_gain_exchange G hG hMadm hs
  intro u z hp hN
  apply hstop
  obtain ⟨hu, hz, es, hU, hcov, hg, hpath, hmin, heq⟩ := hp
  exact ⟨hN, u, z, hu, hz, es, hU, hcov, ht.trans hg, hpath,
    resPath_nodup_of_min _ _ hpath hmin, heq⟩

/-- Any admissible start reaches a local minimum giving the required
MF-subgraph. Count improving moves, without estimating search time. -/
theorem local_mf35 (G : BipMultigraph X Y E) (hG : G.IsBiregular 3 5)
    {M : Finset E} (hM : G.IsAdmissibleMatching35 M)
    {t : ℕ} (ht : t ≤ 4) :
    ∃ N B n, ExchangeRun (Exchange35 G t) G.potential35 M N n ∧
      n ≤ 4 * (Finset.univ.filter (fun y => ¬ G.IsFixedHigh y)).card ∧
      (∀ P, Exchange35 G t N P → G.potential35 N ≤ G.potential35 P) ∧
      G.IsMFSubgraph N B := by
  obtain ⟨N, n, hr, hN, hs⟩ := terminal_exchange G.IsAdmissibleMatching35
    (Exchange35 G t) G.potential35 (fun _ _ h => h.1) M hM
  obtain ⟨B, hB⟩ := mf_of_cut35 G hG hN (claim_1_2_of_no_exchange G hG hN ht hs)
  refine ⟨N, B, n, hr, ?_, hs, hB⟩
  apply le_trans (Nat.le_add_right n _ |>.trans hr.bound)
  unfold BipMultigraph.potential35
  exact (Finset.sum_le_sum (fun y _ => potentialAt35_le_four G y (G.unmatchedDeg M y))).trans
    (by simp [mul_comm])

/-- A single alternating exchange preserving a Y-saturating matching. -/
def LayerExchange (G : BipMultigraph X Y E) (M N : Finset E) : Prop :=
  (G.IsMatching N ∧ G.SaturatesY N) ∧
  ∃ (u z : X) (es : List E), ¬ G.CoversLeft M u ∧ G.CoversLeft M z ∧
    ResPath G M (.inl u) (.inl z) es ∧ es.Nodup ∧ N = symmDiff M es.toFinset

/-- The local alternative in Claim 3.1, starting at any Y-saturating matching. -/
theorem local_layer_matching (r : ℕ) (hr : r = 3 ∨ r = 4)
    (G : BipMultigraph X Y E) (hsimp : G.IsSimple) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1))
    {M : Finset E} (hM : G.IsMatching M) (hsat : G.SaturatesY M) :
    let φ := fun P => ∑ y : Y, pot3 r (G.unmatchedDeg P y)
    ∃ N n, ExchangeRun (LayerExchange G) φ M N n ∧ n ≤ pot3 r (2 * r) * Fintype.card Y ∧
      G.IsMatching N ∧ G.SaturatesY N ∧ (∀ P, LayerExchange G N P → φ N ≤ φ P) ∧
      ∀ T : Finset X, T ⊆ Finset.univ.filter (fun x => ¬ G.CoversLeft N x) →
        ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) ≤ (r - 1) * T.card := by
  intro φ
  obtain ⟨N, n, run, ⟨hm, hy⟩, hs⟩ := terminal_exchange
    (fun P => G.IsMatching P ∧ G.SaturatesY P) (LayerExchange G) φ
    (fun _ _ h => h.1) M ⟨hM, hsat⟩
  refine ⟨N, n, run, ?_, hm, hy, hs, claim_3_1_of_no_exchange r hr G hsimp hG hm hy ?_⟩
  · have hbound (d : ℕ) : pot3 r d ≤ pot3 r (2 * r) := by
      rcases hr with rfl | rfl <;>
        (match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
        | _ + 8 => exact le_rfl)
    apply le_trans (Nat.le_add_right n _ |>.trans run.bound)
    unfold φ
    exact (Finset.sum_le_sum (fun y _ => hbound (G.unmatchedDeg M y))).trans (by simp [mul_comm])
  · intro u z es hu hz hp hn hm' hy'
    exact hs _ ⟨⟨hm', hy'⟩, u, z, es, hu, hz, hp, hn, rfl⟩

end PaletteIndexBiregular
