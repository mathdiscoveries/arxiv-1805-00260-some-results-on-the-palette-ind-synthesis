/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.Defs
public import PaletteIndexBiregular.GraphFoundations
public import PaletteIndexBiregular.Theorem1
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

/-! # A matching with the first-layer cut bound -/

@[expose] public section

namespace PaletteIndexBiregular

open Classical

set_option maxHeartbeats 1400000

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Convex potential `f_r(d)` for `r = 3` (`(0,0,0,2,5,9,13)`) and `r = 4` (`(0,0,0,4,9,15,22,30,38)`). -/
def pot3 (r d : ℕ) : ℕ :=
  if r = 3 then
    match d with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 5 | 5 => 9 | _ => 13
  else
    match d with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 9 | 5 => 15 | 6 => 22 | 7 => 30 | _ => 38

/-- First differences `Δ_k = f_r(k) - f_r(k - 1)` (with `Δ_0 = 0`, `Δ_{2r+1} = Δ_{2r}`). -/
def delta3 (r k : ℕ) : ℕ :=
  if r = 3 then
    match k with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 3 | _ => 4
  else
    match k with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | _ => 8

def constC3 (r : ℕ) : ℕ := if r = 3 then 6 else 10

lemma pot3_step_eq (r : ℕ) (hr : r = 3 ∨ r = 4) (d : ℕ) (hd : d < 2 * r) :
    pot3 r (d + 1) = pot3 r d + delta3 r (d + 1) := by
  rcases hr with rfl | rfl <;> (interval_cases d <;> decide)

lemma delta3_mono (r : ℕ) (hr : r = 3 ∨ r = 4) {a b : ℕ} (hab : a ≤ b) :
    delta3 r a ≤ delta3 r b := by
  have step (n : ℕ) : delta3 r n ≤ delta3 r (n+1) := by
    by_cases hn : n ≤ 7
    · rcases hr with rfl | rfl <;> interval_cases n <;> decide
    · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ n)
      rw [hm, Nat.add_comm 8]
      rcases hr with rfl | rfl <;> exact le_rfl
  exact monotone_nat_of_le_succ step hab

lemma pot3_ineq1 (r : ℕ) (hr : r = 3 ∨ r = 4) (d : ℕ) (hd : d ≤ 2 * r) :
    constC3 r * (d - 2) ≤ d * delta3 r d := by
  rcases hr with rfl | rfl <;> (interval_cases d <;> decide)

lemma pot3_ineq2 (r : ℕ) (hr : r = 3 ∨ r = 4) (d : ℕ) (hd : d ≤ 2 * r) :
    (2 * r + 1 - d) * delta3 r (d + 1) ≤ (r - 1) * constC3 r := by
  rcases hr with rfl | rfl <;> (interval_cases d <;> decide)

/-- Claim 3.1 for a matching with no improving single alternating path.
It suffices to test paths with no repeated edge. -/
theorem claim_3_1_of_no_exchange (r : ℕ) (hr : r = 3 ∨ r = 4)
    (G : BipMultigraph X Y E) (hsimp : G.IsSimple) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1))
    {M : Finset E} (hM_match : G.IsMatching M) (hM_sat : G.SaturatesY M)
    (hstop : ∀ (u z : X) (es : List E), ¬ G.CoversLeft M u → G.CoversLeft M z →
      ResPath G M (.inl u) (.inl z) es → es.Nodup →
      G.IsMatching (symmDiff M es.toFinset) → G.SaturatesY (symmDiff M es.toFinset) →
      (∑ y : Y, pot3 r (G.unmatchedDeg M y)) ≤
        ∑ y : Y, pot3 r (G.unmatchedDeg (symmDiff M es.toFinset) y)) :
      ∀ T : Finset X, T ⊆ Finset.univ.filter (fun x => ¬ G.CoversLeft M x) →
        ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) ≤ (r - 1) * T.card := by
  let Φ : Finset E → ℕ := fun M => ∑ y : Y, pot3 r (G.unmatchedDeg M y)
  let U : Finset X := Finset.univ.filter (fun x => ¬ G.CoversLeft M x)
  -- Helper: mult x y ∈ {0, 1} since G is simple, and unmatchedDeg M y = ∑ x ∈ U, mult x y ≤ 2r!
  have hmult_le1 : ∀ x y, G.mult x y ≤ 1 := hsimp
  have hdegM := (isMatching_iff_subDeg G M).mp ⟨hM_match,hM_sat⟩
  have hunm_sum : ∀ y : Y, G.unmatchedDeg M y = ∑ x ∈ U, G.mult x y := by
    intro y
    unfold BipMultigraph.unmatchedDeg BipMultigraph.mult
    have h1 := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun e : E => G.right e = y)) U G.left
    have hEqL : (Finset.univ.filter (fun e : E => G.right e = y)).filter (fun e => G.left e ∈ U) =
        Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft M (G.left e)) := by
      ext e; simp [U]
    rw [hEqL] at h1; rw [← h1]
    apply Finset.sum_congr rfl; intro x _
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hunm_le2r : ∀ y : Y, G.unmatchedDeg M y ≤ 2 * r := by
    intro y
    obtain ⟨e, heM, heR⟩ := hM_sat y
    have hlt : G.unmatchedDeg M y < G.degR y := by
      unfold BipMultigraph.unmatchedDeg BipMultigraph.degR BipMultigraph.subDegR
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2.1⟩, fun hEq => ?_⟩
      have hmem : e ∈ Finset.univ.filter (fun e' => G.right e' = y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩
      rw [← hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2.2 ⟨e, heM, rfl⟩
    rw [hG.2.2.2 y] at hlt; omega
  -- Step 2: Claim 3.1: ∀ T ⊆ U, ∑ y : Y, (∑ x ∈ T, mult x y - 2) ≤ (r - 1) * T.card!
  have hClaim31 : ∀ T : Finset X, T ⊆ U →
      ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) ≤ (r - 1) * T.card := by
    intro T hTU
    by_contra hgt; push Not at hgt
    let dT : Y → ℕ := fun y => ∑ x ∈ T, G.mult x y
    let g : X → ℕ := fun u => ∑ y : Y, G.mult u y * delta3 r (G.unmatchedDeg M y)
    have hdT_le : ∀ y : Y, dT y ≤ G.unmatchedDeg M y := fun y => by
      rw [hunm_sum y]; exact Finset.sum_le_sum_of_subset hTU
    have hsum_g : (r - 1) * constC3 r * T.card < ∑ u ∈ T, g u := by
      have h1 : ∑ u ∈ T, g u = ∑ y : Y, dT y * delta3 r (G.unmatchedDeg M y) := by
        simp only [g]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [← Finset.sum_mul]
      have h2 : constC3 r * ∑ y : Y, (dT y - 2) ≤ ∑ y : Y, dT y * delta3 r (G.unmatchedDeg M y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro y _
        calc constC3 r * (dT y - 2)
            ≤ dT y * delta3 r (dT y) := pot3_ineq1 r hr (dT y) (le_trans (hdT_le y) (hunm_le2r y))
          _ ≤ dT y * delta3 r (G.unmatchedDeg M y) :=
              Nat.mul_le_mul_left _ (delta3_mono r hr (hdT_le y))
      have hCpos : 0 < constC3 r := by rcases hr with rfl | rfl <;> decide
      rw [h1]
      have h3 : (r - 1) * constC3 r * T.card < constC3 r * ∑ y : Y, (dT y - 2) := by
        have := Nat.mul_lt_mul_of_pos_left hgt hCpos; linarith
      omega
    have hTne : T.Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE; subst hE; simp at hgt
    have hex_u : ∃ u ∈ T, (r - 1) * constC3 r < g u := by
      by_contra hall; push Not at hall
      have hle : ∑ u ∈ T, g u ≤ T.card * ((r - 1) * constC3 r) := by
        calc ∑ u ∈ T, g u ≤ ∑ _u ∈ T, (r - 1) * constC3 r := Finset.sum_le_sum hall
          _ = T.card * ((r - 1) * constC3 r) := by simp
      linarith
    rcases hex_u with ⟨u, huT, hgu⟩
    have huU : u ∈ U := hTU huT
    have hu_notcov : ¬ G.CoversLeft M u := (Finset.mem_filter.mp huU).2
    -- Residual alternating reachability from u in G relative to M
    let R : Finset Y := Finset.univ.filter (fun y => Relation.ReflTransGen (ResStep G M) (Sum.inl u) (Sum.inr y))
    choose eY heYM heYR using hM_sat
    let mY : Y → X := fun y => G.left (eY y)
    let Z : Finset X := R.image mY
    have hmY_inj : Function.Injective mY := fun y₁ y₂ hEq => by
      by_contra hne
      have he_ne : eY y₁ ≠ eY y₂ := fun h => hne ((heYR y₁).symm.trans ((congrArg G.right h).trans (heYR y₂)))
      exact (hM_match (eY y₁) (heYM y₁) (eY y₂) (heYM y₂) he_ne).1 hEq
    have hZR_card : Z.card = R.card := Finset.card_image_of_injective R hmY_inj
    have hRne : R.Nonempty := by
      have hdeg_pos : 0 < G.degL u := by rw [hG.2.2.1 u]; rcases hr with rfl | rfl <;> omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg_pos
      have heL : G.left e = u := (Finset.mem_filter.mp he).2
      have henotM : e ∉ M := fun h => hu_notcov ⟨e, h, heL⟩
      exact ⟨G.right e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.single ⟨e, henotM, heL, rfl⟩⟩⟩
    have hZ_disj_U : Disjoint Z U := by
      rw [Finset.disjoint_left]; intro z hzZ hzU
      rcases Finset.mem_image.mp hzZ with ⟨y, _, rfl⟩
      exact (Finset.mem_filter.mp hzU).2 ⟨eY y, heYM y, rfl⟩
    have hZ_reach : ∀ z ∈ Z, Relation.ReflTransGen (ResStep G M) (Sum.inl u) (Sum.inl z) := by
      intro z hzZ; rcases Finset.mem_image.mp hzZ with ⟨y, hyR, rfl⟩
      exact Relation.ReflTransGen.tail (Finset.mem_filter.mp hyR).2 ⟨eY y, heYM y, rfl, heYR y⟩
    have hZ_nbr_R : ∀ z ∈ Z, ∀ y : Y, 0 < G.mult z y → y ∈ R := by
      intro z hzZ y hpos
      by_cases hzm : z = mY y
      · rcases Finset.mem_image.mp hzZ with ⟨y', hy'R, hy'z⟩
        have : y' = y := hmY_inj (hy'z.trans hzm); exact this ▸ hy'R
      · obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        rcases (Finset.mem_filter.mp he).2 with ⟨heL, heR⟩
        have henotM : e ∉ M := fun heM => by
          have hEqE : e = eY y := Finset.card_le_one.mp (hdegM.2 y).le
            _ (Finset.mem_filter.mpr ⟨heM, heR⟩) _ (Finset.mem_filter.mpr ⟨heYM y, heYR y⟩)
          exact hzm (heL.symm.trans (congrArg G.left hEqE))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (hZ_reach z hzZ) ⟨e, henotM, heL, heR⟩⟩
    -- For every z ∈ Z, toggling shortest ResPath from u to z yields Φ(M) ≤ Φ(Mz) -> g u ≤ cost z!
    let cost : X → ℕ := fun z => ∑ y : Y, G.mult z y * delta3 r (G.unmatchedDeg M y + 1)
    have hgu_le_cost : ∀ z ∈ Z, g u ≤ cost z := by
      intro z hzZ
      have hex : ∃ n : ℕ, ∃ es : List E, es.length = n ∧ ResPath G M (Sum.inl u) (Sum.inl z) es := by
        obtain ⟨es, hes⟩ := resPath_of_reflTransGen G M (hZ_reach z hzZ)
        exact ⟨es.length, es, rfl, hes⟩
      obtain ⟨es, hlen, hp⟩ := Nat.find_spec hex
      have hnd : es.Nodup := resPath_nodup_of_min G M hp (fun es' hp' => by
        rw [hlen]; exact Nat.find_min' hex ⟨es', rfl, hp'⟩)
      obtain ⟨hdegL', hdegR'⟩ := resPath_toggle_deg G M hp hnd
      set Mz := symmDiff M es.toFinset
      have hzu_ne : z ≠ u := fun h => Finset.disjoint_left.mp hZ_disj_U hzZ (h.symm ▸ huU)
      have hMz_degL : ∀ x : X, G.subDegL Mz x = if x = u then 1 else if x = z then 0 else G.subDegL M x := by
        intro x
        have hx := hdegL' x
        have hM_u : G.subDegL M u = 0 := by
          unfold BipMultigraph.subDegL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hL; exact hu_notcov ⟨e, he, hL⟩
        have hM_z : G.subDegL M z = 1 := by
          rcases Finset.mem_image.mp hzZ with ⟨y, _, rfl⟩
          exact le_antisymm (hdegM.1 _) (Finset.card_pos.mpr ⟨eY y, Finset.mem_filter.mpr ⟨heYM y, rfl⟩⟩)
        rcases eq_or_ne x u with rfl | h1
        · simp only [↓reduceIte, Sum.inl.injEq, hzu_ne, hzu_ne.symm] at hx ⊢; omega
        · rcases eq_or_ne x z with rfl | h2
          · simp only [↓reduceIte, Sum.inl.injEq, h1, h1.symm] at hx ⊢; omega
          · simp only [↓reduceIte, Sum.inl.injEq, h1, h1.symm, h2, h2.symm] at hx ⊢; omega
      have hMz_degR : ∀ y : Y, G.subDegR Mz y = 1 := fun y => by
        have hy := hdegR' y; simp only [reduceCtorEq, ↓reduceIte] at hy; have := hdegM.2 y; omega
      have hMz_le : ∀ x, G.subDegL Mz x ≤ 1 := fun x => by
        rw [hMz_degL x]; split_ifs <;> [omega; omega; exact hdegM.1 x]
      obtain ⟨hMz_match, hMz_sat⟩ := (isMatching_iff_subDeg G Mz).mpr ⟨hMz_le, hMz_degR⟩
      have hzcov : G.CoversLeft M z := by
        by_contra hn
        exact Finset.disjoint_left.mp hZ_disj_U hzZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have hΦle : Φ M ≤ Φ Mz := hstop u z es hu_notcov hzcov hp hnd hMz_match hMz_sat
      -- Express unmatchedDeg Mz y = unmatchedDeg M y - mult u y + mult z y (using U_z = insert z (U.erase u))
      have hUz_iff : ∀ x : X, ¬ G.CoversLeft Mz x ↔ x ∈ insert z (U.erase u) := by
        intro x
        rw [coversLeft_iff_subDegL_eq_one G hMz_le x, hMz_degL x, Finset.mem_insert, Finset.mem_erase]
        by_cases h1 : x = u
        · subst h1; simp [hzu_ne.symm]
        · by_cases h2 : x = z
          · subst h2; simp [h1]
          · simp only [h1, h2, ↓reduceIte, false_or, ne_eq, not_false_eq_true, true_and, U,
              Finset.mem_filter, Finset.mem_univ, coversLeft_iff_subDegL_eq_one G hdegM.1 x]
      have hunm_Mz : ∀ y : Y, G.unmatchedDeg Mz y + G.mult u y = G.unmatchedDeg M y + G.mult z y := by
        intro y
        have hsum_Mz : G.unmatchedDeg Mz y = ∑ x ∈ insert z (U.erase u), G.mult x y := by
          unfold BipMultigraph.unmatchedDeg BipMultigraph.mult
          have h1 := Finset.sum_card_fiberwise_eq_card_filter
            (Finset.univ.filter (fun e : E => G.right e = y)) (insert z (U.erase u)) G.left
          have hEqL : (Finset.univ.filter (fun e : E => G.right e = y)).filter
                (fun e => G.left e ∈ insert z (U.erase u)) =
              Finset.univ.filter (fun e : E => G.right e = y ∧ ¬ G.CoversLeft Mz (G.left e)) := by
            ext e; simp [hUz_iff]
          rw [hEqL] at h1; rw [← h1]
          apply Finset.sum_congr rfl; intro x _; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hz_not : z ∉ U.erase u := fun h => Finset.disjoint_left.mp hZ_disj_U hzZ (Finset.mem_of_mem_erase h)
        rw [hsum_Mz, Finset.sum_insert hz_not, hunm_sum y, ← Finset.add_sum_erase _ _ huU]
        omega
      -- Termwise potential inequality: pot3 r (unm Mz y) + mult u y * delta3 r (unm M y) ≤ pot3 r (unm M y) + mult z y * delta3 r (unm M y + 1)!
      have hterm : ∀ y : Y,
          pot3 r (G.unmatchedDeg Mz y) + G.mult u y * delta3 r (G.unmatchedDeg M y) ≤
          pot3 r (G.unmatchedDeg M y) + G.mult z y * delta3 r (G.unmatchedDeg M y + 1) := by
        intro y
        have hmu := hmult_le1 u y
        have hmz := hmult_le1 z y
        have hd_eq := hunm_Mz y
        have hd_le := hunm_le2r y
        have hMz_le : G.unmatchedDeg Mz y ≤ 2 * r := by
          obtain ⟨e, heM, heR⟩ := hMz_sat y
          have hlt : G.unmatchedDeg Mz y < G.degR y := by
            unfold BipMultigraph.unmatchedDeg BipMultigraph.degR BipMultigraph.subDegR
            apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2.1⟩, fun hEq => ?_⟩
            have hmem : e ∈ Finset.univ.filter (fun e' => G.right e' = y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩
            rw [← hEq] at hmem; exact (Finset.mem_filter.mp hmem).2.2 ⟨e, heM, rfl⟩
          rw [hG.2.2.2 y] at hlt; omega
        interval_cases hmu' : G.mult u y <;> interval_cases hmz' : G.mult z y
        · have : G.unmatchedDeg Mz y = G.unmatchedDeg M y := by omega
          rw [this]; simp
        · have hlt : G.unmatchedDeg M y < 2 * r := by omega
          have hsucc : G.unmatchedDeg Mz y = G.unmatchedDeg M y + 1 := by omega
          rw [hsucc, pot3_step_eq r hr _ hlt]; simp
        · have hpos : 1 ≤ G.unmatchedDeg M y := by
            rw [hunm_sum y, ← Finset.add_sum_erase _ _ huU]; omega
          have hpred : G.unmatchedDeg M y = G.unmatchedDeg Mz y + 1 := by omega
          have hlt : G.unmatchedDeg Mz y < 2 * r := by omega
          rw [hpred, pot3_step_eq r hr _ hlt]; simp
        · have : G.unmatchedDeg Mz y = G.unmatchedDeg M y := by omega
          rw [this]; simp only [one_mul]
          exact Nat.add_le_add_left (delta3_mono r hr (Nat.le_succ (G.unmatchedDeg M y))) _
      have hsum_term := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hterm y)
      simp only [Finset.sum_add_distrib] at hsum_term
      change Φ Mz + g u ≤ Φ M + cost z at hsum_term
      omega
    -- Sum cost z over Z: ≤ ∑ y ∈ R, (2r + 1 - unm M y) * delta3 r (unm M y + 1) ≤ (r - 1) * C * |R| = (r - 1) * C * |Z|!
    have hsum_cost : ∑ z ∈ Z, cost z ≤ (r - 1) * constC3 r * Z.card := by
      have hswap : ∑ z ∈ Z, cost z = ∑ y : Y, (∑ z ∈ Z, G.mult z y) * delta3 r (G.unmatchedDeg M y + 1) := by
        simp only [cost]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _; rw [← Finset.sum_mul]
      rw [hswap]
      have hsupp : ∑ y : Y, (∑ z ∈ Z, G.mult z y) * delta3 r (G.unmatchedDeg M y + 1) =
          ∑ y ∈ R, (∑ z ∈ Z, G.mult z y) * delta3 r (G.unmatchedDeg M y + 1) := by
        symm; apply Finset.sum_subset (Finset.subset_univ R)
        intro y _ hynR
        have h0 : ∑ z ∈ Z, G.mult z y = 0 := Finset.sum_eq_zero (fun z hzZ => by
          by_contra hpos; exact hynR (hZ_nbr_R z hzZ y (by omega)))
        rw [h0, zero_mul]
      rw [hsupp, hZR_card]
      calc ∑ y ∈ R, (∑ z ∈ Z, G.mult z y) * delta3 r (G.unmatchedDeg M y + 1)
          ≤ ∑ y ∈ R, (2 * r + 1 - G.unmatchedDeg M y) * delta3 r (G.unmatchedDeg M y + 1) := by
            apply Finset.sum_le_sum; intro y _
            apply Nat.mul_le_mul_right
            -- Z ⊆ univ \ U, so ∑ z ∈ Z, mult z y ≤ degR y - unmatchedDeg M y = 2r + 1 - unmatchedDeg M y!
            have htot : ∑ x : X, G.mult x y = 2 * r + 1 := by
              rw [sum_mult_left G y, hG.2.2.2 y]
            have hdisj_sum : (∑ z ∈ Z, G.mult z y) + (∑ x ∈ U, G.mult x y) ≤ ∑ x : X, G.mult x y := by
              rw [← Finset.sum_union hZ_disj_U]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [← hunm_sum y] at hdisj_sum; omega
        _ ≤ ∑ _y ∈ R, (r - 1) * constC3 r := Finset.sum_le_sum (fun y _ => pot3_ineq2 r hr _ (hunm_le2r y))
        _ = (r - 1) * constC3 r * R.card := by simp [mul_comm]
    have hge_cost : Z.card * g u ≤ ∑ z ∈ Z, cost z := by
      calc Z.card * g u = ∑ _z ∈ Z, g u := by simp
        _ ≤ ∑ z ∈ Z, cost z := Finset.sum_le_sum hgu_le_cost
    have hZpos : 0 < Z.card := by rw [hZR_card]; exact Finset.card_pos.mpr hRne
    nlinarith
  exact hClaim31

/-- A matching minimizing the discrete potential satisfies the cut bound. -/
theorem exists_layer_matching (r : ℕ) (hr : r = 3 ∨ r = 4)
    (G : BipMultigraph X Y E) (hsimp : G.IsSimple) (hG : G.IsBiregular (2 * r - 1) (2 * r + 1)) :
    ∃ M : Finset E, G.IsMatching M ∧ G.SaturatesY M ∧
      ∀ T : Finset X, T ⊆ Finset.univ.filter (fun x => ¬ G.CoversLeft M x) →
        ∑ y : Y, ((∑ x ∈ T, G.mult x y) - 2) ≤ (r - 1) * T.card := by
  -- Step 1: Existence of a Y-saturating matching minimizing Φ(M) = ∑ y, pot3 r (unmatchedDeg M y)
  let Matchings : Finset (Finset E) :=
    Finset.univ.filter (fun M => G.IsMatching M ∧ G.SaturatesY M)
  have hMatch_ne : Matchings.Nonempty := by
    obtain ⟨M₀, hM₀, hsat₀⟩ := exists_matching_saturating_Y_of_deg_bound G (2 * r - 1) (by rcases hr with rfl | rfl <;> omega)
      (fun x => by rw [hG.2.2.1 x]) (fun y => by rw [hG.2.2.2 y]; omega)
    exact ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀, hsat₀⟩⟩
  let Φ : Finset E → ℕ := fun M => ∑ y : Y, pot3 r (G.unmatchedDeg M y)
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image Matchings Φ hMatch_ne
  rcases (Finset.mem_filter.mp hMmem).2 with ⟨hM_match, hM_sat⟩
  refine ⟨M, hM_match, hM_sat, claim_3_1_of_no_exchange r hr G hsimp hG hM_match hM_sat ?_⟩
  intro u z es _ _ _ _ hm hs
  exact hMmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hs⟩)

end PaletteIndexBiregular
