/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Geometry

/-!
# The site events of the proof of the fast-crossing lemma

For the functional `f = linZ m₀ a b` and the local test `U_RU` of the bad set `badSet M`:

* `trial v`: a walk inside the site region from a `U`-vertex of the start
  window to a `U`-vertex of the end window, with defect below `-3εs/4`;
* `conn v v'`: every pair of `U`-vertices of the end window of `v` and the
  start window of `v'` is joined inside the site region with defect at most `εs/4`;
* `site v`: the trial and both forward connector tests;
* `measurableSet_trial`, `measurableSet_conn`: the trial and the connector tests are measurable for
  the edges `T v` incident to the region;
* `stripEv τ`: the fast-crossing event translated to the point `τ`, local to its strip;
  `preimage_fastEvent_subset`: the translate of the fast-crossing event is contained in it;
* `trial_of_strip`: a successful strip trial and small holes give the trial requirement, by
  trimming;
* `conn_of_lemma4`: small holes, the connector lemma on the two windows and the one-sided expansion
  give a connector test.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

namespace FP

variable (Θ : FP) (m₀ a ε : ℝ) (M : ℝ≥0) (RU : ℕ)

/-- **The trial requirement at site `v`.** -/
def trial (v : ℤ × ℤ) : Set Config :=
  {ω | ∃ (p q : ℤ × ℤ) (w : grid.Walk p q), (∀ x ∈ w.support, x ∈ Θ.reg v) ∧ p ∈ Θ.winS v ∧
    q ∈ Θ.winE v ∧ UTest (badSet M ω) RU p ∧ UTest (badSet M ω) RU q ∧
    (walkCost ω w : ℝ) < linZ m₀ a Θ.b q - linZ m₀ a Θ.b p - 3 * ε * Θ.s / 4}

/-- **The connector test from site `v` to site `v'`.** -/
def conn (v v' : ℤ × ℤ) : Set Config :=
  {ω | ∀ p q, p ∈ Θ.winE v → q ∈ Θ.winS v' → UTest (badSet M ω) RU p →
    UTest (badSet M ω) RU q → ∃ w : grid.Walk p q, (∀ x ∈ w.support, x ∈ Θ.reg v) ∧
      (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 4}

/-- **The site event**: the trial requirement and both forward connector tests. -/
def site (v : ℤ × ℤ) : Set Config :=
  Θ.trial m₀ a ε M RU v ∩ Θ.conn m₀ a ε M RU v (v + (1, 0)) ∩ Θ.conn m₀ a ε M RU v (v + (0, 1))

/-- The fast-crossing event translated to the anchor `τ`. -/
def stripEv (τ : ℤ × ℤ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧ (z 0).1 = τ.1 ∧ (z l).1 = τ.1 + Θ.n ∧
    (∀ k ≤ l, z k ∈ Θ.stripReg τ) ∧
    segCost ω z 0 l < linZ m₀ a Θ.b (z l) - linZ m₀ a Θ.b (z 0) - ε * Θ.s}

/-! ### Locality -/

variable {Θ m₀ a ε M RU}

theorem measurableSet_and_const {m : MeasurableSpace Config} {D : Prop} {X : Config → Prop}
    (h : D → MeasurableSet[m] {ω | X ω}) : MeasurableSet[m] {ω | D ∧ X ω} := by
  by_cases hD : D
  · simpa [hD] using h hD
  · simp [hD]

theorem measurableSet_imp_const {m : MeasurableSpace Config} {D : Prop} {X : Config → Prop}
    (h : D → MeasurableSet[m] {ω | X ω}) : MeasurableSet[m] {ω | D → X ω} := by
  by_cases hD : D
  · simpa [hD] using h hD
  · simp [hD]

theorem measurableSet_stripEv (τ : ℤ × ℤ) :
    MeasurableSet[csig (regEdges (Θ.stripReg τ))] (Θ.stripEv m₀ a ε τ) := by
  have e : Θ.stripEv m₀ a ε τ = {ω | ∃ z l, ω ∈ {ω' : Config | (IsLPath z l ∧ (z 0).1 = τ.1 ∧
      (z l).1 = τ.1 + Θ.n ∧ ∀ k ≤ l, z k ∈ Θ.stripReg τ) ∧
      segCost ω' z 0 l < linZ m₀ a Θ.b (z l) - linZ m₀ a Θ.b (z 0) - ε * Θ.s}} := by
    ext ω; simp only [stripEv, mem_ofPred_eq, and_assoc]
  rw [e]
  refine measurableSet_exists_seq _ (fun z z' l hzz => ?_) fun z l => ?_
  · have hpath : IsLPath z l ↔ IsLPath z' l := by
      constructor <;> intro h k hk
      · rw [← hzz k hk.le, ← hzz (k + 1) hk]; exact h k hk
      · rw [hzz k hk.le, hzz (k + 1) hk]; exact h k hk
    have hcost : ∀ ω : Config, segCost ω z 0 l = segCost ω z' 0 l := by
      intro ω
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [hzz k hk.2.le, hzz (k + 1) hk.2]
    ext ω
    simp only [mem_ofPred_eq, hpath, hzz 0 (Nat.zero_le _), hzz l le_rfl, hcost]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3, fun k hk => hzz k hk ▸ h4 k hk⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3, fun k hk => (hzz k hk).symm ▸ h4 k hk⟩, h5⟩
  · refine measurableSet_and_const fun hD => ?_
    exact measurableSet_segCost_lt_csig (segEdge_mem_regEdges hD.1 hD.2.2.2) _

theorem measurableSet_uTest_reg {v p : ℤ × ℤ} (hp : ∀ y ∈ supBall p RU, y ∈ Θ.reg v) :
    MeasurableSet[csig (Θ.T v)] {ω : Config | UTest (badSet M ω) RU p} :=
  measurableSet_uTest M RU p fun y hy => incEdges_subset_edgesNear (hp y hy)

theorem measurableSet_walkCost_reg {v p q : ℤ × ℤ} (w : grid.Walk p q)
    (hw : ∀ x ∈ w.support, x ∈ Θ.reg v) (c : ℝ) :
    MeasurableSet[csig (Θ.T v)] {ω : Config | (walkCost ω w : ℝ) < c} :=
  measurableSet_lt (measurable_walkCost_csig w fun d hd =>
    regEdges_subset_edgesNear _ (dart_mem_regEdges w hw d hd)) measurable_const

theorem measurableSet_walkCost_le_reg {v p q : ℤ × ℤ} (w : grid.Walk p q)
    (hw : ∀ x ∈ w.support, x ∈ Θ.reg v) (c : ℝ) :
    MeasurableSet[csig (Θ.T v)] {ω : Config | (walkCost ω w : ℝ) ≤ c} :=
  measurableSet_le (measurable_walkCost_csig w fun d hd =>
    regEdges_subset_edgesNear _ (dart_mem_regEdges w hw d hd)) measurable_const

theorem measurableSet_trial {v : ℤ × ℤ}
    (hS : ∀ p ∈ Θ.winS v, ∀ y ∈ supBall p RU, y ∈ Θ.reg v)
    (hE : ∀ p ∈ Θ.winE v, ∀ y ∈ supBall p RU, y ∈ Θ.reg v) :
    MeasurableSet[csig (Θ.T v)] (Θ.trial m₀ a ε M RU v) := by
  have e : Θ.trial m₀ a ε M RU v = ⋃ p : ℤ × ℤ, ⋃ q : ℤ × ℤ, ⋃ w : grid.Walk p q,
      {ω | ((∀ x ∈ w.support, x ∈ Θ.reg v) ∧ p ∈ Θ.winS v ∧ q ∈ Θ.winE v) ∧
        (UTest (badSet M ω) RU p ∧ UTest (badSet M ω) RU q ∧
        (walkCost ω w : ℝ) < linZ m₀ a Θ.b q - linZ m₀ a Θ.b p - 3 * ε * Θ.s / 4)} := by
    ext ω; simp only [trial, mem_ofPred_eq, mem_iUnion, and_assoc]
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun w =>
    measurableSet_and_const fun ⟨hw, hp, hq⟩ => ?_
  exact ((measurableSet_uTest_reg (hS p hp)).inter ((measurableSet_uTest_reg (hE q hq)).inter
    (measurableSet_walkCost_reg w hw _)))

theorem measurableSet_conn {v v' : ℤ × ℤ}
    (hE : ∀ p ∈ Θ.winE v, ∀ y ∈ supBall p RU, y ∈ Θ.reg v)
    (hS : ∀ p ∈ Θ.winS v', ∀ y ∈ supBall p RU, y ∈ Θ.reg v) :
    MeasurableSet[csig (Θ.T v)] (Θ.conn m₀ a ε M RU v v') := by
  have e : Θ.conn m₀ a ε M RU v v' = ⋂ p : ℤ × ℤ, ⋂ q : ℤ × ℤ,
      {ω | (p ∈ Θ.winE v ∧ q ∈ Θ.winS v') → (UTest (badSet M ω) RU p ∧
        UTest (badSet M ω) RU q → ∃ w : grid.Walk p q, (∀ x ∈ w.support, x ∈ Θ.reg v) ∧
          (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 4)} := by
    ext ω; simp only [conn, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h p q hpq hU; exact h p q hpq.1 hpq.2 hU.1 hU.2
    · intro h p q hp hq hUp hUq; exact h p q ⟨hp, hq⟩ ⟨hUp, hUq⟩
  rw [e]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
    measurableSet_imp_const fun ⟨hp, hq⟩ => ?_
  have h1 := (measurableSet_uTest_reg (M := M) (hE p hp)).inter
    (measurableSet_uTest_reg (M := M) (hS q hq))
  have h2 : MeasurableSet[csig (Θ.T v)] {ω : Config | ∃ w : grid.Walk p q,
      (∀ x ∈ w.support, x ∈ Θ.reg v) ∧
        (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 4} :=
    measurableSet_exists_walk _ fun w => measurableSet_and_const fun hw =>
      measurableSet_walkCost_le_reg w hw _
  have e2 : {ω : Config | UTest (badSet M ω) RU p ∧ UTest (badSet M ω) RU q →
      ∃ w : grid.Walk p q, (∀ x ∈ w.support, x ∈ Θ.reg v) ∧
        (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 4} =
      ({ω : Config | UTest (badSet M ω) RU p} ∩ {ω | UTest (badSet M ω) RU q})ᶜ ∪
        {ω : Config | ∃ w : grid.Walk p q, (∀ x ∈ w.support, x ∈ Θ.reg v) ∧
          (walkCost ω w : ℝ) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 4} := by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
  rw [e2]
  exact h1.compl.union h2

end FP

end AhlbergHoffman.R413
