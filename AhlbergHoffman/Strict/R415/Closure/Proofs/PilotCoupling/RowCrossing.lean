/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowGauge
import Mathlib.Tactic

/-! # Crossings of reindexed walls and the link infimum under the row shift

Let each new wall `V_i` be the old wall `W_i` reindexed by `m_i`, translated by `−z`, with clock
lowered by `c_i`. Let the coordinates at `y + z` be those at `y` with the row raised by `B`.
Then the old crossings at row `row' + B` and centers `e_i + m_i` correspond to the new crossings
at row `row'` and centers `e_i`, with occurrences shifted by `m_i` and paths translated by `z`
(`CrossingReindex.map`). Their costs agree in the environments differing by `Shape.shift z`, with
the marked gauges shifted by the carries (`interpolatedGauge_reindex`, `CrossingReindex.cost_map`).
So the infima agree (`CrossingReindex.infOf_eq`). For the row shift this gives the link
infimum identity for the row shift on the almost sure event of the wall and gauge transports
(`phasedInfimum_rowShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The interpolated gauge of a reindexed road, with marked gauges shifted by the clock offset. -/
theorem interpolatedGauge_reindex (h : Plane →L[ℝ] ℝ) (env : Config) {R S : ParametrizedWalk}
    (m : ℤ) (z : ℤ × ℤ) (c : ℤ) (hv : ∀ j, R.1.1 (j + m) = S.1.1 j + z)
    (hc : ∀ t : ℝ, R.1.2 (t + m) = S.1.2 t + c) (g : ℤ → ℝ) (u : ℝ) :
    P2.interpolatedGauge h env R g (u + m) =
      P2.interpolatedGauge h (Shape.shift z env) S (fun K => g (K + c)) u := by
  have hfl : ⌊R.1.2 (u + m)⌋ = ⌊S.1.2 u⌋ + c := by rw [hc, Int.floor_add_intCast]
  have hcut : cutParameter R ((⌊S.1.2 u⌋ + c : ℤ) : ℝ) = cutParameter S (⌊S.1.2 u⌋ : ℝ) + m := by
    rw [Int.cast_add]
    exact cutParameter_reindex m c hc _
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod]
  rw [hfl, hcut, rawOccurrenceCost_reindex' h env m z hv,
    correctedPeriod_reindex h env m z c hv hc g (fun K => g (K + c)) (fun K => rfl), hc]
  push_cast
  ring

/-- Two crossing data whose walls are reindexed translates with clock offsets. -/
structure CrossingReindex (I : Run P p S) (w : WorldKey) (j : ℤ) (row row' : ℝ)
    (W₀ W₁ V₀ V₁ : ParametrizedWalk) (z : ℤ × ℤ) (m₀ m₁ c₀ c₁ : ℤ) (B : ℝ) : Prop where
  hv₀ : ∀ i, W₀.1.1 (i + m₀) = V₀.1.1 i + z
  hv₁ : ∀ i, W₁.1.1 (i + m₁) = V₁.1.1 i + z
  hc₀ : ∀ t : ℝ, W₀.1.2 (t + m₀) = V₀.1.2 t + c₀
  hc₁ : ∀ t : ℝ, W₁.1.2 (t + m₁) = V₁.1.2 t + c₁
  hcoord : ∀ y, Links.coordinates I w (y + toPlane z) =
    ((Links.coordinates I w y).1, (Links.coordinates I w y).2 + B)
  hrow : row = row' + B

namespace CrossingReindex

variable {I : Run P p S} {w : WorldKey} {j : ℤ} {row row' : ℝ}
  {W₀ W₁ V₀ V₁ : ParametrizedWalk} {z : ℤ × ℤ} {m₀ m₁ c₀ c₁ : ℤ} {B : ℝ}

theorem walkPoint₀ (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) (u : ℝ) :
    walkPoint W₀ (u + m₀) = walkPoint V₀ u + toPlane z :=
  Roads.walkPoint_reindex m₀ z hs.hv₀ u

theorem walkPoint₁ (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) (u : ℝ) :
    walkPoint W₁ (u + m₁) = walkPoint V₁ u + toPlane z :=
  Roads.walkPoint_reindex m₁ z hs.hv₁ u

theorem coord_snd (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) (y : Plane) :
    (Links.coordinates I w (y + toPlane z)).2 - row = (Links.coordinates I w y).2 - row' := by
  rw [hs.hcoord, hs.hrow]
  ring

theorem coord_fst (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) (y : Plane) :
    (Links.coordinates I w (y + toPlane z)).1 = (Links.coordinates I w y).1 := by
  rw [hs.hcoord]

/-- The old crossing of a new crossing. -/
def map (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) {d₀ d₁ e₀ e₁ : ℝ}
    (hd₀ : d₀ = e₀ + m₀) (hd₁ : d₁ = e₁ + m₁) (c : CrossingOf I w j row' V₀ V₁ e₀ e₁) :
    CrossingOf I w j row W₀ W₁ d₀ d₁ where
  leftOccurrence := c.leftOccurrence + m₀
  rightOccurrence := c.rightOccurrence + m₁
  left_window := by
    rw [hd₀, hs.hc₀, hs.hc₀, add_sub_add_right_eq_sub]
    exact c.left_window
  right_window := by
    rw [hd₁, hs.hc₁, hs.hc₁, add_sub_add_right_eq_sub]
    exact c.right_window
  path := copyWalk (translateWalk z c.path) (walkPointGraph_reindex m₀ z hs.hv₀ _).symm
    (walkPointGraph_reindex m₁ z hs.hv₁ _).symm
  endpoint_band := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hs.walkPoint₀, hs.coord_snd]
      exact c.endpoint_band _ (by simp)
    · rw [hs.walkPoint₁, hs.coord_snd]
      exact c.endpoint_band _ (by simp)
  endpoint_strip := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hs.walkPoint₀, hs.coord_fst]
      exact c.endpoint_strip _ (by simp)
    · rw [hs.walkPoint₁, hs.coord_fst]
      exact c.endpoint_strip _ (by simp)
  endpoint_drawdown := by
    rw [hs.walkPoint₀, hs.walkPoint₁, hs.coord_fst, hs.coord_fst]
    exact c.endpoint_drawdown
  band := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_translate z c.path _ _ i
    rw [hi, segmentPoint_translate, hs.coord_snd]
    exact c.band i₀ θ
  strip := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_translate z c.path _ _ i
    rw [hi, segmentPoint_translate, hs.coord_fst]
    exact c.strip i₀ θ
  drawdown := by
    intro i k θ φ hik
    obtain ⟨i₀, hi₀, hi⟩ := segments_get_translate z c.path _ _ i
    obtain ⟨k₀, hk₀, hk⟩ := segments_get_translate z c.path _ _ k
    rw [hi, hk, segmentPoint_translate, segmentPoint_translate, hs.coord_fst, hs.coord_fst]
    have hik₀ : i₀.val < k₀.val ∨ (i₀ = k₀ ∧ θ ≤ φ) := by
      rcases hik with h | ⟨h, hθ⟩
      · left; omega
      · right
        refine ⟨Fin.ext ?_, hθ⟩
        rw [hi₀, hk₀, h]
    exact c.drawdown i₀ k₀ θ φ hik₀

theorem cost_map (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B)
    {d₀ d₁ e₀ e₁ : ℝ} (hd₀ : d₀ = e₀ + m₀) (hd₁ : d₁ = e₁ + m₁) (env : Config) (g₀ g₁ : ℤ → ℝ)
    (c : CrossingOf I w j row' V₀ V₁ e₀ e₁) :
    costOf I w j row env g₀ g₁ W₀ W₁ d₀ d₁ (hs.map hd₀ hd₁ c) =
      costOf I w j row' (Shape.shift z env) (fun K => g₀ (K + c₀)) (fun K => g₁ (K + c₁))
        V₀ V₁ e₀ e₁ c := by
  subst hd₀ hd₁
  simp only [costOf, map, walkCost_copy, walkCost_translate,
    rawOccurrenceCost_reindex' I.f.h env m₀ z hs.hv₀,
    rawOccurrenceCost_reindex' I.f.h env m₁ z hs.hv₁,
    interpolatedGauge_reindex I.f.h env m₀ z c₀ hs.hv₀ hs.hc₀,
    interpolatedGauge_reindex I.f.h env m₁ z c₁ hs.hv₁ hs.hc₁,
    hs.walkPoint₀, hs.walkPoint₁, add_sub_add_right_eq_sub]

theorem infOf_le (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B)
    {d₀ d₁ e₀ e₁ : ℝ} (hd₀ : d₀ = e₀ + m₀) (hd₁ : d₁ = e₁ + m₁) (env : Config) (g₀ g₁ : ℤ → ℝ) :
    infOf I w j row env g₀ g₁ W₀ W₁ d₀ d₁ ≤
      infOf I w j row' (Shape.shift z env) (fun K => g₀ (K + c₀)) (fun K => g₁ (K + c₁))
        V₀ V₁ e₀ e₁ := by
  unfold infOf
  refine le_iInf fun c => ?_
  rw [← hs.cost_map hd₀ hd₁ env g₀ g₁ c]
  exact iInf_le (fun c' => (costOf I w j row env g₀ g₁ W₀ W₁ d₀ d₁ c' : EReal)) (hs.map hd₀ hd₁ c)

/-- The inverse correspondence. -/
theorem symm (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B) :
    CrossingReindex I w j row' row V₀ V₁ W₀ W₁ (-z) (-m₀) (-m₁) (-c₀) (-c₁) (-B) where
  hv₀ i := by
    have := hs.hv₀ (i + -m₀)
    rw [neg_add_cancel_right] at this
    rw [this]
    abel
  hv₁ i := by
    have := hs.hv₁ (i + -m₁)
    rw [neg_add_cancel_right] at this
    rw [this]
    abel
  hc₀ t := by
    have := hs.hc₀ (t + ((-m₀ : ℤ) : ℝ))
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this
    rw [this]
    ring
  hc₁ t := by
    have := hs.hc₁ (t + ((-m₁ : ℤ) : ℝ))
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this
    rw [this]
    ring
  hcoord y := by
    have hy := hs.hcoord (y + toPlane (-z))
    rw [R418.toPlane_neg, neg_add_cancel_right] at hy
    rw [hy, R418.toPlane_neg]
    apply Prod.ext <;> simp only
    ring
  hrow := by rw [hs.hrow]; ring

/-- **Reindexed crossing data have equal infima.** -/
theorem infOf_eq (hs : CrossingReindex I w j row row' W₀ W₁ V₀ V₁ z m₀ m₁ c₀ c₁ B)
    {d₀ d₁ e₀ e₁ : ℝ} (hd₀ : d₀ = e₀ + m₀) (hd₁ : d₁ = e₁ + m₁) (env : Config) (g₀ g₁ : ℤ → ℝ) :
    infOf I w j row env g₀ g₁ W₀ W₁ d₀ d₁ =
      infOf I w j row' (Shape.shift z env) (fun K => g₀ (K + c₀)) (fun K => g₁ (K + c₁))
        V₀ V₁ e₀ e₁ := by
  refine le_antisymm (hs.infOf_le hd₀ hd₁ env g₀ g₁) ?_
  have h := hs.symm.infOf_le (d₀ := e₀) (d₁ := e₁) (e₀ := d₀) (e₁ := d₁)
    (by rw [hd₀]; push_cast; ring) (by rw [hd₁]; push_cast; ring) (Shape.shift z env)
    (fun K => g₀ (K + c₀)) (fun K => g₁ (K + c₁))
  rw [Shape.shift_shift, add_neg_cancel, Shape.shift_zero] at h
  simpa only [neg_add_cancel_right] using h

end CrossingReindex

/-! ### The link infimum under the row shift -/

theorem frame_directionB_self (I : Run P p S) (o : Fin 2) :
    I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I o)) o = (I.plan.g.s : ℝ) := by
  fin_cases o
  · show I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I 0)) 0 = _
    simp [Recipes.Primary.geometry, Roads.frame_directionB]
  · show I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I 1)) 1 = _
    simp [Recipes.Primary.geometry, Recipes.Primary.directionB_swapGeometry,
      Roads.frame_directionA]

/-- The link coordinates move up by `q/m` under the row vector. -/
theorem coordinates_add_rowVector (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q : ℤ) (y : Plane) :
    Links.coordinates I (Gauges.worldKey kind o x) (y + toPlane (rowVector I o q)) =
      ((Links.coordinates I (Gauges.worldKey kind o x) y).1,
        (Links.coordinates I (Gauges.worldKey kind o x) y).2 + (q : ℝ) / (I.plan.phaseSize : ℝ)) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  have hz : I.plan.g.frame ((1 / (I.n : ℝ)) • toPlane (rowVector I o q)) =
      ((q : ℝ) / (I.plan.phaseSize : ℝ)) •
        I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I o)) := by
    rw [rowVector_eq I o h q, R418.toPlane_zsmul, Recipes.Primary.toPlane_phaseStep I o h, smul_smul,
      smul_smul, map_smul]
    congr 1
    field_simp
  simp only [Links.coordinates, Gauges.orientation_worldKey, add_sub_right_comm, smul_add, map_add,
    Pi.add_apply, hz, Pi.smul_apply, smul_eq_mul, frame_directionB_self,
    PilotPrimary.frame_directionB_transverse]
  apply Prod.ext
  · simp only
    ring
  · simp only
    ring

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The link infimum under the row shift**, at a sample where the two walls and their marked
gauges are transported. -/
theorem phasedInfimum_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q j : ℤ) (row : ℝ) (ω : I.Ω)
    (henv : Gauges.environment I (Gauges.worldKey kind o x)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      Shape.shift (rowVector I o q) (Gauges.environment I (Gauges.worldKey kind o x) ω))
    (hw₀ : RoadShiftRel (Links.wall I (Gauges.worldKey kind o x) j ω)
      (Links.wall I (Gauges.worldKey kind o x) j (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q)
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))
    (hw₁ : RoadShiftRel (Links.wall I (Gauges.worldKey kind o x) (j + 1) ω)
      (Links.wall I (Gauges.worldKey kind o x) (j + 1)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q)
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) (j + 1)) ω)))
    (hg₀ : ∀ K : ℤ, phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) j
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) j ω
        (K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))
    (hg₁ : ∀ K : ℤ, phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) (j + 1)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) (j + 1) ω
        (K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) (j + 1)) ω))) :
    phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey kind o x) j
        (row + (q : ℝ) / (I.plan.phaseSize : ℝ)) ω =
      phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey kind o x) j row
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) := by
  obtain ⟨k₀, hv₀, hc₀⟩ := hw₀
  obtain ⟨k₁, hv₁, hc₁⟩ := hw₁
  have hs : CrossingReindex I (Gauges.worldKey kind o x) j (row + (q : ℝ) / (I.plan.phaseSize : ℝ))
      row (Links.wall I (Gauges.worldKey kind o x) j ω)
      (Links.wall I (Gauges.worldKey kind o x) (j + 1) ω)
      (Links.wall I (Gauges.worldKey kind o x) j (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (Links.wall I (Gauges.worldKey kind o x) (j + 1)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q) k₀ k₁
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) (j + 1)) ω))
      ((q : ℝ) / (I.plan.phaseSize : ℝ)) :=
    ⟨hv₀, hv₁, hc₀, hc₁, coordinates_add_rowVector I kind o x h q, rfl⟩
  have hg₀' : phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) j
      (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      fun K => phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) j ω
        (K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)) :=
    funext hg₀
  have hg₁' : phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) (j + 1)
      (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      fun K => phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) (j + 1) ω
        (K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) (j + 1))
          ω)) :=
    funext hg₁
  rw [phasedInfimum_eq_infOf, phasedInfimum_eq_infOf, hg₀', hg₁', henv]
  exact hs.infOf_eq (center_rowShift I kind o x h q j row ω hc₀)
    (center_rowShift I kind o x h q (j + 1) row ω hc₁) _ _ _

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
