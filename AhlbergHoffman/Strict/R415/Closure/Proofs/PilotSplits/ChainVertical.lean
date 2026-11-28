/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.VerticalRoutes
import Mathlib.Tactic

/-! # Vertical deviation of the aligned chain

Every vertex of the aligned chain is a vertex of a block path: a primary walk, or a replacement
made of an incoming arrival, a spare portion and an outgoing departure (`blockPath_support`). On
the cut, meeting and tracking events, with `s` the slope and `r = s/1000`:
* the primary walk is the selected walk (`primaryPath_eq_selected`, the slot tests pass as for the primary cost), made of baseline vertices, primary link vertices (deviation in `[−11s/10, 6s/10]`) and
  primary wall arms between them;
* the routes are made of baseline vertices (`|·| ≤ 2r`), spare vertices (`10 s (1 − s²) ± 2r`),
  transition link vertices (rows `y` with `y − s c ∈ [0, 21s/2]`) and wall arms between these;
* a wall arm between two vertices of deviation at most `11 s` deviates by at most `11 s + 4r`.
So every vertex deviates by at most `12 s` (`chain_vdev`), and `ae_chain_vertical_of` is the
bound `14 s`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Block paths of replacement pieces -/

theorem blockPath_support {Um Up F : ℤ → Prop} {G L B T : ℤ}
    (Q : Deterministic.Replacement.ReplacementPieces Um Up T) (hG : 2 * B ≤ G) (hT : 1 ≤ T)
    (hBT : T < B) (V : ℤ × ℤ → Prop)
    (hprim : ∀ i, ∀ v ∈ (Q.primary i).support, V v)
    (hin : ∀ i (hi : Um i), ∀ v ∈ (Q.incoming i hi).path.support, V v)
    (hspare : ∀ m, V (Q.spare.1.1 m))
    (hout : ∀ i (hi : Up i), ∀ v ∈ (Q.outgoing i hi).suffix.support, V v) (i : ℤ) :
    ∀ v ∈ (Q.blockPath (F := F) (L := L) hG hT hBT i).support, V v := by
  intro v hv
  unfold Deterministic.Replacement.ReplacementPieces.blockPath at hv
  split_ifs at hv with hc
  · have hv1 := mem_support_of_copy hv
    unfold Deterministic.Replacement.ReplacementPieces.replacement at hv1
    have hv2 := mem_support_of_copy hv1
    unfold Deterministic.Replacement.replacementWalk at hv2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv2 with hv3 | hv3
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv3 with hv4 | hv4
      · exact hin _ _ v hv4
      · obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv4
        rw [Deterministic.Replacement.forwardPortion_length] at hk
        rw [Deterministic.Replacement.forwardPortion_getVert _ _ _ _ _ hk]
        exact hspare _
    · exact hout _ _ v hv3
  · exact hprim i v (mem_support_of_copy hv)

/-! ### The primary walk on the cut event -/

/-- On the cut event, an eligible primary link keeps the total crossing in the slot edges
(the attachment part of `primaryCost_of_route`). -/
theorem crossing_slotEdges_of (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (i a b : ℤ)
    (q : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
      ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
    (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
    (hca : c.leftOccurrence = a) (hcb : c.rightOccurrence = b)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q) :
    ∀ d ∈ (totalPrimaryCrossing (baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), ⟨_, _, q⟩))).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have hcen : ∀ j, (Links.wall I (primaryKey o) j ω).1.2
      (Links.center I (primaryKey o) j (Recipes.Primary.primaryRow I i) ω) =
        Recipes.Primary.primaryRow I i - wallHeight I (primaryKey o) j ω :=
    fun j => P1.clock_cutParameter _ _
  have hlw := c.left_window
  have hrw := c.right_window
  rw [hca, hcen] at hlw
  rw [hcb, hcen] at hrw
  unfold Recipes.Primary.primaryRow at hlw hrw
  rw [hsl] at hlw hrw
  have hlw' := abs_le.mp hlw
  have hrw' := abs_le.mp hrw
  have hl : ((i : ℝ) + 1 / 2) * Recipes.Primary.slope I - Closure.Output.offsets I o ω i -
      (I.plan.g.s : ℝ) / 25 ≤ (Closure.Output.walls I o ω i).1.2 a := by
    show ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - wallHeight I (primaryKey o) i ω -
      (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (primaryKey o) i ω).1.2 a
    linarith [hlw'.1]
  have hau : (Closure.Output.walls I o ω i).1.2 a ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      Closure.Output.offsets I o ω i + (I.plan.g.s : ℝ) / 25 := by
    show (Links.wall I (primaryKey o) i ω).1.2 a ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      wallHeight I (primaryKey o) i ω + (I.plan.g.s : ℝ) / 25
    linarith [hlw'.2]
  have hr : (Closure.Output.walls I o ω (i + 1)).1.2 b ≤ ((i : ℝ) + 1 / 2) *
      Recipes.Primary.slope I - Closure.Output.offsets I o ω (i + 1) + (I.plan.g.s : ℝ) / 25 := by
    show (Links.wall I (primaryKey o) (i + 1) ω).1.2 b ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      wallHeight I (primaryKey o) (i + 1) ω + (I.plan.g.s : ℝ) / 25
    linarith [hrw'.2]
  have hbl : ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - Closure.Output.offsets I o ω (i + 1) -
      (I.plan.g.s : ℝ) / 25 ≤ (Closure.Output.walls I o ω (i + 1)).1.2 b := by
    show ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - wallHeight I (primaryKey o) (i + 1) ω -
      (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (primaryKey o) (i + 1) ω).1.2 b
    linarith [hrw'.1]
  have hgap : Recipes.Primary.heightRadius I + (I.plan.g.s : ℝ) / 25 <
      Recipes.Primary.slope I / 2 := by
    unfold Recipes.Primary.heightRadius Recipes.Primary.cutRadius
    rw [hsl]
    nlinarith
  have hlr := D.forward_wall_order i a b hgap hl hr
  have hWs := sloped_wall_tracking (Recipes.Primary.geometry I o) (Closure.Output.walls I o ω)
    (I.n : ℝ) (Recipes.Primary.slope I / 1000) (Closure.Output.offsets I o ω) hW
  exact fun d hd =>
    (PilotPrimary.crossing_slot_edges I o ω i a b D hWs q c hseg hlr hau hbl d hd).1

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- On the cut and tracking events the bounded primary walk is the selected primary walk. -/
theorem primaryPath_eq_selected (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (i : ℤ) :
    (⟨_, _, Closure.Output.primaryPath hPF hp hMoment hμ I o i ω⟩ : SIPath) =
      ⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω⟩ := by
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have hEb := PilotPrimary.baseline_slot_edges I o ω i D hR
  have hEc : ∀ d ∈ (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i := by
    unfold Closure.Output.crossingPiece
    rcases hroute : Closure.Output.primaryRoute hPF hp hMoment hμ I o i ω with _ | ⟨⟨a, b⟩, q⟩
    · exact fun d hd => (hEb d hd).1
    · unfold Closure.Output.primaryRoute Closure.Output.selectedLink at hroute
      obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hroute
      split_ifs at hκ with hel
      obtain ⟨hab, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      obtain ⟨c, -, hca, hcb, hseg⟩ := hel.choose_spec
      exact crossing_slotEdges_of I o ω hW hcut i _ _ hel.choose c hca hcb hseg
  have hEs : ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i :=
    selectPrimary_edges _ _ _ _ _ (fun d hd => (hEb d hd).1) hEc
  have hv : ∀ j, Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j := by
    intro j
    rw [show Closure.Output.cutVertex I o j ω = D.vertex j from (D.totalPrimaryVertex_eq j).2]
    have hb0 : (j : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
        (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) := (D.baseline_cut_bounds j).1
    have hb1 : (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) ≤
        (j : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := (D.baseline_cut_bounds j).2
    exact primary_cut_mem_slotVertexRegion (Recipes.Primary.geometry I o) (baselineRoad I o ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) j (D.pair j).1 (hR _)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact (boundedSlotPath_agrees (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
    (Recipes.Output.slotEdges I o) (fun _ u v => latticeSegment u.val v.val)
    (fun j => Closure.Output.cutVertex I o j ω)
    (fun j => ⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω⟩) i (hv i)
    (hv (i + 1)) ⟨rfl, rfl, hEs⟩).2.2

/-! ### Arrivals and departures are routes -/

theorem incomingArrival_route (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {A}
    (hA : Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω = some A) :
    ∃ m r, Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω = some (m, r) ∧
      ∀ v ∈ A.path.support, v ∈ r.walk.support := by
  unfold Closure.Output.incomingArrival at hA
  obtain ⟨⟨m, r⟩, hq, hA⟩ := Option.bind_eq_some_iff.mp hA
  split_ifs at hA with h
  obtain rfl := Option.some.inj hA
  exact ⟨m, r, hq, fun v hv => mem_support_of_copy hv⟩

theorem outgoingDeparture_route (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {A}
    (hA : Closure.Output.outgoingDeparture hPF hp hMoment hμ I o k ω = some A) :
    ∃ m r, Closure.Output.outgoingRoute hPF hp hMoment hμ I o k ω = some (m, r) ∧
      ∀ v ∈ A.suffix.support, v ∈ r.walk.support := by
  unfold Closure.Output.outgoingDeparture at hA
  obtain ⟨⟨m, r⟩, hq, hA⟩ := Option.bind_eq_some_iff.mp hA
  split_ifs at hA with h
  obtain rfl := Option.some.inj hA
  exact ⟨m, r, hq, fun v hv => mem_support_of_copy hv⟩

/-! ### Numbers -/

theorem abs_le_of_link {s H x : ℝ} (hs : 0 < s) (hs1 : s < 1 / 4) (hH0 : 0 ≤ H)
    (hH1 : H ≤ 21 / 2 * s)
    (h : (1 - s ^ 2) * H - 11 / 10 * s ≤ x ∧ x ≤ (1 - s ^ 2) * H + s / 10) : |x| ≤ 11 * s := by
  have hd : 0 ≤ 1 - s ^ 2 := by nlinarith
  have k1 : 0 ≤ (1 - s ^ 2) * H := mul_nonneg hd hH0
  have k2 : (1 - s ^ 2) * H ≤ H := by nlinarith
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Baseline vertices deviate by at most `11 s`. -/
theorem vdev_baseline_le (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o))‖ ≤
        Recipes.Primary.slope I / 1000)
    (m : ℤ) : |vdev I o (R.1.1 m)| ≤ 11 * (I.plan.g.s : ℝ) := by
  have hs := PilotPrimary.slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have h := vdev_baseline I o R hB m
  linarith

/-- Spare vertices deviate by at most `11 s`. -/
theorem vdev_spare_le (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hS : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    (m : ℤ) : |vdev I o (R.1.1 m)| ≤ 11 * (I.plan.g.s : ℝ) := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have h := abs_le.mp (vdev_road I o R _ hS m)
  have hd : 0 ≤ 1 - Recipes.Primary.slope I ^ 2 := by nlinarith
  have k1 : 0 ≤ (1 - Recipes.Primary.slope I ^ 2) * (10 * Recipes.Primary.slope I) :=
    mul_nonneg hd (by linarith)
  have k2 : (1 - Recipes.Primary.slope I ^ 2) * (10 * Recipes.Primary.slope I) ≤
      10 * Recipes.Primary.slope I := by nlinarith
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- A wall arm between two vertices of deviation at most `11 s` deviates by at most `12 s`. -/
theorem vdev_arm_le (I : Run P p S) (o : Fin 2) (W : ParametrizedWalk) (j : ℤ) (θ : ℝ)
    (hW : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint W u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        θ • Roads.directionB (Recipes.Primary.geometry I o) +
        W.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    {x y m : ℤ} (hxm : x ≤ m) (hmy : m ≤ y) (hx : |vdev I o (W.1.1 x)| ≤ 11 * (I.plan.g.s : ℝ))
    (hy : |vdev I o (W.1.1 y)| ≤ 11 * (I.plan.g.s : ℝ)) :
    |vdev I o (W.1.1 m)| ≤ 12 * (I.plan.g.s : ℝ) := by
  have hs := PilotPrimary.slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have h := vdev_wall_portion I o W j θ hW hxm hmy
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith [h.1, h.2, hx.1, hx.2, hy.1, hy.2]

/-! ### Link vertices -/

/-- Vertices of a selected primary link deviate by at most `11 s`. -/
theorem vdev_primaryLink (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i : ℤ) {a b : ℤ} {q : SIPath}
    (hq : Closure.Output.primaryRoute hPF hp hMoment hμ I o i ω = some ((a, b), q)) :
    ∀ v ∈ q.walk.support, |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ) := by
  intro v hv
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hq' : Closure.Output.selectedLink hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o ((0 : ℤ) • I.periods o)) i
      (Recipes.Primary.primaryRow I i) ω = some ((a, b), q) := by
    rw [zero_smul]
    exact hq
  have hcol : Links.columnCoordinate I
      (Gauges.worldKey WorldKind.primary o ((0 : ℤ) • I.periods o)) i =
        (i : ℝ) - ((0 : ℤ) : ℝ) := by
    rw [zero_smul, Links.columnCoordinate_worldKey_zero, Int.cast_zero, sub_zero]
  have h := vdev_selectedLink hPF hp hMoment hμ I WorldKind.primary o 0 i _ ω hcol hq' v hv
  have hH : Recipes.Primary.primaryRow I i - (I.plan.g.s : ℝ) * ((i : ℝ) - ((0 : ℤ) : ℝ)) =
      (I.plan.g.s : ℝ) / 2 := by
    unfold Recipes.Primary.primaryRow
    rw [hsl]
    push_cast
    ring
  exact abs_le_of_link hs hs1 (by rw [hH]; linarith) (by rw [hH]; linarith) h

/-- Vertices of a selected incoming transition link deviate by at most `11 s`. -/
theorem vdev_incomingLink (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i J : ℤ) (h1 : i + 1 ≤ J)
    (h2 : J ≤ i + 62) {ab : ℤ × ℤ} {q : SIPath}
    (hq : Closure.Output.tLink hPF hp hMoment hμ I o 0 i J
      (Closure.Improvement.transitionRow I 0 i J) ω = some (ab, q)) :
    ∀ v ∈ q.walk.support, |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ) := by
  intro v hv
  obtain ⟨a, b⟩ := ab
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hcol : Links.columnCoordinate I (Gauges.worldKey
      (if (0 : Fin 2) = 0 then WorldKind.incoming else WorldKind.outgoing) o (i • I.periods o)) J =
      (J : ℝ) - i :=
    Links.columnCoordinate_transitionWorld I o 0 i J
  have h := vdev_selectedLink hPF hp hMoment hμ I _ o i J _ ω hcol hq v hv
  have hH : Closure.Improvement.transitionRow I 0 i J - (I.plan.g.s : ℝ) * ((J : ℝ) - i) =
      (I.plan.g.s : ℝ) / 2 + 10 * (I.plan.g.s : ℝ) * (((J : ℝ) + 1 / 2 - i) / 64) := by
    unfold Closure.Improvement.transitionRow Closure.Improvement.transitionRowAbs
    rw [ite_eq_left rfl]
    unfold incomingRow
    rw [hsl]
    ring
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ J := by exact_mod_cast h1
    linarith
  have hJ2 : (J : ℝ) - i ≤ 62 := by
    have : (J : ℝ) ≤ i + 62 := by exact_mod_cast h2
    linarith
  exact abs_le_of_link hs hs1 (by rw [hH]; nlinarith) (by rw [hH]; nlinarith) h

/-- Vertices of a selected outgoing transition link deviate by at most `11 s`. -/
theorem vdev_outgoingLink (I : Run P p S) (o : Fin 2) (ω : I.Ω) (j J : ℤ)
    (h1 : j - 63 + 1 ≤ J) (h2 : J ≤ j - 63 + 62) {ab : ℤ × ℤ} {q : SIPath}
    (hq : Closure.Output.tLink hPF hp hMoment hμ I o 1 j J
      (Closure.Improvement.transitionRow I 1 j J) ω = some (ab, q)) :
    ∀ v ∈ q.walk.support, |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ) := by
  intro v hv
  obtain ⟨a, b⟩ := ab
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hcol : Links.columnCoordinate I (Gauges.worldKey
      (if (1 : Fin 2) = 0 then WorldKind.incoming else WorldKind.outgoing) o (j • I.periods o)) J =
      (J : ℝ) - j :=
    Links.columnCoordinate_transitionWorld I o 1 j J
  have h := vdev_selectedLink hPF hp hMoment hμ I _ o j J _ ω hcol hq v hv
  have hH : Closure.Improvement.transitionRow I 1 j J - (I.plan.g.s : ℝ) * ((J : ℝ) - j) =
      (I.plan.g.s : ℝ) / 2 +
        10 * (I.plan.g.s : ℝ) * (1 - ((J : ℝ) + 1 / 2 - ((j - 63 : ℤ) : ℝ)) / 64) := by
    unfold Closure.Improvement.transitionRow Closure.Improvement.transitionRowAbs
    rw [ite_eq_right (by decide)]
    unfold outgoingRow
    rw [hsl]
    ring
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) - ((j - 63 : ℤ) : ℝ) := by
    have : (((j - 63 + 1 : ℤ)) : ℝ) ≤ J := by exact_mod_cast h1
    push_cast at this ⊢
    linarith
  have hJ2 : (J : ℝ) - ((j - 63 : ℤ) : ℝ) ≤ 62 := by
    have : (J : ℝ) ≤ ((j - 63 + 62 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  exact abs_le_of_link hs hs1 (by rw [hH]; nlinarith) (by rw [hH]; nlinarith) h

/-! ### The pieces -/

/-- **Primary walks** deviate by at most `12 s` on the cut and tracking events. -/
theorem primaryPath_vdev (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (i : ℤ) :
    ∀ v ∈ (Closure.Output.primaryPath hPF hp hMoment hμ I o i ω).support,
      |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ) := by
  intro v hv
  have hs := PilotPrimary.slope_pos I
  have hsup := congrArg (fun q : SIPath => q.walk.support)
    (primaryPath_eq_selected hPF hp hMoment hμ I o ω hB hW hcut i)
  simp only at hsup
  rw [hsup] at hv
  unfold Closure.Output.selectedPrimary selectPrimary at hv
  split_ifs at hv
  · exact totalPrimaryBaseline_support _ _ _ _ _ _ _ i
      (fun v => |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ))
      (fun m => by have := vdev_baseline_le I o _ hB m; linarith) v hv
  · exact totalPrimaryCrossing_support _ _ _ _ _ _ _ i _
      (fun v => |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ))
      (fun v => |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ)) (fun v h => by linarith)
      (vdev_baseline_le I o _ hB)
      (fun a b q hq => vdev_primaryLink hPF hp hMoment hμ I o ω i hq)
      (fun J x y m hxm hmy hx hy => vdev_arm_le I o (primaryWall I o J ω) J _ (hW J) hxm hmy hx hy)
      v hv

/-- **Incoming arrivals** deviate by at most `12 s` on the meeting and tracking events. -/
theorem incomingArrival_vdev (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hS : ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (i : ℤ)
    (hF : ∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω - Recipes.Primary.heightRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 63) ω) a b)
    {A} (hA : Closure.Output.incomingArrival hPF hp hMoment hμ I o i ω = some A) :
    ∀ v ∈ A.path.support, |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ) := by
  intro v hv
  have hs := PilotPrimary.slope_pos I
  obtain ⟨m, r, hroute, hsub⟩ := incomingArrival_route hPF hp hMoment hμ I o i ω hA
  exact incomingRoute_support hPF hp hMoment hμ I o i ω
    (fun v => |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ))
    (fun v => |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ)) (fun v h => by linarith)
    (fun J h1 h2 _ _ hq => vdev_incomingLink hPF hp hMoment hμ I o ω i J h1 h2 hq)
    (fun J x y m hxm hmy hx hy =>
      vdev_arm_le I o (transitionWall I o 0 i J ω) J _ (hTW 0 i J) hxm hmy hx hy)
    (vdev_baseline_le I o _ hB) (vdev_spare_le I o _ hS)
    (PilotPrimary.meetPair_spec _ _ _ _ _ _ hF).2.2.2.2
    (PilotPrimary.meetPair_spec _ _ _ _ _ _ hE).2.2.2.2 hroute v (hsub v hv)

/-- **Outgoing departures** deviate by at most `12 s` on the meeting and tracking events. -/
theorem outgoingDeparture_vdev (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hS : ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (j : ℤ)
    (hF : ∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)
    {A} (hA : Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω = some A) :
    ∀ v ∈ A.suffix.support, |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ) := by
  intro v hv
  have hs := PilotPrimary.slope_pos I
  obtain ⟨m, r, hroute, hsub⟩ := outgoingDeparture_route hPF hp hMoment hμ I o j ω hA
  exact outgoingRoute_support hPF hp hMoment hμ I o j ω
    (fun v => |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ))
    (fun v => |vdev I o v| ≤ 11 * (I.plan.g.s : ℝ)) (fun v h => by linarith)
    (fun J h1 h2 _ _ hq => vdev_outgoingLink hPF hp hMoment hμ I o ω j J h1 h2 hq)
    (fun J x y m hxm hmy hx hy =>
      vdev_arm_le I o (transitionWall I o 1 j J ω) J _ (hTW 1 j J) hxm hmy hx hy)
    (vdev_baseline_le I o _ hB) (vdev_spare_le I o _ hS)
    (PilotPrimary.meetPair_spec _ _ _ _ _ _ hF).2.2.2.2
    (PilotPrimary.meetPair_spec _ _ _ _ _ _ hE).2.2.2.2 hroute v (hsub v hv)

/-- **Every vertex of the aligned chain deviates by at most `12 s`**, on the cut, meeting and
tracking events. -/
theorem chain_vdev (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (ω : I.Ω)
    (hB : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hS : ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hTW : ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω)
    (hF0 : ∀ i : ℤ, ∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω - Recipes.Primary.heightRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 1) ω) a b)
    (hE0 : ∀ i : ℤ, ∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 63) ω) a b)
    (hF1 : ∀ j : ℤ, ∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b)
    (hE1 : ∀ j : ℤ, ∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)
    (j : ℤ) :
    |vdev I o ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex j)| ≤
      12 * (I.plan.g.s : ℝ) := by
  have hs := PilotPrimary.slope_pos I
  have hblock := blockPath_support
    (F := Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω)
    (L := Recipes.Output.clusterLength R) (Closure.Output.pieces hPF hp hMoment hμ I o ω)
    (Recipes.Output.clusterGap_ge R) Recipes.Output.one_le_transitionLength
    (Recipes.Output.transitionLength_lt_clusterMargin hR)
    (fun v => |vdev I o v| ≤ 12 * (I.plan.g.s : ℝ))
    (primaryPath_vdev hPF hp hMoment hμ I o ω hB hW hcut)
    (fun i hi => incomingArrival_vdev hPF hp hMoment hμ I o ω hB hS hTW i (hF0 i) (hE0 i)
      (Option.some_get hi.2).symm)
    (fun m => le_trans (vdev_spare_le I o (spareRoad I o ω) hS m) (by linarith))
    (fun i hi => outgoingDeparture_vdev hPF hp hMoment hμ I o ω hB hS hTW i (hF1 i) (hE1 i)
      (Option.some_get hi.2).symm)
  have hmem := SimpleGraph.Walk.getVert_mem_support
    ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).path
      (Roads.blockIndex (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths j))
    (j - Roads.blockStart (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths
      (Roads.blockIndex (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths j)).toNat
  have hv : (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex j ∈
      ((Closure.Output.pieces hPF hp hMoment hμ I o ω).blockPath
        (F := Recipes.Output.carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω)
        (L := Recipes.Output.clusterLength R) (Recipes.Output.clusterGap_ge R)
        Recipes.Output.one_le_transitionLength (Recipes.Output.transitionLength_lt_clusterMargin hR)
        ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary
          (Roads.blockIndex (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths j))).support :=
    mem_support_of_copy hmem
  exact hblock _ _ hv

/-- **Almost surely every vertex of the aligned chain lies within `14 s` of the line of slope
`s`**, given the cut event and the transition meeting windows. -/
theorem ae_chain_vertical_of (I : Run P p S) (hI : Closure.Improvement.Side I) (R : ℕ)
    (hR : 64 ≤ R) (M : ℝ) (o : Fin 2)
    (hcutAE : ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω)
    (hTAE : ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      (∃ a b, P1.windowMeeting (((k + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω - Recipes.Primary.heightRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 1) ω) a b) ∧
      (∃ a b, P1.windowMeeting (((k + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω - Recipes.Primary.heightRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 63) ω) a b) ∧
      (∃ a b, P1.windowMeeting (((k - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k - 63 + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 k) (k - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((k - 63 + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 k) (k - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 k) (k - 63 + 1) ω) a b) ∧
      (∃ a b, P1.windowMeeting (((k - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k - 63 + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 k) (k - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((k - 63 + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 k) (k - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 k) (k - 63 + 63) ω) a b)) :
    ∀ᵐ ω ∂I.Q F, ∀ j, |(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 1 -
        Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 0| ≤
      14 * (I.plan.g.s : ℝ) := by
  have hph := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have htw : ∀ᵐ ω ∂I.Q F, ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
    rw [ae_all_iff]
    intro side
    rw [ae_all_iff]
    intro i
    exact PilotPrimary.ae_wall_tracking I hPF o _ (i • I.periods o) hph
  filter_upwards [hcutAE, hTAE, PilotPrimary.ae_baseline_tracking I hPF o,
    PilotPrimary.ae_spare_tracking I hPF hI o, PilotPrimary.ae_primaryWall_tracking I hPF hI o,
    htw] with ω hcut hT hB hS hW hTW j
  have h := chain_vdev hPF hp hMoment hμ I R hR M o ω hB hS hW hTW hcut (fun k => (hT k).1)
    (fun k => (hT k).2.1) (fun k => (hT k).2.2.1) (fun k => (hT k).2.2.2) j
  have hs := PilotPrimary.slope_pos I
  exact h.trans (by linarith)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
