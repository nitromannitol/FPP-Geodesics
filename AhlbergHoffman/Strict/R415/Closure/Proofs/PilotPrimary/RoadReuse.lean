/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
import AhlbergHoffman.R418.Basic.Plane

/-! # The inserted baselines are the label roads

`Gauges.inputWorld I w r` reuses the copy's own completion `r.1.1` exactly when the copy's
tracking tube `Gauges.trackingEdges I r` is retained both there and in `w`. Every edge meeting
the tube (frame distance `s/1000` from the nominal line) has both endpoints within frame
distance `s/500` of that line once `‖frame‖/n ≤ s/1000` (`Side.fine`), hence within mesh height
`(s/500)/(1 - s) < 4s/1000` of the height of the copy's nominal origin. That height is `0` for
the primary baseline and `10 s` for the spare baseline (`Side.phase_divisor`, `Side.rows`), in
every world of orientation `o` whose start is a multiple of the improved period: the baseline
and spare completions, the primary world and every transition world.

This follows `Recipes/Primary/Anchored.lean` and `Displacement.lean`, extended to the transition
worlds and the spare copy.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Reuse of a completion -/

theorem road_eq_of_inputWorld_eq (I : Run P p S) {w w' : WorldKey}
    (r : RoadCopy I.periods I.plan.phaseSize)
    (h : Gauges.inputWorld I w r = Gauges.inputWorld I w' r) (ω : I.Ω) :
    Gauges.road I w r ω = Gauges.road I w' r ω := by
  unfold Gauges.road Gauges.roadAtPhase
  rw [h]

theorem inputWorld_self (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Gauges.inputWorld I r.1.1 r = r.1.1 := by
  unfold Gauges.inputWorld
  split_ifs <;> rfl

theorem inputWorld_of_subset (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize)
    (h : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    Gauges.inputWorld I w r = r.1.1 := by
  unfold Gauges.inputWorld
  rw [ite_eq_left h]

/-- A copy's road in a world retaining its whole tube is its road in its own completion. -/
theorem road_eq_own_of_subset (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize)
    (h : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) (ω : I.Ω) :
    Gauges.road I w r ω = Gauges.road I r.1.1 r ω :=
  road_eq_of_inputWorld_eq I r ((inputWorld_of_subset I w r h).trans (inputWorld_self I r).symm) ω

/-! ### The frame near a nominal line -/

/-- The improved direction of orientation `o`, as used by `Gauges.trackingEdges`. -/
def improvedDirection (I : Run P p S) (o : Fin 2) : Plane :=
  if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g

theorem slope_pos (I : Run P p S) : (0 : ℝ) < (I.plan.g.s : ℝ) := by
  exact_mod_cast I.plan.g.s_pos

theorem slope_lt (I : Run P p S) : (I.plan.g.s : ℝ) < 1 / 4 :=
  Deterministic.Slots.geometry_s_lt_real I.plan.g

/-- Each `(A, B)` coordinate is controlled by the plan frame: `|ξ_i| ≤ ‖frame v‖/(1 - s)`. -/
theorem abs_abFrame_le (I : Run P p S) (v : Plane) (i : Fin 2) :
    |abFrame I.plan.g v i| ≤ ‖I.plan.g.frame v‖ / (1 - (I.plan.g.s : ℝ)) := by
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  set s : ℝ := (I.plan.g.s : ℝ) with hs
  set z := I.plan.g.frame v with hzdef
  have hz0 : |z 0| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z 0
  have hz1 : |z 1| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z 1
  have hden : 0 < 1 - s ^ 2 := by nlinarith
  have key : ∀ a b : ℝ, |a| ≤ ‖z‖ → |b| ≤ ‖z‖ →
      |(a - s * b) / (1 - s ^ 2)| ≤ ‖z‖ / (1 - s) := by
    intro a b ha hb
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by linarith)]
    have hab : |a - s * b| ≤ ‖z‖ + s * ‖z‖ := by
      calc |a - s * b| ≤ |a| + |s * b| := abs_sub _ _
        _ = |a| + s * |b| := by rw [abs_mul, abs_of_pos hs0]
        _ ≤ ‖z‖ + s * ‖z‖ := add_le_add ha (mul_le_mul_of_nonneg_left hb hs0.le)
    have h1s : 0 ≤ 1 - s := by linarith
    calc |a - s * b| * (1 - s) ≤ (‖z‖ + s * ‖z‖) * (1 - s) :=
          mul_le_mul_of_nonneg_right hab h1s
      _ = ‖z‖ * (1 - s ^ 2) := by ring
  fin_cases i
  · show |abFrame I.plan.g v 0| ≤ _
    rw [abFrame_zero]
    exact key _ _ hz0 hz1
  · show |abFrame I.plan.g v 1| ≤ _
    rw [abFrame_one]
    exact key _ _ hz1 hz0

theorem abFrame_improvedDirection_transverse (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (improvedDirection I o) (Gauges.transverse o) = 0 := by
  fin_cases o
  · show abFrame I.plan.g (improvedDirection I 0) 1 = 0
    simp only [improvedDirection, ↓reduceIte, abFrame_directionA]
    simp
  · show abFrame I.plan.g (improvedDirection I 1) 0 = 0
    simp only [improvedDirection, one_ne_zero, ↓reduceIte, abFrame_directionB]
    simp

theorem toPlane_periods (I : Run P p S) (o : Fin 2) :
    toPlane (I.periods o) = (I.n : ℝ) • improvedDirection I o := by
  fin_cases o
  · exact Classical.choose_spec I.roads.2.1.period_lattice
  · exact Classical.choose_spec I.roads.2.2.period_lattice

/-- Integer multiples of the improved period have mesh height zero. -/
theorem abFrame_periods_transverse (I : Run P p S) (o : Fin 2) (k : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (k • I.periods o)) (Gauges.transverse o) = 0 := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [R418.toPlane_zsmul, toPlane_periods, smul_smul, smul_smul, map_smul, Pi.smul_apply,
    abFrame_improvedDirection_transverse, smul_zero]

/-- The mesh height of a point in a world of orientation `o` with start `z`. -/
theorem meshPoint_snd_worldKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (x : Plane) :
    (Gauges.meshPoint I (Gauges.worldKey kind o z) x).2 =
      abFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane z)) (Gauges.transverse o) := by
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey]

/-- Both endpoints of an edge meeting a tube lie within frame distance `s/500` of its line. -/
theorem tube_endpoints (I : Run P p S)
    (hfine : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) ≤ (I.plan.g.s : ℝ) / 1000)
    (N : ℤ × ℤ) (d : Plane) {x y : ℤ × ℤ} (hadj : grid.Adj x y) {t : ℝ} {θ : unitInterval}
    (ht : ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y - toPlane N) - t • d)‖ ≤
        (I.plan.g.s : ℝ) / 1000) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (toPlane x - toPlane N) - t • d)‖ ≤
        (I.plan.g.s : ℝ) / 500 ∧
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (toPlane y - toPlane N) - t • d)‖ ≤
        (I.plan.g.s : ℝ) / 500 := by
  have hn : (0 : ℝ) < I.n := by exact_mod_cast I.n.pos
  have hθ0 : 0 ≤ (θ : ℝ) := θ.2.1
  have hθ1 : (θ : ℝ) ≤ 1 := θ.2.2
  have hxy : ‖toPlane x - toPlane y‖ = 1 := by
    rw [norm_sub_rev]
    exact Roads.norm_toPlane_sub_of_adj hadj
  set L : Plane →L[ℝ] (Fin 2 → ℝ) := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)) with hLdef
  have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
  set A : Plane := (1 / (I.n : ℝ)) • ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y -
    toPlane N) - t • d with hAdef
  have hA : ‖L A‖ ≤ (I.plan.g.s : ℝ) / 1000 := ht
  have hstep (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (I.n : ℝ)) (v : Plane) (hv : ‖v‖ = 1) :
      ‖L (A + c • v)‖ ≤ (I.plan.g.s : ℝ) / 500 := by
    rw [map_add]
    have h1 : ‖L (c • v)‖ ≤ ‖L‖ * c := by
      calc ‖L (c • v)‖ ≤ ‖L‖ * ‖c • v‖ := L.le_opNorm _
        _ = ‖L‖ * c := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hc0]
    have h2 : ‖L‖ * c ≤ ‖L‖ / (I.n : ℝ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hc1 hL0
    calc ‖L A + L (c • v)‖ ≤ ‖L A‖ + ‖L (c • v)‖ := norm_add_le _ _
      _ ≤ (I.plan.g.s : ℝ) / 1000 + (I.plan.g.s : ℝ) / 1000 := by linarith
      _ = (I.plan.g.s : ℝ) / 500 := by ring
  have hinv : 0 ≤ 1 / (I.n : ℝ) := by positivity
  have hc1 : (1 / (I.n : ℝ)) * (θ : ℝ) ≤ 1 / (I.n : ℝ) := by nlinarith
  have hc2 : (1 / (I.n : ℝ)) * (1 - (θ : ℝ)) ≤ 1 / (I.n : ℝ) := by nlinarith
  constructor
  · have e : (1 / (I.n : ℝ)) • (toPlane x - toPlane N) - t • d =
        A + ((1 / (I.n : ℝ)) * (θ : ℝ)) • (toPlane x - toPlane y) := by
      simp only [hAdef]
      module
    rw [e]
    exact hstep _ (by positivity) hc1 _ hxy
  · have e : (1 / (I.n : ℝ)) • (toPlane y - toPlane N) - t • d =
        A + ((1 / (I.n : ℝ)) * (1 - (θ : ℝ))) • (toPlane y - toPlane x) := by
      simp only [hAdef]
      module
    rw [e]
    refine hstep _ (by nlinarith) hc2 _ ?_
    rw [norm_sub_rev]
    exact hxy

/-- A point within frame distance `s/500` of the improved line through `N` has mesh height within
`4s/1000` of the height of `N`, in every world of orientation `o`. -/
theorem abs_meshPoint_sub_le (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z N : ℤ × ℤ)
    (x : Plane) (t : ℝ)
    (h : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (x - toPlane N) - t • improvedDirection I o)‖ ≤
      (I.plan.g.s : ℝ) / 500) :
    |(Gauges.meshPoint I (Gauges.worldKey kind o z) x).2 -
        abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (N - z)) (Gauges.transverse o)| ≤
      4 * ((I.plan.g.s : ℝ) / 1000) := by
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  set v : Plane := (1 / (I.n : ℝ)) • (x - toPlane N) - t • improvedDirection I o with hvdef
  have hsplit : (1 / (I.n : ℝ)) • (x - toPlane z) =
      v + t • improvedDirection I o + (1 / (I.n : ℝ)) • toPlane (N - z) := by
    rw [R418.toPlane_sub, hvdef]
    module
  rw [meshPoint_snd_worldKey, hsplit, map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, abFrame_improvedDirection_transverse, smul_zero, add_zero, add_sub_cancel_right]
  refine (abs_abFrame_le I v _).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Retained regions -/

theorem mem_retained_of (I : Run P p S) (w : WorldKey) (e : Edge) {x y : ℤ × ℤ}
    (hxy : e.1 = s(x, y)) (hx : toPlane x ∈ Gauges.retainedRegion I w)
    (hy : toPlane y ∈ Gauges.retainedRegion I w) : e ∈ Gauges.retained I w := by
  intro a b hab
  rw [hxy] at hab
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    subst h2
    exact ⟨hx, hy⟩
  · subst h1
    subst h2
    exact ⟨hy, hx⟩

theorem retainedRegion_primary (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) (x : Plane)
    (h : |(Gauges.meshPoint I (Gauges.worldKey WorldKind.primary o z) x).2| ≤
      3 * (I.plan.g.s : ℝ)) :
    x ∈ Gauges.retainedRegion I (Gauges.worldKey WorldKind.primary o z) := by
  have h0 : (Gauges.worldKey WorldKind.primary o z).1 = WorldKind.primary := rfl
  simp only [Gauges.retainedRegion, h0, ↓reduceIte]
  exact h

theorem retainedRegion_primaryBaseline (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) (x : Plane)
    (h : |(Gauges.meshPoint I (Gauges.worldKey WorldKind.primaryBaseline o z) x).2| ≤
      4 * ((I.plan.g.s : ℝ) / 1000)) :
    x ∈ Gauges.retainedRegion I (Gauges.worldKey WorldKind.primaryBaseline o z) := by
  have h0 : (Gauges.worldKey WorldKind.primaryBaseline o z).1 = WorldKind.primaryBaseline := rfl
  have h1 : WorldKind.primaryBaseline ≠ WorldKind.primary := by decide
  have h2 : ¬(WorldKind.primaryBaseline = WorldKind.spare ∨
      WorldKind.primaryBaseline = WorldKind.spareBaseline) := by decide
  simp only [Gauges.retainedRegion, h0, h1, h2, ↓reduceIte]
  exact h

theorem retainedRegion_spareBaseline (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) (x : Plane)
    (h : |(Gauges.meshPoint I (Gauges.worldKey WorldKind.spareBaseline o z) x).2 -
      10 * (I.plan.g.s : ℝ)| ≤ 4 * ((I.plan.g.s : ℝ) / 1000)) :
    x ∈ Gauges.retainedRegion I (Gauges.worldKey WorldKind.spareBaseline o z) := by
  have h0 : (Gauges.worldKey WorldKind.spareBaseline o z).1 = WorldKind.spareBaseline := rfl
  have h1 : WorldKind.spareBaseline ≠ WorldKind.primary := by decide
  simp only [Gauges.retainedRegion, h0, h1, ↓reduceIte]
  exact h

theorem retainedRegion_transition (I : Run P p S) (o side : Fin 2) (i : ℤ) (x : Plane)
    (h : -3 * (I.plan.g.s : ℝ) ≤ (Gauges.meshPoint I (transitionKey I o side i) x).2 ∧
      (Gauges.meshPoint I (transitionKey I o side i) x).2 ≤ 13 * (I.plan.g.s : ℝ)) :
    x ∈ Gauges.retainedRegion I (transitionKey I o side i) := by
  have hk : (transitionKey I o side i).1 = WorldKind.incoming ∨
      (transitionKey I o side i).1 = WorldKind.outgoing := by
    change (if side = 0 then WorldKind.incoming else WorldKind.outgoing) = WorldKind.incoming ∨
      (if side = 0 then WorldKind.incoming else WorldKind.outgoing) = WorldKind.outgoing
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with hk | hk
  · have h1 : WorldKind.incoming ≠ WorldKind.primary := by decide
    have h2 : ¬(WorldKind.incoming = WorldKind.spare ∨
        WorldKind.incoming = WorldKind.spareBaseline) := by decide
    have h3 : WorldKind.incoming ≠ WorldKind.primaryBaseline := by decide
    simp only [Gauges.retainedRegion, hk, h1, h2, h3, ↓reduceIte]
    exact h
  · have h1 : WorldKind.outgoing ≠ WorldKind.primary := by decide
    have h2 : ¬(WorldKind.outgoing = WorldKind.spare ∨
        WorldKind.outgoing = WorldKind.spareBaseline) := by decide
    have h3 : WorldKind.outgoing ≠ WorldKind.primaryBaseline := by decide
    simp only [Gauges.retainedRegion, hk, h1, h2, h3, ↓reduceIte]
    exact h

theorem transitionKey_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    transitionKey I o side i = Gauges.worldKey
      (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o (i • I.periods o) := rfl

/-! ### The tube is retained -/

/-- A tracking tube is retained in a world of orientation `o` whenever the world's region
contains every point within mesh height `4s/1000` of the height `c` of the copy's nominal
origin. -/
theorem trackingEdges_subset (I : Run P p S)
    (hfine : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) ≤ (I.plan.g.s : ℝ) / 1000)
    (r : RoadCopy I.periods I.plan.phaseSize) (o : Fin 2)
    (ho : Gauges.copyOrientation I r = o) (kind : WorldKind) (z : ℤ × ℤ) (c : ℝ)
    (hc : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Gauges.nominalOrigin I r - z))
      (Gauges.transverse o) = c)
    (hR : ∀ x : Plane, |(Gauges.meshPoint I (Gauges.worldKey kind o z) x).2 - c| ≤
      4 * ((I.plan.g.s : ℝ) / 1000) → x ∈ Gauges.retainedRegion I (Gauges.worldKey kind o z)) :
    Gauges.trackingEdges I r ⊆ Gauges.retained I (Gauges.worldKey kind o z) := by
  rintro e ⟨x, y, hexy, t, θ, ht⟩
  have hadj : grid.Adj x y := by
    have h2 := e.2
    rw [hexy] at h2
    exact h2
  have hdir : (if Gauges.copyOrientation I r = 0 then Roads.directionA I.plan.g
      else Roads.directionB I.plan.g) = improvedDirection I o := by
    rw [ho]
    rfl
  rw [hdir] at ht
  obtain ⟨hx, hy⟩ := tube_endpoints I hfine (Gauges.nominalOrigin I r) _ hadj ht
  have hx' := abs_meshPoint_sub_le I kind o z _ (toPlane x) t hx
  have hy' := abs_meshPoint_sub_le I kind o z _ (toPlane y) t hy
  rw [hc] at hx' hy'
  exact mem_retained_of I _ e hexy (hR _ hx') (hR _ hy')

/-! ### Nominal origins of the two baselines -/

theorem out_mk_eq (d x : ℤ × ℤ) :
    ∃ t : ℤ, Quotient.out (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples d) =
      x + t • d := by
  have h := QuotientAddGroup.eq.mp
    (Quotient.out_eq (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples d))
  obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨-t, ?_⟩
  rw [neg_smul, ht]
  abel

theorem normalizedPosition_eq (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) :
    ∃ k : ℤ, Gauges.normalizedPosition I o z = z + k • I.periods o := by
  refine ⟨-⌊if o = 0 then (Gauges.periodCoordinates I z).1
    else (Gauges.periodCoordinates I z).2⌋, ?_⟩
  unfold Gauges.normalizedPosition
  rw [neg_smul, ← sub_eq_add_neg]

theorem offsetVector_zero (I : Run P p S) (z : ℤ × ℤ) :
    Gauges.offsetVector I z ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
  simp [Gauges.offsetVector]

/-- The nominal origin of a copy of orientation `o`, offset `0` and position class `x`. -/
theorem nominalOrigin_of_class (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ)
    (r : RoadCopy I.periods I.plan.phaseSize) (h1 : r.1.2.1 = ⟨0, I.plan.phaseSize.pos⟩)
    (h2 : r.2 = if o = 0 then .inl (QuotientAddGroup.mk x) else .inr (QuotientAddGroup.mk x)) :
    ∃ k : ℤ, Gauges.nominalOrigin I r = x + k • I.periods o := by
  unfold Gauges.nominalOrigin Gauges.copyOrigin
  rw [h1, offsetVector_zero, add_zero, h2]
  fin_cases o
  · obtain ⟨t, ht⟩ := out_mk_eq (I.periods 0) x
    obtain ⟨k, hk⟩ := normalizedPosition_eq I 0
      (Quotient.out (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 0)))
    refine ⟨t + k, ?_⟩
    show Gauges.normalizedPosition I 0 (Quotient.out
      (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 0))) =
        x + (t + k) • I.periods 0
    rw [hk, ht, add_smul, add_assoc]
  · obtain ⟨t, ht⟩ := out_mk_eq (I.periods 1) x
    obtain ⟨k, hk⟩ := normalizedPosition_eq I 1
      (Quotient.out (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 1)))
    refine ⟨t + k, ?_⟩
    show Gauges.normalizedPosition I 1 (Quotient.out
      (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 1))) =
        x + (t + k) • I.periods 1
    rw [hk, ht, add_smul, add_assoc]

theorem copyOrientation_baselineCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrientation I (baselineCopy I o) = o := by
  fin_cases o <;> rfl

theorem copyOrientation_spareCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrientation I (spareCopy I o) = o := by
  fin_cases o <;> rfl

theorem nominalOrigin_baselineCopy (I : Run P p S) (o : Fin 2) :
    ∃ k : ℤ, Gauges.nominalOrigin I (baselineCopy I o) = k • I.periods o := by
  obtain ⟨k, hk⟩ := nominalOrigin_of_class I o 0 (baselineCopy I o) rfl rfl
  exact ⟨k, by rw [hk, zero_add]⟩

theorem nominalOrigin_spareCopy (I : Run P p S) (o : Fin 2) :
    ∃ k : ℤ, Gauges.nominalOrigin I (spareCopy I o) = spareOrigin I o + k • I.periods o :=
  nominalOrigin_of_class I o (spareOrigin I o) (spareCopy I o) rfl rfl

/-! ### The heights `0` and `10 s` -/

/-- The primary baseline's nominal origin has height `0` in a world with periodic start. -/
theorem baseline_height (I : Run P p S) (o : Fin 2) (i : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) •
      toPlane (Gauges.nominalOrigin I (baselineCopy I o) - i • I.periods o))
      (Gauges.transverse o) = 0 := by
  obtain ⟨k, hk⟩ := nominalOrigin_baselineCopy I o
  rw [hk, ← sub_smul]
  exact abFrame_periods_transverse I o (k - i)

/-- Under `phase_divisor` and `rows`, `sNumerator / m = s` exactly. -/
theorem sNumerator_eq (I : Run P p S) (hI : Closure.Improvement.Side I) :
    (Recipes.Primary.sNumerator I : ℝ) =
      (I.plan.g.s : ℝ) * ((I.plan.phaseSize : ℕ) : ℝ) := by
  obtain ⟨q, hq⟩ := hI.rows
  have hfl : Recipes.Primary.sNumerator I = 128 * q := by
    unfold Recipes.Primary.sNumerator
    rw [hq]
    exact_mod_cast Int.floor_intCast (128 * q)
  have hq' : ((I.plan.g.s * ((I.plan.phaseSize : ℕ) : ℚ) : ℚ) : ℝ) = ((128 * q : ℤ) : ℝ) := by
    rw [hq]
    push_cast
    ring
  rw [hfl, ← hq']
  push_cast
  ring

/-- The spare baseline's nominal origin has height `10 s` in a world with periodic start. -/
theorem spare_height (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) •
      toPlane (Gauges.nominalOrigin I (spareCopy I o) - i • I.periods o))
      (Gauges.transverse o) = 10 * (I.plan.g.s : ℝ) := by
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  obtain ⟨k, hk⟩ := nominalOrigin_spareCopy I o
  have hsplit : Gauges.nominalOrigin I (spareCopy I o) - i • I.periods o =
      spareOrigin I o + (k - i) • I.periods o := by
    rw [hk, sub_smul]
    abel
  have hB : abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I o))
      (Gauges.transverse o) = 1 := by
    fin_cases o
    · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 0)) 1 = 1
      simp only [Recipes.Primary.geometry, ↓reduceIte, abFrame_directionB]
      simp
    · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 1)) 0 = 1
      simp only [Recipes.Primary.geometry, one_ne_zero, ↓reduceIte,
        Recipes.Primary.directionB_swapGeometry, abFrame_directionA]
      simp
  rw [hsplit, R418.toPlane_add, smul_add, map_add, Pi.add_apply,
    abFrame_periods_transverse I o (k - i), add_zero]
  unfold spareOrigin
  rw [R418.toPlane_zsmul, Recipes.Primary.toPlane_phaseStep I o hPE, smul_smul, smul_smul,
    map_smul, Pi.smul_apply, hB, smul_eq_mul, mul_one]
  push_cast
  rw [sNumerator_eq I hI]
  field_simp

/-! ### Assembly -/

theorem baseline_tube_own (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    Gauges.trackingEdges I (baselineCopy I o) ⊆ Gauges.retained I (baselineCopy I o).1.1 := by
  have h := trackingEdges_subset I hI.fine (baselineCopy I o) o
    (copyOrientation_baselineCopy I o) WorldKind.primaryBaseline 0 0
    (by simpa only [zero_smul] using baseline_height I o 0)
    (fun x hx => retainedRegion_primaryBaseline I o 0 x (by simpa only [sub_zero] using hx))
  exact h

theorem baseline_tube_primary (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    Gauges.trackingEdges I (baselineCopy I o) ⊆ Gauges.retained I (primaryKey o) := by
  have hs0 := slope_pos I
  exact trackingEdges_subset I hI.fine (baselineCopy I o) o
    (copyOrientation_baselineCopy I o) WorldKind.primary 0 0
    (by simpa only [zero_smul] using baseline_height I o 0)
    (fun x hx => retainedRegion_primary I o 0 x (by
      rw [sub_zero] at hx
      linarith))

theorem baseline_tube_transition (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o side : Fin 2) (i : ℤ) :
    Gauges.trackingEdges I (baselineCopy I o) ⊆ Gauges.retained I (transitionKey I o side i) := by
  have hs0 := slope_pos I
  rw [transitionKey_eq]
  refine trackingEdges_subset I hI.fine (baselineCopy I o) o
    (copyOrientation_baselineCopy I o) _ (i • I.periods o) 0 (baseline_height I o i)
    (fun x hx => ?_)
  rw [← transitionKey_eq]
  rw [← transitionKey_eq, sub_zero] at hx
  apply retainedRegion_transition
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]

theorem spare_tube_own (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    Gauges.trackingEdges I (spareCopy I o) ⊆ Gauges.retained I (spareCopy I o).1.1 :=
  trackingEdges_subset I hI.fine (spareCopy I o) o
    (copyOrientation_spareCopy I o) WorldKind.spareBaseline 0 _
    (by simpa only [zero_smul] using spare_height I hI o 0)
    (fun x hx => retainedRegion_spareBaseline I o 0 x hx)

theorem spare_tube_transition (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o side : Fin 2) (i : ℤ) :
    Gauges.trackingEdges I (spareCopy I o) ⊆ Gauges.retained I (transitionKey I o side i) := by
  have hs0 := slope_pos I
  rw [transitionKey_eq]
  refine trackingEdges_subset I hI.fine (spareCopy I o) o
    (copyOrientation_spareCopy I o) _ (i • I.periods o) _ (spare_height I hI o i)
    (fun x hx => ?_)
  rw [← transitionKey_eq]
  rw [← transitionKey_eq] at hx
  apply retainedRegion_transition
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]

/-- The fresh spare comparison retains exactly the generating spare band, by the identical
retained-region formula. -/
theorem retained_spareComparison (I : Run P p S) (o : Fin 2) :
    Gauges.retained I (spareComparisonKey o) = Gauges.retained I (spareKey o) := by
  simp [Gauges.retained, Gauges.retainedRegion, spareComparisonKey, spareKey,
    Gauges.worldKey, Gauges.meshPoint, Gauges.orientation, Gauges.origin,
    WorldKind.spare, WorldKind.primary, WorldKind.spareBaseline]

/-- The labeled spare in its fresh comparison is the preserved spare road. -/
theorem spare_comparison_reuse (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) (ω : I.Ω) :
    Gauges.road I (spareComparisonKey o) (spareCopy I o) ω = spareRoad I o ω := by
  apply road_eq_own_of_subset
  rw [retained_spareComparison]
  exact Set.subset_inter (spare_tube_own I hI o) (spare_tube_own I hI o)

/-- **I3.** The label roads of the inserted baselines are the baselines themselves. -/
theorem road_reuse (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (ω : I.Ω) :
    Gauges.road I (primaryKey o) (baselineCopy I o) ω = baselineRoad I o ω ∧
      ∀ side i, Gauges.road I (transitionKey I o side i) (baselineCopy I o) ω =
          baselineRoad I o ω ∧
        Gauges.road I (transitionKey I o side i) (spareCopy I o) ω = spareRoad I o ω := by
  refine ⟨road_eq_own_of_subset I _ _
    (Set.subset_inter (baseline_tube_own I hI o) (baseline_tube_primary I hI o)) ω,
    fun side i => ⟨road_eq_own_of_subset I _ _
      (Set.subset_inter (baseline_tube_own I hI o) (baseline_tube_transition I hI o side i)) ω,
    road_eq_own_of_subset I _ _
      (Set.subset_inter (spare_tube_own I hI o) (spare_tube_transition I hI o side i)) ω⟩⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
