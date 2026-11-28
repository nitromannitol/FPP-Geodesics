/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExteriorMerge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessTransport
import Mathlib.Tactic

/-! # The corridor grid on merged samples

On the merged sample `merge (observed)ᶜ x y` with the template phases `π`, every coordinate off the
observed set is that of `x` (`merge_eq_of_not_observed`), every phase is `π`'s, so every copy has
the same phase and displacement. The corridors lie halfway between sparse sites: a coordinate whose
cell is within `ε` of a corridor's transverse index is at transverse distance `≥ Sp/2 − ε − 1` from
every site, hence outside every test box (`not_observed_of_row`, `not_observed_of_col`).
* Roads: the tube inputs of every window of a corridor road are within `22` of its index
  (the tube estimates), so `AdmissibleRoad.locality` gives a window shift on every
  window (`worldRoad_windowShift`); normalized roads agreeing on all windows are equal
  (`eq_of_windowShift`). This is exact, for every pair.
* Meetings: functions of the two roads and of their center levels (the phases).
* Marked gauges: their registration squares (radius `phasedRadius`) lie within
  `phasedRadius + 3` of the index (`phasedGauge_congr_access`).
* Raw costs and interpolated gauges read the weights on the road's edges; when the road of `x`
  tracks its nominal line (`ComparisonTracked`, `WallTracked`), these edges are within `2` of the
  index (`cell_envCoord`), so the weights agree.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Merged samples -/

section Merge

variable (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
  (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω)

/-- Off the observed set the merged sample with the template phases is the first sample's. -/
theorem merge_eq_of_not_observed {q : I.Coord}
    (hq : q ∉ RealizedAccess.observed D I o ty Sp v) :
    withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y) q = withPhases I π x q := by
  rcases q with e | r | k
  · show merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y (.inl e) = x (.inl e)
    exact ite_eq_left (show _ ∈ (RealizedAccess.observed D I o ty Sp v)ᶜ from hq)
  · show merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y (.inr (.inl r)) = x (.inr (.inl r))
    exact ite_eq_left (show _ ∈ (RealizedAccess.observed D I o ty Sp v)ᶜ from hq)
  · rfl

theorem merge_phase_eq (r : RoadCopy I.periods I.plan.phaseSize) :
    Gauges.phase I r (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) =
      Gauges.phase I r (withPhases I π x) :=
  PilotAccess.phase_congr_set I r (fun q hq => by obtain ⟨-, rfl⟩ := hq; rfl)

theorem merge_displacement_eq (r : RoadCopy I.periods I.plan.phaseSize) :
    Gauges.displacement I r (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) =
      Gauges.displacement I r (withPhases I π x) := by
  unfold Gauges.displacement
  rw [merge_phase_eq]

theorem merge_centerLevel_eq (l : RoadLabel) (c : ℤ × ℤ) :
    RealizedAccess.centerLevel I o l c
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) =
      RealizedAccess.centerLevel I o l c (withPhases I π x) := by
  unfold RealizedAccess.centerLevel
  rw [merge_displacement_eq]

end Merge

/-! ### Cells transversally far from the sites -/

theorem sp_far_aux {Sp h B : ℝ} (hSp : Sp = 2 * h) (hh : 0 ≤ h) (k : ℤ)
    (hm : |Sp * k - h| ≤ B) (hB : B < h) : False := by
  rw [abs_le] at hm
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have : Sp * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hk'
    linarith [hm.1]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Sp ≤ Sp * (k : ℝ) := by nlinarith
    linarith [hm.2]

/-- **A cell transversally near an `A`-corridor row is unobserved.** -/
theorem not_observed_of_row (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1)) (k : ℤ)
    {q : I.Coord} {ε : ℝ}
    (hc : |((RealizedAccess.cell I o q).2 : ℝ) -
      (((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * k - 100 * ((tR : ℝ) + 1))| ≤ ε)
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + ε + 1 ≤ 100 * ((tR : ℝ) + 1)) :
    q ∉ RealizedAccess.observed D I o ty Sp v := by
  rintro ⟨-, w', hw'⟩
  have hbox := (mem_cellBox.1 hw'.1).2
  have hzv := siteVec_sparseSite Sp v w'
  have hz2 : ((siteVec (sparseSite Sp v w')).2 : ℝ) =
      ((v 1 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w' 1 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hb : |((RealizedAccess.cell I o q).2 : ℝ) - ((siteVec (sparseSite Sp v w')).2 : ℝ)| ≤
      ((ty.box + D.margin : ℕ) : ℝ) := by
    have : (((RealizedAccess.cell I o q).2 - (siteVec (sparseSite Sp v w')).2 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).2 : ℝ) - ((siteVec (sparseSite Sp v w')).2 : ℝ) := by
      push_cast; ring
    rw [← this]
    exact_mod_cast hbox
  rw [hz2] at hb
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by rw [hSp]; push_cast; ring
  refine sp_far_aux hSpR (by positivity) (k - siteCoord w' 1)
    (B := ((ty.box + D.margin : ℕ) : ℝ) + ε) ?_ (by linarith)
  rw [Int.cast_sub]
  rw [abs_le] at hc hb ⊢
  constructor <;> nlinarith [hc.1, hc.2, hb.1, hb.2]

/-- **A cell transversally near a `B`-corridor column is unobserved.** -/
theorem not_observed_of_col (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1)) (k : ℤ)
    {q : I.Coord} {ε : ℝ}
    (hc : |((RealizedAccess.cell I o q).1 : ℝ) -
      (((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * k - 100 * ((tR : ℝ) + 1))| ≤ ε)
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + ε + 1 ≤ 100 * ((tR : ℝ) + 1)) :
    q ∉ RealizedAccess.observed D I o ty Sp v := by
  rintro ⟨-, w', hw'⟩
  have hbox := (mem_cellBox.1 hw'.1).1
  have hzv := siteVec_sparseSite Sp v w'
  have hz1 : ((siteVec (sparseSite Sp v w')).1 : ℝ) =
      ((v 0 : ℕ) : ℝ) + ((Sp : ℕ) : ℝ) * (siteCoord w' 0 : ℝ) := by
    rw [hzv]; push_cast; ring
  have hb : |((RealizedAccess.cell I o q).1 : ℝ) - ((siteVec (sparseSite Sp v w')).1 : ℝ)| ≤
      ((ty.box + D.margin : ℕ) : ℝ) := by
    have : (((RealizedAccess.cell I o q).1 - (siteVec (sparseSite Sp v w')).1 : ℤ) : ℝ) =
        ((RealizedAccess.cell I o q).1 : ℝ) - ((siteVec (sparseSite Sp v w')).1 : ℝ) := by
      push_cast; ring
    rw [← this]
    exact_mod_cast hbox
  rw [hz1] at hb
  have hSpR : ((Sp : ℕ) : ℝ) = 2 * (100 * ((tR : ℝ) + 1)) := by rw [hSp]; push_cast; ring
  refine sp_far_aux hSpR (by positivity) (k - siteCoord w' 0)
    (B := ((ty.box + D.margin : ℕ) : ℝ) + ε) ?_ (by linarith)
  rw [Int.cast_sub]
  rw [abs_le] at hc hb ⊢
  constructor <;> nlinarith [hc.1, hc.2, hb.1, hb.2]

/-- The first cell coordinate is the floor of the first mesh coordinate. -/
theorem abs_cell1_sub_le (I : Run P p S) (o : Fin 2) (q : I.Coord) {c ε : ℝ}
    (h : |PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0 - c| ≤ ε) :
    |((RealizedAccess.cell I o q).1 : ℝ) - c| ≤ ε + 1 := by
  rw [PilotAccess.cell_eq_floor]
  have f1 := Int.floor_le (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0)
  have f2 := Int.lt_floor_add_one (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The second cell coordinate is the floor of the second mesh coordinate. -/
theorem abs_cell2_sub_le (I : Run P p S) (o : Fin 2) (q : I.Coord) {c ε : ℝ}
    (h : |PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1 - c| ≤ ε) :
    |((RealizedAccess.cell I o q).2 : ℝ) - c| ≤ ε + 1 := by
  rw [PilotAccess.cell_eq_floor]
  have f1 := Int.floor_le (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1)
  have f2 := Int.lt_floor_add_one (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-! ### Tube inputs of a road window -/

theorem copy_hdir (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) :
    Recipes.Integrator.LinkCoding.MomentEstimates.comparisonFrame I o (Recipes.Integrator.LocalComparison.direction I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) = Pi.single (PilotAccess.labAxis ℓ) 1 := by
  rw [← PilotAccess.copyDirection_eq_direction]
  exact PilotAccess.comparisonFrame_copyDirection I o ℓ

/-- The weight coordinate of a tube edge of a window, shifted by `z`, is within `21` of the
window's nominal points in mesh coordinates. -/
theorem tube_edge_meshV (I : Run P p S) (hfine : PilotAccess.Fine I) (o : Fin 2) (ℓ : RoadLabel)
    (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) {a b : ℝ} {e : Edge}
    (he : e ∈ Recipes.Integrator.LinkCoding.MomentEstimates.localityEdges I (Recipes.Integrator.LocalComparison.direction I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) a b) :
    ∃ t : ℝ, ∀ i : Fin 2, |PilotAccess.meshV I o (Gauges.primitiveLocation I
        (World.environmentCoordinate T w (Bridge.edgeShift z e))) i -
      PilotAccess.meshV I o (toPlane z) i -
        t * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 21 := by
  obtain ⟨x₁, y₁, hxy, θ, t, -, htube⟩ := he
  have hadj : grid.Adj x₁ y₁ := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
  refine ⟨t, fun i => ?_⟩
  rw [PilotAccess.location_envCoord, Output.edgeMidpoint_edgeShift, PilotAccess.meshV_add,
    PilotReplacement.edgeMidpoint_eq e hxy]
  have h1 := PilotAccess.meshV_near I o (copy_hdir I o ℓ) htube i
  have h2 := PilotAccess.abs_meshV_le_fine I hfine o ((1 / 2 : ℝ) • (toPlane x₁ + toPlane y₁) -
    ((1 - (θ : ℝ)) • toPlane x₁ + (θ : ℝ) • toPlane y₁)) i
  have h3 := Recipes.Integrator.LinkCoding.MomentEstimates.midpoint_sub_segment_norm_le_one hadj θ
  rw [PilotAccess.meshV_sub] at h2
  simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- A tube seed of a window, shifted by `z`, is within `20` of the window's nominal points. -/
theorem tube_seed_meshV (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) {a b : ℝ} {i : I.U.Index}
    (hi : i ∈ Recipes.Integrator.LinkCoding.MomentEstimates.localityPrivate I (Recipes.Integrator.LocalComparison.direction I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) a b) :
    ∃ t : ℝ, ∀ j : Fin 2, |PilotAccess.meshV I o (Gauges.primitiveLocation I
        (.inr (.inl (r, I.U.shift z i)) : I.Coord)) j - PilotAccess.meshV I o (toPlane z) j -
        t * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) j| ≤ 21 := by
  obtain ⟨t, -, htube⟩ := hi
  refine ⟨t, fun j => ?_⟩
  change |PilotAccess.meshV I o (I.U.location (I.U.shift z i)) j - _ - _| ≤ _
  rw [I.U.location_shift, PilotAccess.meshV_add]
  have h1 := PilotAccess.meshV_near I o (copy_hdir I o ℓ) htube j
  simp only [Pi.add_apply]
  have h4 := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2]

/-! ### Corridor roads -/

theorem meshV_disp_comparison (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (hf : ℓ.family ≠ 1)
    (ω : I.Ω) :
    PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 1 =
      ℓ.index := by
  rw [PilotAccess.copy_of_family_ne I o ℓ hf, PilotAccess.displacement_compCopy,
    PilotAccess.meshV_zsmul_transverse]
  simp

theorem meshV_disp_wall (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (ℓ : RoadLabel) (hf : ℓ.family = 1) (ω : I.Ω) :
    PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 0 =
      ℓ.index := by
  have hz : PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) =
      (ℓ.index : ℝ) • Pi.single 0 1 +
        Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) ω) • Pi.single 1 1 := by
    rw [PilotAccess.displacement_eq_labZ, PilotAccess.labZ, PilotAccess.copy_of_family_eq I o ℓ hf]
    exact PilotAccess.meshV_wallPhaseOrigin I hdiv o ℓ.index _
  rw [hz]
  simp

/-- **Coordinates near a corridor's nominal line are unobserved**: within `ε` of its nominal
points in mesh coordinates, for the spacing `box + margin + ε + 2 ≤ Sp/2`. -/
theorem corridor_not_observed (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (fam : Fin 2) (k : ℤ) (ω : I.Ω) {q : I.Coord} {t ε : ℝ}
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + ε + 2 ≤ 100 * ((tR : ℝ) + 1))
    (hloc : ∀ i : Fin 2, |PilotAccess.meshV I o (Gauges.primitiveLocation I q) i -
      PilotAccess.meshV I o (toPlane (Gauges.displacement I
        (RealizedAccess.copy I o (RealizedAccess.corridorLabel Sp v fam k)) ω)) i -
        t * (Pi.single (PilotAccess.labAxis (RealizedAccess.corridorLabel Sp v fam k)) (1 : ℝ) :
          Fin 2 → ℝ) i| ≤ ε) :
    q ∉ RealizedAccess.observed D I o ty Sp v := by
  have hidx := corridor_index Sp v tR hSp fam k
  rcases PilotCorridors.fin_two_cases fam with rfl | rfl
  · have hf : (RealizedAccess.corridorLabel Sp v 0 k).family ≠ 1 := by
      show (0 : Fin 2) ≠ 1; decide
    have h1 := hloc 1
    rw [meshV_disp_comparison I o _ hf, hidx] at h1
    simp only [PilotAccess.labAxis, hf, ↓reduceIte, Pi.single_apply, one_ne_zero, mul_zero,
      sub_zero] at h1
    exact not_observed_of_row D I o ty Sp v tR hSp k (abs_cell2_sub_le I o q h1) (by linarith)
  · have hf : (RealizedAccess.corridorLabel Sp v 1 k).family = 1 := rfl
    have h0 := hloc 0
    rw [meshV_disp_wall I hdiv o _ hf, hidx] at h0
    simp only [PilotAccess.labAxis, hf, ↓reduceIte, Pi.single_apply, zero_ne_one, mul_zero,
      sub_zero] at h0
    exact not_observed_of_col D I o ty Sp v tR hSp k (abs_cell1_sub_le I o q h0) (by linarith)

/-- **Corridor roads are equal on merged samples** (exact, every pair of samples). -/
theorem corridor_road_merge_eq (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + 23 ≤ 100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω) (fam : Fin 2) (k : ℤ) :
    RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v fam k)
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) =
      RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v fam k) (withPhases I π x) := by
  symm
  apply PilotReplacement.eq_of_windowShift
  intro T
  rw [PilotAccess.road_eq_roadAtPhase, PilotAccess.road_eq_roadAtPhase,
    merge_phase_eq D I o ty Sp v π x y, PilotAccess.roadAtPhase_eq_world,
    PilotAccess.nominal_add_offset_phase]
  refine PilotReplacement.worldRoad_windowShift I _ _ _ _ _ (by linarith)
    {q | q ∉ RealizedAccess.observed D I o ty Sp v} ?_ ?_ _ _
    (fun q hq => (merge_eq_of_not_observed D I o ty Sp v π x y hq).symm)
  · intro e he
    obtain ⟨t, ht⟩ := tube_edge_meshV I hfine o _ _ _ _ he
    exact corridor_not_observed D I hdiv o ty Sp v tR hSp fam k _ (by linarith) ht
  · intro i hi
    obtain ⟨t, ht⟩ := tube_seed_meshV I o _ _ _ hi
    exact corridor_not_observed D I hdiv o ty Sp v tR hSp fam k _ (by linarith) ht

/-! ### Raw costs and interpolated gauges read the road's edges -/

theorem rawCost_congr_all (h : Plane →L[ℝ] ℝ) (R : ParametrizedWalk) {env env' : Config}
    (hall : ∀ k : ℤ, env (PilotAccess.edgeAt R k) = env' (PilotAccess.edgeAt R k)) (u t : ℝ) :
    P2.rawOccurrenceCost h env R u t = P2.rawOccurrenceCost h env' R u t := by
  refine PilotAccess.rawOccurrenceCost_env_congr h R (K₀ := ⌊min u t⌋) (K₁ := ⌈max u t⌉)
    (fun k _ _ => hall k) ?_ ?_ ?_ ?_
  · exact (Int.floor_le _).trans (min_le_left _ _)
  · exact (le_max_left _ _).trans (Int.le_ceil _)
  · exact (Int.floor_le _).trans (min_le_right _ _)
  · exact (le_max_right _ _).trans (Int.le_ceil _)

theorem interpolatedGauge_env_congr (h : Plane →L[ℝ] ℝ) (R : ParametrizedWalk) {env env' : Config}
    (hall : ∀ k : ℤ, env (PilotAccess.edgeAt R k) = env' (PilotAccess.edgeAt R k)) (G : ℤ → ℝ)
    (u : ℝ) : P2.interpolatedGauge h env R G u = P2.interpolatedGauge h env' R G u := by
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod,
    rawCost_congr_all h R hall]

/-! ### Marked gauges, weights, gauges, costs and meetings of the corridors -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The marked gauges of a corridor road agree on merged samples** (exact): their registration
squares lie within `phasedRadius + 4` of the corridor's index. -/
theorem corridor_markedGauge_merge_eq (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ) (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + (Improvement.phasedRadius I : ℝ) + 6 ≤
      100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω) (fam : Fin 2) (k j : ℤ) :
    RealizedAccess.markedGauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v fam k)
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)) j =
      RealizedAccess.markedGauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v fam k)
        (withPhases I π x) j := by
  set ℓ := RealizedAccess.corridorLabel Sp v fam k with hℓ
  set ω := withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y) with hω
  have hreg (a : Fin (I.plan.phaseSize : ℕ)) :
      |((Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ j) ω).1 : ℝ) -
          (PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 0 +
            (j : ℝ) * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0)| ≤ 1 / 2 ∧
        |((Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ j) ω).2 : ℝ) -
          (PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 1 +
            (j : ℝ) * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1)| ≤ 3 / 2 := by
    have hφ := PilotAccess.phaseFraction_mem I a
    rw [PilotAccess.phasedRegistration_label, PilotAccess.meshV_phasedNominalPoint]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 0 +
      (j : ℝ) * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = y₀
    generalize PilotAccess.meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)) 1 +
      (j : ℝ) * (Pi.single (PilotAccess.labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 = y₁
    have c0 := Int.le_ceil (y₀ - 1 / 2)
    have c1 := Int.ceil_lt_add_one (y₀ - 1 / 2)
    have c2 := Int.le_ceil (y₁ - Gauges.phaseFraction I a - 1 / 2)
    have c3 := Int.ceil_lt_add_one (y₁ - Gauges.phaseFraction I a - 1 / 2)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hφ.1, hφ.2]
  unfold RealizedAccess.markedGauge
  apply PilotAccess.phasedGauge_congr_access hPF hp hMoment hμ I (RealizedAccess.label I o ℓ j)
    (PilotAccess.copy_world I o ℓ)
  · intro q hq
    obtain ⟨-, rfl⟩ := hq
    rfl
  · rintro q hq ⟨a, ha⟩
    apply merge_eq_of_not_observed
    change Gauges.cell I (RealizedAccess.world o) a q ∈ Fields.square (Improvement.phasedRadius I)
      (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ j) ω) at ha
    rw [PilotAccess.cell_offset_eq] at ha
    obtain ⟨h1, h2⟩ := ha
    have h1' : |((⌊PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0⌋ : ℤ) : ℝ) -
        ((Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ j) ω).1 : ℝ)| ≤
          Improvement.phasedRadius I := by
      exact_mod_cast h1
    have h2' : |((⌊PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1 -
        Gauges.phaseFraction I a⌋ : ℤ) : ℝ) -
        ((Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ j) ω).2 : ℝ)| ≤
          Improvement.phasedRadius I := by
      exact_mod_cast h2
    have hφ := PilotAccess.phaseFraction_mem I a
    have f0 := Int.floor_le (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0)
    have f1 := Int.lt_floor_add_one (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 0)
    have f2 := Int.floor_le (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1 -
      Gauges.phaseFraction I a)
    have f3 := Int.lt_floor_add_one (PilotAccess.meshV I o (Gauges.primitiveLocation I q) 1 -
      Gauges.phaseFraction I a)
    obtain ⟨r0, r1⟩ := hreg a
    rw [abs_le] at h1' h2' r0 r1
    refine corridor_not_observed D I hdiv o ty Sp v tR hSp fam k ω (t := j)
      (ε := Improvement.phasedRadius I + 4) (by linarith) ?_
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [abs_le]
      constructor <;> linarith [h1'.1, h1'.2, r0.1, r0.2]
    · rw [abs_le]
      constructor <;> linarith [h2'.1, h2'.2, r1.1, r1.2]
  · intro a
    rfl

/-- **The weights on the edges of a tracked corridor road agree on merged samples.** -/
theorem corridor_env_merge_eq (D : AccessDesign) (I : Run P p S)
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + 4 ≤ 100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x) (fam : Fin 2) (k j : ℤ) :
    RealizedAccess.environment I o
        (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y))
        (PilotAccess.edgeAt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v fam k)
          (withPhases I π x)) j) =
      RealizedAccess.environment I o (withPhases I π x)
        (PilotAccess.edgeAt (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v fam k)
          (withPhases I π x)) j) := by
  set R := RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v fam k) (withPhases I π x)
    with hR
  change (withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y))
      (World.environmentCoordinate (Gauges.retained I (RealizedAccess.world o))
        (RealizedAccess.world o) (PilotAccess.edgeAt R j)) =
    (withPhases I π x) (World.environmentCoordinate (Gauges.retained I (RealizedAccess.world o))
        (RealizedAccess.world o) (PilotAccess.edgeAt R j))
  apply merge_eq_of_not_observed
  have hcell := cell_envCoord I o (Gauges.retained I (RealizedAccess.world o))
    (RealizedAccess.world o) (PilotAccess.edgeAt R j) (u := R.1.1 j) (v := R.1.1 (j + 1)) rfl
  have hidx := corridor_index Sp v tR hSp fam k
  rcases PilotCorridors.fin_two_cases fam with rfl | rfl
  · have hpos := comparison_position I o R ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ)
      (hA (RealizedAccess.corridorLabel Sp v 0 k).index)
    have p0 := (hpos j).2
    have p1 := (hpos (j + 1)).2
    rw [hidx] at p0 p1
    simp only [↓reduceIte] at p0 p1
    refine not_observed_of_row D I o ty Sp v tR hSp k (ε := 2) ?_ (by linarith)
    rw [hcell]
    have fl1 := Int.floor_le ((cellCoord I o (R.1.1 j) 1 + cellCoord I o (R.1.1 (j + 1)) 1) / 2)
    have fl2 := Int.lt_floor_add_one
      ((cellCoord I o (R.1.1 j) 1 + cellCoord I o (R.1.1 (j + 1)) 1) / 2)
    rw [abs_le] at p0 p1 ⊢
    constructor <;> linarith [p0.1, p0.2, p1.1, p1.2]
  · have hW' := hW (RealizedAccess.corridorLabel Sp v 1 k).index
    rw [← PilotCorridors.road_wall_withPhases] at hW'
    have hpos := wall_position I o R ((RealizedAccess.corridorLabel Sp v 1 k).index : ℤ) _ hW'
    have p0 := (hpos j).1
    have p1 := (hpos (j + 1)).1
    rw [hidx] at p0 p1
    simp only [one_ne_zero, ↓reduceIte] at p0 p1
    refine not_observed_of_col D I o ty Sp v tR hSp k (ε := 2) ?_ (by linarith)
    rw [hcell]
    have fl1 := Int.floor_le ((cellCoord I o (R.1.1 j) 0 + cellCoord I o (R.1.1 (j + 1)) 0) / 2)
    have fl2 := Int.lt_floor_add_one
      ((cellCoord I o (R.1.1 j) 0 + cellCoord I o (R.1.1 (j + 1)) 0) / 2)
    rw [abs_le] at p0 p1 ⊢
    constructor <;> linarith [p0.1, p0.2, p1.1, p1.2]

end Gauged

/-! ### The assembled corridor grid -/

section Assembly

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The corridor grid on a merged sample** equals that of its first sample, when the latter's
comparison roads and walls track their nominal lines. -/
theorem corridor_grid_merge_of (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : ((ty.box + D.margin : ℕ) : ℝ) + (Improvement.phasedRadius I : ℝ) + 30 ≤
      100 * ((tR : ℝ) + 1))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω)
    (hA : ComparisonTracked I o π x) (hW : WallTracked I o π x) :
    have ω := withPhases I π (merge (RealizedAccess.observed D I o ty Sp v)ᶜ x y)
    have ω₀ := withPhases I π x
    have C := RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v
    (∀ k, C.A k ω = C.A k ω₀) ∧ (∀ l, C.B l ω = C.B l ω₀) ∧
    (∀ k l, C.mA k l ω = C.mA k l ω₀) ∧ (∀ k l, C.mB k l ω = C.mB k l ω₀) ∧
    (∀ k (u : ℝ), C.gA k ω u = C.gA k ω₀ u) ∧ (∀ l (u : ℝ), C.gB l ω u = C.gB l ω₀ u) ∧
    (∀ k (u u' : ℝ), P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω) (C.A k ω) u u' =
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω₀) (C.A k ω₀) u u') ∧
    (∀ l (u u' : ℝ), P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω) (C.B l ω) u u' =
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω₀) (C.B l ω₀) u u') := by
  intro ω ω₀ C
  have hP0 : (0 : ℝ) ≤ (Improvement.phasedRadius I : ℝ) := Nat.cast_nonneg _
  have hroad := corridor_road_merge_eq D I hdiv hfine o ty Sp v tR hSp (by linarith) π x y
  have hmark := corridor_markedGauge_merge_eq hPF hp hMoment hμ D I hdiv o ty Sp v tR hSp
    (by linarith) π x y
  have henv := corridor_env_merge_eq D I o ty Sp v tR hSp (by linarith) π x y hA hW
  have hcl := merge_centerLevel_eq D I o ty Sp v π x y
  have hgauge : ∀ (fam : Fin 2) (k : ℤ) (u : ℝ),
      RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v fam k) ω u =
        RealizedAccess.gauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v fam k) ω₀ u := by
    intro fam k u
    unfold RealizedAccess.gauge
    rw [hroad fam k, show RealizedAccess.markedGauge hPF hp hMoment hμ I o
        (RealizedAccess.corridorLabel Sp v fam k) ω =
      RealizedAccess.markedGauge hPF hp hMoment hμ I o (RealizedAccess.corridorLabel Sp v fam k) ω₀
        from funext (hmark fam k)]
    exact interpolatedGauge_env_congr I.f.h _ (fun j => henv fam k j) _ u
  refine ⟨fun k => hroad 0 k, fun l => hroad 1 l, fun k l => ?_, fun k l => ?_,
    fun k u => hgauge 0 k u, fun l u => hgauge 1 l u, fun k u u' => ?_, fun l u u' => ?_⟩
  · simp only [C, ω, ω₀, RealizedAccess.corridorGrid, hroad, hcl]
  · simp only [C, ω, ω₀, RealizedAccess.corridorGrid, hroad, hcl]
  · show P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) ω) u u' =
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω₀)
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 0 k) ω₀) u u'
    rw [hroad 0 k]
    exact rawCost_congr_all I.f.h _ (fun j => henv 0 k j) u u'
  · show P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω)
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) ω) u u' =
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω₀)
        (RealizedAccess.road I o (RealizedAccess.corridorLabel Sp v 1 l) ω₀) u u'
    rw [hroad 1 l]
    exact rawCost_congr_all I.f.h _ (fun j => henv 1 l j) u u'

end Assembly

/-- The corridor spacing exceeds the halo box, the registration squares and the tube widths. -/
theorem corridor_spacing_of (I : Run P p S) (D : AccessDesign) (t : Fin D.τ)
    (hsupp : 8 * I.plan.H + 74 ≤ D.supportRadius) :
    ((((D.type t).box + D.margin : ℕ) : ℝ)) + (Improvement.phasedRadius I : ℝ) + 30 ≤
      100 * ((RealizedAccess.testRadius D I.plan.H : ℝ) + 1) := by
  have hle := Finset.le_sup (f := fun t : Fin D.τ => (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  have hT : (D.type t).box + D.margin + Improvement.phasedRadius I + 30 ≤
      100 * (RealizedAccess.testRadius D I.plan.H + 1) := by
    unfold RealizedAccess.testRadius RealizedAccess.envelopeRadius Improvement.phasedRadius
    omega
  have hT' : (((D.type t).box + D.margin + Improvement.phasedRadius I + 30 : ℕ) : ℝ) ≤
      ((100 * (RealizedAccess.testRadius D I.plan.H + 1) : ℕ) : ℝ) := by exact_mod_cast hT
  push_cast at hT' ⊢
  linarith

theorem corridor_spacing_source (I : Run P p S) (o : Fin 2) (m : ℕ)
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ) :
    (((((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).box +
        (Closure.sourceDesign p I.plan.g o I.plan.H m).margin : ℕ) : ℝ)) +
      (Improvement.phasedRadius I : ℝ) + 30 ≤
      100 * ((RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m)
        I.plan.H : ℝ) + 1) :=
  corridor_spacing_of I _ t (by
    show 8 * I.plan.H + 74 ≤ 100 * (8 * I.plan.H + 20 + 4 + Closure.cutWindow I.plan.H + 1)
    unfold Closure.cutWindow
    omega)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
