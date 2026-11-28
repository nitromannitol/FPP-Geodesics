/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.ChainBound
import Mathlib.Tactic

/-! # The physical collection comparison

* **The arms are charged to the envelopes** (`ae_arm_bounds`): for the source design, where the
  roads track their nominal lines (a full-measure event), both exterior occurrences lie in the
  envelope windows of their attachment cells (`ArmWindows`), as do the attachment centers, and
  the test roads are near their attachment cells. So `|armIn| ≤ U_in` and `|armOut| ≤ U_out`.
* **The comparison** (`physical_collection_comparison_of`): almost surely the corridor grid is
  valid, the exterior occurrences of the square's tests are outside their cut windows,
  the exterior detours exist, `U = localU` on the attachment cells of the square, the
  arms are charged, and the calibration dominates every route cost. Then, for every chain of positive
  rewards, `rawReward_w = u_w − charge_w`, and the route bound (`route_bound`) with arbitrary slack
  gives `∑ u_w ≤ endpoint + ∑ conn + ∑ (U_in + U_out)/β`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- An attachment center is in every window of its cell. -/
theorem center_inWindow (I : Run P p S) (o : Fin 2) (W : ℕ) (l : RoadLabel) (c : ℤ × ℤ)
    (ξ : I.Ω) : RealizedAccess.InWindow I o W l c ξ (RealizedAccess.center I o l c ξ) := by
  unfold RealizedAccess.InWindow RealizedAccess.center
  rw [P1.clock_cutParameter]
  have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  constructor <;> linarith

/-- Every type of the source design is a source type. -/
theorem sourceDesign_type_eq {μ' : PlaneNorm} {f : FlatFace μ'} (p : ℝ) (g : RoadGeometry f)
    (o : Fin 2) (H m : ℕ) (t : Fin (sourceDesign p g o H m).τ) :
    ∃ i : TestIndex (10000 * (candidateRadius H m + 1)),
      (sourceDesign p g o H m).type t = sourceType g o (10000 * (candidateRadius H m + 1)) i := by
  unfold sourceDesign
  dsimp only
  exact ⟨_, rfl⟩

section Arms

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The arms are charged to the envelopes** at a tracked sample. -/
theorem arm_bounds {I : Run P p S} (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) (o : Fin 2)
    (m : ℕ) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (t : Fin (sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (w : Site) :
    |armIn hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o t Sp v
        (withPhases I π ω) w| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        (((sourceDesign p I.plan.g o I.plan.H m).type t).inCell + siteVec (sparseSite Sp v w))
        (withPhases I π ω)).toReal ∧
    |armOut hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o t Sp v
        (withPhases I π ω) w| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        (((sourceDesign p I.plan.g o I.plan.H m).type t).outCell + siteVec (sparseSite Sp v w))
        (withPhases I π ω)).toReal := by
  obtain ⟨i, hi⟩ := sourceDesign_type_eq p I.plan.g o I.plan.H m t
  unfold armIn armOut
  rw [hi]
  have hmult : 1 ≤ (sourceDesign p I.plan.g o I.plan.H m).mult := by
    show 1 ≤ 100
    norm_num
  constructor
  · exact abs_correctedCost_le_envelope hPF hp hMoment hμ _ I o _ _ hmult
      (incoming_mem_nearLabels I.plan.g o _ i _)
      (exterior_inWindow_in hdiv hfine o m i _ π ω hA hW)
      (center_inWindow I o _ _ _ _)
  · exact abs_correctedCost_le_envelope hPF hp hMoment hμ _ I o _ _ hmult
      (outgoing_mem_nearLabels I.plan.g o _ i _)
      (center_inWindow I o _ _ _ _)
      (exterior_inWindow_out hdiv hfine o m i _ π ω hA hW)

/-- **The arms are charged to the envelopes** almost surely. -/
theorem ae_arm_bounds (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) (o : Fin 2)
    (m : ℕ) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (t : Fin (sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ w,
      |armIn hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o t Sp v
          (withPhases I π ω) w| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
          (((sourceDesign p I.plan.g o I.plan.H m).type t).inCell + siteVec (sparseSite Sp v w))
          (withPhases I π ω)).toReal ∧
      |armOut hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o t Sp v
          (withPhases I π ω) w| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
          (((sourceDesign p I.plan.g o I.plan.H m).type t).outCell + siteVec (sparseSite Sp v w))
          (withPhases I π ω)).toReal := by
  filter_upwards [ae_tracked I hPF hdiv o π] with ω hω
  exact fun w => arm_bounds hPF hp hMoment hμ hdiv hfine o m Sp v t π ω hω.1 hω.2 w

end Arms

/-- **The physical collection comparison**, from its premises:
the grid is valid, the exterior occurrences are outside the cut windows, the exterior
detours exist, `U = localU`, and the arms are charged to the envelopes. -/
theorem physical_collection_comparison_of (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (D : AccessDesign)
    (I : Run P p S) (o : Fin 2) (t : Fin D.τ) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (hL : 1 ≤ L) (x : P4.Plane)
    (hO22 : ∀ᵐ ω ∂I.Q F,
      (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid (withPhases I π ω))
    (hO23 : ∀ w, ∀ᵐ ω ∂I.Q F, ExteriorOutside D I o t Sp v (withPhases I π ω) w)
    (hO24 : ∀ᵐ ω ∂I.Q F, ∀ w, (∃ γ : grid.Walk
        (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalSW w))
        (entryVertex D I o t Sp v (withPhases I π ω) w),
          RealizedAccess.exteriorWalk D I o (D.type t) Sp v γ) ∧
      (∃ γ : grid.Walk (exitVertex D I o t Sp v (withPhases I π ω) w)
        (portalVertex hPF hp hMoment hμ I o Sp v (withPhases I π ω) (portalNE w)),
          RealizedAccess.exteriorWalk D I o (D.type t) Sp v γ))
    (hO09 : ∀ c, (fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω))
    (harm : ∀ᵐ ω ∂I.Q F, ∀ w,
      |armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal ∧
      |armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal) :
    ∀ᵐ ω ∂I.Q F, ∀ Γ ∈ P4.collectionFamily siteLattice quadrant (1 : ℝ) L x,
      (∀ w ∈ Γ, (0 : ℝ≥0) < RealizedAccess.rawReward hPF hp hMoment hμ D I o (sparseSite Sp v w) t
        (withPhases I π ω)) →
      ∑ w ∈ Γ, (RealizedAccess.rawReward hPF hp hMoment hμ D I o (sparseSite Sp v w) t
          (withPhases I π ω) : ℝ) ≤
        RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
          ((chainPairs none (chainOrder (1 : ℝ) Γ)).map fun pr => ∑ e ∈ connTerms L x pr.1 pr.2,
            RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω).sum +
        ∑ w ∈ Γ, (((RealizedAccess.localU hPF hp hMoment hμ D I o
              ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal +
            (RealizedAccess.localU hPF hp hMoment hμ D I o
              ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal) / I.β -
          RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) (sparseSite Sp v w)
            (withPhases I π ω)) := by
  have hβ := I.β_pos
  have h23 : ∀ᵐ ω ∂I.Q F, ∀ w ∈ P4.squareVertices siteLattice L x,
      ExteriorOutside D I o t Sp v (withPhases I π ω) w :=
    (Filter.eventually_all_finset _).2 fun w _ => hO23 w
  have h09 : ∀ᵐ ω ∂I.Q F, ∀ w ∈ P4.squareVertices siteLattice L x,
      RealizedAccess.localU hPF hp hMoment hμ D I o
          ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω) =
        RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω) ∧
      RealizedAccess.localU hPF hp hMoment hμ D I o
          ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω) =
        RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω) :=
    (Filter.eventually_all_finset _).2 fun w _ => Filter.Eventually.and (hO09 _) (hO09 _)
  have hcal := (Recipes.Integrator.measurePreserving_environment hPF I
    (RealizedAccess.world o)).quasiMeasurePreserving.ae
    (ae_graphIncrement_le_routeCost (Gauges.calibration_spec hPF hp hMoment hμ I.f))
  filter_upwards [hO22, h23, hO24, h09, hcal, harm] with ω hv hwin hdet hU hcalω harmω
  intro Γ hΓ hpos
  have hcal' : ∀ (X Y : MetricGraphPoint) (l : List RoutePiece), IsRoute X l Y →
      Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω)) X Y ≤
        routeCost (RealizedAccess.environment I o (withPhases I π ω)) l := by
    have he : RealizedAccess.environment I o (withPhases I π ω) =
        Gauges.environment I (RealizedAccess.world o) ω :=
      Recipes.Integrator.Envelope.environment_withPhases I _ _ π ω
    rw [he]
    exact hcalω
  have hΓs : Γ ⊆ P4.squareVertices siteLattice L x :=
    ((P4.mem_collectionFamily _ _ _ _ _ _).1 hΓ).1
  have hmemΓ : ∀ w ∈ chainOrder (1 : ℝ) Γ, w ∈ Γ := fun w hw => mem_chainOrder.1 hw
  have hmono := chainPairs_monotone (le_refl (1 : ℝ)) (by linarith : (0 : ℝ) ≤ L) hΓ
  have hdiff : ∀ w ∈ Γ, 0 < RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
      (sparseSite Sp v w) (withPhases I π ω) - RealizedAccess.charge hPF hp hMoment hμ D I o
        (D.type t) (sparseSite Sp v w) (withPhases I π ω) := fun w hw => by
    have h := hpos w hw
    unfold RealizedAccess.rawReward tunnelReward at h
    exact Real.toNNReal_pos.1 h
  have hch : ∀ w, 0 ≤ RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) (sparseSite Sp v w)
      (withPhases I π ω) := fun w => by
    unfold RealizedAccess.charge
    exact div_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hβ.le
  have hraw : ∀ w ∈ Γ, ((RealizedAccess.rawReward hPF hp hMoment hμ D I o (sparseSite Sp v w) t
      (withPhases I π ω) : ℝ≥0) : ℝ) = RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
        (sparseSite Sp v w) (withPhases I π ω) - RealizedAccess.charge hPF hp hMoment hμ D I o
          (D.type t) (sparseSite Sp v w) (withPhases I π ω) := fun w hw => by
    unfold RealizedAccess.rawReward tunnelReward
    exact Real.coe_toNNReal _ (hdiff w hw).le
  have hupos : ∀ w ∈ chainOrder (1 : ℝ) Γ, 0 < RealizedAccess.improvement hPF hp hMoment hμ I o
      (D.type t) (sparseSite Sp v w) (withPhases I π ω) := fun w hw => by
    have h1 := hdiff w (hmemΓ w hw)
    have h2 := hch w
    linarith
  -- the route bound with arbitrary slack
  have hlim : I.β * ((chainOrder (1 : ℝ) Γ).map fun w => RealizedAccess.improvement hPF hp hMoment
      hμ I o (D.type t) (sparseSite Sp v w) (withPhases I π ω)).sum ≤
      I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
        I.β * ((chainPairs none (chainOrder (1 : ℝ) Γ)).map fun pr => ∑ e ∈ connTerms L x pr.1 pr.2,
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω).sum +
        ((chainOrder (1 : ℝ) Γ).map fun w => (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal +
          (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal).sum := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hK : (0 : ℝ) < 3 * ((chainOrder (1 : ℝ) Γ).length : ℝ) + 2 := by positivity
    have hb := route_bound hPF hp hMoment hμ D I o t Sp v L x π ω hv hcal' hdet
      (chainOrder (1 : ℝ) Γ) hmono (fun w hw => hwin w (hΓs (hmemΓ w hw))) hupos (div_pos hδ hK)
    have harms : ((chainOrder (1 : ℝ) Γ).map fun w =>
        armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w +
          armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w).sum ≤
        ((chainOrder (1 : ℝ) Γ).map fun w => (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal +
          (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal).sum := by
      refine List.sum_le_sum fun w hw => ?_
      obtain ⟨h1, h2⟩ := harmω w
      obtain ⟨e1, e2⟩ := hU w (hΓs (hmemΓ w hw))
      rw [e1, e2]
      linarith [le_abs_self (armIn hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w),
        le_abs_self (armOut hPF hp hMoment hμ D I o t Sp v (withPhases I π ω) w)]
    have hmul : (3 * ((chainOrder (1 : ℝ) Γ).length : ℝ) + 2) *
        (δ / (3 * ((chainOrder (1 : ℝ) Γ).length : ℝ) + 2)) = δ := by
      field_simp
    linarith
  -- back to sums over the chain
  have hsumΓ : ∀ f : Site → ℝ, ∑ w ∈ Γ, f w = ((chainOrder (1 : ℝ) Γ).map f).sum := fun f => by
    rw [← List.sum_toFinset f (chainOrder_nodup 1 Γ), chainOrder_toFinset]
  rw [Finset.sum_congr rfl hraw, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div]
  simp only [hsumΓ]
  have key : ((chainOrder (1 : ℝ) Γ).map fun w => RealizedAccess.improvement hPF hp hMoment
      hμ I o (D.type t) (sparseSite Sp v w) (withPhases I π ω)).sum ≤
      RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω +
        ((chainPairs none (chainOrder (1 : ℝ) Γ)).map fun pr => ∑ e ∈ connTerms L x pr.1 pr.2,
          RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω).sum +
        ((chainOrder (1 : ℝ) Γ).map fun w => (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).inCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal +
          (RealizedAccess.localU hPF hp hMoment hμ D I o
            ((D.type t).outCell + siteVec (sparseSite Sp v w)) (withPhases I π ω)).toReal).sum /
          I.β := by
    refine le_of_mul_le_mul_left (le_trans hlim (le_of_eq ?_)) hβ
    field_simp
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
