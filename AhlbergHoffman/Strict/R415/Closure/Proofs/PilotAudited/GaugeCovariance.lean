/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.CoarseKernel
import Mathlib.Tactic

/-! # Marked access gauges under the completed coarse shift

Let `T = completedCoarseShift (world o) d`, `Δ = siteDisplacement d`, and for a road label `l` let
`l' = shiftLabel l (relativeSite o d)` and `m₀ = siteCoord (relativeSite o d) l.family`.
* On a phase-free event of full measure, every access road satisfies the road relation
  (`road_rel_of_cov`). The anchor of `(l, K)` after `T` is the anchor of `(l', K + m₀)` moved back
  by `Δ`. With the calibration identities, its potential is that of `(l', K + m₀)` minus the
  centered calibration increment `c` of the template world along `Δ` (`potential_label_ccs`).
* Registrations move by the mesh shift of `Δ` (`phasedRegistration_label_ccs`). References move
  to the shifted wall at the shifted mark (`phasedReference_ccs`), so the potential differences in
  the gauge formula are exactly covariant.
* The kernels transport to relabeled coordinate sets (`signedKernel_ccs`, `window_ccs`). The
  phase kernel loses `c`, whose mean is `0`. All kernel identities hold at fixed phases, since the
  good event is phase-free (`ae_signedKernel_eq_phaseFree`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Labels

variable (I : Run P p S) (o : Fin 2) (d : Site)

theorem copy_wall (J : ℤ) : RealizedAccess.copy I o ⟨1, J⟩ =
    Gauges.wallCopy I (RealizedAccess.world o) J := by
  unfold RealizedAccess.copy
  simp only [ite_true]

theorem shiftLabel_wall (J : ℤ) :
    shiftLabel ⟨1, J⟩ (RealizedAccess.relativeSite o d) = ⟨1, J + siteCoord d o⟩ := by
  simp only [shiftLabel, siteVec, one_ne_zero, ite_false, siteCoord_relativeSite, ite_true]

theorem meshShift_world : meshShift d (RealizedAccess.world o) =
    (siteCoord d o, siteCoord d (Gauges.transverse o)) := by
  unfold meshShift
  rw [show Gauges.orientation (RealizedAccess.world o) = o from Gauges.orientation_worldKey _ _ _]

/-- **Anchors under the shift**, from the road relation. -/
theorem anchor_label_ccs (l : RoadLabel) (K : ℤ) (ξ : I.Ω)
    (hrel : PilotReplacement.RoadShiftRel
      (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ)
      (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d ξ))
      (siteDisplacement I d) (siteCoord (RealizedAccess.relativeSite o d) l.family)) :
    Gauges.anchor I (RealizedAccess.label I o l K)
        (completedCoarseShift I (RealizedAccess.world o) d ξ) =
      PilotReplacement.translatePoint (-siteDisplacement I d)
        (Gauges.anchor I (RealizedAccess.label I o (shiftLabel l (RealizedAccess.relativeSite o d))
          (K + siteCoord (RealizedAccess.relativeSite o d) l.family)) ξ) := by
  obtain ⟨m, hv, hc⟩ := hrel
  set R := RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d ξ) with hR
  set R' := RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ with hR'
  unfold Gauges.anchor RealizedAccess.label
  rw [Gauges.anchorParameter_zero, Gauges.anchorParameter_zero]
  change Roads.walkPointGraph R (cutParameter R K) =
    PilotReplacement.translatePoint (-siteDisplacement I d)
      (Roads.walkPointGraph R' (cutParameter R'
        ((K + siteCoord (RealizedAccess.relativeSite o d) l.family : ℤ) : ℝ)))
  have hcut : cutParameter R' ((K + siteCoord (RealizedAccess.relativeSite o d) l.family : ℤ) : ℝ) =
      cutParameter R K + m := by
    rw [← PilotReplacement.cutParameter_reindex m _ hc, Int.cast_add]
  have hpt : Roads.walkPointGraph R' (cutParameter R K + m) =
      PilotReplacement.translatePoint (siteDisplacement I d)
        (Roads.walkPointGraph R (cutParameter R K)) := by
    apply Subtype.ext
    change walkPoint R' (cutParameter R K + m) = walkPoint R (cutParameter R K) +
      toPlane (siteDisplacement I d)
    exact Roads.walkPoint_reindex m _ hv _
  rw [hcut, hpt, PilotReplacement.translatePoint_neg]

/-- The nominal point of the shifted label at the shifted mark. -/
theorem phasedNominalPoint_label_ccs (l : RoadLabel) (K : ℤ) (ξ : I.Ω) :
    Improvement.phasedNominalPoint I (RealizedAccess.label I o (shiftLabel l
        (RealizedAccess.relativeSite o d)) (K + siteCoord (RealizedAccess.relativeSite o d) l.family)) ξ =
      Improvement.phasedNominalPoint I (RealizedAccess.label I o l K)
        (completedCoarseShift I (RealizedAccess.world o) d ξ) + toPlane (siteDisplacement I d) := by
  have hori' : Gauges.copyOrientation I
      (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) =
      Gauges.copyOrientation I (RealizedAccess.copy I o l) := by
    rw [copyOrientation_copy, copyOrientation_copy]
    rfl
  unfold Improvement.phasedNominalPoint RealizedAccess.label
  simp only
  unfold Gauges.displacement
  rw [displacement_shiftLabel I o d l ξ, hori', ← R418.toPlane_add]
  unfold copyPoint
  congr 1
  rw [add_zsmul, neg_zsmul]
  abel

/-- **Registrations under the shift.** -/
theorem phasedRegistration_label_ccs (l : RoadLabel) (K : ℤ) (ξ : I.Ω)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    Improvement.phasedRegistration I b (RealizedAccess.label I o (shiftLabel l
        (RealizedAccess.relativeSite o d)) (K + siteCoord (RealizedAccess.relativeSite o d) l.family)) ξ =
      Improvement.phasedRegistration I b (RealizedAccess.label I o l K)
        (completedCoarseShift I (RealizedAccess.world o) d ξ) + meshShift d (RealizedAccess.world o) := by
  unfold Improvement.phasedRegistration
  simp only
  rw [phasedNominalPoint_label_ccs I o d l K ξ]
  change ((⌈(Gauges.meshPoint I (RealizedAccess.world o) (_ + toPlane (siteDisplacement I d))).1 -
      1/2⌉, ⌈(Gauges.meshPoint I (RealizedAccess.world o) (_ + toPlane (siteDisplacement I d))).2 -
      Gauges.phaseFraction I b - 1/2⌉) : ℤ × ℤ) = _
  rw [meshPoint_add_siteDisplacement]
  unfold meshShift
  apply Prod.ext
  · simp only [Prod.fst_add]
    rw [show (Gauges.meshPoint I (RealizedAccess.world o) (Improvement.phasedNominalPoint I
          (RealizedAccess.label I o l K) (completedCoarseShift I (RealizedAccess.world o) d ξ))).1 +
        (siteCoord d (Gauges.orientation (RealizedAccess.world o)) : ℝ) - 1/2 =
      (Gauges.meshPoint I (RealizedAccess.world o) (Improvement.phasedNominalPoint I
          (RealizedAccess.label I o l K) (completedCoarseShift I (RealizedAccess.world o) d ξ))).1 -
        1/2 + (siteCoord d (Gauges.orientation (RealizedAccess.world o)) : ℝ) by ring,
      Int.ceil_add_intCast]
    rfl
  · simp only [Prod.snd_add]
    rw [show (Gauges.meshPoint I (RealizedAccess.world o) (Improvement.phasedNominalPoint I
          (RealizedAccess.label I o l K) (completedCoarseShift I (RealizedAccess.world o) d ξ))).2 +
        (siteCoord d (Gauges.transverse (Gauges.orientation (RealizedAccess.world o))) : ℝ) -
          Gauges.phaseFraction I b - 1/2 =
      (Gauges.meshPoint I (RealizedAccess.world o) (Improvement.phasedNominalPoint I
          (RealizedAccess.label I o l K) (completedCoarseShift I (RealizedAccess.world o) d ξ))).2 -
        Gauges.phaseFraction I b - 1/2 +
          (siteCoord d (Gauges.transverse (Gauges.orientation (RealizedAccess.world o))) : ℝ) by ring,
      Int.ceil_add_intCast]
    rfl

theorem meshPoint_add_zsmul_period (v : WorldKey) (x : Plane) (k : ℤ) (o' : Fin 2) :
    Gauges.meshPoint I v (x + toPlane (k • I.periods o')) =
      Gauges.meshPoint I v x + ((k : ℝ) * (Pi.single o' 1 : Fin 2 → ℝ) (Gauges.orientation v),
        (k : ℝ) * (Pi.single o' 1 : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation v))) := by
  have hlin : abFrame I.plan.g ((1 / (I.n : ℝ)) • (x + toPlane (k • I.periods o') -
      toPlane (Gauges.origin v))) = abFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin v))) +
      abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (k • I.periods o')) := by
    rw [← map_add, ← smul_add]
    congr 2
    abel
  unfold Gauges.meshPoint
  simp only
  rw [hlin, PilotOutput.abFrame_zsmul_period]
  refine Prod.ext ?_ ?_ <;> simp [smul_eq_mul]

/-- **References under the shift**: the shifted wall at the shifted mark. -/
theorem phasedReference_ccs (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ) (ξ : I.Ω) :
    ∃ J K' : ℤ, Improvement.phasedReference I (RealizedAccess.world o) b Z
        (completedCoarseShift I (RealizedAccess.world o) d ξ) = RealizedAccess.label I o ⟨1, J⟩ K' ∧
      Improvement.phasedReference I (RealizedAccess.world o) b (Z + meshShift d (RealizedAccess.world o)) ξ =
        RealizedAccess.label I o (shiftLabel ⟨1, J⟩ (RealizedAccess.relativeSite o d))
          (K' + siteCoord (RealizedAccess.relativeSite o d) 1) := by
  set w := RealizedAccess.world o with hw
  have how : Gauges.orientation w = o := Gauges.orientation_worldKey _ _ _
  set J := Z.1 + Gauges.absoluteStartColumn I w with hJ
  set K' : ℤ := ⌈(Z.2 : ℝ) + Gauges.phaseFraction I b - (Gauges.meshPoint I w (toPlane
    (Gauges.displacement I (Gauges.wallCopy I w J) (completedCoarseShift I w d ξ)))).2 - 1/2⌉ with hK'
  refine ⟨J, K', ?_, ?_⟩
  · unfold Improvement.phasedReference RealizedAccess.label
    rw [copy_wall]
  · have hdisp := displacement_shiftLabel I o d ⟨1, J⟩ ξ
    have hori : Gauges.copyOrientation I (RealizedAccess.copy I o ⟨1, J⟩) = Gauges.transverse o := by
      rw [copyOrientation_copy]
      rfl
    have hm₁ : siteCoord (RealizedAccess.relativeSite o d) (⟨1, J⟩ : RoadLabel).family =
        siteCoord d (Gauges.transverse o) := by
      rw [siteCoord_relativeSite]
      rfl
    rw [hori, hm₁, shiftLabel_wall, copy_wall, copy_wall] at hdisp
    have hJ' : (Z + meshShift d w).1 + Gauges.absoluteStartColumn I w = J + siteCoord d o := by
      rw [meshShift_world, Prod.fst_add, hJ]
      ring
    have hy : Gauges.meshPoint I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w
          (J + siteCoord d o)) ξ)) =
        Gauges.meshPoint I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J)
          (completedCoarseShift I w d ξ))) + ((siteCoord d o : ℝ), 0) := by
      have h1 : Gauges.displacement I (Gauges.wallCopy I w (J + siteCoord d o)) ξ =
          Gauges.displacement I (Gauges.wallCopy I w J) (completedCoarseShift I w d ξ) +
            siteDisplacement I d + (-siteCoord d (Gauges.transverse o)) • I.periods (Gauges.transverse o) :=
        hdisp
      rw [h1, R418.toPlane_add, meshPoint_add_zsmul_period, R418.toPlane_add,
        meshPoint_add_siteDisplacement, how]
      have hne : Gauges.transverse o ≠ o := PilotOutput.transverse_ne o
      simp only [Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, mul_zero, mul_one]
      apply Prod.ext
      · simp only [Prod.fst_add, add_zero]
      · simp only [Prod.snd_add]
        push_cast
        ring
    have hK2 : ⌈(((Z + meshShift d w).2 : ℤ) : ℝ) + Gauges.phaseFraction I b -
        (Gauges.meshPoint I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w J)
          (completedCoarseShift I w d ξ))) + ((siteCoord d o : ℝ), 0)).2 - 1/2⌉ =
        K' + siteCoord (RealizedAccess.relativeSite o d) 1 := by
      rw [meshShift_world, siteCoord_relativeSite]
      simp only [Prod.snd_add, add_zero]
      rw [show ((Z.2 + siteCoord d (Gauges.transverse o) : ℤ) : ℝ) +
          Gauges.phaseFraction I b - (Gauges.meshPoint I w (toPlane (Gauges.displacement I
            (Gauges.wallCopy I w J) (completedCoarseShift I w d ξ)))).2 - 1/2 =
        (Z.2 : ℝ) + Gauges.phaseFraction I b - (Gauges.meshPoint I w (toPlane (Gauges.displacement I
            (Gauges.wallCopy I w J) (completedCoarseShift I w d ξ)))).2 - 1/2 +
          (siteCoord d (Gauges.transverse o) : ℤ) by push_cast; ring, Int.ceil_add_intCast]
      rfl
    unfold Improvement.phasedReference RealizedAccess.label
    rw [shiftLabel_wall, copy_wall]
    dsimp only
    rw [hJ', hy, hK2]

end Labels

/-! ### The gauge formula -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phase-free good event: the calibration identities and the rule's covariance at every
shifted road input. -/
def CcsGood (I : Run P p S) (o : Fin 2) (d : Site) (ω : I.Ω) : Prop :=
  PilotReplacement.CalGood hPF hp hMoment hμ I (RealizedAccess.world o) ω ∧
    ∀ (fam : Fin 2) (J : ℤ) (a : Fin (I.plan.phaseSize : ℕ)),
      CovAt I (Recipes.Integrator.LocalComparison.inputRoad I
        (Gauges.copyOrientation I (RealizedAccess.copy I o ⟨fam, J⟩))) (roadInput I o d ⟨fam, J⟩ a ω)

theorem ae_ccsGood (I : Run P p S) (o : Fin 2) (d : Site) :
    ∀ᵐ ω ∂I.Q F, CcsGood hPF hp hMoment hμ I o d ω := by
  filter_upwards [PilotReplacement.ae_calGood hPF hp hMoment hμ I (RealizedAccess.world o),
    ae_all_iff.mpr fun fam : Fin 2 => ae_all_iff.mpr fun J : ℤ => ae_covAt hPF I o d ⟨fam, J⟩]
    with ω h1 h2
  exact ⟨h1, fun fam J a => h2 fam J a⟩

theorem ccsGood_phaseFree (I : Run P p S) (o : Fin 2) (d : Site) (x y : I.Ω)
    (hxy : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i)
    (hx : CcsGood hPF hp hMoment hμ I o d x) : CcsGood hPF hp hMoment hμ I o d y := by
  have he : Gauges.environment I (RealizedAccess.world o) x =
      Gauges.environment I (RealizedAccess.world o) y := by
    funext e
    exact hxy _ fun ⟨_, _, h⟩ => by
      simp only [World.environmentCoordinate] at h
      exact Sum.inl_ne_inr h
  refine ⟨?_, fun fam J a => ?_⟩
  · have h := hx.1
    unfold PilotReplacement.CalGood at h ⊢
    rwa [he] at h
  · rw [roadInput_congr I o d ⟨fam, J⟩ a (ξ := y) (ω := x) fun i hi => (hxy i hi).symm]
    exact hx.2 fam J a

/-- **Potentials under the shift** on the good event. -/
theorem potential_label_ccs (I : Run P p S) (o : Fin 2) (d : Site)
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (ξ : I.Ω) (hξ : CcsGood hPF hp hMoment hμ I o d ξ) (l : RoadLabel) (K : ℤ) :
    Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l K)
        (completedCoarseShift I (RealizedAccess.world o) d ξ) =
      Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o (shiftLabel l
          (RealizedAccess.relativeSite o d)) (K + siteCoord (RealizedAccess.relativeSite o d) l.family)) ξ -
        PilotReplacement.calIncrement hPF hp hMoment hμ I (RealizedAccess.world o)
          (siteDisplacement I d) ξ := by
  have hrel : PilotReplacement.RoadShiftRel
      (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ)
      (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d ξ))
      (siteDisplacement I d) (siteCoord (RealizedAccess.relativeSite o d) l.family) :=
    road_rel_of_cov I o d h077 l ξ (hξ.2 l.family l.index _)
  have henv : Gauges.environment I (labelWorld (RealizedAccess.label I o l K))
      (completedCoarseShift I (RealizedAccess.world o) d ξ) =
      Shape.shift (siteDisplacement I d) (Gauges.environment I (labelWorld (RealizedAccess.label I o
        (shiftLabel l (RealizedAccess.relativeSite o d))
          (K + siteCoord (RealizedAccess.relativeSite o d) l.family))) ξ) := by
    rw [Shape.shift_apply]
    exact h077 ξ
  exact PilotReplacement.potential_shift hPF hp hMoment hμ I (siteDisplacement I d) henv
    (anchor_label_ccs I o d l K ξ hrel) hξ.1

/-- **The marked access gauges are covariant under the completed coarse shift**, at fixed
phases. -/
theorem ae_markedGauge_ccs (I : Run P p S) (o : Fin 2) (d : Site)
    (h076 : MeasurePreserving (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d))
      (I.Q F) (I.Q F))
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (l : RoadLabel) (k : ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o l
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) k) =ᵐ[I.Q F]
      fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o
        (shiftLabel l (RealizedAccess.relativeSite o d)) (withPhases I π ω)
        (k + siteCoord (RealizedAccess.relativeSite o d) l.family) := by
  set w := RealizedAccess.world o with hw
  set Δ := siteDisplacement I d with hΔ
  set l' := shiftLabel l (RealizedAccess.relativeSite o d) with hl'
  set m₀ := siteCoord (RealizedAccess.relativeSite o d) l.family with hm₀
  set R := Improvement.phasedRadius I with hR
  set s := meshShift d w with hs
  set c := PilotReplacement.calIncrement hPF hp hMoment hμ I w Δ with hc
  set G := CcsGood hPF hp hMoment hμ I o d with hG
  have hfree : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) →
      x ∈ {ω | G ω} → y ∈ {ω | G ω} :=
    fun x y hxy hx => ccsGood_phaseFree hPF hp hMoment hμ I o d x y hxy hx
  have hGae : ∀ᵐ ω ∂I.Q F, ω ∈ {ω | G ω} := ae_ccsGood hPF hp hMoment hμ I o d
  -- the potential differences of the gauge formula on the good event
  have hΔeq : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ), ∀ x ∈ {ω | G ω},
      (Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l k) (completedCoarseShift I w d x) -
        Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
          (z + (4 * (R : ℤ), 4 * (R : ℤ))) (completedCoarseShift I w d x))
          (completedCoarseShift I w d x)) =
      Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l' (k + m₀)) x -
        Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
          (z + s + (4 * (R : ℤ), 4 * (R : ℤ))) x) x := by
    intro b z x hx
    obtain ⟨J, K', h1, h2⟩ := phasedReference_ccs I o d b (z + (4 * (R : ℤ), 4 * (R : ℤ))) x
    rw [show z + s + (4 * (R : ℤ), 4 * (R : ℤ)) = z + (4 * (R : ℤ), 4 * (R : ℤ)) + s by abel, h1, h2,
      potential_label_ccs hPF hp hMoment hμ I o d h077 x hx l k,
      potential_label_ccs hPF hp hMoment hμ I o d h077 x hx ⟨1, J⟩ K']
    ring
  have hK1 := ae_signedKernel_eq_phaseFree I (Fields.phaseCoordinates (I := I))
    (f := fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l k)
      (completedCoarseShift I w d x))
    (g := fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l' (k + m₀)) x - c x)
    {ω | G ω} hGae hfree (fun x hx => potential_label_ccs hPF hp hMoment hμ I o d h077 x hx l k)
  have hK2 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ξ : I.Ω),
      (∀ i, i ∉ Fields.phaseCoordinates (I := I) → ξ i = ω i) →
      Access.signedKernel (I.Q F)
          ({i | Gauges.cell I w b i ∈ Fields.square R (z + s)} ∪ Fields.phaseCoordinates (I := I))
          (fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l k)
              (completedCoarseShift I w d x) -
            Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
              (z + (4 * (R : ℤ), 4 * (R : ℤ))) (completedCoarseShift I w d x))
              (completedCoarseShift I w d x)) ξ =
        Access.signedKernel (I.Q F)
          ({i | Gauges.cell I w b i ∈ Fields.square R (z + s)} ∪ Fields.phaseCoordinates (I := I))
          (fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l' (k + m₀)) x -
            Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
              (z + s + (4 * (R : ℤ), 4 * (R : ℤ))) x) x) ξ :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun z =>
      ae_signedKernel_eq_phaseFree I _ {ω | G ω} hGae hfree (hΔeq b z)
  have hK3 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ξ : I.Ω),
      (∀ i, i ∉ Fields.phaseCoordinates (I := I) → ξ i = ω i) →
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l k)
              (completedCoarseShift I w d x) -
            Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
              (z + (4 * (R : ℤ), 4 * (R : ℤ))) (completedCoarseShift I w d x))
              (completedCoarseShift I w d x)) ξ =
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun x => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o l' (k + m₀)) x -
            Gauges.potential hPF hp hMoment hμ I (Improvement.phasedReference I w b
              (z + s + (4 * (R : ℤ), 4 * (R : ℤ))) x) x) ξ :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun z =>
      ae_signedKernel_eq_phaseFree I _ {ω | G ω} hGae hfree (hΔeq b z)
  filter_upwards [hK1, hK2, hK3] with ω h1 h2 h3
  set ξ := withPhases I π ω with hξ
  have hξω : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → ξ i = ω i :=
    fun i hi => withPhases_spatial I π ω fun k' hk' => hi ⟨k'.1, k'.2, hk'⟩
  simp only [RealizedAccess.markedGauge, Improvement.phasedGauge]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlw : labelWorld (RealizedAccess.label I o l k) = w := rfl
  have hlw' : labelWorld (RealizedAccess.label I o l' (k + m₀)) = w := rfl
  rw [hlw, hlw', phasedRegistration_label_ccs I o d l k ξ b,
    signedKernel_ccs I w d h076, signedKernel_ccs I w d h076, signedKernel_ccs I w d h076,
    ccsSet_phaseCoordinates, window_ccs]
  rw [h1 ξ hξω, PilotReplacement.signedKernel_phase_sub I _ c
      (PilotReplacement.calIncrement_phaseFree hPF hp hMoment hμ I w Δ)
      (PilotReplacement.integrable_calIncrement hPF hp hMoment hμ I w Δ)
      (PilotReplacement.integral_calIncrement hPF hp hMoment hμ I w Δ) ξ,
    h2 b _ ξ hξω, h3 b _ ξ hξω]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
