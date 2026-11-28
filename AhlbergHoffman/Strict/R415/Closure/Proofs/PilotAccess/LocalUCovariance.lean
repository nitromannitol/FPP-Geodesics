/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CovarianceLift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CompletedShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessCopies
import Mathlib.Tactic

/-! # The local access envelope under the completed coarse shift

The completed coarse shift `T` reads the sample at relabeled coordinates (`PilotAudited.ccsCoord`)
and preserves the world law (`measurePreserving_completedLatticeShift'`), so a product kernel
at `T ω` is the kernel of `f ∘ T` on the relabeled set (`spatialKernel_ccs`). The relabeled
neighbourhood of `c` is the neighbourhood of `c + siteVec (relativeSite o d)`: spatial cells move by
the mesh shift, and the wall phase keys move to the keys of the shifted walls
(`ccsSet_neighborhood`). Kernels of almost surely equal functions agree almost surely
(`spatialKernel_congr_ae`). With the covariance of the access envelope this gives the covariance of `localU` (`localU_ccs`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **A product kernel at the shifted sample** is the kernel of the shifted function on the
relabeled coordinates. -/
theorem spatialKernel_ccs (I : Run P p S) (w : WorldKey) (d : Site) (A : Set I.Coord)
    (f : I.Ω → ℝ≥0∞) (ω : I.Ω) :
    spatialKernel (I.Q F) A f (completedCoarseShift I w d ω) =
      spatialKernel (I.Q F) (PilotAudited.ccsSet I w d A)
        (fun ω' => f (completedCoarseShift I w d ω')) ω := by
  unfold spatialKernel
  have hm : MeasurePreserving (PilotAudited.ccsEquiv I w d) (I.Q F) (I.Q F) :=
    PilotAudited.measurePreserving_completedCoarseShift I w d
      (measurePreserving_completedLatticeShift' I w _)
  rw [← hm.lintegral_comp_emb (PilotAudited.ccsEquiv I w d).measurableEmbedding
    (fun y => f (merge A (completedCoarseShift I w d ω) y))]
  congr 1
  funext y
  exact congrArg f (PilotAudited.merge_ccs I w d A ω y)

/-- Kernels of almost surely equal functions agree almost surely. -/
theorem spatialKernel_congr_ae (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ≥0∞}
    (hfg : f =ᵐ[I.Q F] g) :
    ∀ᵐ ω ∂I.Q F, spatialKernel (I.Q F) A f ω = spatialKernel (I.Q F) A g ω := by
  have hmp := measurePreserving_merge (World.coordinateLaw (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) F) A
  have hQ : I.Q F = Measure.infinitePi (World.coordinateLaw (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) F) := rfl
  have h2 : ∀ᵐ q ∂(I.Q F).prod (I.Q F), f (merge A q.1 q.2) = g (merge A q.1 q.2) := by
    rw [hQ] at hfg ⊢
    exact hmp.quasiMeasurePreserving.ae hfg
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with ω hω
  exact lintegral_congr_ae hω

/-- The wall phase key of the wall `c.1 + j − R` is relabeled to that of the shifted wall. -/
theorem ccsCoord_key (I : Run P p S) (o : Fin 2) (d : Site) (R : ℕ) (c : ℤ × ℤ)
    (j : Fin (2 * R + 1)) :
    PilotAudited.ccsCoord I (RealizedAccess.world o) d (phaseCoord I (RealizedAccess.keys I o R c j)) =
      phaseCoord I (RealizedAccess.keys I o R (c + siteVec (RealizedAccess.relativeSite o d)) j) := by
  have hJ := PilotAudited.copyOrigin_copy_shiftLabel I o ⟨1, c.1 + (j : ℕ) - R⟩ d
  have hsh : shiftLabel (⟨1, c.1 + (j : ℕ) - R⟩ : RoadLabel) (RealizedAccess.relativeSite o d) =
      ⟨1, (c + siteVec (RealizedAccess.relativeSite o d)).1 + (j : ℕ) - R⟩ := by
    simp only [shiftLabel, Prod.fst_add, RoadLabel.mk.injEq, true_and, one_ne_zero, ite_false]
    ring
  rw [hsh, PilotAudited.copyOrientation_copy, copy_of_family_eq I o _ rfl,
    copy_of_family_eq I o _ rfl] at hJ
  simp only [ite_true, PilotAudited.siteCoord_relativeSite, one_ne_zero, ite_false] at hJ
  have ho : Gauges.orientation (RealizedAccess.world o) = o := Gauges.orientation_worldKey _ _ _
  simp only [RealizedAccess.keys, Gauges.phaseKey, phaseCoord, PilotAudited.ccsCoord,
    wallLongitudinalDisplacement]
  rw [show (Gauges.wallCopy I (RealizedAccess.world o) (c.1 + (j : ℕ) - R)).1.1 =
      RealizedAccess.world o from rfl,
    show (Gauges.wallCopy I (RealizedAccess.world o)
      ((c + siteVec (RealizedAccess.relativeSite o d)).1 + (j : ℕ) - R)).1.1 =
      RealizedAccess.world o from rfl, ho, hJ]
  congr 3
  abel

/-- **The relabeled neighbourhood is the neighbourhood of the shifted cell.** -/
theorem ccsSet_neighborhood (I : Run P p S) (o : Fin 2) (d : Site) (R : ℕ) (c : ℤ × ℤ) :
    PilotAudited.ccsSet I (RealizedAccess.world o) d (RealizedAccess.neighborhood I o R c) =
      RealizedAccess.neighborhood I o R (c + siteVec (RealizedAccess.relativeSite o d)) := by
  set w := RealizedAccess.world o with hw
  set v := siteVec (RealizedAccess.relativeSite o d) with hv
  have hms : PilotAudited.meshShift d w = v := by
    simp only [PilotAudited.meshShift, hw, RealizedAccess.world, Gauges.orientation_worldKey, hv,
      PilotAudited.siteVec_relativeSite]
  have hsp : ∀ q : I.Coord, q ∈ spatialSet I ↔ q ∉ Fields.phaseCoordinates (I := I) := by
    intro q
    simp only [spatialSet, Fields.phaseCoordinates, phaseCoord, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro h a b hq
      exact h (a, b) hq
    · intro h k hq
      exact h k.1 k.2 hq
  have hcell : ∀ q, q ∉ Fields.phaseCoordinates (I := I) →
      RealizedAccess.cell I o (PilotAudited.ccsCoord I w d q) = RealizedAccess.cell I o q + v := by
    intro q hq
    rw [← hms]
    exact PilotAudited.cell_ccsCoord I w d w _ q hq
  have hbox : ∀ z : ℤ × ℤ, z ∈ cellBox c R ↔ z + v ∈ cellBox (c + v) R := by
    intro z
    simp only [mem_cellBox, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  ext q
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hi with ⟨hcellI, hspI⟩ | ⟨k, ⟨j, rfl⟩, rfl⟩
    · have hnp : i ∉ Fields.phaseCoordinates (I := I) := (hsp i).1 hspI
      left
      refine ⟨?_, (hsp _).2 fun h => hnp ((PilotAudited.ccsCoord_mem_phase_iff I w d i).1 h)⟩
      show RealizedAccess.cell I o (PilotAudited.ccsCoord I w d i) ∈ (cellBox (c + v) R : Set _)
      rw [hcell i hnp]
      exact (hbox _).1 hcellI
    · right
      exact ⟨_, ⟨j, rfl⟩, (ccsCoord_key I o d R c j).symm⟩
  · intro hq
    refine ⟨PilotAudited.ccsCoordInv I w d q, ?_, PilotAudited.ccsCoord_inv I w d q⟩
    rcases hq with ⟨hcellQ, hspQ⟩ | ⟨k, ⟨j, rfl⟩, rfl⟩
    · have hnpq : q ∉ Fields.phaseCoordinates (I := I) := (hsp q).1 hspQ
      have hnp : PilotAudited.ccsCoordInv I w d q ∉ Fields.phaseCoordinates (I := I) := by
        intro h
        apply hnpq
        rw [← PilotAudited.ccsCoord_inv I w d q]
        exact (PilotAudited.ccsCoord_mem_phase_iff I w d _).2 h
      left
      refine ⟨?_, (hsp _).2 hnp⟩
      have h1 := hcell _ hnp
      rw [PilotAudited.ccsCoord_inv] at h1
      show RealizedAccess.cell I o (PilotAudited.ccsCoordInv I w d q) ∈ (cellBox c R : Set _)
      exact (hbox _).2 (by rw [← h1]; exact hcellQ)
    · right
      refine ⟨_, ⟨j, rfl⟩, ?_⟩
      rw [← ccsCoord_key I o d R c j, PilotAudited.ccsCoordInv_coord]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The local access envelope is covariant under the completed coarse shift.** -/
theorem localU_ccs (D : AccessDesign) (I : Run P p S) (o : Fin 2) (d : Site) (c : ℤ × ℤ)
    (hU : (fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        (c + siteVec (RealizedAccess.relativeSite o d)) ω) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
        (completedCoarseShift I (RealizedAccess.world o) d ω)) :
    (fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o
        (c + siteVec (RealizedAccess.relativeSite o d)) ω) =ᵐ[I.Q F]
      fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o c
        (completedCoarseShift I (RealizedAccess.world o) d ω) := by
  filter_upwards [spatialKernel_congr_ae I (RealizedAccess.neighborhood I o
    (RealizedAccess.envelopeRadius D I.plan.H) (c + siteVec (RealizedAccess.relativeSite o d))) hU]
    with ω hω
  unfold RealizedAccess.localU
  rw [spatialKernel_ccs, ccsSet_neighborhood]
  exact hω

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
