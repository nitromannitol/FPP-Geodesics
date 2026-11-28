/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurable
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupShift

/-!
# Auxiliary facts for the law of the face supremum

A face in the signed axes `a`, `Rot a` lists the corners of a unit square in a rotated cyclic order, and the
closed integral, the list sum and the face supremum depend only on the cyclic order; the integral of a
bounded function of the face supremum at a unit face is independent of the face, by stationarity.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Faces

/-- Rotating a closed list of four vertices does not change the closed integral. -/
theorem faceSupLaw_loopIntegral_rotate (ω : Config) (f g : ℤ × ℤ → ℝ) (p q r s : ℤ × ℤ) :
    loopIntegral ω f g [q, r, s, p] = loopIntegral ω f g [p, q, r, s] := by
  simp [loopIntegral, List.rotate]
  ring

/-- Rotating a closed list of four vertices does not change the list sum. -/
theorem faceSupLaw_listSum_rotate (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (p q r s : ℤ × ℤ) :
    listSum ω fs [q, r, s, p] = listSum ω fs [p, q, r, s] := by
  simp only [listSum, faceSupLaw_loopIntegral_rotate]

/-- Rotating a closed list of four vertices does not change the face supremum. -/
theorem faceSupLaw_faceSup_rotate (ω : Config) {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (p q r s : ℤ × ℤ) :
    faceSup ω H B [q, r, s, p] = faceSup ω H B [p, q, r, s] := by
  simp only [faceSup, faceSupLaw_listSum_rotate]

/-- A face in the signed axes `a`, `Rot a` has the face supremum of the unit face at its lower left corner. -/
theorem faceSupLaw_exists_unitFace (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (c : ℤ × ℤ) :
    ∃ c' : ℤ × ℤ, ∀ (ω : Config) (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ),
      faceSup ω H B (axisFace a c) = faceSup ω H B (unitFace c') := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨c, fun _ _ _ => rfl⟩
  · refine ⟨c + (-1, -1), fun ω H B => ?_⟩
    have h1 : axisFace (-1, 0) c =
        [c + (-1, -1) + (1, 1), c + (-1, -1) + (0, 1), c + (-1, -1), c + (-1, -1) + (1, 0)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [h1, unitFace_eq, faceSupLaw_faceSup_rotate, faceSupLaw_faceSup_rotate]
  · refine ⟨c + (-1, 0), fun ω H B => ?_⟩
    have h1 : axisFace (0, 1) c =
        [c + (-1, 0) + (1, 0), c + (-1, 0) + (1, 1), c + (-1, 0) + (0, 1), c + (-1, 0)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [h1, unitFace_eq, faceSupLaw_faceSup_rotate]
  · refine ⟨c + (0, -1), fun ω H B => ?_⟩
    have h1 : axisFace (0, -1) c =
        [c + (0, -1) + (0, 1), c + (0, -1), c + (0, -1) + (1, 0), c + (0, -1) + (1, 1)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, true_and, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [h1, unitFace_eq, faceSupLaw_faceSup_rotate, faceSupLaw_faceSup_rotate,
      faceSupLaw_faceSup_rotate]

/-- The truncated face supremum at a unit face has the same expectation as at the unit face at the origin
(stationarity of `P`). -/
theorem faceSupLaw_lintegral_unitFace (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (c : ℤ × ℤ) :
    ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c)) 1 ∂P =
      ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P := by
  have hmeas : Measurable fun ω => min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 :=
    (measurable_faceSup H B hHB.1 hHB.2.1 _).min measurable_const
  have hshift := faceSup_latticeShift P hP H B hHB c 0
  calc ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c)) 1 ∂P
      = ∫⁻ ω, min (faceSup (latticeShift c ω) (fun i => H i (latticeShift c ω))
          (fun i => B i (latticeShift c ω)) (unitFace 0)) 1 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hshift] with ω hω
        rw [hω, zero_add]
    _ = ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P :=
        (hP.ergodic.1 c).lintegral_comp hmeas

/-- Every face of `Q_N` in the signed axes `a`, `Rot a` contributes the same expectation as the unit face at
the origin. -/
theorem faceSupLaw_lintegral_axisFace (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (c : ℤ × ℤ) :
    ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (axisFace a c)) 1 ∂P =
      ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P := by
  obtain ⟨c', hc'⟩ := faceSupLaw_exists_unitFace a ha c
  simp only [hc']
  exact faceSupLaw_lintegral_unitFace P hP H B hHB c'

end AhlbergHoffman.A2.Faces
