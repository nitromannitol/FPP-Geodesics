/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.East

/-!
# South is an accumulation direction of `L`

Output of the angle step of the west-ray lemma: under `EndsCCW L h U` for a west lattice ray `h`,
east is an accumulation direction of `L` and of `U`, and south of `L`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem rot_comm_planeRot (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    (x : Plane) : A (planeRot x) = planeRot (A x) := by
  obtain ⟨h0, h1⟩ := rotation_coords A hdet (planeRot x)
  obtain ⟨g0, g1⟩ := rotation_coords A hdet x
  ext i
  fin_cases i
  · show (A (planeRot x)) 0 = (planeRot (A x)) 0
    rw [h0]
    simp [planeRot, g1]; ring
  · show (A (planeRot x)) 1 = (planeRot (A x)) 1
    rw [h1]
    simp [planeRot, g0]; ring

theorem east_south_of_endsCCW {L U h : ℕ → ℤ × ℤ} (hL : Function.Injective L)
    (hU : Function.Injective U) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L)
    (hwestb : ∃ B κ : ℝ, 0 < κ ∧ ∀ k, (A (toPlane (h k))) 0 + |(A (toPlane (h k))) 1| ≤ B - κ * k)
    (hE : EndsCCW L h U) :
    A.symm (EuclideanSpace.single 0 1) ∈ dir L ∧ A.symm (EuclideanSpace.single 0 1) ∈ dir U ∧
      A.symm !₂[0, -1] ∈ dir L := by
  obtain ⟨hEL, hEU⟩ := east_mem_dir_of_endsCCW hL hU A hdet hLd hUd hwestb hE
  refine ⟨hEL, hEU, ?_⟩
  rw [hrot] at hEU
  obtain ⟨s, hs, hse⟩ := hEU
  have : A s = !₂[0, -1] := by
    have h1 : A (planeRot s) = EuclideanSpace.single 0 1 := by rw [hse]; simp
    rw [rot_comm_planeRot A hdet] at h1
    have a0 := congrArg (fun p : Plane => p 0) h1
    have a1 := congrArg (fun p : Plane => p 1) h1
    simp [planeRot] at a0 a1
    ext i; fin_cases i
    · simpa using a1
    · simp; linarith
  rw [← this]
  simpa using hs

end AhlbergHoffman.A2.PartB.Late
