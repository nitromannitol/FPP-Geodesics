/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Neighborhoods

/-!
# The angular chart with a prescribed missing direction
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def slitAngle (φ : ℂ) (u : Plane) : ℝ :=
  (planeToComplex u * star (-φ)).arg

theorem mul_conj_neg_mem_slitPlane {z φ : ℂ} (hz : ‖z‖ = 1) (hφ : ‖φ‖ = 1)
    (hne : z ≠ φ) : z * star (-φ) ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have hd0 : star (-φ) ≠ 0 := by simpa only [star_ne_zero, neg_ne_zero] using
    (norm_ne_zero_iff.mp (hφ ▸ one_ne_zero))
  have hn : ‖z * star (-φ)‖ = 1 := by rw [norm_mul, norm_star, norm_neg, hz, hφ, one_mul]
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, mul_ne_zero hz0 hd0⟩
  intro harg
  have hearg : (z * star (-φ)).arg = (-1 : ℂ).arg := by
    simpa only [Complex.arg_neg_one] using harg
  have hrot : z * star (-φ) = -1 := by
    have he := (Complex.arg_eq_arg_iff (mul_ne_zero hz0 hd0) (by norm_num : (-1 : ℂ) ≠ 0)).mp hearg
    simpa only [hn, norm_neg, norm_one, Complex.ofReal_one, div_one, one_mul] using he
  have hdd : star (-φ) * (-φ) = 1 := by
    simpa only [starRingEnd_apply, norm_neg, hφ, Complex.ofReal_one, one_pow]
      using Complex.conj_mul' (-φ)
  apply hne
  calc
    z = z * (star (-φ) * (-φ)) := by rw [hdd, mul_one]
    _ = (z * star (-φ)) * (-φ) := (mul_assoc _ _ _).symm
    _ = φ := by rw [hrot]; ring

theorem continuousAt_slitAngle {φ : ℂ} (hφ : ‖φ‖ = 1) {u : Plane}
    (hu : ‖u‖ = 1) (hne : planeToComplex u ≠ φ) : ContinuousAt (slitAngle φ) u := by
  unfold slitAngle
  apply ContinuousAt.comp' (f := fun v : Plane => planeToComplex v * star (-φ))
  · exact Complex.continuousAt_arg
      (mul_conj_neg_mem_slitPlane ((norm_planeToComplex u).trans hu) hφ hne)
  · exact (continuous_planeToComplex.mul_const _).continuousAt

theorem slitAngle_injOn_sphere {φ : ℂ} (hφ : ‖φ‖ = 1) :
    Set.InjOn (slitAngle φ) (Metric.sphere (0 : Plane) 1) := by
  intro u hu v hv huv
  have hn (u : Plane) (hu : u ∈ Metric.sphere (0 : Plane) 1) :
      ‖planeToComplex u * star (-φ)‖ = 1 := by
    rw [norm_mul, norm_star, norm_neg, norm_planeToComplex,
      mem_sphere_zero_iff_norm.mp hu, hφ, one_mul]
  have hu' : planeToComplex u * star (-φ) ≠ 0 := norm_ne_zero_iff.mp (hn u hu ▸ one_ne_zero)
  have hv' : planeToComplex v * star (-φ) ≠ 0 := norm_ne_zero_iff.mp (hn v hv ▸ one_ne_zero)
  have he := (Complex.arg_eq_arg_iff hu' hv').mp huv
  rw [hn u hu, hn v hv, Complex.ofReal_one, div_one, one_mul] at he
  have hd : star (-φ) ≠ 0 := by
    simpa only [star_ne_zero, neg_ne_zero] using (norm_ne_zero_iff.mp (hφ ▸ one_ne_zero))
  have hC := mul_right_cancel₀ hd he
  apply (Convex.eq_iff u v).mpr
  simpa only [planeToComplex] using And.intro (congrArg Complex.re hC) (congrArg Complex.im hC)

theorem argCCW_of_slitAngle_lt {φ : ℂ} (hφ : ‖φ‖ = 1) {u v w : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : slitAngle φ u < slitAngle φ v) (hvw : slitAngle φ v < slitAngle φ w) :
    ArgCCW (planeToComplex u) (planeToComplex v) (planeToComplex w) := by
  have hn (p : Plane) (hp : ‖p‖ = 1) : planeToComplex p ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_planeToComplex p).trans hp ▸ one_ne_zero)
  have hd : star (-φ) ≠ 0 := by
    simpa only [star_ne_zero, neg_ne_zero] using (norm_ne_zero_iff.mp (hφ ▸ one_ne_zero))
  apply (argCCW_mul_right_iff (hn u hu) (hn v hv) (hn w hw) hd).mp
  exact ⟨mul_ne_zero (hn u hu) hd, mul_ne_zero (hn v hv) hd, mul_ne_zero (hn w hw) hd,
    Or.inl ⟨huv, hvw⟩⟩

end AhlbergHoffman.A2.PartA
