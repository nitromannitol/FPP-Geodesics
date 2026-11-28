/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxCovariance
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxMetric
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Fixed-slope uniqueness: translation of candidate rays along the boundary

A full ray in the shifted environment `θ_{mτ} ω`, together with its Busemann function, its linear
asymptote and its restricted limit function on the half-plane, translates to the same data in `ω`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_normalCoord_add_smul_tau (n : Z2) (m : ℤ) (x : Z2) :
    normalCoord n (x + m • fixedTau n) = normalCoord n x := by
  simp [normalCoord, fixedTau]
  ring

theorem fixed_halfPlane_add_smul_tau (n a : Z2) (m : ℤ) (x : Z2) :
    x + m • fixedTau n ∈ fixedHalfPlane n a ↔ x ∈ fixedHalfPlane n a := by
  simp only [fixedHalfPlane, Set.mem_ofPred_eq]
  rw [fixed_normalCoord_add_smul_tau]

/-- Translation of a half-plane point by `m` boundary steps. -/
def fixedShiftPt (n a : Z2) (m : ℤ) (x : fixedHalfPlane n a) : fixedHalfPlane n a :=
  ⟨(x : Z2) + m • fixedTau n, (fixed_halfPlane_add_smul_tau n a m x).2 x.property⟩

theorem fixedShiftPt_coe (n a : Z2) (m : ℤ) (x : fixedHalfPlane n a) :
    (fixedShiftPt n a m x : Z2) = (x : Z2) + m • fixedTau n := rfl

theorem fixedShiftPt_shiftPt (n a : Z2) (l m : ℤ) (x : fixedHalfPlane n a) :
    fixedShiftPt n a m (fixedShiftPt n a l x) = fixedShiftPt n a (l + m) x := by
  apply Subtype.ext
  simp only [fixedShiftPt_coe, add_smul, add_assoc]

theorem fixedShiftPt_zero (n a : Z2) (x : fixedHalfPlane n a) :
    fixedShiftPt n a 0 x = x := by
  apply Subtype.ext
  simp [fixedShiftPt_coe]

theorem fixedShiftPt_boundary (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (hp : fixedBoundaryParam n a p) (k m : ℤ) :
    fixedShiftPt n a m (p k) = p (k + m) := by
  apply Subtype.ext
  rw [fixedShiftPt_coe, hp k, hp (k + m)]
  simp only [fixedBoundaryPoint, add_smul, add_assoc]

theorem fixed_hH_shift (n a : Z2) (m : ℤ) :
    ∀ x : Z2, x ∈ fixedHalfPlane n a ↔ x + m • fixedTau n ∈ fixedHalfPlane n a :=
  fun x => (fixed_halfPlane_add_smul_tau n a m x).symm

theorem fixed_isRay_shift {z : Z2} {ω : Config} {g : ℕ → Z2}
    (hg : IsRay (latticeShift z ω) g) :
    IsRay ω (fun k => g k + z) := by
  have h := mem_rays_map_configMap (gridTranslate z) ω (u := g 0)
    (g := g) ⟨rfl, hg⟩
  exact h.2

theorem fixed_busemannLinearTo_shift {z : Z2} {ω : Config} {g : ℕ → Z2}
    {r : Plane →L[ℝ] ℝ} (h : BusemannLinearTo (latticeShift z ω) g r) :
    BusemannLinearTo ω (fun k => g k + z) r := by
  have h' : BusemannLinearTo (R418.envAct z ω) (fun k => (g k + z) - z) r := by
    simpa only [add_sub_cancel_right, R418.envAct, latticeShift_eq_shift] using h
  exact R418.busemannLinearTo_of_envAct h'

/-- Restricted limits translate along the boundary. -/
theorem fixedRestrictedLimits_shift (n a : Z2) (m : ℤ) (ω : Config)
    (g : ℕ → fixedHalfPlane n a) (Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hB : fixedRestrictedLimits (latticeShift (m • fixedTau n) ω) (fixedHalfPlane n a) g Bh) :
    fixedRestrictedLimits ω (fixedHalfPlane n a) (fun k => fixedShiftPt n a m (g k))
      (fun x y => Bh (fixedShiftPt n a (-m) x) (fixedShiftPt n a (-m) y)) := by
  intro x y
  have hx := hB (fixedShiftPt n a (-m) x) (fixedShiftPt n a (-m) y)
  have key : ∀ (u v : fixedHalfPlane n a),
      fixedRestrictedTime (latticeShift (m • fixedTau n) ω) (fixedHalfPlane n a) u v =
        fixedRestrictedTime ω (fixedHalfPlane n a) (fixedShiftPt n a m u)
          (fixedShiftPt n a m v) := by
    intro u v
    exact fixedRay_restrictedTime_latticeShift (m • fixedTau n) (fixed_hH_shift n a m) ω u v
  have hxs : fixedShiftPt n a m (fixedShiftPt n a (-m) x) = x := by
    rw [fixedShiftPt_shiftPt, neg_add_cancel, fixedShiftPt_zero]
  have hys : fixedShiftPt n a m (fixedShiftPt n a (-m) y) = y := by
    rw [fixedShiftPt_shiftPt, neg_add_cancel, fixedShiftPt_zero]
  refine hx.congr (fun k => ?_)
  rw [key (fixedShiftPt n a (-m) x) (g k), key (fixedShiftPt n a (-m) y) (g k), hxs, hys]

/-- Translation of a candidate (full linear ray with restricted limits) back along the boundary. -/
theorem fixed_cand_shift (n a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (r : Plane →L[ℝ] ℝ) (i : ℤ) (ω : Config)
    (g : ℕ → fixedHalfPlane n a) (Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hray : IsRay (latticeShift (i • fixedTau n) ω) (fixedUnderlying g))
    (hlin : BusemannLinearTo (latticeShift (i • fixedTau n) ω) (fixedUnderlying g) r)
    (hlim : fixedRestrictedLimits (latticeShift (i • fixedTau n) ω) (fixedHalfPlane n a) g Bh) :
    ∃ (g' : ℕ → fixedHalfPlane n a) (B' : fixedHalfPlane n a → fixedHalfPlane n a → ℝ),
      IsRay ω (fixedUnderlying g') ∧ BusemannLinearTo ω (fixedUnderlying g') r ∧
      fixedRestrictedLimits ω (fixedHalfPlane n a) g' B' ∧
      ∀ x y : ℤ, B' (p x) (p y) = Bh (p (x - i)) (p (y - i)) := by
  refine ⟨fun k => fixedShiftPt n a i (g k),
    fun x y => Bh (fixedShiftPt n a (-i) x) (fixedShiftPt n a (-i) y),
    fixed_isRay_shift hray, fixed_busemannLinearTo_shift hlin,
    fixedRestrictedLimits_shift n a i ω g Bh hlim, ?_⟩
  intro x y
  simp only [fixedShiftPt_boundary n a p hp, sub_eq_add_neg]

/-- Shifting by `-(k τ)` after shifting by `k τ` is the identity. -/
theorem fixed_latticeShift_cancel (n : Z2) (k : ℤ) (ω : Config) :
    latticeShift ((-k) • fixedTau n) (latticeShift (k • fixedTau n) ω) = ω := by
  rw [latticeShift_latticeShift, ← add_smul, add_neg_cancel, zero_smul, latticeShift_zero]

/-- Integer powers of the boundary shift are lattice shifts. -/
theorem fixed_zpow_shift_apply (n : Z2) (i : ℤ) (ω : Config) :
    ((Shape.shift (fixedTau n)).toEquiv ^ i) ω = latticeShift (i • fixedTau n) ω := by
  rw [zpow_shift_apply', latticeShift_eq_shift]

end AhlbergHoffman.A2.PartA
