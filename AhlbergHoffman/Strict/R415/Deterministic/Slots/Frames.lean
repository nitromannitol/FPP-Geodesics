/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Bands
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Costs
public import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases

/-! # The network frame and the sloped frame

The setting has vertical `B`-walls, a sloping baseline and `r = s/1000`; the network frame
comes with a coordinate-conversion bound.

`networkFrame g` is the road frame followed by the inverse shear; in it the two
road directions are the coordinate axes. `slopedFrame g` follows it by
`(x, y) ↦ (x, s x + y)`, so `A = (1, s)` and `B = (0, 1)`, and its transverse
coordinate `y - s x` is exactly the network's second coordinate. Tracking of a
baseline in the original frame therefore puts every traversed edge in a tube of
half-width `2r`, and the tube is invariant under the longitudinal lattice period.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### The shear and the network frame -/

def shearMap (s : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi (fun i => if i = 0 then
    ContinuousLinearMap.proj 0 + s • ContinuousLinearMap.proj 1
    else s • ContinuousLinearMap.proj 0 + ContinuousLinearMap.proj 1)

theorem shearMap_zero (s : ℝ) (x : Fin 2 → ℝ) : shearMap s x 0 = x 0 + s * x 1 := rfl
theorem shearMap_one (s : ℝ) (x : Fin 2 → ℝ) : shearMap s x 1 = s * x 0 + x 1 := rfl

theorem shear_den_pos (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1 / 4) : 0 < 1 - s ^ 2 := by
  nlinarith only [hs, hs']

def shearEquiv (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1 / 4) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun := shearMap s
  invFun := fun y => (1 - s ^ 2)⁻¹ • shearMap (-s) y
  left_inv := by
    intro x
    have hd := (shear_den_pos s hs hs').ne'
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;> simp only [Pi.smul_apply, smul_eq_mul, shearMap_zero, shearMap_one] <;>
      field_simp <;> ring
  right_inv := by
    intro x
    have hd := (shear_den_pos s hs hs').ne'
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;> simp only [shearMap_zero, shearMap_one, Pi.smul_apply, smul_eq_mul] <;>
      field_simp <;> ring
  map_add' := map_add (shearMap s)
  map_smul' := map_smul (shearMap s)
  continuous_toFun := (shearMap s).continuous
  continuous_invFun := by fun_prop

theorem norm_shearMap_le (s : ℝ) (x : Fin 2 → ℝ) : ‖shearMap s x‖ ≤ (1 + |s|) * ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 1
  apply (pi_norm_le_iff_of_nonempty _).mpr
  simp only [Real.norm_eq_abs]
  rw [Fin.forall_fin_two]
  constructor
  · rw [shearMap_zero]
    calc |x 0 + s * x 1| ≤ |x 0| + |s| * |x 1| := by
          simpa only [abs_mul] using abs_add_le (x 0) (s * x 1)
      _ ≤ ‖x‖ + |s| * ‖x‖ := add_le_add h0 (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      _ = _ := by ring
  · rw [shearMap_one]
    calc |s * x 0 + x 1| ≤ |s| * |x 0| + |x 1| := by
          simpa only [abs_mul] using abs_add_le (s * x 0) (x 1)
      _ ≤ |s| * ‖x‖ + ‖x‖ := add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)) h1
      _ = _ := by ring

theorem norm_shearEquiv_symm_le_two (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1 / 4) (x : Fin 2 → ℝ) :
    ‖(shearEquiv s hs hs').symm x‖ ≤ 2 * ‖x‖ := by
  have hd := shear_den_pos s hs hs'
  change ‖(1 - s ^ 2)⁻¹ • shearMap (-s) x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  have hn := norm_shearMap_le (-s) x
  rw [abs_neg, abs_of_nonneg hs] at hn
  have hc : (1 - s ^ 2)⁻¹ * (1 + s) ≤ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ hd]
    nlinarith only [hs, hs']
  calc (1 - s ^ 2)⁻¹ * ‖shearMap (-s) x‖ ≤ (1 - s ^ 2)⁻¹ * ((1 + s) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hd.le)
    _ = ((1 - s ^ 2)⁻¹ * (1 + s)) * ‖x‖ := (mul_assoc _ _ _).symm
    _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem geometry_s_lt_real {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    (g.s : ℝ) < 1 / 4 := by
  have hc : (g.s : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr g.s_lt
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hc
  exact hc

/-- The frame in which the two road directions are the coordinate axes. -/
def networkFrame {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  g.frame.trans (shearEquiv (g.s : ℝ) (by exact_mod_cast g.s_pos.le) (geometry_s_lt_real g)).symm

theorem networkFrame_directionA {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    networkFrame g (Roads.directionA g) = Pi.single 0 1 := by
  let e := shearEquiv (g.s : ℝ) (by exact_mod_cast g.s_pos.le) (geometry_s_lt_real g)
  apply e.injective
  change e (e.symm (g.frame (Roads.directionA g))) = e (Pi.single 0 1)
  rw [e.apply_symm_apply, Roads.frame_directionA]
  change _ = shearMap (g.s : ℝ) (Pi.single 0 1)
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> simp [shearMap_zero, shearMap_one]

theorem networkFrame_directionB {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    networkFrame g (Roads.directionB g) = Pi.single 1 1 := by
  let e := shearEquiv (g.s : ℝ) (by exact_mod_cast g.s_pos.le) (geometry_s_lt_real g)
  apply e.injective
  change e (e.symm (g.frame (Roads.directionB g))) = e (Pi.single 1 1)
  rw [e.apply_symm_apply, Roads.frame_directionB]
  change _ = shearMap (g.s : ℝ) (Pi.single 1 1)
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> simp [shearMap_zero, shearMap_one]

theorem norm_networkFrame_le_two {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (x : Plane) : ‖networkFrame g x‖ ≤ 2 * ‖g.frame x‖ :=
  norm_shearEquiv_symm_le_two (g.s : ℝ) (by exact_mod_cast g.s_pos.le) (geometry_s_lt_real g)
    (g.frame x)

/-! ### The sloped frame -/

def slopedCoordinates (s : ℝ) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun x := fun i => if i = 0 then x 0 else s * x 0 + x 1
  invFun y := fun i => if i = 0 then y 0 else y 1 - s * y 0
  left_inv x := by
    ext i
    fin_cases i <;> norm_num
  right_inv x := by
    ext i
    fin_cases i <;> norm_num
  map_add' x y := by
    ext i
    fin_cases i <;> norm_num [Pi.add_apply]
    ring
  map_smul' a x := by
    ext i
    fin_cases i <;> norm_num [Pi.smul_apply]
    ring
  continuous_toFun := continuous_pi fun i => by split_ifs <;> fun_prop
  continuous_invFun := continuous_pi fun i => by split_ifs <;> fun_prop

theorem slopedCoordinates_zero (s : ℝ) (x : Fin 2 → ℝ) : slopedCoordinates s x 0 = x 0 := rfl

theorem slopedCoordinates_one (s : ℝ) (x : Fin 2 → ℝ) :
    slopedCoordinates s x 1 = s * x 0 + x 1 := rfl

theorem norm_slopedCoordinates_le (s : ℝ) (x : Fin 2 → ℝ) :
    ‖slopedCoordinates s x‖ ≤ (1 + |s|) * ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 1
  apply (pi_norm_le_iff_of_nonempty _).mpr
  rw [Fin.forall_fin_two]
  constructor
  · rw [slopedCoordinates_zero, Real.norm_eq_abs]
    exact h0.trans (by nlinarith only [abs_nonneg s, norm_nonneg x])
  · rw [slopedCoordinates_one, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans ((add_le_add
      (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left h0 (abs_nonneg s)) h1).trans_eq
        (by ring))

/-- Vertical `B`-walls and the sloping primary baseline. -/
def slopedFrame {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  (networkFrame g).trans (slopedCoordinates (g.s : ℝ))

theorem slopedFrame_directionA {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    slopedFrame g (Roads.directionA g) = Pi.single 0 1 + (g.s : ℝ) • Pi.single 1 1 := by
  change slopedCoordinates (g.s : ℝ) (networkFrame g (Roads.directionA g)) = _
  rw [networkFrame_directionA]
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> norm_num [slopedCoordinates_zero, slopedCoordinates_one]

theorem slopedFrame_directionB {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    slopedFrame g (Roads.directionB g) = Pi.single 1 1 := by
  change slopedCoordinates (g.s : ℝ) (networkFrame g (Roads.directionB g)) = _
  rw [networkFrame_directionB]
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> norm_num [slopedCoordinates_zero, slopedCoordinates_one]

/-- The conversion from the original frame costs at most a factor four. -/
theorem norm_slopedFrame_le_four {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (x : Plane) : ‖slopedFrame g x‖ ≤ 4 * ‖g.frame x‖ := by
  have hs : |(g.s : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast g.s_pos.le)]
    exact (geometry_s_lt_real g).le.trans (by norm_num)
  exact (norm_slopedCoordinates_le (g.s : ℝ) (networkFrame g x)).trans
    ((mul_le_mul_of_nonneg_left (norm_networkFrame_le_two g x) (by positivity)).trans (by
      nlinarith only [hs, norm_nonneg (g.frame x)]))

theorem slopedFrame_symm_vertical {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    (slopedFrame g).symm (Pi.single 1 1) = Roads.directionB g := by
  apply (slopedFrame g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, slopedFrame_directionB]

theorem slopedFrame_symm_baseline {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    (slopedFrame g).symm (Pi.single 0 1) + (g.s : ℝ) • (slopedFrame g).symm (Pi.single 1 1) =
      Roads.directionA g := by
  apply (slopedFrame g).injective
  rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, slopedFrame_directionA]

/-- The sloped transverse coordinate is the network's second coordinate. -/
theorem slopedFrame_transverse {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (x : Plane) :
    transverseCoordinate (slopedFrame g) 1 (g.s : ℝ) x = networkFrame g x 1 := by
  simp only [transverseCoordinate, div_one, slopedFrame,
    ContinuousLinearEquiv.trans_apply, slopedCoordinates_zero, slopedCoordinates_one]
  ring

/-! ### Tracked baselines and their tubes -/

/-! ### Clearances for the source tracking radius -/

theorem vertical_tracking_of_norm (R : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n column offset ρ : ℝ)
    (hR : ∀ u, ‖frame ((1 / n) • walkPoint R u -
      (column • frame.symm (Pi.single 0 1) + offset • frame.symm (Pi.single 1 1) +
        R.1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ) :
    ∀ u, |frame ((1 / n) • walkPoint R u) 0 - column| ≤ ρ ∧
      |frame ((1 / n) • walkPoint R u) 1 - (offset + R.1.2 u)| ≤ ρ := by
  intro u
  have hn i := (norm_le_pi_norm (frame ((1 / n) • walkPoint R u -
    (column • frame.symm (Pi.single 0 1) + offset • frame.symm (Pi.single 1 1) +
      R.1.2 u • frame.symm (Pi.single 1 1)))) i).trans (hR u)
  constructor
  · simpa only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_one, add_zero,
      Real.norm_eq_abs] using hn 0
  · simpa only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one, zero_add,
      Real.norm_eq_abs] using hn 1

end AhlbergHoffman.Strict.R415.Deterministic.Slots
