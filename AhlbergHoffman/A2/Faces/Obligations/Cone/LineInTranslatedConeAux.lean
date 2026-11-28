/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# A translated cone contains a line: helpers

Cone-geometric steps for `exists_translatedCone_side`: the far points of a ray whose directions
lie in the interior of a cone lie in the cone, a cone with nonempty interior contains a
translate of every bounded set once pushed far enough along an interior direction, and a ray with
an accumulation direction outside a closed cone has infinitely many points outside every
translate of the cone.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- A nonzero lattice point whose normalized point lies in a cone lies in the cone. -/
theorem lineInCone_toPlane_mem_of_unitDir_mem {C : Set Plane}
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) {z : ℤ × ℤ} (hz : z ≠ 0)
    (h : unitDir z ∈ C) : toPlane z ∈ C := by
  have hn : ‖toPlane z‖ ≠ 0 := norm_ne_zero_iff.mpr (Shape.toPlane_ne_zero hz)
  have : toPlane z = ‖toPlane z‖ • unitDir z := by
    unfold unitDir
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [this]
  exact hCk _ h _ (norm_nonneg _)

/-- The far points of an injective path whose accumulation directions lie in the interior of a
cone lie in the cone. -/
theorem lineInCone_eventually_toPlane_mem {C : Set Plane}
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (hd : dir g ⊆ interior C) : ∀ᶠ k in atTop, toPlane (g k) ∈ C := by
  have hfin : {k | g k = 0}.Finite :=
    Set.Subsingleton.finite (fun a ha b hb => hg (ha.trans hb.symm))
  have hne : ∀ᶠ k in atTop, g k ≠ 0 := by
    have := hfin.eventually_cofinite_notMem
    exact Nat.cofinite_eq_atTop ▸ this
  filter_upwards [hne, A2.PartB.Late.eventually_unitDir_mem_of_dir_subset hg isOpen_interior hd]
    with k hk hk'
  exact lineInCone_toPlane_mem_of_unitDir_mem hCk hk (interior_subset hk')

/-- A convex cone is closed under addition. -/
theorem lineInCone_add_mem {C : Set Plane} (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) {y w : Plane} (hy : y ∈ C) (hw : w ∈ C) :
    y + w ∈ C := by
  have h := hCk _ (hCv hy hw (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)) 2 (by norm_num)
  convert h using 1
  rw [smul_add, smul_smul, smul_smul]
  norm_num

/-- Pushing far enough along an interior direction `e` of a cone moves every point of norm at most
`R` into the cone. -/
theorem lineInCone_exists_push {C : Set Plane} (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    {e : Plane} (he : e ∈ interior C) (R : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ y : Plane, ‖y‖ ≤ R → y + T • e ∈ C := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  refine ⟨max R 0 / δ + 1, by positivity, fun y hy => ?_⟩
  set T : ℝ := max R 0 / δ + 1 with hT
  have hTpos : 0 < T := by positivity
  have hRT : R < δ * T := by
    have : δ * T = max R 0 + δ := by
      rw [hT]; field_simp
    rw [this]
    linarith [le_max_left R 0]
  have hmem : e + T⁻¹ • y ∈ C := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg hTpos.le]
    calc T⁻¹ * ‖y‖ ≤ T⁻¹ * R := by gcongr
      _ < δ := by
        rw [inv_mul_lt_iff₀ hTpos]; linarith
  have := hCk _ hmem T hTpos.le
  rwa [smul_add, smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul, add_comm] at this

/-- A ray with an accumulation direction outside a closed cone has infinitely many points outside
every translate of the cone. -/
theorem lineInCone_frequently_notMem {C : Set Plane} (hCc : IsClosed C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g)
    {v : Plane} (hv : v ∈ dir g) (hvC : v ∉ C) (w : Plane) :
    ∃ᶠ k in atTop, toPlane (g k) + w ∉ C := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hCc.isOpen_compl v hvC
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg.tendsto_cofinite
  have hbig : ∀ᶠ k in atTop, 2 * ‖w‖ / η + 1 ≤ ‖toPlane (g k)‖ :=
    hnorm.eventually_ge_atTop _
  have hfreq : ∃ᶠ k in atTop, unitDir (g k) ∈ Metric.ball v (η / 2) :=
    mapClusterPt_iff_frequently.mp hv.2 _ (Metric.ball_mem_nhds v (by positivity))
  refine (hfreq.and_eventually hbig).mono fun k ⟨hk1, hk2⟩ hmem => ?_
  set r : ℝ := ‖toPlane (g k)‖ with hr
  have hrpos : 0 < r := by
    have : 0 ≤ 2 * ‖w‖ / η := by positivity
    linarith
  have hw : ‖w‖ < η / 2 * r := by
    have h1 : 2 * ‖w‖ / η < r := by linarith
    rw [div_lt_iff₀ hη] at h1
    linarith
  have hcone : unitDir (g k) + r⁻¹ • w ∈ C := by
    have := hCk _ hmem r⁻¹ (inv_nonneg.mpr hrpos.le)
    rwa [smul_add, show r⁻¹ • toPlane (g k) = unitDir (g k) from rfl] at this
  have hdist : dist (unitDir (g k) + r⁻¹ • w) v < η := by
    calc dist (unitDir (g k) + r⁻¹ • w) v
        ≤ dist (unitDir (g k) + r⁻¹ • w) (unitDir (g k)) + dist (unitDir (g k)) v :=
          dist_triangle _ _ _
      _ = r⁻¹ * ‖w‖ + dist (unitDir (g k)) v := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
            Real.norm_of_nonneg hrpos.le]
      _ < η / 2 + η / 2 := by
          have h1 : r⁻¹ * ‖w‖ < η / 2 := by
            rw [inv_mul_lt_iff₀ hrpos]; linarith
          have h2 : dist (unitDir (g k)) v < η / 2 := hk1
          linarith
      _ = η := by ring
  exact hball hdist hcone

end AhlbergHoffman.A2.Faces
