/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Rotate
public import AhlbergHoffman.A2.PartB.LateAux.Order
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Direction sets of the rotated reference

Assembly step for the late-witness lemma: the direction set of the upper
reference is the quarter turn of the direction set of the lower one.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

theorem planeRot_smul (c : ℝ) (x : Plane) : planeRot (c • x) = c • planeRot x := by
  rw [← PartA.planeRotL_apply, ← PartA.planeRotL_apply]
  exact map_smul _ _ _

theorem continuous_planeRot : Continuous planeRot := by
  have : planeRot = PartA.planeRotL := by
    funext x; exact (PartA.planeRotL_apply x).symm
  rw [this]; exact PartA.planeRotL.continuous

theorem planeRot_four (x : Plane) : planeRot (planeRot (planeRot (planeRot x))) = x := by
  ext i
  fin_cases i <;> simp [planeRot]

theorem unitDir_gridRot' (z : ℤ × ℤ) : unitDir (gridRot z) = planeRot (unitDir z) := by
  unfold unitDir
  rw [PartA.toPlane_gridRot, PartA.norm_planeRot, planeRot_smul]

theorem dir_gridRot (g : ℕ → ℤ × ℤ) :
    dir (fun k => gridRot (g k)) = planeRot '' dir g := by
  have key : ∀ (f : ℕ → Plane) (u : Plane),
      MapClusterPt (planeRot u) atTop (fun k => planeRot (f k)) ↔ MapClusterPt u atTop f := by
    intro f u
    constructor
    · intro h
      have h3 : Continuous (fun x => planeRot (planeRot (planeRot x))) :=
        continuous_planeRot.comp (continuous_planeRot.comp continuous_planeRot)
      have := MapClusterPt.continuousAt_comp (f := fun x => planeRot (planeRot (planeRot x)))
        h3.continuousAt h
      simpa [Function.comp_def, planeRot_four] using this
    · intro h
      exact MapClusterPt.continuousAt_comp continuous_planeRot.continuousAt h
  ext u
  simp only [dir, mem_ofPred_eq, mem_image, unitDir_gridRot']
  constructor
  · rintro ⟨hu, hc⟩
    refine ⟨planeRot (planeRot (planeRot u)), ⟨?_, ?_⟩, planeRot_four u⟩
    · rw [PartA.norm_planeRot, PartA.norm_planeRot, PartA.norm_planeRot, hu]
    · rw [← key]; rw [planeRot_four]; exact hc
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    exact ⟨by rw [PartA.norm_planeRot, hw], (key _ _).2 hc⟩

theorem ne_rot_slope {q qU : Plane →L[ℝ] ℝ} (hq : q ≠ 0)
    (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x)))) : q ≠ qU := by
  intro h
  apply hq
  ext x
  have h1 : ∀ y : Plane, q (planeRot y) = q y := by
    intro y
    have := hqU (planeRot y)
    rw [← h, planeRot_four] at this
    exact this
  have h2 : q (-x) = q x := by
    have e : planeRot (planeRot x) = -x := by
      ext i; fin_cases i <;> simp [planeRot]
    rw [← e, h1, h1]
  have h3 : q (-x) = -q x := map_neg q x
  have : q x = 0 := by linarith
  simpa using this

/-- Almost surely the direction set of the upper reference is the quarter turn of the lower one. -/
theorem ae_dir_upper_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    {q qU : Plane →L[ℝ] ℝ} (hq : q ≠ 0)
    (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU) {K : Set Plane}
    (hK : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (FL ω x) = K) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (FU ω x) = planeRot '' K := by
  have hne := ne_rot_slope hq hqU
  have hL' := isCanonicalFamily_rotate P hP.symmetric hL hqU
  have h1 := hA21 hL hU hL'
  have h2 := hA21 hL hL' hU
  have h3 := PartA.ae_not_coalesce_of_slopes_ne hL hU hne
  have h4 := PartA.ae_not_coalesce_of_slopes_ne hL hL' hne
  have hKr : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (FL (rotateConfig ω) x) = K :=
    hP.symmetric.1.quasiMeasurePreserving.ae hK
  filter_upwards [h1, h2, h3, h4, hKr, ae_isMetricConfig P hP, hL.1.2.1, hU.1.2.1, hL'.1.2.1]
    with ω o1 o2 n3 n4 hKω hω rL rU rL'
  intro x
  have heq : FU ω x = fun k => gridRot (FL (rotateConfig ω) (gridRot.symm x) k) :=
    eq_of_no_cyclic_orders hω (rL x) (rU x) (rL' x) (n3 x x) (n4 x x)
      (fun h => (PartA.slopeCCW_pairwise_ne ((o1 x).1 h)).2.1 rfl)
      (fun h => (PartA.slopeCCW_pairwise_ne ((o2 x).1 h)).2.1 rfl)
  rw [heq, dir_gridRot, hKω]

end AhlbergHoffman.A2.PartB.Late
