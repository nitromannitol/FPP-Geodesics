/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainGeom
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Chain
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Separation
public import AhlbergHoffman.A2.PartA.CommonDirAux
public import AhlbergHoffman.A2.PartB.Planar.DigitalPath
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Order
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Topology
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# End orders of three rays from their direction sets

The two end orders used for the side of the first return: `EndsCCW q⁻ g q⁺` for a horizontal ray `g` between the two ends of a line with
directions `-u, u` (`u₂ > 0`), and `EndsCCW q⁺ g q⁻` for a ray whose accumulation directions `d` satisfy
`det(u, d) > 0` (strictly counterclockwise of `u`, in the open half circle between `u` and `-u`). Both are instances of
`PartA.endsCCW_of_weakly_ordered_directions` with a slit direction chosen outside the three direction sets.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open PartA

namespace TelescopingAux

/-- The horizontal ray `k ↦ y + (k, 0)`. -/
def horizRay (y : Vertex) : ℕ → Vertex := fun k => (y.1 + k, y.2)

theorem isRay_horizRay (y : Vertex) : Planar.IsRay Planar.squareLattice (horizRay y) := by
  refine ⟨fun n => ?_, fun a b hab => ?_⟩
  · rw [Planar.squareLattice_adj_iff]
    left
    simp [horizRay]
    ring
  · have h := congrArg Prod.fst hab
    simpa [horizRay] using h

theorem dir_horizRay (y : Vertex) : dir (horizRay y) = {toPlane (1, 0)} := by
  have hw : toPlane (1, 0) ≠ 0 := Shape.toPlane_ne_zero (by simp)
  have hn : ‖toPlane (1, 0)‖ = 1 := by simpa using norm_toPlane_horizontal 1
  have h := PartB.Late.dir_eq_of_approx (isRay_horizRay y) hw (C := ‖toPlane y‖) (norm_nonneg _)
    (fun n => ⟨n, Nat.cast_nonneg n, by
      have : toPlane (horizRay y n) - (n : ℝ) • toPlane (1, 0) = toPlane y := by
        ext i
        fin_cases i <;> simp [toPlane, horizRay]
      rw [this]⟩)
  rw [hn] at h
  simpa using h

/-- Config 1: `EndsCCW a g c` for directions `-u, e₁, u` with `u₂ > 0` (slit along the negative real axis). -/
theorem endsCCW_neg_horiz_pos {a g c : ℕ → Vertex} (ha : Planar.IsRay Planar.squareLattice a)
    (hg : Planar.IsRay Planar.squareLattice g) (hc : Planar.IsRay Planar.squareLattice c)
    (hab : (range a ∩ range g).Finite) (hbc : (range g ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite) {u : Plane} (hu1 : 0 < u 1)
    (hda : dir a = {-u}) (hdg : dir g = {toPlane (1, 0)}) (hdc : dir c = {u}) : EndsCCW a g c := by
  have he0 : (toPlane (1, 0) : Plane) 0 = 1 := by simp [toPlane]
  have he1 : (toPlane (1, 0) : Plane) 1 = 0 := by simp [toPlane]
  refine endsCCW_of_weakly_ordered_directions ha hg hc hab hbc hac (φ := -1) (by simp) ?_ ?_ ?_
  · intro v hv
    rcases hv with (hv | hv) | hv
    · rw [hda, mem_singleton_iff] at hv
      subst hv
      intro h
      have := congrArg Complex.im h
      simp [planeToComplex] at this
      linarith
    · rw [hdg, mem_singleton_iff] at hv
      subst hv
      intro h
      have := congrArg Complex.re h
      simp [planeToComplex, he0] at this
      linarith
    · rw [hdc, mem_singleton_iff] at hv
      subst hv
      intro h
      have := congrArg Complex.im h
      simp [planeToComplex] at this
      linarith
  · intro x hx v hv w hw
    rw [hda, mem_singleton_iff] at hx
    rw [hdg, mem_singleton_iff] at hv
    rw [hdc, mem_singleton_iff] at hw
    rw [hx, hv, hw]
    simp only [slitAngle, neg_neg, star_one, mul_one]
    refine ⟨?_, ?_⟩
    · have h1 : (planeToComplex (-u)).arg < 0 := by
        rw [Complex.arg_neg_iff]
        simp [planeToComplex]
        exact hu1
      have h2 : (planeToComplex (toPlane (1, 0))).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]
        simp [planeToComplex, he0, he1]
      linarith
    · have h2 : (planeToComplex (toPlane (1, 0))).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]
        simp [planeToComplex, he0, he1]
      have h3 : 0 ≤ (planeToComplex u).arg := by
        rw [Complex.arg_nonneg_iff]
        simp [planeToComplex]
        exact hu1.le
      linarith
  · intro w
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rw [hda, Set.singleton_eq_singleton_iff] at h1
      rw [hdg, Set.singleton_eq_singleton_iff] at h2
      have := congrArg (fun v : Plane => v 1) (h1.trans h2.symm)
      simp [he1] at this
      linarith
    · rintro ⟨h1, h2⟩
      rw [hdg, Set.singleton_eq_singleton_iff] at h1
      rw [hdc, Set.singleton_eq_singleton_iff] at h2
      have := congrArg (fun v : Plane => v 1) (h1.trans h2.symm)
      simp [he1] at this
      linarith
    · rintro ⟨h1, h2⟩
      rw [hda, Set.singleton_eq_singleton_iff] at h1
      rw [hdc, Set.singleton_eq_singleton_iff] at h2
      have := congrArg (fun v : Plane => v 1) (h1.trans h2.symm)
      simp at this
      linarith

/-- The slit direction `φ = -i u` (to the right of `u`): the slit angle of `v` is the argument of
`w_v = -i v ū`, whose real part is `det(u, v)` and imaginary part `-⟨u, v⟩`. -/
noncomputable def slitRight (u : Plane) : ℂ := -Complex.I * planeToComplex u

theorem slitRight_re (u v : Plane) :
    (planeToComplex v * star (-slitRight u)).re = u 0 * v 1 - u 1 * v 0 := by
  simp [slitRight, planeToComplex]
  ring

theorem slitRight_im (u v : Plane) :
    (planeToComplex v * star (-slitRight u)).im = -(u 0 * v 0 + u 1 * v 1) := by
  simp [slitRight, planeToComplex]
  ring

theorem norm_slitRight {u : Plane} (hu : ‖u‖ = 1) : ‖slitRight u‖ = 1 := by
  simp [slitRight, norm_planeToComplex, hu]

theorem sq_sum_of_norm_eq_one {u : Plane} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have h := Convex.norm_sq_eq u
  rw [hu] at h
  linarith

theorem ne_slitRight_of_det_nonneg {u v : Plane} (hu : ‖u‖ = 1) (hdet : 0 ≤ u 0 * v 1 - u 1 * v 0) :
    planeToComplex v ≠ slitRight u := by
  intro h
  have h0 : v 0 = u 1 := by
    have := congrArg Complex.re h
    simpa [slitRight, planeToComplex] using this
  have h1 : v 1 = -u 0 := by
    have := congrArg Complex.im h
    simpa [slitRight, planeToComplex] using this
  have := sq_sum_of_norm_eq_one hu
  rw [h0, h1] at hdet
  nlinarith

/-- Config 2: `EndsCCW a g c` for directions `u`, a set strictly counterclockwise of `u` (`det(u, d) > 0`), `-u`. -/
theorem endsCCW_pos_tail_neg {a g c : ℕ → Vertex} (ha : Planar.IsRay Planar.squareLattice a)
    (hg : Planar.IsRay Planar.squareLattice g) (hc : Planar.IsRay Planar.squareLattice c)
    (hab : (range a ∩ range g).Finite) (hbc : (range g ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite) {u : Plane} (hu : ‖u‖ = 1)
    (hda : dir a = {u}) (hdg : ∀ d ∈ dir g, 0 < u 0 * d 1 - u 1 * d 0) (hdc : dir c = {-u}) :
    EndsCCW a g c := by
  have hsq := sq_sum_of_norm_eq_one hu
  refine endsCCW_of_weakly_ordered_directions ha hg hc hab hbc hac (φ := slitRight u)
    (norm_slitRight hu) ?_ ?_ ?_
  · intro v hv
    refine ne_slitRight_of_det_nonneg hu ?_
    rcases hv with (hv | hv) | hv
    · rw [hda, mem_singleton_iff] at hv
      rw [hv]
      nlinarith
    · exact (hdg v hv).le
    · rw [hdc, mem_singleton_iff] at hv
      rw [hv]
      simp
      nlinarith
  · intro x hx v hv w hw
    rw [hda, mem_singleton_iff] at hx
    rw [hdc, mem_singleton_iff] at hw
    have hdet := (hdg v hv).le
    have hx' : planeToComplex x * star (-slitRight u) = -Complex.I := by
      apply Complex.ext
      · rw [slitRight_re, hx]
        simp
        ring
      · rw [slitRight_im, hx]
        simp
        linarith
    have hw' : planeToComplex w * star (-slitRight u) = Complex.I := by
      apply Complex.ext
      · rw [slitRight_re, hw]
        simp
        ring
      · rw [slitRight_im, hw]
        simp
        linarith
    unfold slitAngle
    rw [hx', hw', Complex.arg_neg_I, Complex.arg_I]
    refine ⟨Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl ?_), Complex.arg_le_pi_div_two_iff.2 (Or.inl ?_)⟩
    · rw [slitRight_re]
      exact hdet
    · rw [slitRight_re]
      exact hdet
  · intro w
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rw [hda, Set.singleton_eq_singleton_iff] at h1
      have hmem : u ∈ dir g := by rw [h2, ← h1]; exact mem_singleton _
      have := hdg u hmem
      nlinarith
    · rintro ⟨h1, h2⟩
      rw [hdc, Set.singleton_eq_singleton_iff] at h2
      have hmem : -u ∈ dir g := by rw [h1, ← h2]; exact mem_singleton _
      have := hdg (-u) hmem
      simp at this
      nlinarith
    · rintro ⟨h1, h2⟩
      rw [hda, Set.singleton_eq_singleton_iff] at h1
      rw [hdc, Set.singleton_eq_singleton_iff] at h2
      have h3 := h1.trans h2.symm
      have h4 : u 0 = -u 0 := congrArg (fun v : Plane => v 0) h3
      have h5 : u 1 = -u 1 := congrArg (fun v : Plane => v 1) h3
      have : u 0 = 0 := by linarith
      have : u 1 = 0 := by linarith
      nlinarith

end TelescopingAux

end AhlbergHoffman.A2.PartF
