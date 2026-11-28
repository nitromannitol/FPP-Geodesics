/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxCoalescence
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.Obligations.Families

/-!
# Applying the forward-graph argument to contact sectors

Quarter-turn symmetry supplies an axial or diagonal normal positive on the entire contact arc.
Rotating the lattice reduces the eight normals to x and x+y.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

def contactRotateArrows (F : R418.Frame) (d : ℤ × ℤ → ℤ × ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  F.R (d (F.R.symm x))

theorem arrowPath_contactRotateArrows (F : R418.Frame) (d : ℤ × ℤ → ℤ × ℤ)
    (x : ℤ × ℤ) (k : ℕ) :
    arrowPath (contactRotateArrows F d) x k = F.R (arrowPath d (F.R.symm x) k) := by
  induction k with
  | zero => simp only [arrowPath_zero, AddEquiv.apply_symm_apply]
  | succ k ih =>
      rw [arrowPath_succ, ih, arrowPath_succ, map_add]
      simp only [contactRotateArrows, AddEquiv.symm_apply_apply]

theorem ancestors_contactRotateArrows (F : R418.Frame) (d : ℤ × ℤ → ℤ × ℤ)
    (y : ℤ × ℤ) :
    ancestors (arrowPath (contactRotateArrows F d)) y =
      F.R '' ancestors (arrowPath d) (F.R.symm y) := by
  ext x
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨F.R.symm x, ⟨k, ?_⟩, F.R.apply_symm_apply x⟩
    apply F.R.injective
    simpa only [arrowPath_contactRotateArrows, AddEquiv.apply_symm_apply] using hk
  · rintro ⟨u, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_⟩
    rw [arrowPath_contactRotateArrows, AddEquiv.symm_apply_apply, hk,
      AddEquiv.apply_symm_apply]

theorem ae_coalesce_of_finite_ancestors_frame {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {τ : ℤ × ℤ → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) Q Q)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (F : R418.Frame) (e : Bool)
    (hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x))
    (ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (F.R (arrowPath (d w) x k))) atTop atTop)
    (hinj : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d w) x))
    (hfinite : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite) :
    ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
  let d' : Ω → ℤ × ℤ → ℤ × ℤ := fun w => contactRotateArrows F (d w)
  let τ' : ℤ × ℤ → Ω → Ω := fun z => τ (F.R.symm z)
  have hd' (x : ℤ × ℤ) : Measurable fun w => d' w x :=
    Measurable.of_discrete.comp (hd (F.R.symm x))
  have hc' : ∀ᵐ w ∂Q, ∀ z x, d' (τ' z w) x = d' w (x + z) := by
    filter_upwards [hcov] with w hw z x
    simp only [d', τ', contactRotateArrows, hw, map_add]
  have hN' : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d' w x) := by
    filter_upwards [hNN] with w hw x
    have h := (F.adj_iff _ _).mpr (hw (F.R.symm x))
    simpa only [map_add, AddEquiv.apply_symm_apply, d', contactRotateArrows] using h
  have ht' : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (arrowPath (d' w) x k)) atTop atTop := by
    filter_upwards [ht] with w hw x
    simpa only [d', arrowPath_contactRotateArrows] using hw (F.R.symm x)
  have hi' : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d' w) x) := by
    filter_upwards [hinj] with w hw x i j hij
    apply hw (F.R.symm x)
    apply F.R.injective
    simpa only [d', arrowPath_contactRotateArrows] using hij
  have hf' : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d' w)) y).Finite := by
    filter_upwards [hfinite] with w hw y
    change (ancestors (arrowPath (contactRotateArrows F (d w))) y).Finite
    rw [ancestors_contactRotateArrows]
    exact (hw (F.R.symm y)).image F.R
  have hc := ae_coalesce_of_finite_ancestors_forward
    (fun z => hτ (F.R.symm z)) hd' hc' e hN' ht' hi' hf'
  filter_upwards [hc] with w hw x y
  obtain ⟨i, j, hij⟩ := hw (F.R x) (F.R y)
  refine ⟨i, j, fun k => F.R.injective ?_⟩
  simpa only [d', arrowPath_contactRotateArrows, AddEquiv.symm_apply_apply] using hij k

theorem exists_frame_contactNormal (n : ℤ × ℤ)
    (hn : n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Set (ℤ × ℤ))) :
    ∃ (F : R418.Frame) (e : Bool), ∀ z : ℤ × ℤ,
      contactNormal e (F.R z) = n.1 * z.1 + n.2 * z.2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨R418.Frame.std, false, fun _ => by simp [contactNormal, R418.Frame.std]⟩
  · refine ⟨R418.Frame.std.turn.turn.turn, false, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]
  · refine ⟨R418.Frame.std.turn.turn, false, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]
  · refine ⟨R418.Frame.std.turn, false, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]
  · refine ⟨R418.Frame.std, true, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std]
  · refine ⟨R418.Frame.std.turn, true, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]
    omega
  · refine ⟨R418.Frame.std.turn.turn.turn, true, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]
    omega
  · refine ⟨R418.Frame.std.turn.turn, true, fun z => ?_⟩
    simp [contactNormal, R418.Frame.std, R418.Frame.turn]

/-- The infinite-ancestry step of the contact sector lemma, in contrapositive form. Stationary graphs directed in
a deterministic contact arc must coalesce if all their ancestor sets are finite. -/
theorem ae_coalesce_of_finite_ancestors_contactArc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (hfinite : ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite) :
    ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  have hrot := fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1
  obtain ⟨n, hn, hpos⟩ := exists_axialDiagonal_pos_on_contactArc μ hrot hr
  obtain ⟨F, e, hF⟩ := exists_frame_contactNormal n hn
  let L : Plane →L[ℝ] ℝ := innerSL ℝ (toPlane n)
  have hL (u : Plane) : L u = (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1 := by
    change innerSL ℝ (toPlane n) u = _
    rw [innerSL_apply_apply, AhlbergHoffman.Convex.inner_eq]
    rfl
  have hcast (z : ℤ × ℤ) : (contactNormal e (F.R z) : ℝ) = L (toPlane z) := by
    rw [hF, hL]
    simp [toPlane]
  have ht : ∀ᵐ w ∂Q, ∀ x,
      Tendsto (fun k => contactNormal e (F.R (arrowPath (d w) x k))) atTop atTop := by
    filter_upwards [hE.ae_factor (ae_isMetricConfig P hP), hgeo, hdir]
      with w hw hg hdi x
    have hesc := R418.Deductions.tendsto_cofinite_of_isRay hw.1 (hg x).2
    have htd := R418.Deductions.isDirectedIn_of_dir_subset hesc (hdi x)
    have hreal := tendsto_linear_atTop_of_directed
      (AhlbergHoffman.Convex.isCompact_contactArc r)
      (AhlbergHoffman.Convex.IsSupporting.contactArc_nonempty hr) htd L
      (fun u hu => by rw [hL]; exact hpos u hu)
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hreal.eventually (eventually_ge_atTop (M : ℝ))] with k hk
    have h := hk
    rw [← hcast] at h
    exact_mod_cast h
  have hNN : ∀ᵐ w ∂Q, ∀ x, Planar.squareLattice.Adj x (x + d w x) := by
    filter_upwards [hgeo] with w hw x
    rw [← Glue.grid_eq_squareLattice]
    simpa only [arrowPath_zero, arrowPath_succ] using (hw x).2.1 0
  have hinj : ∀ᵐ w ∂Q, ∀ x, Function.Injective (arrowPath (d w) x) := by
    filter_upwards [hE.ae_factor (ae_isMetricConfig P hP), hgeo] with w hw hg x
    exact R418.isRay_injective_of_pos hw.1 (hg x).2
  exact ae_coalesce_of_finite_ancestors_frame hE.measurePreserving_act hd hcov F e
    hNN ht hinj hfinite

end AhlbergHoffman.A2.PartA
