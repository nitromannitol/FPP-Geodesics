/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Support
public import AhlbergHoffman.A2.PartC.Barrier.SupportingCircle

/-! # The supporting set lies on an affine real line

The two distinct extreme points are its only extreme points. In particular every other
support belongs to `supportInterior`, so its order is controlled by the
orientation premise of the corner-wedge estimate.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

noncomputable def normalMap : (Plane →L[ℝ] ℝ) →ₗ[ℝ] ℂ where
  toFun r := ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩
  map_add' a b := by apply Complex.ext <;> rfl
  map_smul' t a := by apply Complex.ext <;> simp only [smul_apply, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, RingHom.id_apply]

theorem normalMap_injective : Function.Injective normalMap := by
  intro a b hab
  ext p
  have hexpand : p = p 0 • toPlane (1, 0) + p 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have h0 : a (toPlane (1, 0)) = b (toPlane (1, 0)) := congrArg Complex.re hab
  have h1 : a (toPlane (0, 1)) = b (toPlane (0, 1)) := congrArg Complex.im hab
  rw [hexpand, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

noncomputable def supportLineMap (p : Plane) : (Plane →L[ℝ] ℝ) →ₗ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (star (complexOfPlane p))).comp normalMap

theorem supportLineMap_re (p : Plane) (r : Plane →L[ℝ] ℝ) :
    (supportLineMap p r).re = r p := by
  change (star (complexOfPlane p) *
    (⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩ : ℂ)).re = r p
  have hexpand : p = p 0 • toPlane (1, 0) + p 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  conv_rhs => rw [hexpand]
  simp only [complexOfPlane_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    map_add, map_smul, smul_eq_mul]
  ring

theorem supportLineMap_injective {p : Plane} (hp : p ≠ 0) :
    Function.Injective (supportLineMap p) := by
  intro a b hab
  apply normalMap_injective
  have hne : star (complexOfPlane p) ≠ 0 := by
    apply star_ne_zero.mpr
    exact fun he => hp (complexOfPlane.injective (he.trans complexOfPlane.map_zero.symm))
  exact mul_left_cancel₀ hne hab

theorem mem_openSegment_of_re_one {a b c : ℂ} (ha : a.re = 1) (hb : b.re = 1)
    (hc : c.re = 1) (hab : a.im < b.im) (hbc : b.im < c.im) :
    b ∈ openSegment ℝ a c := by
  let t := (b.im - a.im) / (c.im - a.im)
  have hd : 0 < c.im - a.im := sub_pos.mpr (hab.trans hbc)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hab) hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith only [hbc])
  refine ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, ha, hb, hc]
    ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    dsimp only [t]
    field_simp
    ring

theorem mem_openSegment_of_supportLine_im_lt {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b c : Plane →L[ℝ] ℝ}
    (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p) (hc : c ∈ supportSet μ p)
    (hab : (supportLineMap p a).im < (supportLineMap p b).im)
    (hbc : (supportLineMap p b).im < (supportLineMap p c).im) :
    b ∈ openSegment ℝ a c := by
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  obtain ⟨s, t, hs, ht, hst, heq⟩ := mem_openSegment_of_re_one
    ((supportLineMap_re p a).trans ha.2) ((supportLineMap_re p b).trans hb.2)
    ((supportLineMap_re p c).trans hc.2) hab hbc
  refine ⟨s, t, hs, ht, hst, supportLineMap_injective hp0 ?_⟩
  rw [map_add, map_smul, map_smul]
  exact heq

theorem supportInterior_of_ne_extreme_endpoints {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b r : Plane →L[ℝ] ℝ}
    (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hab : a ≠ b)
    (hr : r ∈ supportSet μ p) (hra : r ≠ a) (hrb : r ≠ b) :
    r ∈ supportInterior μ p := by
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  let f := fun q => (supportLineMap p q).im
  have hneq {s t : Plane →L[ℝ] ℝ} (hs : s ∈ supportSet μ p)
      (ht : t ∈ supportSet μ p) (hne : s ≠ t) : f s ≠ f t := by
    intro he
    apply hne
    apply supportLineMap_injective hp0
    apply Complex.ext
    · rw [supportLineMap_re, supportLineMap_re, hs.2, ht.2]
    · exact he
  refine ⟨hr, fun hre => ?_⟩
  have hno {s t z : Plane →L[ℝ] ℝ} (hs : s ∈ supportSet μ p)
      (ht : t ∈ supportSet μ p) (hz : z ∈ (supportSet μ p).extremePoints ℝ)
      (hsz : f s < f z) (hzt : f z < f t) : False := by
    have hseg := mem_openSegment_of_supportLine_im_lt hp hs (extremePoints_subset hz) ht hsz hzt
    have he := (mem_extremePoints.mp hz).2 s hs t ht hseg
    exact (ne_of_lt hsz) (congrArg f he.1)
  have hab' := hneq (extremePoints_subset ha) (extremePoints_subset hb) hab
  have hra' := hneq hr (extremePoints_subset ha) hra
  have hrb' := hneq hr (extremePoints_subset hb) hrb
  have hna := hno (extremePoints_subset hb) hr ha
  have hna' := hno hr (extremePoints_subset hb) ha
  have hnb := hno (extremePoints_subset ha) hr hb
  have hnb' := hno hr (extremePoints_subset ha) hb
  have hnr := hno (extremePoints_subset ha) (extremePoints_subset hb) hre
  have hnr' := hno (extremePoints_subset hb) (extremePoints_subset ha) hre
  grind

/-- An exterior normal, ordered from the counterclockwise endpoint back to the clockwise
endpoint, is outside the whole supporting set, including its endpoints. -/
theorem not_mem_supportSet_of_reverse_order {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b r : Plane →L[ℝ] ℝ}
    (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hab : a ≠ b)
    (horient : ∀ s ∈ supportInterior μ p, SlopeCCW a s b)
    (horder : SlopeCCW b r a) : r ∉ supportSet μ p := by
  intro hr
  have hra : r ≠ a := by
    intro he
    subst r
    exact (horder : ArgCCW _ _ _).not_swap horder
  have hrb : r ≠ b := by
    intro he
    subst r
    exact (horder : ArgCCW _ _ _).rotate.not_swap horder
  have hforward := horient r (supportInterior_of_ne_extreme_endpoints hp ha hb hab hr hra hrb)
  exact (hforward : ArgCCW _ _ _).not_swap (horder : ArgCCW _ _ _).rotate.rotate

end AhlbergHoffman.A2.PartC.Barrier
