/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurableAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurableAuxTest
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumLawAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.R418.Rayb.Busemann
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability of the class sum

Helpers for `exists_measurable_covariant_slopeClass_sum`.

* `classSumLaw_faceSup_eq_iSup_lists`: the face supremum of the subcollection cut out by a predicate `Q`
  is the supremum, over the countably many lists of indices, of the list sums of the lists of members of `Q`
  whose representatives are in counterclockwise order;
* `classSumLaw_Rs`: the countable test "the difference of the Busemann functions from the origin is
  `o(‖y‖)`" for the relation of common asymptote, a measurable event for measurable Busemann functions
  (`measurableSet_classSumLaw_Rs`);
* `classSumLaw_rel_iff_Rs`: for members whose Busemann functions are asymptotically linear (almost surely
  all of them, by the root), the test is equivalent to the existence of a common asymptote;
* `measurable_classSumLaw_sum`: the class sum with respect to the test is a measurable function of the
  environment.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

open scoped Classical in
/-- The face supremum of the subcollection cut out by a predicate is a supremum over the lists of
indices (not of members of a subtype). -/
theorem classSumLaw_faceSup_eq_iSup_lists (ω : Config) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (Q : ℕ → Prop) (W : List (ℤ × ℤ)) :
    faceSup ω (fun l : {l : ℕ // Q l} => H l.1 ω) (fun l => B l.1 ω) W =
      ⨆ l : List ℕ, if (∀ m ∈ l, Q m) ∧ IsCCWEndList (l.map fun m => H m ω 0) then
        ENNReal.ofReal (listSum ω (l.map fun m => B m ω 0) W) else 0 := by
  refine le_antisymm (iSup₂_le fun L hL => ?_) (iSup_le fun l => ?_)
  · have hmem : ∀ m ∈ L.map Subtype.val, Q m := fun m hm => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
      exact a.2
    have hccw : IsCCWEndList ((L.map Subtype.val).map fun m => H m ω 0) := by
      rw [List.map_map]
      exact hL
    refine le_iSup_of_le (L.map Subtype.val) ?_
    split_ifs with h
    · rw [List.map_map]
      exact le_rfl
    · exact absurd ⟨hmem, hccw⟩ h
  · split_ifs with h
    · obtain ⟨hmem, hccw⟩ := h
      have hL : (l.pmap Subtype.mk hmem).map Subtype.val = l := by
        rw [List.map_pmap]
        simp
      have hH : (l.pmap Subtype.mk hmem).map (fun a : {l : ℕ // Q l} => H a.1 ω 0) =
          l.map fun m => H m ω 0 := by
        calc _ = ((l.pmap Subtype.mk hmem).map Subtype.val).map (fun m => H m ω 0) := by
              rw [List.map_map]; rfl
          _ = _ := by rw [hL]
      have hBB : (l.pmap Subtype.mk hmem).map (fun a : {l : ℕ // Q l} => B a.1 ω 0) =
          l.map fun m => B m ω 0 := by
        calc _ = ((l.pmap Subtype.mk hmem).map Subtype.val).map (fun m => B m ω 0) := by
              rw [List.map_map]; rfl
          _ = _ := by rw [hL]
      have hc : IsCCWEndList ((l.pmap Subtype.mk hmem).map fun a : {l : ℕ // Q l} =>
          H a.1 ω 0) := by
        rw [hH]
        exact hccw
      refine le_trans ?_ (le_faceSup ω (fun l : {l : ℕ // Q l} => H l.1 ω) (fun l => B l.1 ω) W
        (l.pmap Subtype.mk hmem) hc)
      rw [hBB]
    · exact zero_le

/-- The countable test for the relation of common asymptote: the difference of the Busemann functions of
`i` and `l` from the origin is `o(‖y‖)`. -/
def classSumLaw_Rs (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (i l : ℕ) (ω : Config) : Prop :=
  Tendsto (fun y : ℤ × ℤ => |B i ω 0 y - B l ω 0 y| / ‖toPlane y‖) cofinite (𝓝 0)

/-- The countable test for the relation of common asymptote is a measurable event. -/
theorem measurableSet_classSumLaw_Rs (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ i x y, Measurable fun ω => B i ω x y) (i l : ℕ) :
    MeasurableSet {ω | classSumLaw_Rs B i l ω} := by
  have : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated :=
    HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩
  have hm (y : ℤ × ℤ) : Measurable fun ω => |B i ω 0 y - B l ω 0 y| / ‖toPlane y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (((hB i 0 y).sub (hB l 0 y)).norm).div_const ‖toPlane y‖
  exact measurableSet_tendsto_fun hm (measurable_const (a := (0 : ℝ)))

/-- **The class sum with respect to the countable test is measurable.** -/
theorem measurable_classSumLaw_sum (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hH : ∀ i, Measurable (H i))
    (hB : ∀ i x y, Measurable fun ω => B i ω x y) (c : ℤ × ℤ) :
    Measurable fun ω => classSumLaw_sum H B ω (fun i l => classSumLaw_Rs B i l ω) c := by
  classical
  unfold classSumLaw_sum
  refine Measurable.tsum fun i => ?_
  have hfs : Measurable fun ω => faceSup ω (fun l : {l : ℕ // classSumLaw_Rs B i l ω} =>
      H l.1 ω) (fun l => B l.1 ω) (unitFace c) := by
    simp_rw [classSumLaw_faceSup_eq_iSup_lists]
    refine Measurable.iSup fun l => ?_
    have hset : MeasurableSet {ω : Config | (∀ m ∈ l, classSumLaw_Rs B i m ω) ∧
        IsCCWEndList (l.map fun m => H m ω 0)} := by
      have h1 : MeasurableSet {ω : Config | ∀ m ∈ l, classSumLaw_Rs B i m ω} := by
        have : {ω : Config | ∀ m ∈ l, classSumLaw_Rs B i m ω} =
            ⋂ m ∈ {m | m ∈ l}, {ω | classSumLaw_Rs B i m ω} := by
          ext ω
          simp
        rw [this]
        exact MeasurableSet.biInter l.finite_toSet.countable fun m _ =>
          measurableSet_classSumLaw_Rs B hB i m
      have h2 : MeasurableSet {ω : Config | IsCCWEndList (l.map fun m => H m ω 0)} :=
        Faces.faceSupMeas_measurableSet_isCCWEndList (fun i ω => H i ω 0)
          (fun i => (measurable_pi_apply (0 : ℤ × ℤ)).comp (hH i)) l
      exact h1.inter h2
    have hsum : Measurable fun ω => ENNReal.ofReal (listSum ω (l.map fun m => B m ω 0)
        (unitFace c)) :=
      ENNReal.measurable_ofReal.comp
        (Faces.faceSupMeas_measurable_listSum (fun i ω x => B i ω 0 x) (fun i x => hB i 0 x) l _)
    exact Measurable.ite hset hsum measurable_const
  have hfirst : MeasurableSet {ω : Config | ∀ m < i, ¬ classSumLaw_Rs B i m ω} := by
    have : {ω : Config | ∀ m < i, ¬ classSumLaw_Rs B i m ω} =
        ⋂ m ∈ {m | m < i}, {ω | classSumLaw_Rs B i m ω}ᶜ := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.biInter (Set.finite_Iio i).countable fun m _ =>
      (measurableSet_classSumLaw_Rs B hB i m).compl
  have : (fun ω => Set.indicator {i : ℕ | ∀ m < i, ¬ classSumLaw_Rs B i m ω}
      (fun i => faceSup ω (fun l : {l : ℕ // classSumLaw_Rs B i l ω} => H l.1 ω)
        (fun l => B l.1 ω) (unitFace c)) i) = fun ω =>
      if ∀ m < i, ¬ classSumLaw_Rs B i m ω then faceSup ω
        (fun l : {l : ℕ // classSumLaw_Rs B i l ω} => H l.1 ω) (fun l => B l.1 ω) (unitFace c)
      else 0 := by
    funext ω
    simp [Set.indicator]
  rw [this]
  exact Measurable.ite hfirst hfs measurable_const

/-- Triangle inequality for the sublinear tests. -/
theorem classSumLaw_tendsto_triangle {f g k : ℤ × ℤ → ℝ}
    (h1 : Tendsto (fun y : ℤ × ℤ => |f y - g y| / ‖toPlane y‖) cofinite (𝓝 0))
    (h2 : Tendsto (fun y : ℤ × ℤ => |g y - k y| / ‖toPlane y‖) cofinite (𝓝 0)) :
    Tendsto (fun y : ℤ × ℤ => |f y - k y| / ‖toPlane y‖) cofinite (𝓝 0) := by
  have h := h1.add h2
  rw [add_zero] at h
  refine squeeze_zero (fun y => div_nonneg (abs_nonneg _) (norm_nonneg _)) (fun y => ?_) h
  show |f y - k y| / ‖toPlane y‖ ≤ |f y - g y| / ‖toPlane y‖ + |g y - k y| / ‖toPlane y‖
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (norm_nonneg _)

/-- The sublinear test is symmetric. -/
theorem classSumLaw_tendsto_symm {f g : ℤ × ℤ → ℝ}
    (h : Tendsto (fun y : ℤ × ℤ => |f y - g y| / ‖toPlane y‖) cofinite (𝓝 0)) :
    Tendsto (fun y : ℤ × ℤ => |g y - f y| / ‖toPlane y‖) cofinite (𝓝 0) := by
  simpa only [abs_sub_comm] using h

/-- Asymptotic linearity of a path to `r` is that of its (unique) Busemann function. -/
theorem classSumLaw_bl_iff_asymp {ω : Config} {g : ℕ → ℤ × ℤ} {Bg : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hg : IsBusemann ω g Bg) (r : Plane →L[ℝ] ℝ) :
    BusemannLinearTo ω g r ↔ R418.AsympLinearTo (Bg 0) r := by
  constructor
  · rintro ⟨B', hB', h⟩
    rw [R418.isBusemann_unique hg hB']
    exact h
  · intro h
    exact ⟨Bg, hg, h⟩

/-- For paths whose Busemann functions are asymptotically linear, the relation of common asymptote is
the countable test that the difference of the Busemann functions from the origin is `o(‖y‖)`. -/
theorem classSumLaw_rel_iff_tendsto {ω : Config} {g h : ℕ → ℤ × ℤ}
    {Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ} (hg : IsBusemann ω g Bg) (hh : IsBusemann ω h Bh)
    (hlg : ∃ r, BusemannLinearTo ω g r) (hlh : ∃ r, BusemannLinearTo ω h r) :
    ClassSumLawRel ω g h ↔
      Tendsto (fun y : ℤ × ℤ => |Bg 0 y - Bh 0 y| / ‖toPlane y‖) cofinite (𝓝 0) := by
  constructor
  · rintro ⟨r, hr1, hr2⟩
    have a1 := (classSumLaw_bl_iff_asymp hg r).1 hr1
    have a2 := (classSumLaw_bl_iff_asymp hh r).1 hr2
    exact classSumLaw_tendsto_triangle (g := fun y => r (toPlane y)) a1
      (classSumLaw_tendsto_symm a2)
  · intro ht
    obtain ⟨r, hr⟩ := hlg
    obtain ⟨s, hs⟩ := hlh
    have a1 := (classSumLaw_bl_iff_asymp hg r).1 hr
    have a2 := (classSumLaw_bl_iff_asymp hh s).1 hs
    have a3 : R418.AsympLinearTo (Bg 0) s :=
      classSumLaw_tendsto_triangle (g := Bh 0) ht a2
    have hrs : r = s := PartA.linear_eq_of_asympLinearTo a1 a3
    exact ⟨r, hr, hrs ▸ hs⟩

/-- On configurations where every member is a represented end whose Busemann function is the given one
and is asymptotically linear, the relation of common asymptote is the countable test. -/
theorem classSumLaw_sum_eq_of_linear (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (ω : Config)
    (h3 : ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r, BusemannLinearTo ω (H i ω 0) r) (c : ℤ × ℤ) :
    classSumLaw_sum H B ω (fun i l => ClassSumLawRel ω (H i ω 0) (H l ω 0)) c =
      classSumLaw_sum H B ω (fun i l => classSumLaw_Rs B i l ω) c := by
  have h : (fun i l => ClassSumLawRel ω (H i ω 0) (H l ω 0)) =
      fun i l => classSumLaw_Rs B i l ω := funext fun i => funext fun l =>
    propext (classSumLaw_rel_iff_tendsto (h3 i).2 (h3 l).2 (hlin i) (hlin l))
  rw [h]

end AhlbergHoffman.A2.EndBoundary
