/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B10Refl

/-!
# Convex classes of interior rays are full
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.B10

open GapSetAux

theorem ae_gap_convex_class_of (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hB05 : GapSetAux.IdealCutStmt P)
    (hA21 : GapSetAux.CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {V : Config → Set (ℕ → ℤ × ℤ)} (hV : VHyp P Ga Gb V) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → g ∈ V ω := by
  have haD : a ∈ slopeSet P := hab.1
  have hbD : b ∈ slopeSet P := hab.2.1
  have hlow := ae_exists_below P hP hB05 hA21 hrot μ hsupp hab hGa hGb hV
  have hab' : IsGap (slopeSet P) (reflectSlope b) (reflectSlope a) := by
    refine ⟨mem_slopeSet_reflect P hP hbD, mem_slopeSet_reflect P hP haD, ?_, ?_⟩
    · intro h
      have := congrArg reflectSlope h
      rw [reflectSlope_reflectSlope, reflectSlope_reflectSlope] at this
      exact hab.2.2.1 this.symm
    · intro r hr hs
      have hr0 : reflectSlope r ∈ slopeSet P := mem_slopeSet_reflect P hP hr
      have hs' : SlopeCCW (reflectSlope b) (reflectSlope (reflectSlope r)) (reflectSlope a) := by
        rwa [reflectSlope_reflectSlope]
      have := slopeCCW_reflect_flip_iff.mp hs'
      exact hab.2.2.2 _ hr0 this.rotate
  have hGa' := isCanonicalFamily_reflect P hP hGb
  have hGb' := isCanonicalFamily_reflect P hP hGa
  have hup := ae_exists_below P hP hB05 hA21 hrot μ hsupp hab' hGa' hGb'
    (reflVHyp P hP hGa hGb hV)
  have hmp := hmp_refl P hP
  filter_upwards [hlow, configMap_ae_of_ae P hmp hup, hV.tail, hV.conv, hV.sub,
    hGa.1.2.2.2, hGb.1.2.2.2] with ω h₁ h₂ htl hcv hs hgac hgbc x h hh hint
  obtain ⟨w₁, hw₁, c₁⟩ := h₁ x h hh hint
  have hx : h 0 = x := hh.1
  have hint' : EndsCCW (reflectFamily Gb (AhlbergHoffman.A2.PartA.configMap gridRefl ω)
      (gridRefl x)) (fun k => gridRefl (h k))
      (reflectFamily Ga (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl x)) := by
    rw [reflectFamily_configMap, reflectFamily_configMap]
    exact (endsCCW_gridRefl_iff (Gb ω x) h (Ga ω x)).2 hint.rotate.rotate
  obtain ⟨ŵ, hŵ, c⟩ := h₂ (gridRefl x) _ (mem_rays_refl hh) hint'
  rw [reflectFamily_configMap] at c
  set w₂ : ℕ → ℤ × ℤ := fun k => gridRefl (ŵ k) with hw₂def
  have hŵe : (fun k => gridRefl (w₂ k)) = ŵ := by
    funext k; exact gridRefl_gridRefl _
  have hw₂ : w₂ ∈ V ω := by
    rw [← reflV_reflV V ω w₂, hŵe]; exact hŵ
  have c₂ : Coalesce h w₂ ∨ EndsCCW (Ga ω x) h w₂ := by
    rcases c with c | c
    · left
      have := coalesce_refl_path c
      simp only [gridRefl_gridRefl] at this
      exact AhlbergHoffman.A2.PartA.coalesce_symmetric this
    · right
      rw [← hŵe] at c
      have c' := (endsCCW_gridRefl_iff (Gb ω x) w₂ h).1 (by
        simpa only [gridRefl_gridRefl] using c)
      exact CornerFlux.endsCCW_cut_between hint
        (interior_of hgac hgbc hs hw₂ x) c'.rotate
  have hhr : h ∈ rays ω (h 0) := B09.rays_zero hh
  have hr₁ : w₁ ∈ rays ω (w₁ 0) := (hs w₁ hw₁).1
  have hr₂ : w₂ ∈ rays ω (w₂ 0) := (hs w₂ hw₂).1
  rcases c₁ with c₁ | c₁
  · exact (htl w₁ h hr₁ hhr c₁).1 hw₁
  rcases c₂ with c₂ | c₂
  · exact (htl h w₂ hhr hr₂ c₂).2 hw₂
  exact hcv w₁ hw₁ w₂ hw₂ h hhr (by rw [hx]; exact c₁) (by rw [hx]; exact c₂)

end AhlbergHoffman.A2.PartB.B10
