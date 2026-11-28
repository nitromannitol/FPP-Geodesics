/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimitsAuxGeometry

/-!
# Extremal ordinary limits

Source: Part I, Sections 7 and 8 (compactness of terminals; the least and greatest values `l_ab, u_ab` are the liminf and limsup and are attained diagonally; widths are symmetric with the triangle inequality).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Extremal ordinary limits** (Part I, Section 8). For a nonempty compact set `K` of unit vectors, at every pair of
sites the limsup and the liminf of the differences `T(x, z) - T(y, z)` along `z → K` are attained by ordinary limits,
and every ordinary limit takes at `(x, y)` a value between them. -/
theorem exists_isContactLimit_eq_limsup_and_liminf (ω : Config) (K : Set Plane) (hK : IsCompact K)
    (hne : K.Nonempty) (hK1 : ∀ u ∈ K, ‖u‖ = 1) (x y : ℤ × ℤ) :
    (∃ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl ∧ Pl x y = Filter.limsup
      (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K)) ∧
    (∃ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl ∧ Pl x y = Filter.liminf
      (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K)) ∧
    ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl →
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) ≤ Pl x y ∧
      Pl x y ≤ Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) := by
  obtain ⟨u, hu⟩ := hne
  have : (toContact K).NeBot := toContact_neBot hu (hK1 u hu)
  have : (toContact K).IsCountablyGenerated := ExtremalContactLimitsAux.isCountablyGenerated_toContact hK
  set D : ℤ × ℤ → ℝ := fun z => (passageTime ω x z : ℝ) - passageTime ω y z
  have hbd : ∀ z, |D z| ≤ passageTime ω x y := fun z => ExtremalContactLimitsAux.abs_diff_le ω x y z
  have hup : IsBoundedUnder (· ≤ ·) (toContact K) D :=
    isBoundedUnder_of ⟨(passageTime ω x y : ℝ), fun z => (abs_le.1 (hbd z)).2⟩
  have hlow : IsBoundedUnder (· ≥ ·) (toContact K) D :=
    isBoundedUnder_of ⟨-(passageTime ω x y : ℝ), fun z => (abs_le.1 (hbd z)).1⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, hw, hwl⟩ := ExtremalContactLimitsAux.exists_seq_tendsto_limsup D hup hlow
    obtain ⟨φ, Pl, hφ, hPl, hlim⟩ := ExtremalContactLimitsAux.exists_subseq_isContactLimit ω K hw
    exact ⟨Pl, hPl, tendsto_nhds_unique (hlim x y) (hwl.comp hφ.tendsto_atTop)⟩
  · obtain ⟨w, hw, hwl⟩ := ExtremalContactLimitsAux.exists_seq_tendsto_liminf D hup hlow
    obtain ⟨φ, Pl, hφ, hPl, hlim⟩ := ExtremalContactLimitsAux.exists_subseq_isContactLimit ω K hw
    exact ⟨Pl, hPl, tendsto_nhds_unique (hlim x y) (hwl.comp hφ.tendsto_atTop)⟩
  · rintro Pl ⟨z, hz, hzl⟩
    have hlim : Tendsto (fun n => D (z n)) atTop (𝓝 (Pl x y)) := hzl x y
    refine ⟨?_, ?_⟩
    · have h := hz.liminf_le_liminf_comp (u := D) (hvf := (hup.mono hz).isCoboundedUnder_ge) (hg := hlow)
      rwa [Function.comp_def, hlim.liminf_eq] at h
    · have h := hz.limsup_comp_le_limsup (u := D) (hvf := (hlow.mono hz).isCoboundedUnder_le) (hg := hup)
      rwa [Function.comp_def, hlim.limsup_eq] at h

end AhlbergHoffman.Ordinary
