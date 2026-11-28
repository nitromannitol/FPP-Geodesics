/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyRefl
public import AhlbergHoffman.A2.PartB.LateAux.AssemblySupply
public import AhlbergHoffman.Infra.RayGlue

/-!
# Almost sure source claims, narrow-cone case

The narrow-cone case of the late-witness lemma, assembled over the probability space.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- Almost surely both boundary families have source claims at every box radius, for the frames
`BL` (lower boundary) and `BU` (upper boundary). -/
def AeClaims (P : Measure Config) (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (BL BU : Plane ≃ₗᵢ[ℝ] Plane) : Prop :=
  ∀ᵐ ω ∂P,
    (∀ R : ℕ, SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) (FL ω 0) BL R) ∧
    (∀ R : ℕ, SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) (FU ω 0) BU R)

theorem ray_injective_of_setup {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hS : Setup ω (FL ω) (FU ω) A) (x : ℤ × ℤ) :
    Function.Injective (FL ω x) ∧ Function.Injective (FU ω x) :=
  ⟨(Glue.isRay_planar hS.metric.1 (hS.rayL x).2).injective,
    (Glue.isRay_planar hS.metric.1 (hS.rayU x).2).injective⟩

theorem ae_claims_case1 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCoalescingFamily P FL)
    (hU : IsCoalescingFamily P FU)
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    {A : Plane ≃ₗᵢ[ℝ] Plane} (BL BU : Plane ≃ₗᵢ[ℝ] Plane)
    (hBL0 : ∀ p, (BL p) 0 = (A p) 0) (hBL1 : ∀ p, |(BL p) 1| = |(A p) 1|)
    (hBU0 : ∀ p, (BU p) 0 = (A p) 0) (hBU1 : ∀ p, |(BU p) 1| = |(A p) 1|)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hSa : ∀ᵐ ω ∂P, Setup ω (FL ω) (FU ω) A) (hCa : ∀ᵐ ω ∂P, CovData ω FL FU C Pr)
    (hdirL : ∀ᵐ ω ∂P, ∀ u ∈ dir (FL ω 0), c * |(A u) 1| < (A u) 0)
    (hdirU : ∀ᵐ ω ∂P, ∀ u ∈ dir (FU ω 0), c * |(A u) 1| < (A u) 0) :
    AeClaims P C Pr FL FU BL BU := by
  have hfin : ∀ᵐ ω ∂P, (badSet A c (FL ω 0)).Finite ∧ (badSet A c (FU ω 0)).Finite := by
    filter_upwards [hSa, hdirL, hdirU] with ω hS hdl hdu
    exact ⟨finite_bad_of_dir_subset (ray_injective_of_setup hS 0).1 A hdl,
      finite_bad_of_dir_subset (ray_injective_of_setup hS 0).2 A hdu⟩
  obtain ⟨m, hm⟩ := exists_goodCut_pos P C Pr FL FU A c hfin hpos
  have hE := nullMeasurableSet_sourceEvent P C Pr hCm hPm hL hU A c m
  have hc0' : (!₂[3 * c / 8, -3 / 2] : Plane) ≠ 0 := by
    intro h
    have := congrArg (fun p : Plane => p 1) h
    simp at this
  have hρ : 0 < c / 8 := by positivity
  have s1 := ae_exists_source_near_target hP hE hm BL hc0' hρ
  have s2 := ae_exists_source_near_target hP hE hm BU hc0' hρ
  filter_upwards [hSa, hCa, hfin, s1, s2] with ω hS hc hf t1 t2
  exact ⟨fun R => sourceClaims_case1 hS hc BL hBL0 hBL1 hc0 hc1 (hS.rayL 0) hf.1 t1 R,
    fun R => sourceClaims_case1 hS hc BU hBU0 hBU1 hc0 hc1 (hS.rayU 0) hf.2 t2 R⟩

end AhlbergHoffman.A2.PartB.Late
