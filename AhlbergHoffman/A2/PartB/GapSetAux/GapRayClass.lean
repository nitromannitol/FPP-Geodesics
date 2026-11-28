/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.Measurability
public import AhlbergHoffman.A2.PartB.GapSetAux.Translation
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.Surface.IsGap

/-!
# Measurability of the class of rays in a gap
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- The rays strictly between the two selected canonical ends at their starting vertex. -/
def gapRayClass (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) :
    Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0))}

/-- Membership of a varying rooted ray in the interior gap class is Borel. -/
theorem measurableSet_mem_gapRayClass_at_start {P : Measure Config}
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a b : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ gapRayClass Ga Gb p.1} := by
  have hGa' := measurable_canonicalFamily_at_start hGa
  have hGb' := measurable_canonicalFamily_at_start hGb
  exact measurableSet_mem_rays_at_start measurable_fst measurable_snd |>.inter
    (AhlbergHoffman.A2.PartB.Transfer.measurableSet_endsCCW
      hGa' measurable_snd hGb')

/-- The interior gap class is translation covariant when its two boundary families are. -/
theorem ae_gapRayClass_covariant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {a b : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ),
      g ∈ gapRayClass Ga Gb (latticeShift z ω) ↔
        (fun k => g k + z) ∈ gapRayClass Ga Gb ω := by
  have hmetric : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  have hGaRaysShift : ∀ᵐ ω ∂P, ∀ z x,
      Ga (latticeShift z ω) x ∈ rays (latticeShift z ω) x := by
    simp only [ae_all_iff]
    intro z
    simpa only [ae_all_iff] using
      (hP.ergodic.1 z).quasiMeasurePreserving.ae hGa.1.2.1
  have hGbRaysShift : ∀ᵐ ω ∂P, ∀ z x,
      Gb (latticeShift z ω) x ∈ rays (latticeShift z ω) x := by
    simp only [ae_all_iff]
    intro z
    simpa only [ae_all_iff] using
      (hP.ergodic.1 z).quasiMeasurePreserving.ae hGb.1.2.1
  filter_upwards [hmetric, hGaRaysShift, hGbRaysShift,
    hGa.1.2.2.1, hGb.1.2.2.1] with ω hmetricω hGaRays hGbRays hGaCov hGbCov
  intro z g
  let x := g 0
  have hshift : latticeShift (-z) (latticeShift z ω) = ω := by
    simp [latticeShift_latticeShift, latticeShift_zero]
  have hGaRay := hGaRays z x
  have hGbRay := hGbRays z x
  have hmetricTarget : IsMetricConfig (latticeShift (-z) (latticeShift z ω)) := by
    rw [hshift]
    simpa only [latticeShift_zero] using hmetricω 0
  have hGaCov := hGaCov x z
  have hGbCov := hGbCov x z
  have hGaAdd : (fun k => Ga (latticeShift z ω) x k + z) = Ga ω (x + z) := by
    rw [hGaCov]
    funext k
    simp
  have hGbAdd : (fun k => Gb (latticeShift z ω) x k + z) = Gb ω (x + z) := by
    rw [hGbCov]
    funext k
    simp
  have hRay : g ∈ rays (latticeShift z ω) x ↔
      (fun k => g k + z) ∈ rays ω (x + z) := by
    have h := mem_rays_latticeShift_add (ω := latticeShift z ω) z x g
    simpa only [hshift] using h
  have hEnds (hg : g ∈ rays (latticeShift z ω) x) :
      EndsCCW (Ga (latticeShift z ω) x) g (Gb (latticeShift z ω) x) ↔
        EndsCCW (Ga ω (x + z)) (fun k => g k + z) (Gb ω (x + z)) := by
    have h := endsCCW_latticeShift_add_iff z x (hmetricω z)
      hmetricTarget hGaRay hg hGbRay
    simpa only [hGaAdd, hGbAdd] using h
  change (g ∈ rays (latticeShift z ω) x ∧
      EndsCCW (Ga (latticeShift z ω) x) g (Gb (latticeShift z ω) x)) ↔
    ((fun k => g k + z) ∈ rays ω (x + z) ∧
      EndsCCW (Ga ω (x + z)) (fun k => g k + z) (Gb ω (x + z)))
  constructor
  · rintro ⟨hg, horder⟩
    exact ⟨hRay.mp hg, (hEnds hg).mp horder⟩
  · rintro ⟨hg, horder⟩
    have hg' : g ∈ rays (latticeShift z ω) x := hRay.mpr hg
    exact ⟨hg', (hEnds hg').mpr horder⟩

end AhlbergHoffman.A2.PartB.GapSetAux
