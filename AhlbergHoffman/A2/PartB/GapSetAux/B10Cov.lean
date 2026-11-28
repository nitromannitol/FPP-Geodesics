/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B10Class

/-!
# Covariance and tail invariance of the generated class
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.B10

theorem coalesce_add_iff {a b : ℕ → ℤ × ℤ} (z : ℤ × ℤ) :
    Coalesce (fun k => a k + z) (fun k => b k + z) ↔ Coalesce a b := by
  refine ⟨?_, coalesce_add z⟩
  rintro ⟨i, j, h⟩
  exact ⟨i, j, fun k => add_right_cancel (h k)⟩

theorem ae_semClass_covariant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b qU rE : Plane →L[ℝ] ℝ}
    {Ga Gb FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {V : Config → Set (ℕ → ℤ × ℤ)}
    (hC : Ctx P a b qU rE Ga Gb FU FE) (hV : VHyp P Ga Gb V) :
    ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ semClass Ga Gb FU FE V (latticeShift z ω) ↔
      (fun k => g k + z) ∈ semClass Ga Gb FU FE V ω := by
  have hgood := ae_good (ae_isMetricConfig P hP) hC hV
  have hgoodz : ∀ᵐ ω ∂P, ∀ z, Good Ga Gb FU FE V (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae hgood
  have hup := GapSetAux.ae_upperRays_covariant P hP hC.hGa hC.hFU hC.hFE
  filter_upwards [hgood, hgoodz, hup, hC.hGb.1.2.2.1, hC.hFE.1.2.2.1, hV.cov] with
    ω hω hωz hu hGbC hFEC hVc
  intro z g
  have hθ := hωz z
  have eB : ∀ x, (fun k => Gb (latticeShift z ω) x k + z) = Gb ω (x + z) := by
    intro x; rw [hGbC x z]; funext k; simp
  have eE : ∀ x, (fun k => FE (latticeShift z ω) x k + z) = FE ω (x + z) := by
    intro x; rw [hFEC x z]; funext k; simp
  have key : g ∈ rays (latticeShift z ω) (g 0) →
      ((g ∈ topRays Gb FE (latticeShift z ω) ∨ g ∈ genRays FE V (latticeShift z ω)) ↔
        ((fun k => g k + z) ∈ topRays Gb FE ω ∨ (fun k => g k + z) ∈ genRays FE V ω)) := by
    intro hgr
    have hGbr : Gb (latticeShift z ω) (g 0) ∈ rays (latticeShift z ω) (Gb (latticeShift z ω) (g 0) 0) :=
      B09.rays_zero (hθ.gb _)
    have hFEr : FE (latticeShift z ω) (g 0) ∈ rays (latticeShift z ω) (FE (latticeShift z ω) (g 0) 0) :=
      B09.rays_zero (hθ.fe _)
    have htop : g ∈ topRays Gb FE (latticeShift z ω) ↔
        (fun k => g k + z) ∈ topRays Gb FE ω := by
      change (Coalesce g (Gb (latticeShift z ω) (g 0)) ∨
          EndsCCW (FE (latticeShift z ω) (g 0)) (Gb (latticeShift z ω) (g 0)) g) ↔
        (Coalesce (fun k => g k + z) (Gb ω (g 0 + z)) ∨
          EndsCCW (FE ω (g 0 + z)) (Gb ω (g 0 + z)) (fun k => g k + z))
      rw [← eB (g 0), ← eE (g 0), coalesce_add_iff,
        endsCCW_shift_iff hθ.met hFEr hGbr hgr]
    have hgen : g ∈ genRays FE V (latticeShift z ω) ↔
        (fun k => g k + z) ∈ genRays FE V ω := by
      change (∃ w ∈ V (latticeShift z ω), Coalesce w g ∨
          EndsCCW (FE (latticeShift z ω) (g 0)) w g) ↔
        ∃ w ∈ V ω, Coalesce w (fun k => g k + z) ∨ EndsCCW (FE ω (g 0 + z)) w (fun k => g k + z)
      constructor
      · rintro ⟨w, hw, h⟩
        refine ⟨fun k => w k + z, (hVc z w).1 hw, ?_⟩
        have hwr : w ∈ rays (latticeShift z ω) (w 0) := (hθ.vsub w hw).1
        rcases h with h | h
        · exact Or.inl (coalesce_add z h)
        · right
          rw [← eE (g 0)]
          exact (endsCCW_shift_iff hθ.met hFEr hwr hgr).2 h
      · rintro ⟨w', hw', h⟩
        have hw : (fun k => w' k - z) ∈ V (latticeShift z ω) := by
          refine (hVc z _).2 ?_
          simpa using hw'
        have hwz : (fun k => (fun k => w' k - z) k + z) = w' := by funext k; simp
        refine ⟨fun k => w' k - z, hw, ?_⟩
        have hwr : (fun k => w' k - z) ∈ rays (latticeShift z ω) ((fun k => w' k - z) 0) :=
          (hθ.vsub _ hw).1
        rw [← hwz] at h
        rcases h with h | h
        · exact Or.inl ((coalesce_add_iff z).1 h)
        · right
          rw [← eE (g 0)] at h
          exact (endsCCW_shift_iff hθ.met hFEr hwr hgr).1 h
    rw [htop, hgen]
  constructor
  · rintro ⟨hgu, hs⟩
    exact ⟨(hu z g).1 hgu, (key hgu.1).1 hs⟩
  · rintro ⟨hgu, hs⟩
    have hgu' := (hu z g).2 hgu
    exact ⟨hgu', (key hgu'.1).2 hs⟩

end AhlbergHoffman.A2.PartB.B10
