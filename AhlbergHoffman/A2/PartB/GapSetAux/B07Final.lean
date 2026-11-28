/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07Main

/-!
# The common direction set of interior rays, conditional on the planar step
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.B07

open GapSetAux

theorem ae_pattern (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hB05 : GapSetAux.IdealCutStmt P) (hA21 : GapSetAux.CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hplan : PlanarHitConv P Ga Gb) :
    ∃ T : Set (ℕ × ℚ), ∀ᵐ ω ∂P, ∀ i, ballIdx i → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      EndsCCW (Ga ω x) g (Gb ω x) → (g ∈ hitSet (ballFam i) ↔ i ∈ T) := by
  classical
  refine ⟨{i | ballIdx i ∧ 0 < P {ω | ∃ g ∈ hitClass Ga Gb (ballFam i) ω, g 0 = 0}}, ?_⟩
  have key : ∀ i, ballIdx i → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      EndsCCW (Ga ω x) g (Gb ω x) → (g ∈ hitSet (ballFam i) ↔ (ballIdx i ∧
        0 < P {ω | ∃ g ∈ hitClass Ga Gb (ballFam i) ω, g 0 = 0})) := by
    intro i hi
    have hOo : IsOpen (ballFam i) := Metric.isOpen_ball
    by_cases hpos : 0 < P {ω | ∃ g ∈ hitClass Ga Gb (ballFam i) ω, g 0 = 0}
    · have hall := B10.ae_gap_convex_class_of P hP hB05 hA21 hrot μ hsupp hab hGa hGb
        (V := hitClass Ga Gb (ballFam i))
        (vhyp_hitClass P hP hGa hGb hplan hOo (isSmallBall_ballFam hi) hpos)
      filter_upwards [hall] with ω h x g hg hint
      exact ⟨fun _ => ⟨hi, hpos⟩, fun _ => (h x g hg hint).2⟩
    · have hzero : P {ω | ∃ g ∈ hitClass Ga Gb (ballFam i) ω, g 0 = 0} = 0 :=
        le_antisymm (not_lt.1 hpos) (zero_le)
      have h0 := measure_eq_zero_iff_ae_notMem.1 hzero
      have hae : ∀ᵐ ω ∂P, ∀ z, ¬ ∃ g ∈ hitClass Ga Gb (ballFam i) (latticeShift z ω), g 0 = 0 := by
        rw [ae_all_iff]
        intro z
        exact (hP.ergodic.1 z).quasiMeasurePreserving.ae h0
      filter_upwards [hae, ae_hitClass_cov P hP hGa hGb (ballFam i)] with ω h1 h2 x g hg hint
      constructor
      · intro hh
        exfalso
        have hgm : g ∈ hitClass Ga Gb (ballFam i) ω :=
          ⟨⟨by rwa [hg.1], by rw [hg.1]; exact hint⟩, hh⟩
        have e : (fun k => (g k - x) + x) = g := by funext k; simp
        refine h1 x ⟨fun k => g k - x, (h2 x _).2 (by rw [e]; exact hgm), by simp [hg.1]⟩
      · rintro ⟨-, hp⟩
        exact absurd hp hpos
  have hall : ∀ᵐ ω ∂P, ∀ i, ballIdx i → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      EndsCCW (Ga ω x) g (Gb ω x) → (g ∈ hitSet (ballFam i) ↔ (ballIdx i ∧
        0 < P {ω | ∃ g ∈ hitClass Ga Gb (ballFam i) ω, g 0 = 0})) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : ballIdx i
    · exact (key i hi).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hi
  exact hall

theorem exists_common_dir_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hB05 : GapSetAux.IdealCutStmt P) (hA21 : GapSetAux.CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hplan : PlanarHitConv P Ga Gb) :
    ∃ K : Set Plane, IsCompact K ∧ IsConnected K ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = K := by
  by_cases hnone : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)
  · exact ⟨{0}, isCompact_singleton, isConnected_singleton,
      hnone.mono fun ω h x g hg hc => absurd hc (h x g hg)⟩
  obtain ⟨T, hT⟩ := ae_pattern P hP hB05 hA21 hrot μ hsupp hab hGa hGb hplan
  have hfr : ∃ᶠ ω in ae P, ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) := by
    by_contra h
    apply hnone
    rw [Filter.not_frequently] at h
    filter_upwards [h] with ω hω x g hg hc
    exact hω ⟨x, g, hg, hc⟩
  obtain ⟨ω, ⟨x, g, hg, hc⟩, hTω, hmet⟩ :=
    (hfr.and_eventually (hT.and (ae_isMetricConfig P hP))).exists
  obtain ⟨-, hcomp, hconn⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hmet hg
  have hKeq : dir g = patternSet T :=
    dir_eq_patternSet hcomp fun i hi => hTω i hi x g hg hc
  refine ⟨patternSet T, hKeq ▸ hcomp, hKeq ▸ hconn, ?_⟩
  filter_upwards [hT, ae_isMetricConfig P hP] with ω' hω' hm' x' g' hg' hc'
  exact dir_eq_patternSet (PartA.dir_nonempty_isCompact_isConnected_aux hm' hg').2.1
    fun i hi => hω' i hi x' g' hg' hc'

end AhlbergHoffman.A2.PartB.B07
