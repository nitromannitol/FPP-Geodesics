/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S6S9
public import AhlbergHoffman.A2.PartD.Route.Psi.S21S22
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex

/-!
# The pathwise counting bound
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartD

/-- The mass of the gap between two good rays at a vertex is at least `4⁻ᵏ`. -/
theorem s23_mass_gap {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {Ev E0 a b : ℕ → ℤ × ℤ} (hEv : Ev ∈ rays ω v) (hco : Coalesce Ev E0) {k : ℕ}
    (ha : IsGoodRay Ev ω v k a) (hb : IsGoodRay Ev ω v k b)
    (hle0 : EndsLE E0 a b) (hab : ¬ EndsLE E0 b a) {m : ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω v m) :
    ((4 : ℝ) ^ k)⁻¹ ≤
      ((m {g' | g' ∈ rays ω v ∧ EndsLE E0 g' b ∧ ¬ EndsLE E0 g' a} : ℝ≥0) : ℝ) := by
  have hcc : ∀ g : ℕ → ℤ × ℤ, Coalesce g g := fun g => ⟨0, 0, fun _ => rfl⟩
  have hcyl : (cyl ω v (pathPrefix b k)).Nonempty := ⟨b, hb.1, fun i hi => by
    rw [getElem_pathPrefix]⟩
  have hlen : (pathPrefix b k).length = k := by simp [pathPrefix]
  have hsub : cyl ω v (pathPrefix b k) ⊆
      {g' | g' ∈ rays ω v ∧ EndsLE E0 g' b ∧ ¬ EndsLE E0 g' a} := by
    intro g' hg'
    refine ⟨hg'.1, (endsLE_congr hco (hcc g') (hcc b)).1 (hb.2.2 g' hg'), fun hle => ?_⟩
    have hbc : b ∈ cyl ω v (pathPrefix b k) := ⟨hb.1, fun i hi => by rw [getElem_pathPrefix]⟩
    have hle' : EndsLE Ev g' a := (endsLE_congr hco (hcc g') (hcc a)).2 hle
    have hab' : EndsLE Ev a b := (endsLE_congr hco (hcc a) (hcc b)).2 hle0
    have hacyl : a ∈ cyl ω v (pathPrefix b k) :=
      mem_cyl_of_endsLE_proof hω hEv (by rw [hlen]; exact hb.2.1) hg' hbc ha.1 hle' hab'
    have hpa : pathPrefix a k = pathPrefix b k := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      rw [getElem_pathPrefix]
      have := hacyl.2 i (by simpa using hi)
      rw [this, getElem_pathPrefix]
    have hbca : b ∈ cyl ω v (pathPrefix a k) := by rw [hpa]; exact hbc
    exact hab ((endsLE_congr hco (hcc b) (hcc a)).1 (ha.2.2 b hbca))
  have h1 : (m : Measure (ℕ → ℤ × ℤ)) (cyl ω v (pathPrefix b k)) ≤
      (m : Measure (ℕ → ℤ × ℤ)) {g' | g' ∈ rays ω v ∧ EndsLE E0 g' b ∧ ¬ EndsLE E0 g' a} :=
    measure_mono hsub
  have h2 : (4 : ℝ≥0∞)⁻¹ ^ k ≤ ((m : Measure (ℕ → ℤ × ℤ)) (cyl ω v (pathPrefix b k))) := by
    rw [hm.2.2 _ hcyl]
    simpa using inv_four_pow_le_splitMass ω v (pathPrefix b k) hcyl
  have h3 : (4 : ℝ≥0∞)⁻¹ ^ k ≤
      (m {g' | g' ∈ rays ω v ∧ EndsLE E0 g' b ∧ ¬ EndsLE E0 g' a} : ℝ≥0∞) := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact h2.trans h1
  have h4 := ENNReal.toReal_mono (ENNReal.coe_ne_top) h3
  rw [ENNReal.coe_toReal] at h4
  have : ((4 : ℝ≥0∞)⁻¹ ^ k).toReal = ((4 : ℝ) ^ k)⁻¹ := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]; simp
  rwa [this] at h4

theorem ae_card_hitSet_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (hlt : ∀ᵐ ω ∂P, EndsLT (Gm ω 0) (a0 ω) (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ U ∈ boxFinset N,
      ((hitSet M Gm a0 b0 K0 k α ε N ω U).card : ℝ) ≤ 2 * ε * 4 ^ k * (boxFinset N).card := by
  have hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hgoodAll : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ k : ℕ, 1 ≤ k → K0 (latticeShift v ω) ≤ k →
      IsGoodRay (Gm (latticeShift v ω) 0) (latticeShift v ω) 0 k (a0 (latticeShift v ω)) ∧
        IsGoodRay (Gm (latticeShift v ω) 0) (latticeShift v ω) 0 k (b0 (latticeShift v ω)) :=
    ae_all_iff.2 fun v => (hmp v).quasiMeasurePreserving.ae hgood
  have hltAll : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ,
      EndsLT (Gm (latticeShift v ω) 0) (a0 (latticeShift v ω)) (b0 (latticeShift v ω)) :=
    ae_all_iff.2 fun v => (hmp v).quasiMeasurePreserving.ae hlt
  have hcan := hGm
  obtain ⟨⟨-, hray, hcov, hcoal⟩, -⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcoal, hgoodAll, hltAll,
    ae_isGoodRay_latticeShift_iff P hP hcan, ae_endsLE_latticeShift_iff P hP hcan]
    with ω hω hr hco hg hl hgi hle
  intro U hU
  have hc4 : (0 : ℝ) < ((4 : ℝ) ^ k)⁻¹ := by positivity
  have key : ∀ v ∈ hitSet M Gm a0 b0 K0 k α ε N ω U,
      (fun i => a0 (latticeShift v ω) i + v) ∈ rays ω (0 + v) ∧
      (fun i => b0 (latticeShift v ω) i + v) ∈ rays ω (0 + v) ∧
      EndsLE (Gm ω 0) (fun i => a0 (latticeShift v ω) i + v) (fun i => b0 (latticeShift v ω) i + v) ∧
      ((4 : ℝ) ^ k)⁻¹ ≤ ((M ω v {g' | g' ∈ rays ω v ∧
        EndsLE (Gm ω 0) g' (fun i => b0 (latticeShift v ω) i + v) ∧
        ¬ EndsLE (Gm ω 0) g' (fun i => a0 (latticeShift v ω) i + v)} : ℝ≥0) : ℝ) := by
    intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    obtain ⟨ga, gb⟩ := hg v k hk hv'.1
    have ga' := (hgi v 0 k _).1 ga
    have gb' := (hgi v 0 k _).1 gb
    have hlt' := hl v
    have hari : a0 (latticeShift v ω) ∈ rays (latticeShift v ω) (a0 (latticeShift v ω) 0) := by
      have := ga.1; rw [← this.1] at this; exact this
    have hbri : b0 (latticeShift v ω) ∈ rays (latticeShift v ω) (b0 (latticeShift v ω) 0) := by
      have := gb.1; rw [← this.1] at this; exact this
    have hlt0 : EndsLE (Gm (latticeShift v ω) 0) (a0 (latticeShift v ω)) (b0 (latticeShift v ω)) := by
      rcases hlt' with H | H
      · exact Or.inr (Or.inl H.1)
      · exact Or.inr (Or.inr H)
    have hle1 := (hle v _ _ hari hbri).1 hlt0
    have hnot : ¬ EndsLE (Gm ω 0) (fun i => b0 (latticeShift v ω) i + v)
        (fun i => a0 (latticeShift v ω) i + v) :=
      fun H => hlt'.not_endsLE ((hle v _ _ hbri hari).2 H)
    have hra := PartA.theoremC_mem_rays_latticeShift_iff.1 ga.1
    have hrb := PartA.theoremC_mem_rays_latticeShift_iff.1 gb.1
    rw [zero_add] at ga' gb'
    exact ⟨hra, hrb, hle1, s23_mass_gap hω (hr v) (hco v 0) ga' gb' hle1 hnot (hM ω hω v)⟩
  have hlen := card_mul_le_of_cellMass_mem_Ioo hω M (E := Gm ω 0)
    (by rw [(hr 0).1]; exact hr 0) N U (hitSet M Gm a0 b0 K0 k α ε N ω U)
    (Finset.filter_subset _ _) (fun v => fun i => a0 (latticeShift v ω) i + v)
    (fun v => fun i => b0 (latticeShift v ω) i + v)
    (fun v hv => by
      show _ ∈ rays ω (a0 (latticeShift v ω) 0 + v)
      obtain ⟨h1, -⟩ := key v hv
      have h0 : a0 (latticeShift v ω) 0 = 0 :=
        (hg v k hk (Finset.mem_filter.1 hv).2.1).1.1.1
      rw [h0]; simpa using h1)
    (fun v hv => by
      show _ ∈ rays ω (b0 (latticeShift v ω) 0 + v)
      obtain ⟨-, h1, -⟩ := key v hv
      have h0 : b0 (latticeShift v ω) 0 = 0 :=
        (hg v k hk (Finset.mem_filter.1 hv).2.1).2.1.1
      rw [h0]; simpa using h1)
    (fun v hv => (key v hv).2.2.1) ((4 : ℝ) ^ k)⁻¹
    (fun v hv => (key v hv).2.2.2) hε.le
    (fun v hv => ⟨(Finset.mem_filter.1 hv).2.2.1, (Finset.mem_filter.1 hv).2.2.2⟩)
  have hK : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc ((hitSet M Gm a0 b0 K0 k α ε N ω U).card : ℝ)
      = (hitSet M Gm a0 b0 K0 k α ε N ω U).card * ((4 : ℝ) ^ k)⁻¹ * (4 : ℝ) ^ k := by
        field_simp
    _ ≤ (2 * ε * (boxFinset N).card) * (4 : ℝ) ^ k := by gcongr
    _ = _ := by ring

end AhlbergHoffman.A2.PartD
