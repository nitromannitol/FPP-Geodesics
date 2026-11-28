/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.PartA.Obligations.Retained
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartB.Obligations.Corner
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.A2.PartA.NoBigeodesicAux
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry

/-!
# Fixed differentiability directions (Theorem 2.2 of Ahlberg and Hoffman, under A2)

The fixed-direction corollary and its proof. The proof uses the corner direction of the gap theorem
(`PartB.ae_gap_dir_eq_corner`), the retained ray theorem, and the local uniqueness lemma for retained rays with a fixed label.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartA

/-- **Fixed direction, `r_u ∈ D`**: under A2, the unique supporting functional
`r_u` at `u/μ(u)` lies in `D`. -/
theorem mem_slopeSet_of_unique_support (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ru ∈ slopeSet P := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hμu : μ.1 u ≠ 0 := fun h => hu0 (μ.2 u h)
  have hp1 : μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (apply_nonneg _ _),
      inv_mul_cancel₀ hμu]
  have hset : supportSet μ ((μ.1 u)⁻¹ • u) = {ru} := hru
  have hext : ru ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ := by
    rw [hset, extremePoints_singleton]; rfl
  exact extremePoints_supportSet_subset_slopeSet P hP μ hμ _ hp1 hext

/-- **Fixed direction, coalescence**: under A2, if `u/μ(u)` has the unique supporting
functional `r_u`, then almost surely every ray from any root accumulating at `u` coalesces with `G_{r_u}`. -/
theorem ae_coalesce_of_mem_dir (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1) (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru})
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCanonicalFamily P G ru) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, u ∈ dir g → Coalesce g (G ω x) := by
  classical
  obtain ⟨Q, Gs, hQ, hGs⟩ := exists_labelSkeleton_canonical P hP
  have hGQ : ∀ q ∈ Q, IsCanonicalFamily P (Gs q) q := fun q hq => hGs q (hQ.1 hq)
  have hcount := countable_isGap P hP
  have hgap : ∀ᵐ ω ∂P, ∀ ab : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) //
      IsGap (slopeSet P) ab.1 ab.2}, ∀ p : Plane, μ.1 p = 1 →
      (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW ab.1.1 r ab.1.2 → r p = 1) →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Gs ab.1.1 ω x) g (Gs ab.1.2 ω x) →
          dir g = {‖p‖⁻¹ • p} := by
    have : Countable {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) // IsGap (slopeSet P) ab.1 ab.2} :=
      hcount.to_subtype
    exact ae_all_iff.mpr fun ab =>
      PartB.ae_gap_dir_eq_corner P hP μ hμ ab.2 (hGs _ ab.2.1) (hGs _ ab.2.2.1)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hμu : μ.1 u ≠ 0 := fun h => hu0 (μ.2 u h)
  filter_upwards [hgap, ae_existsUnique_isLabel P hP Q hQ Gs hGQ, ae_eq_of_isLabel P hP Q hQ Gs hGQ hG,
    ae_retained_uniform P hP Q hQ Gs hGQ, R418.rayb_supporting_direction_ae P μ hμ,
    ae_isMetricConfig P hP] with ω hgapω hlab heq hunif hsupp hω
  intro x g hg hu'
  have hg0 : g 0 = x := hg.1
  by_cases hret : IsRetained (slopeSet P) Gs ω g
  · obtain ⟨ℓ, hℓ, -⟩ := hlab x g hg hret
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
    have hlin : BusemannLinearTo ω g ℓ := by
      refine ⟨B, hB, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif 0 (ε / 2) (half_pos hε)
      obtain ⟨C, hC, hbound⟩ := hN x g hg hret
      have he : C = B := R418.isBusemann_unique hC hB
      filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (Filter.eventually_ge_atTop N),
        R418.tendsto_norm_toPlane_cofinite.eventually (Filter.eventually_gt_atTop 0)] with z hz hn
      have herr := hbound ℓ hℓ z hz
      rw [he, zero_add] at herr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)
    obtain ⟨hsl, hdir⟩ := hsupp hω.1 g ℓ hg.2 hlin
    have hc : μ.1 u = ℓ u := (hdir hu').2
    have hmem : ℓ ∈ {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} := by
      refine ⟨hsl, ?_⟩
      rw [map_smul, ← hc, smul_eq_mul, inv_mul_cancel₀ hμu]
    rw [hru, Set.mem_singleton_iff] at hmem
    subst hmem
    have := heq x g hg hret hℓ
    exact ⟨0, 0, fun k => by simp [this]⟩
  · exfalso
    unfold IsRetained at hret
    push Not at hret
    obtain ⟨a, b, hab, hend⟩ := hret
    rw [hg0] at hend
    obtain ⟨p, hp1, hnt, harc⟩ := exists_corner_of_isGap P hP μ hμ hab
    have hd := hgapω ⟨(a, b), hab⟩ p hp1 (fun r hr hccw => (harc r hr hccw).1.2) x g hg hend
    rw [hd, Set.mem_singleton_iff] at hu'
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp1
    have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
    have hpu : p = ‖p‖ • u := by
      rw [hu', smul_smul, mul_inv_cancel₀ hnp, one_smul]
    have hμp : ‖p‖ * μ.1 u = 1 := by
      have := hp1
      rw [hpu, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this
    have hinv : ‖p‖ = (μ.1 u)⁻¹ := eq_inv_of_mul_eq_one_left hμp
    have hp' : p = (μ.1 u)⁻¹ • u := by rw [← hinv]; exact hpu
    have hset : supportSet μ p = {ru} := by
      rw [hp']
      exact hru
    rw [hset] at hnt
    exact Set.not_nontrivial_singleton hnt

/-- **Fixed direction, disjoint rays and bigeodesics**: under A2, if `u/μ(u)` has a
unique supporting functional, then almost surely no two disjoint rays accumulate at `u` and no bigeodesic
has an arm accumulating at `u`. -/
theorem ae_no_disjoint_no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ∀ᵐ ω ∂P, (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
        Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      ¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g := by
  obtain ⟨G, hG⟩ := mem_slopeSet_of_unique_support P hP μ hμ u hu ru hru
  filter_upwards [ae_coalesce_of_mem_dir P hP μ hμ u hu ru hru G hG,
    ae_finite_ancestors P hP hG.1, hG.1.2.1, hG.1.2.2.2, hG.2, ae_isMetricConfig P hP] with
    ω hco hfin hray hcoal hlin hω
  obtain ⟨B, hB, -⟩ := hlin
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, g, h, hg, hh, hdis, hug, huh⟩
    exact not_disjoint_of_coalesce
      (coalesce_trans (coalesce_trans (hco x g hg hug) (hcoal x y))
        (coalesce_symmetric (hco y h hh huh))) hdis
  · rintro ⟨g, hg, hu'⟩
    rcases biDir_arm hu' with h | h
    · exact no_bigeodesic_of_coalesce hω hray hcoal hB hfin hg
        (hco (g 0) (fun k : ℕ => g k) ⟨rfl, by simpa using hg 0⟩ h)
    · have hg' := R418.Sector.isBigeodesic_neg hg
      exact no_bigeodesic_of_coalesce hω hray hcoal hB hfin hg'
        (hco (g (-0)) (fun k : ℕ => g (-(k : ℤ))) ⟨by simp, by simpa using hg' 0⟩ h)

end AhlbergHoffman.A2.PartA
