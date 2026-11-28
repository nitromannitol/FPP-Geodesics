/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKAux

/-!
# The limit of `∫ Φ_k dQ^#`

Off a null set the function `Φ_k` is eventually constant: `c_a` on `{R = a}` and `c_b` on `{R = b}`.
Dominated convergence and the independence of `R` and the environment give the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem phik_slopeCoords_injective {r s : Plane →L[ℝ] ℝ} (h : slopeCoords r = slopeCoords s) :
    r = s := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  ext x
  have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  have key : ∀ t : Plane →L[ℝ] ℝ, t x = x 0 * t (toPlane (1, 0)) + x 1 * t (toPlane (0, 1)) := by
    intro t
    conv_lhs => rw [hx]
    simp
  rw [key r, key s, h1, h2]

theorem phik_integral_indicator_fst {Q : Measure (Config × CocycleSpace)} [IsProbabilityMeasure Q]
    {P : Measure Config} {A : Set (Config × CocycleSpace)}
    (hA : MeasurableSet A)
    (hind : ∀ B' : Set Config, MeasurableSet B' → Q (Prod.fst ⁻¹' B' ∩ A) = P B' * Q A)
    {g : Config → ℝ} (hg : AEMeasurable g P) :
    ∫ p, A.indicator (fun p : Config × CocycleSpace => g p.1) p ∂Q =
      (Q A).toReal * ∫ ω, g ω ∂P := by
  rw [integral_indicator hA]
  have hmap : (Q.restrict A).map Prod.fst = Q A • P := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      hind B hB, Measure.smul_apply, smul_eq_mul, mul_comm]
  have hg' : AEStronglyMeasurable g ((Q.restrict A).map Prod.fst) := by
    rw [hmap]
    exact hg.aestronglyMeasurable.smul_measure _
  have h1 : ∫ p in A, g p.1 ∂Q = ∫ ω, g ω ∂((Q.restrict A).map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hg').symm
  rw [h1, hmap, integral_smul_measure, smul_eq_mul]

theorem phik_ae_ray_ne (P : Measure Config) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {a b : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) :
    ∀ᵐ ω ∂P, Ga ω 0 0 = Gb ω 0 0 ∧ Ga ω 0 ≠ Gb ω 0 := by
  filter_upwards [hGa.1.2.1, hGb.1.2.1, hne] with ω h1 h2 h3
  obtain ⟨g, -, hg⟩ := h3 0
  exact ⟨by rw [(h1 0).1, (h2 0).1], (PartA.endsCCW_pairwise_ne hg).2.2⟩

theorem tendsto_integral_phiK_limit_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (Q : Measure (Config × CocycleSpace))
    [IsProbabilityMeasure Q] (hQm : Q.map Prod.fst = P) (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) =
        P B' * Q {p | slopeCoords (R p) ∈ T})
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) :
    Tendsto (fun k => ∫ x, phiK M Gm Ga Gb k x ∂Q) atTop
      (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) := by
  classical
  have hmGa := hGa.1.1
  have hmGb := hGb.1.1
  have hmGm := hGm.1.1
  have hGa0 : Measurable fun ω => Ga ω 0 := measurable_pi_iff.mpr (phik_measurable_coord hmGa)
  have hGb0 : Measurable fun ω => Gb ω 0 := measurable_pi_iff.mpr (phik_measurable_coord hmGb)
  have hcaM := phik_aemeasurable_cutMass P hP M hM hmGm hGa0
  have hcbM := phik_aemeasurable_cutMassLT P hP M hM hmGm hGb0
  set ca : Config → ℝ := fun ω => cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) with hca
  set cb : Config → ℝ := fun ω => cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) with hcb
  have hcaI : Integrable ca P :=
    Integrable.of_bound hcaM.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [cutMass_nonneg (M ω 0) ω 0 (Gm ω 0) (Ga ω 0)],
        cutMass_le_one _ _ _ _ _⟩)
  have hcbI : Integrable cb P :=
    Integrable.of_bound hcbM.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [phik_cutMassLT_nonneg (M ω 0) ω 0 (Gm ω 0) (Gb ω 0)],
        phik_cutMassLT_le_one _ _ _ _ _⟩)
  -- the event `R = b`
  set A : Set (Config × CocycleSpace) := {p | R p = b} with hA
  have hmR : Measurable fun p => slopeCoords (R p) :=
    (hRm (toPlane (1, 0))).prodMk (hRm (toPlane (0, 1)))
  have hAeq : A = {p | slopeCoords (R p) ∈ ({slopeCoords b} : Set (ℝ × ℝ))} := by
    ext p
    simp only [hA, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => by rw [h], phik_slopeCoords_injective⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]; exact hmR (measurableSet_singleton _)
  have hind : ∀ B' : Set Config, MeasurableSet B' → Q (Prod.fst ⁻¹' B' ∩ A) = P B' * Q A := by
    intro B' hB'
    rw [hAeq]
    exact hRind B' _ hB' (measurableSet_singleton _)
  -- quasi-measure-preserving first projection
  have hqmp : Measure.QuasiMeasurePreserving (Prod.fst : Config × CocycleSpace → Config) Q P :=
    ⟨measurable_fst, by rw [hQm]⟩
  have hcaQ : AEMeasurable (fun p : Config × CocycleSpace => ca p.1) Q :=
    hcaM.comp_quasiMeasurePreserving hqmp
  have hcbQ : AEMeasurable (fun p : Config × CocycleSpace => cb p.1) Q :=
    hcbM.comp_quasiMeasurePreserving hqmp
  -- measurability of `phiK k`
  have hSa : ∀ k, MeasurableSet {p : Config × CocycleSpace |
      pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Ga p.1 0) k} := fun k =>
    phik_measurableSet_prefix_eq phik_measurable_arrowPath_coord
      (fun j => (phik_measurable_coord hmGa j).comp measurable_fst) k
  have hSb : ∀ k, MeasurableSet {p : Config × CocycleSpace |
      pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Gb p.1 0) k} := fun k =>
    phik_measurableSet_prefix_eq phik_measurable_arrowPath_coord
      (fun j => (phik_measurable_coord hmGb j).comp measurable_fst) k
  have hmeas : ∀ k, AEStronglyMeasurable (phiK M Gm Ga Gb k) Q := by
    intro k
    have : phiK M Gm Ga Gb k = Set.piecewise {p : Config × CocycleSpace |
          pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Ga p.1 0) k} (fun p => ca p.1)
        (Set.piecewise {p : Config × CocycleSpace |
          pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Gb p.1 0) k} (fun p => cb p.1)
          (fun _ => 0)) := by
      funext p
      unfold phiK
      simp only [Set.piecewise, mem_ofPred_eq, hca, hcb]
    rw [this]
    refine AEMeasurable.aestronglyMeasurable ⟨Set.piecewise
      {p : Config × CocycleSpace | pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Ga p.1 0) k}
      hcaQ.mk (Set.piecewise {p : Config × CocycleSpace |
        pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Gb p.1 0) k} hcbQ.mk (fun _ => 0)),
      Measurable.piecewise (hSa k) hcaQ.measurable_mk
        (Measurable.piecewise (hSb k) hcbQ.measurable_mk measurable_const), ?_⟩
    filter_upwards [hcaQ.ae_eq_mk, hcbQ.ae_eq_mk] with p h1 h2
    simp only [Set.piecewise]
    split_ifs
    · exact h1
    · exact h2
    · rfl
  have hbd : ∀ k, ∀ᵐ p ∂Q, ‖phiK M Gm Ga Gb k p‖ ≤ 1 := by
    intro k
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold phiK
    split_ifs
    · exact ⟨by linarith [cutMass_nonneg (M p.1 0) p.1 0 (Gm p.1 0) (Ga p.1 0)],
        cutMass_le_one _ _ _ _ _⟩
    · exact ⟨by linarith [phik_cutMassLT_nonneg (M p.1 0) p.1 0 (Gm p.1 0) (Gb p.1 0)],
        phik_cutMassLT_le_one _ _ _ _ _⟩
    · constructor <;> norm_num
  -- the pointwise limit
  set F : Config × CocycleSpace → ℝ := fun p => ca p.1 + A.indicator
    (fun p : Config × CocycleSpace => cb p.1 - ca p.1) p with hF
  have hωae : ∀ᵐ p ∂Q, Ga p.1 0 0 = Gb p.1 0 0 ∧ Ga p.1 0 ≠ Gb p.1 0 :=
    hqmp.ae (phik_ae_ray_ne P hGa hGb hne)
  have hlim : ∀ᵐ p ∂Q, Tendsto (fun k => phiK M Gm Ga Gb k p) atTop (𝓝 (F p)) := by
    filter_upwards [hRab, hωae] with p hp hω
    rcases hp with ⟨hR, hpath⟩ | ⟨hR, hpath⟩
    · have hRb : p ∉ A := by
        intro h
        exact hab.2.2.1 (hR.symm.trans h)
      have hFp : F p = ca p.1 := by simp [hF, hRb]
      rw [hFp]
      refine tendsto_const_nhds.congr fun k => ?_
      unfold phiK
      rw [ite_eq_left (by rw [hpath])]
    · have hRb : p ∈ A := hR
      have hFp : F p = cb p.1 := by simp [hF, hRb]
      rw [hFp]
      have hev := phik_eventually_prefix_ne hω.1.symm hω.2.symm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      unfold phiK
      rw [ite_eq_right (by rw [hpath]; exact hk), ite_eq_left (by rw [hpath])]
  have hdom := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas
    (integrable_const _) hbd hlim
  have hcaB : ∀ p : Config × CocycleSpace, 0 ≤ ca p.1 ∧ ca p.1 ≤ 1 := fun p =>
    ⟨cutMass_nonneg _ _ _ _ _, cutMass_le_one _ _ _ _ _⟩
  have hcbB : ∀ p : Config × CocycleSpace, 0 ≤ cb p.1 ∧ cb p.1 ≤ 1 := fun p =>
    ⟨phik_cutMassLT_nonneg _ _ _ _ _, phik_cutMassLT_le_one _ _ _ _ _⟩
  have hcaQI : Integrable (fun p : Config × CocycleSpace => ca p.1) Q :=
    Integrable.of_bound hcaQ.aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hcaB p).1], (hcaB p).2⟩)
  have hindI : Integrable (A.indicator (fun p : Config × CocycleSpace => cb p.1 - ca p.1)) Q := by
    refine Integrable.of_bound ((hcbQ.sub hcaQ).aestronglyMeasurable.indicator hAm) 1
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp, abs_le]
      have h1 := hcaB p
      have h2 := hcbB p
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [indicator_of_notMem hp]; norm_num
  have h1 : ∫ p, ca p.1 ∂Q = ∫ ω, ca ω ∂P := by
    rw [← hQm, integral_map measurable_fst.aemeasurable (hQm ▸ hcaI.aestronglyMeasurable)]
  have h2 := phik_integral_indicator_fst hAm hind (g := fun ω => cb ω - ca ω)
    (hcbM.sub hcaM)
  beta_reduce at h2
  have hI : ∫ p, F p ∂Q = (∫ ω, ca ω ∂P) + (Q A).toReal * ((∫ ω, cb ω ∂P) - ∫ ω, ca ω ∂P) := by
    rw [show (fun p => F p) = fun p => ca p.1 + A.indicator
      (fun p : Config × CocycleSpace => cb p.1 - ca p.1) p from rfl,
      integral_add hcaQI hindI, h1, h2, integral_sub hcbI hcaI]
  rw [hI] at hdom
  exact hdom

end AhlbergHoffman.A2.PartD
