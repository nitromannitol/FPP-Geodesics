/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.GoodPoints
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.EtaStep
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.PhiKAux
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# The pointwise squeeze of the endpoint cut mass

Off the exceptional set `bad_k`, `|M_0[Γ⋆, end 𝒢̃(0)] - Φ_k| ≤ η_{a,k} + η_{b,k}` (by the squeeze); on `bad_k` both
terms lie in `[0, 1]`. Measurability of `bad_k`, of the cut mass of the arrow path and of `Φ_k`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem phiK_mem_Icc (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (k : ℕ) (x : Config × CocycleSpace) :
    0 ≤ phiK M Gm Ga Gb k x ∧ phiK M Gm Ga Gb k x ≤ 1 := by
  classical
  unfold phiK
  split_ifs
  · exact ⟨cutMass_nonneg _ _ _ _ _, cutMass_le_one _ _ _ _ _⟩
  · exact ⟨cutMassLT_nonneg _ _ _ _ _, cutMassLT_le_one _ _ _ _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem endpoints_abs_sub_phiK_le (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (k : ℕ) {x : Config × CocycleSpace}
    (hx : x ∈ endpointGood Ga Gb Gm) :
    |cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) - phiK M Gm Ga Gb k x| ≤
      etaStep M Ga x.1 k + etaStep M Gb x.1 k + (badK Ga Gb Gm k).indicator 1 x := by
  classical
  obtain ⟨hmet, hLr, hUr, hEr, hELU, hgr, hLgU⟩ := hx
  have hηa : 0 ≤ etaStep M Ga x.1 k := NNReal.coe_nonneg _
  have hηb : 0 ≤ etaStep M Gb x.1 k := NNReal.coe_nonneg _
  by_cases hbad : x ∈ badK Ga Gb Gm k
  · rw [indicator_of_mem hbad]
    have h1 := phiK_mem_Icc M Gm Ga Gb k x
    have h2 := cutMass_nonneg (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
    have h3 := cutMass_le_one (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
    rw [abs_le]
    simp only [Pi.one_apply]
    constructor <;> linarith [h1.1, h1.2]
  · rw [indicator_of_notMem hbad]
    simp only [badK, mem_ofPred_eq, not_or, not_not] at hbad
    obtain ⟨⟨hk1, hk2, hk3⟩, hgLU⟩ := hbad
    obtain ⟨hS1, hS2⟩ := cutMass_squeeze_proof hmet hEr hLr hUr hELU
      (m := M x.1 0) (k := k) ⟨hk1, hk2, hk3⟩ hgr hLgU
    by_cases hgL : pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Ga x.1 0) k
    · have hphi : phiK M Gm Ga Gb k x = cutMass (M x.1 0) x.1 0 (Gm x.1 0) (Ga x.1 0) := by
        unfold phiK; rw [ite_eq_left hgL]
      obtain ⟨hA, hB⟩ := hS1 hgL
      rw [hphi, abs_le]
      simp only [add_zero]
      unfold etaStep
      constructor <;> linarith
    · have hgU : pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Gb x.1 0) k := (by by_contra h; exact hgLU ⟨hgL, h⟩)
      have hphi : phiK M Gm Ga Gb k x = cutMassLT (M x.1 0) x.1 0 (Gm x.1 0) (Gb x.1 0) := by
        unfold phiK; rw [ite_eq_right hgL, ite_eq_left hgU]
      obtain ⟨hA, hB⟩ := hS2 hgU
      rw [hphi, abs_le]
      simp only [add_zero]
      unfold etaStep
      constructor <;> linarith

theorem measurableSet_pathPrefix_eq {α : Type*} [MeasurableSpace α] {f g : α → ℕ → ℤ × ℤ}
    (hf : ∀ i, Measurable fun x => f x i) (hg : ∀ i, Measurable fun x => g x i) (k : ℕ) :
    MeasurableSet {x | pathPrefix (f x) k = pathPrefix (g x) k} := by
  have : {x | pathPrefix (f x) k = pathPrefix (g x) k} =
      ⋂ i ∈ Finset.range k, {x | f x (i + 1) = g x (i + 1)} := by
    ext x
    simp only [mem_ofPred_eq, phiK_pathPrefix_eq_iff, mem_iInter, Finset.mem_range]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_eq_fun (hf _) (hg _)

theorem measurableSet_badK {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : ∀ x k, Measurable fun ω => Ga ω x k) (hGb : ∀ x k, Measurable fun ω => Gb ω x k)
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (k : ℕ) :
    MeasurableSet (badK Ga Gb Gm k) := by
  have cA : ∀ i, Measurable fun x : Config × CocycleSpace => Ga x.1 0 i := fun i =>
    (hGa 0 i).comp measurable_fst
  have cB : ∀ i, Measurable fun x : Config × CocycleSpace => Gb x.1 0 i := fun i =>
    (hGb 0 i).comp measurable_fst
  have cM : ∀ i, Measurable fun x : Config × CocycleSpace => Gm x.1 0 i := fun i =>
    (hGm 0 i).comp measurable_fst
  have cD : ∀ i, Measurable fun x : Config × CocycleSpace => arrowPath x.2.2 0 i := fun i =>
    (measurable_pi_apply i).comp (mixFlow_measurable_arrowPath_zero.comp
      (measurable_snd.comp measurable_snd))
  have e1 := measurableSet_pathPrefix_eq cM cA k
  have e2 := measurableSet_pathPrefix_eq cA cB k
  have e3 := measurableSet_pathPrefix_eq cM cB k
  have e4 := measurableSet_pathPrefix_eq cD cA k
  have e5 := measurableSet_pathPrefix_eq cD cB k
  have : badK Ga Gb Gm k =
      ({x : Config × CocycleSpace | pathPrefix (Gm x.1 0) k = pathPrefix (Ga x.1 0) k} ∪
        ({x | pathPrefix (Ga x.1 0) k = pathPrefix (Gb x.1 0) k} ∪
          {x | pathPrefix (Gm x.1 0) k = pathPrefix (Gb x.1 0) k})) ∪
        ({x : Config × CocycleSpace | pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Ga x.1 0) k}ᶜ ∩
          {x | pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Gb x.1 0) k}ᶜ) := by
    ext x
    simp only [badK, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [this]
  exact (e1.union (e2.union e3)).union (e4.compl.inter e5.compl)

end AhlbergHoffman.A2.PartD
