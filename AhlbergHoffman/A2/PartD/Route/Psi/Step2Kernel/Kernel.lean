/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.Step2Kernel.Good
public import AhlbergHoffman.A2.PartD.Infra.CovariantKernel
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13

/-!
# The covariant flow kernel
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval ProbabilityTheory

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- The lattice shift as a measurable equivalence. -/
noncomputable def step2ShiftEquiv (z : ℤ × ℤ) : Config ≃ᵐ Config where
  toFun := latticeShift z
  invFun := latticeShift (-z)
  left_inv ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  right_inv ω := by
    rw [latticeShift_latticeShift, neg_add_cancel, latticeShift_zero]
  measurable_toFun := measurable_latticeShift z
  measurable_invFun := measurable_latticeShift (-z)

theorem exists_flowKernel_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∃ κ : Kernel Config FlowSpace, IsMarkovKernel κ ∧
      (ν : Measure (Config × FlowSpace)) = P.compProd κ ∧
      (∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z)) ∧
      (∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) := by
  obtain ⟨hfst, hinv⟩ := flowLimit_stationary_marginal_proof P hP hGm M hM hΩs L νs hνs ν hν
  have hfst' : (ν : Measure (Config × FlowSpace)).fst = P := hfst
  obtain ⟨gmax, hgm, hgmax⟩ : ∃ gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ,
      (∀ v Q k, Measurable fun ω => gmax v Q ω k) ∧
      ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω) :=
    exists_measurable_cylMax_proof P hP hGm
  have hgood := ae_flowLimit_stabGood_proof P hP hGm gmax hgm hgmax M hM hΩs L hL νs hνs ν hν
  have : Nonempty FlowSpace := ⟨fun _ _ => 0⟩
  obtain ⟨E, -, hE0, -, hcov⟩ := exists_invariant_full_condKernel_covariant
    (ν := (ν : Measure (Config × FlowSpace))) (fun z => step2ShiftEquiv z)
    (fun z w ω => by
      show latticeShift (z + w) ω = latticeShift z (latticeShift w ω)
      rw [latticeShift_latticeShift, add_comm])
    flowShift measurable_flowShift hinv
  have hcomp : (ν : Measure (Config × FlowSpace)) =
      P ⊗ₘ (ν : Measure (Config × FlowSpace)).condKernel := by
    have h := Measure.disintegrate (ν : Measure (Config × FlowSpace))
      (ν : Measure (Config × FlowSpace)).condKernel
    rw [hfst'] at h
    exact h.symm
  refine ⟨(ν : Measure (Config × FlowSpace)).condKernel, inferInstance, hcomp, ?_, ?_⟩
  · rw [hfst'] at hE0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with ω hω
    exact hcov ω (not_not.1 hω)
  · refine Measure.ae_ae_of_ae_compProd ?_
    rw [← hcomp]
    exact hgood

end AhlbergHoffman.A2.PartD
