/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Universal measurability of the end interval sets `𝓘_k`

The set of configurations `ω` such that some ray of `Cyl_0(Q)` has its end in the closed interval
`[G_a(0), G_b(0)]` is the projection of a Borel subset of `Config × (ℕ → ℤ²)`, hence null measurable.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

theorem measurableSet_cylEndsIcc_graph
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : ∀ x k, Measurable fun ω => Ga ω x k)
    (hGb : ∀ x k, Measurable fun ω => Gb ω x k) (Q : List (ℤ × ℤ)) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) |
      p.2 ∈ cyl p.1 0 Q ∧ EndsIcc (Ga p.1 0) (Gb p.1 0) p.2} := by
  have hA : Measurable fun p : Config × (ℕ → ℤ × ℤ) => Ga p.1 0 :=
    (measurable_pi_iff.mpr (hGa 0)).comp measurable_fst
  have hB : Measurable fun p : Config × (ℕ → ℤ × ℤ) => Gb p.1 0 :=
    (measurable_pi_iff.mpr (hGb 0)).comp measurable_fst
  have hg : Measurable fun p : Config × (ℕ → ℤ × ℤ) => p.2 := measurable_snd
  have h1 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ cyl p.1 0 Q} := by
    have : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ cyl p.1 0 Q} =
        {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ rays p.1 0} ∩
          ⋂ i : ℕ, ⋂ hi : i < Q.length, {p : Config × (ℕ → ℤ × ℤ) | p.2 (i + 1) = Q[i]} := by
      ext p
      simp only [cyl, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [this]
    refine (measurableSet_setOf_mem_rays 0).inter 
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_)
    have hm : Measurable fun p : Config × (ℕ → ℤ × ℤ) => p.2 (i + 1) :=
      (measurable_pi_apply (i + 1)).comp measurable_snd
    exact hm (measurableSet_singleton Q[i])
  have h2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | EndsIcc (Ga p.1 0) (Gb p.1 0) p.2} := by
    unfold EndsIcc
    have c1 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | Coalesce p.2 (Ga p.1 0)} :=
      (hg.prodMk hA) measurableSet_coalesce
    have c2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | Coalesce p.2 (Gb p.1 0)} :=
      (hg.prodMk hB) measurableSet_coalesce
    have c3 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | EndsCCW (Ga p.1 0) p.2 (Gb p.1 0)} :=
      (hA.prodMk (hg.prodMk hB)) measurableSet_endsCCW
    exact c1.union (c2.union c3)
  exact h1.inter h2

theorem nullMeasurableSet_cyl_endsIcc (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : ∀ x k, Measurable fun ω => Ga ω x k)
    (hGb : ∀ x k, Measurable fun ω => Gb ω x k) (Q : List (ℤ × ℤ)) :
    NullMeasurableSet {ω | ∃ g ∈ cyl ω 0 Q, EndsIcc (Ga ω 0) (Gb ω 0) g} P := by
  have := AhlbergHoffman.nullMeasurableSet_image_fst
    (measurableSet_cylEndsIcc_graph hGa hGb Q) P
  convert this using 1
  ext ω
  simp

end AhlbergHoffman.A2.PartD
