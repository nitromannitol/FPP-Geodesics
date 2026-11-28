/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.Psi.S5S10
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Helpers for the limits of `Φ_k`

Prefix equality of paths, eventual distinctness of prefixes of distinct paths from a common root,
continuity and measurability of arrow-path prefixes, and almost-everywhere measurability of the cut
masses.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem phik_prefix_eq_iff {g h : ℕ → ℤ × ℤ} {k : ℕ} :
    pathPrefix g k = pathPrefix h k ↔ ∀ j < k, g (j + 1) = h (j + 1) := by
  unfold pathPrefix
  rw [List.map_inj_left]
  simp only [List.mem_range]

theorem phik_eventually_prefix_ne {g h : ℕ → ℤ × ℤ} (h0 : g 0 = h 0) (hne : g ≠ h) :
    ∀ᶠ k in atTop, pathPrefix g k ≠ pathPrefix h k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hi0 : i ≠ 0 := fun h' => hi (h' ▸ h0)
  filter_upwards [eventually_ge_atTop i] with k hk heq
  have := phik_prefix_eq_iff.1 heq (i - 1) (by omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at this
  exact hi this

theorem phik_measurableSet_prefix_eq {α : Type*} [MeasurableSpace α] {f g : α → ℕ → ℤ × ℤ}
    (hf : ∀ j, Measurable fun a => f a j) (hg : ∀ j, Measurable fun a => g a j) (k : ℕ) :
    MeasurableSet {a | pathPrefix (f a) k = pathPrefix (g a) k} := by
  have : {a | pathPrefix (f a) k = pathPrefix (g a) k} =
      ⋂ j ∈ Finset.range k, {a | f a (j + 1) = g a (j + 1)} := by
    ext a
    simp only [phik_prefix_eq_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_eq_fun (hf _) (hg _)

theorem phik_continuous_arrowPath (j : ℕ) :
    Continuous fun d : ℤ × ℤ → ℤ × ℤ => arrowPath d 0 j := by
  induction j with
  | zero => exact continuous_const
  | succ n ih =>
      simp only [arrowPath_succ]
      refine ih.add ?_
      rw [continuous_iff_continuousAt]
      intro d
      have hloc : ∀ᶠ d' in 𝓝 d, arrowPath d' 0 n = arrowPath d 0 n :=
        ih.continuousAt.eventually ((isOpen_discrete {arrowPath d 0 n}).mem_nhds (mem_singleton _))
      have hc : ContinuousAt (fun d' : ℤ × ℤ → ℤ × ℤ => d' (arrowPath d 0 n)) d :=
        (continuous_apply _).continuousAt
      refine hc.congr ?_
      filter_upwards [hloc] with d' hd'
      rw [hd']

theorem phik_measurable_arrowPath_coord (j : ℕ) :
    Measurable fun p : Config × CocycleSpace => arrowPath p.2.2 0 j :=
  (phik_continuous_arrowPath j).measurable.comp (measurable_snd.comp measurable_snd)

theorem phik_measurable_coord {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (j : ℕ) :
    Measurable fun ω => G ω 0 j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)

theorem phik_measurable_coord_all {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (x : ℤ × ℤ) (j : ℕ) : Measurable fun ω => G ω x j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hG)

theorem phik_aemeasurable_cutMass (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable Gm) {h : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) :
    AEMeasurable (fun ω => cutMass (M ω 0) ω 0 (Gm ω 0) (h ω)) P := by
  have hD := measurable_cutMass_indicator_metric M hM (phik_measurable_coord_all hGm) 0
  have hcomp := hD.comp (measurable_id.prodMk hh)
  refine hcomp.aemeasurable.congr ?_
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  have : (ω, h ω) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hω
  simp [Set.indicator_of_mem this]

theorem phik_aemeasurable_cutMassLT (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable Gm) {h : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) :
    AEMeasurable (fun ω => cutMassLT (M ω 0) ω 0 (Gm ω 0) (h ω)) P := by
  have hD := measurable_cutMassLT_indicator M hM (phik_measurable_coord_all hGm) 0
  have hcomp := hD.comp (measurable_id.prodMk hh)
  refine hcomp.aemeasurable.congr ?_
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  have : (ω, h ω) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hω
  simp [Set.indicator_of_mem this]

theorem phik_cutMassLT_nonneg (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : 0 ≤ cutMassLT m ω u E g :=
  NNReal.coe_nonneg _

theorem phik_cutMassLT_le_one (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : cutMassLT m ω u E g ≤ 1 := by
  unfold cutMassLT
  exact_mod_cast ProbabilityMeasure.apply_le_one m _

end AhlbergHoffman.A2.PartD
