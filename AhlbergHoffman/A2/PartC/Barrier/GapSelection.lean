/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.A2.PartC.Barrier.Prefixes
public import AhlbergHoffman.A2.PartC.Barrier.Probability
public import AhlbergHoffman.R418.Exist.Projection

/-! # Measurable choices on the empty and nonempty parts of a gap

A proposed gap ray is tested by countably many geodesic equations and by the tree order.
The choice uses that ray on this event and the canonical endpoint on its complement. Under
the conclusions of the rooted gap approximation, the test for its first ray agrees with
nonemptiness of the rooted gap on the common full event. No zero-one inference from positive
probability is needed.
-/

@[expose] public section

open MeasureTheory Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measurableSet_mem_rays (g : Config → ℕ → ℤ × ℤ)
    (hg : ∀ i, Measurable fun ω => g ω i) (x : ℤ × ℤ) :
    MeasurableSet {ω : Config | g ω ∈ rays ω x} := by
  have hT (i j : ℕ) : Measurable fun ω : Config =>
      (passageTime ω (g ω i) (g ω j) : ℝ) := by
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
        (passageTime q.1 q.2.1 q.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact hU.comp (measurable_id.prodMk ((hg i).prodMk (hg j)))
  have hwt (i j : ℕ) : Measurable fun ω : Config => R418.Exist.wt ω (g ω i) (g ω j) := by
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
        R418.Exist.wt q.1 q.2.1 q.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      show Measurable fun ω : Config => R418.Exist.wt ω v.1 v.2
      by_cases h : grid.Adj v.1 v.2
      · simp only [R418.Exist.wt, h, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), h⟩ : Edge)).coe_nnreal_real
      · simp only [R418.Exist.wt, h, dite_false]
        exact measurable_const
    exact hU.comp (measurable_id.prodMk ((hg i).prodMk (hg j)))
  have heq : {ω : Config | g ω ∈ rays ω x} =
      {ω : Config | g ω 0 = x} ∩
        ((⋂ k : ℕ, {ω : Config | grid.Adj (g ω k) (g ω (k + 1))}) ∩
          ⋂ i : ℕ, ⋂ n : ℕ, {ω : Config |
            (passageTime ω (g ω i) (g ω (i + n)) : ℝ) =
              ∑ k ∈ Finset.range n, R418.Exist.wt ω (g ω (i + k)) (g ω (i + k + 1))}) := by
    ext ω
    simp only [rays, mem_ofPred_eq, R418.Exist.isRay_iff, mem_inter_iff, mem_iInter]
  rw [heq]
  refine (measurableSet_eq_fun (hg 0) measurable_const).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun k => ((hg k).prodMk (hg (k + 1)))
      (MeasurableSet.of_discrete (s := {q : (ℤ × ℤ) × (ℤ × ℤ) | grid.Adj q.1 q.2}))
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (hT i (i + n))
        (Finset.measurable_sum _ fun k _ => hwt (i + k) (i + k + 1))

theorem treeSBtw_distinct_paths {a b c : ℕ → ℤ × ℤ} (h : TreeSBtw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hcodes : rayCode a ≠ rayCode b ∧ rayCode b ≠ rayCode c ∧ rayCode a ≠ rayCode c := by
    change Cyc (rayCode a) (rayCode b) (rayCode c) at h
    rcases h with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact ⟨ne_of_lt hab, ne_of_lt hbc, ne_of_lt (hab.trans hbc)⟩
    · exact ⟨ne_of_gt (hbc.trans hca), ne_of_lt hbc, ne_of_gt hca⟩
    · exact ⟨ne_of_lt hab, ne_of_gt (hca.trans hab), ne_of_gt hca⟩
  exact ⟨fun he => hcodes.1 (congrArg rayCode he),
    fun he => hcodes.2.1 (congrArg rayCode he), fun he => hcodes.2.2 (congrArg rayCode he)⟩

def gapInteriorEvent (a b g : Config → ℕ → ℤ × ℤ) : Set Config :=
  {ω | g ω ∈ rays ω 0 ∧ TreeSBtw (a ω) (g ω) (b ω)}

theorem measurableSet_gapInteriorEvent (a b g : Config → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (hg : ∀ i, Measurable fun ω => g ω i) : MeasurableSet (gapInteriorEvent a b g) :=
  (measurableSet_mem_rays g hg 0).inter (measurableSet_treeSBtw a g b ha hg hb)

theorem mem_gapInteriorEvent_iff {ω : Config} (hω : IsMetricConfig ω)
    {a b g : Config → ℕ → ℤ × ℤ} (ha : a ω ∈ rays ω 0) (hb : b ω ∈ rays ω 0) :
    ω ∈ gapInteriorEvent a b g ↔ g ω ∈ rays ω 0 ∧ EndsCCW (a ω) (g ω) (b ω) := by
  constructor
  · rintro ⟨hg, htree⟩
    obtain ⟨h1, h2, h3⟩ := treeSBtw_distinct_paths htree
    exact ⟨hg, (endsCCW_iff_treeSBtw hω ha hg hb h1 h2 h3).mpr htree⟩
  · rintro ⟨hg, horder⟩
    exact ⟨hg, treeSBtw_of_endsCCW hω ha hg hb horder⟩

open Classical in
/-- On a nonempty rooted gap use the selected gap ray; on an empty gap use its endpoint. -/
noncomputable def gapBarrier (a b f : Config → ℕ → ℤ × ℤ)
    (h : ℕ → Config → ℕ → ℤ × ℤ) (n : ℕ) (ω : Config) : ℕ → ℤ × ℤ :=
  if ω ∈ gapInteriorEvent a b (h 0) then h n ω else f ω

theorem measurable_gapBarrier (a b f : Config → ℕ → ℤ × ℤ)
    (h : ℕ → Config → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (hf : ∀ i, Measurable fun ω => f ω i)
    (hh : ∀ n i, Measurable fun ω => h n ω i) (n i : ℕ) :
    Measurable fun ω => gapBarrier a b f h n ω i := by
  classical
  have hm : Measurable (fun ω => if ω ∈ gapInteriorEvent a b (h 0) then h n ω i else f ω i) :=
    Measurable.ite (measurableSet_gapInteriorEvent a b (h 0) ha hb (hh 0)) (hh n i) (hf i)
  convert hm using 1
  funext ω
  unfold gapBarrier
  split_ifs <;> rfl

/-- Prefix convergence on the nonempty part gives a deterministic index in probability on
that part. The event is fixed before taking the limit. -/
theorem tendsto_measure_not_agreeUpTo_on (P : Measure Config) [IsFiniteMeasure P]
    (A : Set Config) (hA : MeasurableSet A)
    (g : ℕ → Config → ℕ → ℤ × ℤ) (h : Config → ℕ → ℤ × ℤ)
    (hg : ∀ n i, Measurable fun ω => g n ω i) (hh : ∀ i, Measurable fun ω => h ω i)
    (hlim : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => g n ω) atTop (𝓝 (h ω))) (m : ℕ) :
    Tendsto (fun n => P (A ∩ {ω | ¬ AgreeUpTo (g n ω) (h ω) m})) atTop (𝓝 0) := by
  apply tendsto_measure_zero_of_ae_eventually_not_mem P _
    (fun n => hA.inter (measurableSet_agreeUpTo (g n) h (hg n) hh m).compl)
  filter_upwards [hlim] with ω hω
  by_cases hωA : ω ∈ A
  · filter_upwards [eventually_agreeUpTo_of_tendsto (hω hωA) m] with n hn hmem
    exact hmem.2 hn
  · exact Eventually.of_forall fun n hn => hωA hn.1

end AhlbergHoffman.A2.PartC.Barrier
