/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.SplitFamily
public import AhlbergHoffman.A2.PartD.Infra.SplitMeasureUniq
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Joint Borel measurability of the half-open cut mass

The cylinder masses of the equal-splitting
family are Borel in the configuration (child counts are finite sums of indicators of the Borel
ray-extendibility events), so by the π–λ theorem `ω ↦ M_u^ω` is a measurable kernel on the metric
event; the cut mass is the kernel integral of the Borel indicator of the end order.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem cellAvg_coalesce_meas {α : Type*} [MeasurableSpace α] {f₁ f₂ : α → ℕ → ℤ × ℤ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) : MeasurableSet {a | Coalesce (f₁ a) (f₂ a)} :=
  measurableSet_coalesce.preimage (h₁.prodMk h₂)

private theorem cellAvg_endsCCW_meas {α : Type*} [MeasurableSpace α] {f₁ f₂ f₃ : α → ℕ → ℤ × ℤ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    MeasurableSet {a | EndsCCW (f₁ a) (f₂ a) (f₃ a)} := by
  have := measurableSet_endsCCW.preimage (h₁.prodMk (h₂.prodMk h₃))
  exact this

private theorem cellAvg_endsLT_meas {α : Type*} [MeasurableSpace α] {f₁ f₂ f₃ : α → ℕ → ℤ × ℤ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    MeasurableSet {a | EndsLT (f₁ a) (f₂ a) (f₃ a)} := by
  have A := cellAvg_coalesce_meas h₂ h₁
  have B := cellAvg_coalesce_meas h₃ h₁
  have C := cellAvg_endsCCW_meas h₁ h₂ h₃
  exact (A.inter B.compl).union C

theorem cellAvg_measurableSet_endsLT {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLT (Gm p.1 0) p.2.1 p.2.2} :=
  cellAvg_endsLT_meas ((measurable_pi_iff.mpr (hGm 0)).comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

open scoped Classical

private theorem cellAvgMeas_adj {ω : Config} {u y : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (h : (cyl ω u (Q ++ [y])).Nonempty) : grid.Adj (Q.getLastD u) y := by
  obtain ⟨g, hg, hpre⟩ := h
  have hy : g (Q.length + 1) = y := by simpa using hpre Q.length (by simp)
  have hl : g Q.length = Q.getLastD u := by
    rcases List.eq_nil_or_concat Q with rfl | ⟨L, b, rfl⟩
    · simpa using hg.1
    · have := hpre L.length (by simp)
      simpa using this
  have := hg.2.1 Q.length
  rwa [hy, hl] at this

private theorem cellAvgMeas_childCount (u : ℤ × ℤ) (Q : List (ℤ × ℤ)) :
    Measurable fun ω : Config => childCount ω u Q := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ y, grid.Adj (Q.getLastD u) y → y ∈ S :=
    ⟨(AhlbergHoffman.A2.PartC.grid_neighborSet_finite (Q.getLastD u)).toFinset,
      fun y hy => by simpa using hy⟩
  have key : (fun ω : Config => childCount ω u Q) = fun ω => ∑ y ∈ S,
      if ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < (Q ++ [y]).length),
        g (i + 1) = (Q ++ [y])[i]} then 1 else 0 := by
    funext ω
    unfold childCount
    have hset : childSet ω u Q = ↑(S.filter fun y => ω ∈ {ω : Config | ∃ g ∈ rays ω u,
        ∀ i (hi : i < (Q ++ [y]).length), g (i + 1) = (Q ++ [y])[i]}) := by
      ext y
      simp only [childSet, mem_ofPred_eq, Finset.coe_filter]
      constructor
      · intro h
        exact ⟨hS y (cellAvgMeas_adj h), h⟩
      · intro h; exact h.2
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  rw [key]
  exact Finset.measurable_sum _ fun y _ =>
    Measurable.ite (measurableSet_setOf_exists_ray_prefix u (Q ++ [y])) measurable_const
      measurable_const

private theorem cellAvgMeas_splitMass (u : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    Measurable fun ω : Config => (∏ j ∈ Finset.range P.length, ((childCount ω u (P.take j) : ℝ≥0∞))⁻¹) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  exact (Measurable.of_discrete (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹)).comp
    (cellAvgMeas_childCount u (P.take j))

section Fam

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem cellAvgMeas_splitCyl_measurable (n : ℕ) (h : ℕ → α) : MeasurableSet (splitCyl n h) := by
  have : splitCyl n h = ⋂ i ∈ Finset.range (n + 1), {g : ℕ → α | g i = h i} := by
    ext g; simp [splitCyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const

private def cellAvgMeasFam : Set (Set (ℕ → α)) := {s | ∃ n h, s = splitCyl n h}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem cellAvgMeasFam_isPiSystem' : IsPiSystem (cellAvgMeasFam (α := α)) := by
  classical
  have key : ∀ (n n' : ℕ) (h h' : ℕ → α), n ≤ n' → (splitCyl n h ∩ splitCyl n' h').Nonempty →
      splitCyl n h ∩ splitCyl n' h' = splitCyl n' h' := by
    intro n n' h h' hn ⟨g, hg1, hg2⟩
    ext x
    refine ⟨fun hx => hx.2, fun hx => ⟨fun i hi => ?_, hx⟩⟩
    exact (hx i (hi.trans hn)).trans ((hg2 i (hi.trans hn)).symm.trans (hg1 i hi))
  intro s ⟨n, h, hs⟩ t ⟨n', h', ht⟩ hne
  subst hs ht
  rcases le_total n n' with hn | hn
  · exact ⟨n', h', (key n n' h h' hn hne).symm ▸ rfl⟩
  · rw [inter_comm] at hne ⊢
    exact ⟨n, h, (key n' n h' h hn hne).symm ▸ rfl⟩

private theorem cellAvgMeasFam_generate' :
    (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom (cellAvgMeasFam (α := α)) := by
  classical
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro S _
    have hS : (fun g : ℕ → α => g i) ⁻¹' S =
        ⋃ (h' : Π j : Fin (i + 1), α) (_ : h' (Fin.last i) ∈ S),
          splitCyl i (fun j => if hj : j < i + 1 then h' ⟨j, hj⟩ else h' (Fin.last i)) := by
      ext g
      simp only [mem_preimage, mem_iUnion, splitCyl, mem_ofPred_eq]
      constructor
      · intro hg
        refine ⟨fun j => g j, hg, fun j hj => ?_⟩
        simp [Nat.lt_succ_of_le hj]
      · rintro ⟨h', hh', hg⟩
        have := hg i le_rfl
        simp at this
        rw [this]; exact hh'
    show MeasurableSet[MeasurableSpace.generateFrom cellAvgMeasFam] _
    rw [hS]
    exact MeasurableSet.iUnion fun h' => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, _, rfl⟩
  · exact MeasurableSpace.generateFrom_le fun s ⟨n, h, hs⟩ => hs ▸ cellAvgMeas_splitCyl_measurable n h

end Fam

open Classical in
/-- The kernel `ω ↦ M_u^ω` on the metric event (a fixed measure off it). -/
private noncomputable def cellAvgMeasKer
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (u : ℤ × ℤ) (ω : Config) :
    Measure (ℕ → ℤ × ℤ) :=
  if IsMetricConfig ω then (M ω u : Measure (ℕ → ℤ × ℤ)) else Measure.dirac (fun _ => 0)

private instance cellAvgMeas_prob (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (u : ℤ × ℤ) (ω : Config) : IsProbabilityMeasure (cellAvgMeasKer M u ω) := by
  unfold cellAvgMeasKer
  split_ifs
  · infer_instance
  · infer_instance

private theorem cellAvgMeas_cyl_mass {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {u : ℤ × ℤ} {ω : Config} (hM : IsSplitMeasure ω u (M ω u))
    (n : ℕ) (h : ℕ → ℤ × ℤ) :
    (M ω u : Measure (ℕ → ℤ × ℤ)) (splitCyl n h) =
      if h 0 = u then
        (if ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < ((List.range n).map fun j => h (j + 1)).length),
          g (i + 1) = ((List.range n).map fun j => h (j + 1))[i]}
          then (∏ j ∈ Finset.range ((List.range n).map fun j => h (j + 1)).length, ((childCount ω u (((List.range n).map fun j => h (j + 1)).take j) : ℝ≥0∞))⁻¹) else 0) else 0 := by
  classical
  set P : List (ℤ × ℤ) := (List.range n).map fun j => h (j + 1) with hP
  have key : splitCyl n h = {g : ℕ → ℤ × ℤ | g 0 = h 0 ∧ ∀ i (hi : i < P.length),
      g (i + 1) = P[i]} := by
    ext g
    simp only [splitCyl, mem_ofPred_eq, hP, List.length_map, List.length_range]
    constructor
    · intro H; exact ⟨H 0 (Nat.zero_le _), fun i hi => by simpa using H (i + 1) hi⟩
    · rintro ⟨h0, H⟩ i hi
      rcases i with _ | i
      · exact h0
      · simpa using H i (by omega)
  have hconull := hM.2.1
  rw [key, ← measure_inter_conull hconull]
  by_cases h0 : h 0 = u
  · rw [ite_eq_left h0]
    have hset : {g : ℕ → ℤ × ℤ | g 0 = h 0 ∧ ∀ i (hi : i < P.length), g (i + 1) = P[i]} ∩
        rays ω u = cyl ω u P := by
      ext g
      simp only [mem_inter_iff, mem_ofPred_eq, cyl]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨h3.1.trans h0.symm, h2⟩, h3⟩
    rw [hset]
    by_cases hne : (cyl ω u P).Nonempty
    · rw [ite_eq_left (show ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < P.length),
        g (i + 1) = P[i]} from hne)]
      exact hM.2.2 P hne
    · rw [ite_eq_right (show ω ∉ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < P.length),
        g (i + 1) = P[i]} from hne), not_nonempty_iff_eq_empty.1 hne]
      simp
  · rw [ite_eq_right h0]
    have : {g : ℕ → ℤ × ℤ | g 0 = h 0 ∧ ∀ i (hi : i < P.length), g (i + 1) = P[i]} ∩
        rays ω u = ∅ := by
      ext g
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨a, _⟩, b⟩
      exact h0 (a.symm.trans b.1)
    rw [this]; simp

private theorem cellAvgMeas_kernel_measurable
    {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (u : ℤ × ℤ) : Measurable (cellAvgMeasKer M u) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := ?_) ?_ ?_ ?_
  · exact cellAvgMeasFam (α := ℤ × ℤ)
  · exact cellAvgMeasFam_generate'
  · exact cellAvgMeasFam_isPiSystem'
  · rintro s ⟨n, h, rfl⟩
    have hmeas := measurableSet_isMetricConfig_proof
    have hF : Measurable fun ω : Config =>
        if h 0 = u then
          (if ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < ((List.range n).map fun j => h (j + 1)).length),
            g (i + 1) = ((List.range n).map fun j => h (j + 1))[i]}
            then (∏ j ∈ Finset.range ((List.range n).map fun j => h (j + 1)).length, ((childCount ω u (((List.range n).map fun j => h (j + 1)).take j) : ℝ≥0∞))⁻¹) else 0) else 0 := by
      by_cases h0 : h 0 = u
      · simp only [ite_eq_left h0]
        exact Measurable.ite (measurableSet_setOf_exists_ray_prefix u _)
          (cellAvgMeas_splitMass u _) measurable_const
      · simp [h0]
    have : (fun ω : Config => cellAvgMeasKer M u ω (splitCyl n h)) = fun ω =>
        if ω ∈ {ω : Config | IsMetricConfig ω} then
          (if h 0 = u then
            (if ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < ((List.range n).map fun j => h (j + 1)).length),
              g (i + 1) = ((List.range n).map fun j => h (j + 1))[i]}
              then (∏ j ∈ Finset.range ((List.range n).map fun j => h (j + 1)).length, ((childCount ω u (((List.range n).map fun j => h (j + 1)).take j) : ℝ≥0∞))⁻¹) else 0) else 0)
        else Measure.dirac (fun _ : ℕ => (0 : ℤ × ℤ)) (splitCyl n h) := by
      funext ω
      unfold cellAvgMeasKer
      by_cases hω : IsMetricConfig ω
      · simp only [ite_eq_left hω, mem_ofPred_eq]
        exact cellAvgMeas_cyl_mass (hM ω hω u) n h
      · simp [hω]
    rw [this]
    exact Measurable.ite hmeas hF measurable_const

/-- Joint Borel measurability of the half-open cut mass `M_u^ω[Γ⋆, end(g))`, set to `0` off the metric
event (the analogue of the Borel measurability of the closed cut mass). -/
theorem cellAvg_measurable_cutMassLT_indicator (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (u : ℤ × ℤ) :
    Measurable ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMassLT (M p.1 u) p.1 u (Gm p.1 0) p.2) := by
  classical
  let κ : ProbabilityTheory.Kernel Config (ℕ → ℤ × ℤ) :=
    ⟨cellAvgMeasKer M u, cellAvgMeas_kernel_measurable hM u⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => cellAvgMeas_prob M u ω⟩
  let κ' : ProbabilityTheory.Kernel (Config × (ℕ → ℤ × ℤ)) (ℕ → ℤ × ℤ) :=
    κ.comap Prod.fst measurable_fst
  let t : Set ((Config × (ℕ → ℤ × ℤ)) × (ℕ → ℤ × ℤ)) :=
    {q | q.2 ∈ rays q.1.1 u ∧ EndsLT (Gm q.1.1 0) q.2 q.1.2}
  have ht : MeasurableSet t := by
    have h1 : MeasurableSet {q : (Config × (ℕ → ℤ × ℤ)) × (ℕ → ℤ × ℤ) | q.2 ∈ rays q.1.1 u} :=
      (measurableSet_setOf_mem_rays u).preimage (measurable_fst.fst.prodMk measurable_snd)
    have h2 : MeasurableSet {q : (Config × (ℕ → ℤ × ℤ)) × (ℕ → ℤ × ℤ) |
        EndsLT (Gm q.1.1 0) q.2 q.1.2} :=
      (cellAvg_measurableSet_endsLT hGm).preimage
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact h1.inter h2
  have hmeas : Measurable fun p : Config × (ℕ → ℤ × ℤ) => (κ' p (Prod.mk p ⁻¹' t)).toReal :=
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left ht).ennreal_toReal
  have hset : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} :=
    measurableSet_isMetricConfig_proof.preimage measurable_fst
  have heq : ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMassLT (M p.1 u) p.1 u (Gm p.1 0) p.2) =
      {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => (κ' p (Prod.mk p ⁻¹' t)).toReal := by
    funext p
    by_cases hp : IsMetricConfig p.1
    · have hp' : p ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp']
      unfold cutMassLT
      rw [ProbabilityTheory.Kernel.comap_apply]
      change _ = ((cellAvgMeasKer M u p.1) _).toReal
      unfold cellAvgMeasKer
      rw [ite_eq_left hp]
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (ENNReal.coe_toReal _).symm
    · have hp' : p ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp']
  rw [heq]
  exact hmeas.indicator hset

end AhlbergHoffman.A2.PartD
