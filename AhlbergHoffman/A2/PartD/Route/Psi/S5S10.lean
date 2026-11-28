/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.SplitFamily
public import AhlbergHoffman.A2.PartD.Route.ContinuumRays
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableAux
public import AhlbergHoffman.A2.PartD.Infra.SplitMeasureUniq
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Cov
public import AhlbergHoffman.A2.PartB.IdealAux.BracketLimit
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Cross-root covariance of the cut mass and Borel cut sets
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

open scoped Classical

private theorem s10Meas_adj {ω : Config} {u y : ℤ × ℤ} {Q : List (ℤ × ℤ)}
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

private theorem s10Meas_childCount (u : ℤ × ℤ) (Q : List (ℤ × ℤ)) :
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
        exact ⟨hS y (s10Meas_adj h), h⟩
      · intro h; exact h.2
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  rw [key]
  exact Finset.measurable_sum _ fun y _ =>
    Measurable.ite (measurableSet_setOf_exists_ray_prefix u (Q ++ [y])) measurable_const
      measurable_const

private theorem s10Meas_splitMass (u : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    Measurable fun ω : Config => (∏ j ∈ Finset.range P.length, ((childCount ω u (P.take j) : ℝ≥0∞))⁻¹) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  exact (Measurable.of_discrete (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹)).comp
    (s10Meas_childCount u (P.take j))

section Fam

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem s10Meas_splitCyl_measurable (n : ℕ) (h : ℕ → α) : MeasurableSet (splitCyl n h) := by
  have : splitCyl n h = ⋂ i ∈ Finset.range (n + 1), {g : ℕ → α | g i = h i} := by
    ext g; simp [splitCyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const

private def s10MeasFam : Set (Set (ℕ → α)) := {s | ∃ n h, s = splitCyl n h}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem s10MeasFam_isPiSystem' : IsPiSystem (s10MeasFam (α := α)) := by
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

private theorem s10MeasFam_generate' :
    (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom (s10MeasFam (α := α)) := by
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
    show MeasurableSet[MeasurableSpace.generateFrom s10MeasFam] _
    rw [hS]
    exact MeasurableSet.iUnion fun h' => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, _, rfl⟩
  · exact MeasurableSpace.generateFrom_le fun s ⟨n, h, hs⟩ => hs ▸ s10Meas_splitCyl_measurable n h

end Fam

open Classical in
/-- The kernel `ω ↦ M_u^ω` on the metric event (a fixed measure off it). -/
private noncomputable def s10MeasKer
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (u : ℤ × ℤ) (ω : Config) :
    Measure (ℕ → ℤ × ℤ) :=
  if IsMetricConfig ω then (M ω u : Measure (ℕ → ℤ × ℤ)) else Measure.dirac (fun _ => 0)

private instance s10Meas_prob (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (u : ℤ × ℤ) (ω : Config) : IsProbabilityMeasure (s10MeasKer M u ω) := by
  unfold s10MeasKer
  split_ifs
  · infer_instance
  · infer_instance

private theorem s10Meas_cyl_mass {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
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

private theorem s10Meas_kernel_measurable
    {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (u : ℤ × ℤ) : Measurable (s10MeasKer M u) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := ?_) ?_ ?_ ?_
  · exact s10MeasFam (α := ℤ × ℤ)
  · exact s10MeasFam_generate'
  · exact s10MeasFam_isPiSystem'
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
          (s10Meas_splitMass u _) measurable_const
      · simp [h0]
    have : (fun ω : Config => s10MeasKer M u ω (splitCyl n h)) = fun ω =>
        if ω ∈ {ω : Config | IsMetricConfig ω} then
          (if h 0 = u then
            (if ω ∈ {ω : Config | ∃ g ∈ rays ω u, ∀ i (hi : i < ((List.range n).map fun j => h (j + 1)).length),
              g (i + 1) = ((List.range n).map fun j => h (j + 1))[i]}
              then (∏ j ∈ Finset.range ((List.range n).map fun j => h (j + 1)).length, ((childCount ω u (((List.range n).map fun j => h (j + 1)).take j) : ℝ≥0∞))⁻¹) else 0) else 0)
        else Measure.dirac (fun _ : ℕ => (0 : ℤ × ℤ)) (splitCyl n h) := by
      funext ω
      unfold s10MeasKer
      by_cases hω : IsMetricConfig ω
      · simp only [ite_eq_left hω, mem_ofPred_eq]
        exact s10Meas_cyl_mass (hM ω hω u) n h
      · simp [hω]
    rw [this]
    exact Measurable.ite hmeas hF measurable_const

private theorem s5Cov_cyl_iff (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) (g : ℕ → ℤ × ℤ) :
    g ∈ cyl (latticeShift z ω) u P ↔
      (fun k => g k + z) ∈ cyl ω (u + z) (P.map fun p => p + z) := by
  unfold cyl
  simp only [mem_ofPred_eq, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  exact (add_left_inj z).symm

private theorem s5Cov_childCount (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) :
    childCount (latticeShift z ω) u P = childCount ω (u + z) (P.map fun p => p + z) := by
  unfold childCount
  have : childSet ω (u + z) (P.map fun p => p + z) =
      (fun p => p + z) '' childSet (latticeShift z ω) u P := by
    ext y
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨y - z, ?_, by simp⟩
      refine ⟨fun k => g k - z, ?_⟩
      rw [s5Cov_cyl_iff]
      simpa [List.map_append] using hg
    · rintro ⟨y, ⟨g, hg⟩, rfl⟩
      refine ⟨fun k => g k + z, ?_⟩
      have := (s5Cov_cyl_iff z u ω (P ++ [y]) g).1 hg
      simpa [List.map_append] using this
  rw [this, Set.ncard_image_of_injective _ (add_left_injective z)]

private theorem s5Cov_splitMass (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ))
    (hP : (cyl (latticeShift z ω) u P).Nonempty)
    (hP' : (cyl ω (u + z) (P.map fun p => p + z)).Nonempty) :
    splitMass (latticeShift z ω) u P hP = splitMass ω (u + z) (P.map fun p => p + z) hP' := by
  unfold splitMass
  rw [List.length_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [s5Cov_childCount, List.map_take]

/-- Translation of path space by `-z`. -/
private noncomputable def s5CovShift (z : ℤ × ℤ) : (ℕ → ℤ × ℤ) ≃ᵐ (ℕ → ℤ × ℤ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight (-z)

private theorem s5Cov_shift_apply (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (k : ℕ) :
    s5CovShift z g k = g k - z := by
  rw [sub_eq_add_neg]; rfl

private theorem s5Cov_isSplit (z u : ℤ × ℤ) (ω : Config) {m : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω (u + z) m) : IsSplitMeasure (latticeShift z ω) u (m.map (s5CovShift z)) := by
  obtain ⟨hp, hr, hc⟩ := hm
  have hpre : ∀ S : Set (ℕ → ℤ × ℤ), (m.map (s5CovShift z)) S = m (s5CovShift z ⁻¹' S) :=
    fun S => MeasurableEquiv.map_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (s5CovShift z).measurable.aemeasurable).2 hp
  · rw [hpre]
    refine measure_mono_null (fun h hh => ?_) hr
    intro hmem
    apply hh
    show s5CovShift z h ∈ rays (latticeShift z ω) u
    rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    convert hmem using 2 with k
    simp [s5Cov_shift_apply]
  · intro P hP
    rw [hpre]
    have hset : s5CovShift z ⁻¹' cyl (latticeShift z ω) u P = cyl ω (u + z) (P.map fun p => p + z) := by
      ext h
      rw [mem_preimage, s5Cov_cyl_iff]
      have : (fun k => s5CovShift z h k + z) = h := by
        funext k; simp [s5Cov_shift_apply]
      rw [this]
    rw [hset, s5Cov_splitMass]
    refine hc _ ?_
    obtain ⟨g, hg⟩ := hP
    exact ⟨_, (s5Cov_cyl_iff z u ω P g).1 hg⟩

private theorem s5Cov_endsLT_iff {ω : Config} {z : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift z ω))
    {E0 E g' g : ℕ → ℤ × ℤ} (hE0 : E0 ∈ rays (latticeShift z ω) (E0 0))
    (hg' : g' ∈ rays (latticeShift z ω) (g' 0)) (hg : g ∈ rays (latticeShift z ω) (g 0))
    (hEE : Coalesce (fun k => E0 k + z) E) :
    EndsLT E (fun k => g' k + z) (fun k => g k + z) ↔ EndsLT E0 g' g := by
  have hs := AhlbergHoffman.A2.PartA.coalesce_symmetric hEE
  have h2 : ∀ a : ℕ → ℤ × ℤ, Coalesce (fun k => a k + z) E ↔ Coalesce a E0 := fun a => by
    rw [← AhlbergHoffman.A2.PartB.B10.coalesce_add_iff z (a := a) (b := E0)]
    exact ⟨fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hs,
      fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hEE⟩
  have h3 : EndsCCW E (fun k => g' k + z) (fun k => g k + z) ↔ EndsCCW E0 g' g := by
    rw [← AhlbergHoffman.A2.PartB.B10.endsCCW_shift_iff hθ hE0 hg' hg]
    constructor
    · intro h
      exact (AhlbergHoffman.A2.PartB.Ideal.endsCCW_congr_thd hs h.rotate).rotate.rotate
    · intro h
      exact (AhlbergHoffman.A2.PartB.Ideal.endsCCW_congr_thd hEE h.rotate).rotate.rotate
  unfold EndsLT
  rw [h2, h2, h3]

private theorem s5_cutMassLT_shift {ω : Config} (hω : IsMetricConfig ω) (z u : ℤ × ℤ)
    (m m' : ProbabilityMeasure (ℕ → ℤ × ℤ)) (hm : IsSplitMeasure ω (u + z) m)
    (hm' : IsSplitMeasure (latticeShift z ω) u m') {E0 E : ℕ → ℤ × ℤ}
    (hE0 : E0 ∈ rays (latticeShift z ω) 0) (hEE : Coalesce (fun k => E0 k + z) E)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays (latticeShift z ω) (g 0)) :
    cutMassLT m' (latticeShift z ω) u E0 g = cutMassLT m ω (u + z) E (fun k => g k + z) := by
  have hθ : IsMetricConfig (latticeShift z ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω z
  have hsplit := s5Cov_isSplit z u ω hm
  have huniq : (m' : Measure (ℕ → ℤ × ℤ)) = (m : Measure (ℕ → ℤ × ℤ)).map (s5CovShift z) :=
    isSplitMeasure_unique_proof hm' hsplit
  have hset : s5CovShift z ⁻¹' {g' | g' ∈ rays (latticeShift z ω) u ∧ EndsLT E0 g' g} =
      {g' | g' ∈ rays ω (u + z) ∧ EndsLT E g' (fun k => g k + z)} := by
    ext h
    have hh : (fun k => s5CovShift z h k + z) = h := by
      funext k; simp [s5Cov_shift_apply]
    have hmem : s5CovShift z h ∈ rays (latticeShift z ω) u ↔ h ∈ rays ω (u + z) := by
      rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff, hh]
    simp only [mem_preimage, mem_ofPred_eq, hmem]
    refine and_congr_right fun hhm => ?_
    have hh0 : s5CovShift z h ∈ rays (latticeShift z ω) (s5CovShift z h 0) := by
      have : s5CovShift z h 0 = u := by
        rw [s5Cov_shift_apply]; have := hhm.1; rw [this]; simp
      rw [this]; exact hmem.2 hhm
    have := s5Cov_endsLT_iff hθ (by rw [show E0 0 = 0 from hE0.1]; exact hE0) hh0 hg hEE
    rw [hh] at this
    exact this.symm
  have key : (m' : Measure (ℕ → ℤ × ℤ))
      {g' | g' ∈ rays (latticeShift z ω) u ∧ EndsLT E0 g' g} =
      (m : Measure (ℕ → ℤ × ℤ)) {g' | g' ∈ rays ω (u + z) ∧ EndsLT E g' (fun k => g k + z)} := by
    rw [huniq, MeasurableEquiv.map_apply, hset]
  unfold cutMassLT
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at key
  have := congrArg ENNReal.toReal key
  simpa only [ENNReal.coe_toReal] using this

theorem ae_cutMass_latticeShift_cross (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∀ᵐ ω ∂P, ∀ (z u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays (latticeShift z ω) (g 0) →
      cutMass (M (latticeShift z ω) u) (latticeShift z ω) u (Gm (latticeShift z ω) 0) g =
          cutMass (M ω (u + z)) ω (u + z) (Gm ω 0) (fun k => g k + z) ∧
        cutMassLT (M (latticeShift z ω) u) (latticeShift z ω) u (Gm (latticeShift z ω) 0) g =
          cutMassLT (M ω (u + z)) ω (u + z) (Gm ω 0) (fun k => g k + z) := by
  obtain ⟨⟨_, hray, hcov, hco⟩, _⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcov, hco] with ω hω hr hc hco
  intro z u g hg
  have hθ : IsMetricConfig (latticeShift z ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω z
  have hE0 : Gm (latticeShift z ω) 0 = fun k => Gm ω z k - z := by
    rw [hc 0 z, zero_add]
  have hEz : (fun k => Gm (latticeShift z ω) 0 k + z) = Gm ω z := by
    funext k; rw [hE0]; simp
  have hEE : Coalesce (fun k => Gm (latticeShift z ω) 0 k + z) (Gm ω 0) := by
    rw [hEz]; exact hco z 0
  have hGr : Gm (latticeShift z ω) 0 ∈ rays (latticeShift z ω) 0 := by
    rw [hE0, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hr z
  exact ⟨flowAux_cutMass_shift hω z u _ _ (hM ω hω (u + z)) (hM _ hθ u) hGr hEE hg,
    s5_cutMassLT_shift hω z u _ _ (hM ω hω (u + z)) (hM _ hθ u) hGr hEE hg⟩

theorem measurable_splitMeasure_indicator (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (u : ℤ × ℤ)
    {S : Set (Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ))} (hS : MeasurableSet S) :
    Measurable ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => ((M p.1 u {g' | (p.1, g', p.2) ∈ S} : ℝ≥0) : ℝ)) := by
  classical
  let κ : ProbabilityTheory.Kernel Config (ℕ → ℤ × ℤ) :=
    ⟨s10MeasKer M u, s10Meas_kernel_measurable hM u⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => s10Meas_prob M u ω⟩
  let κ' : ProbabilityTheory.Kernel (Config × (ℕ → ℤ × ℤ)) (ℕ → ℤ × ℤ) :=
    κ.comap Prod.fst measurable_fst
  let t : Set ((Config × (ℕ → ℤ × ℤ)) × (ℕ → ℤ × ℤ)) := {q | (q.1.1, q.2, q.1.2) ∈ S}
  have ht : MeasurableSet t :=
    hS.preimage (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hmeas : Measurable fun p : Config × (ℕ → ℤ × ℤ) => (κ' p (Prod.mk p ⁻¹' t)).toReal :=
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left ht).ennreal_toReal
  have hset : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} :=
    measurableSet_isMetricConfig_proof.preimage measurable_fst
  have heq : ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => ((M p.1 u {g' | (p.1, g', p.2) ∈ S} : ℝ≥0) : ℝ)) =
      {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => (κ' p (Prod.mk p ⁻¹' t)).toReal := by
    funext p
    by_cases hp : IsMetricConfig p.1
    · have hp' : p ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp']
      rw [ProbabilityTheory.Kernel.comap_apply]
      change _ = ((s10MeasKer M u p.1) _).toReal
      unfold s10MeasKer
      rw [ite_eq_left hp]
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (ENNReal.coe_toReal _).symm
    · have hp' : p ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp']
  rw [heq]
  exact hmeas.indicator hset

theorem measurable_cutMassLT_indicator (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (u : ℤ × ℤ) :
    Measurable ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMassLT (M p.1 u) p.1 u (Gm p.1 0) p.2) := by
  have hG : Measurable fun ω => Gm ω 0 := measurable_pi_iff.mpr (hGm 0)
  have hE : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Gm p.1 0 :=
    hG.comp measurable_fst
  have hg : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have hh : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  have hS : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) |
      p.2.1 ∈ rays p.1 u ∧ EndsLT (Gm p.1 0) p.2.1 p.2.2} := by
    have h1 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | p.2.1 ∈ rays p.1 u} :=
      (measurableSet_setOf_mem_rays u).preimage (measurable_fst.prodMk hg)
    have hF : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) =>
        (Gm p.1 0, p.2.1, p.2.2) := hE.prodMk (hg.prodMk hh)
    have hc : ∀ (a b : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) → ℕ → ℤ × ℤ), Measurable a →
        Measurable b → MeasurableSet {p | Coalesce (a p) (b p)} := fun a b ha hb =>
      measurableSet_coalesce.preimage (ha.prodMk hb)
    have h2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) |
        EndsLT (Gm p.1 0) p.2.1 p.2.2} := by
      have c1 := hc _ _ hg hE
      have c2 := hc _ _ hh hE
      have c3 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) |
          EndsCCW (Gm p.1 0) p.2.1 p.2.2} :=
        MeasurableSet.preimage (f := fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) =>
          (Gm p.1 0, p.2.1, p.2.2)) measurableSet_endsCCW hF
      have heq : {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLT (Gm p.1 0) p.2.1 p.2.2} =
          ({p | Coalesce p.2.1 (Gm p.1 0)} ∩ {p | Coalesce p.2.2 (Gm p.1 0)}ᶜ) ∪
            {p | EndsCCW (Gm p.1 0) p.2.1 p.2.2} := by
        ext p
        exact Iff.rfl
      rw [heq]
      exact (c1.inter c2.compl).union c3
    exact h1.inter h2
  have key := measurable_splitMeasure_indicator M hM u hS
  exact key

end AhlbergHoffman.A2.PartD
