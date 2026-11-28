/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Selector
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.InteriorCylinder
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.OrderAux
public import AhlbergHoffman.A2.PartC.RootedGapAux.Order

/-!
# A measurable all-root family inside a nonempty gap

Choose the first cylinder avoiding both boundary prefixes whose measurable member lies strictly
between the boundaries. Its entire cylinder lies in that interval (by the statement on cylinders inside a strict
interval of ends), so the all-root fusion selector lies there as well. All choices are made from a countable
enumeration.
-/

@[expose] public section

open MeasureTheory Filter Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

open PartB.Transfer

private theorem fusionRoute_prefix_ne_of_not_agree {ω : Config} {v : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {g E : ℕ → ℤ × ℤ} (h0 : g 0 = E 0) (hg : g ∈ cyl ω v Q)
    (hnot : ¬ AgreeUpTo g E Q.length) : Q ≠ pathPrefix E Q.length := by
  intro hQ
  apply hnot
  intro i hi
  cases i with
  | zero => exact h0
  | succ i =>
    have hpre := hg.2 i (by omega)
    have heq := congrArg (fun l : List (ℤ × ℤ) => l[i]?) hQ
    have hiQ : i < Q.length := by omega
    have hiE : i < (pathPrefix E Q.length).length := by
      simpa only [pathPrefix, List.length_map, List.length_range] using hiQ
    rw [List.getElem?_eq_getElem hiQ, List.getElem?_eq_getElem hiE, Option.some.injEq] at heq
    exact hpre.trans (by simpa only [pathPrefix, List.getElem_map, List.getElem_range] using heq)

/-- A nonempty strict gap contains a measurably selected all-root coalescent family. -/
theorem exists_allRootFamily_in_gap_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ H : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => H ω x k) ∧
      ∀ᵐ ω ∂P, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
        IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0) := by
  classical
  obtain ⟨Hsel, hHm, hHs⟩ := exists_fusion_selector_all P hP
  choose σ hσm hσs using fun Q : List (ℤ × ℤ) => exists_borel_lexLeast_fusionClass_proof 0 Q []
  have hσ (Q : List (ℤ × ℤ)) : Measurable (σ Q) := Measurable.of_eval (hσm Q)
  have hσmem (ω : Config) (Q : List (ℤ × ℤ)) (hne : (cyl ω 0 Q).Nonempty) : σ Q ω ∈ cyl ω 0 Q := by
    obtain ⟨g, hg⟩ := hne
    have hc : (fusionClass ω 0 Q []).Nonempty := ⟨g, hg, fun c hc => (List.not_mem_nil hc).elim⟩
    exact (hσs Q ω hc).1.1
  have hGa0 : Measurable fun ω => Ga ω 0 := (measurable_pi_apply 0).comp hGa.1.1
  have hGb0 : Measurable fun ω => Gb ω 0 := (measurable_pi_apply 0).comp hGb.1.1
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List (ℤ × ℤ))
  let Good : Config → ℕ → Prop := fun ω n =>
    ¬ AgreeUpTo (σ (enum n) ω) (Ga ω 0) (enum n).length ∧
    ¬ AgreeUpTo (σ (enum n) ω) (Gb ω 0) (enum n).length ∧
    (cyl ω 0 (enum n)).Nonempty ∧ EndsCCW (Ga ω 0) (σ (enum n) ω) (Gb ω 0)
  have hGood (n : ℕ) : MeasurableSet {ω | Good ω n} := by
    have hne : MeasurableSet {ω : Config | (cyl ω 0 (enum n)).Nonempty} := by
      simpa only [fusionClass, List.not_mem_nil, false_implies, implies_true, and_true, Set.ofPred_mem_eq] using
        measurableSet_fusionClass_nonempty_proof 0 (enum n) []
    exact (measurableSet_agreeUpTo (hσ (enum n)) hGa0 _).compl.inter
      ((measurableSet_agreeUpTo (hσ (enum n)) hGb0 _).compl.inter
        (hne.inter (PartB.Transfer.measurableSet_endsCCW hGa0 (hσ (enum n)) hGb0)))
  let N : Config → ℕ := PartC.RootedGapAux.firstNat Good
  have hNm : Measurable N := PartC.RootedGapAux.measurable_firstNat Good hGood
  let H : Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun ω => Hsel 0 (enum (N ω)) ω
  refine ⟨H, fun x k => ?_, ?_⟩
  · have hm : Measurable fun p : Config × ℕ => Hsel 0 (enum p.2) p.1 x k :=
      measurable_from_prod_countable_left fun n => hHm 0 (enum n) x k
    exact hm.comp (measurable_id.prodMk hNm)
  · filter_upwards [hHs, ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1] with ω hsel hω hLar hUar
    intro hinside
    have hL := hLar 0
    have hU := hUar 0
    obtain ⟨g, hg, hLgU⟩ := hinside
    obtain ⟨k, hkL, hkU⟩ := exists_pathPrefix_ne_of_endsCCW
      (hL.1.trans hg.1.symm) (hU.1.trans hg.1.symm) hLgU
    let Q := pathPrefix g k
    have hQlen : Q.length = k := by simp only [Q, pathPrefix, List.length_map, List.length_range]
    have hgQ : g ∈ cyl ω 0 Q := by
      refine ⟨hg, fun i hi => ?_⟩
      simp only [Q, pathPrefix, List.getElem_map, List.getElem_range]
    have hQL : Q ≠ pathPrefix (Ga ω 0) Q.length := by rwa [hQlen]
    have hQU : Q ≠ pathPrefix (Gb ω 0) Q.length := by rwa [hQlen]
    have hσQ := hσmem ω Q ⟨g, hgQ⟩
    have hQinside := forall_endsCCW_of_mem_cyl hω hL hU hLgU hgQ hQL hQU
    have hex : ∃ n, Good ω n := by
      obtain ⟨n, hn⟩ := henum Q
      refine ⟨n, ?_⟩
      change ¬ AgreeUpTo (σ (enum n) ω) (Ga ω 0) (enum n).length ∧
        ¬ AgreeUpTo (σ (enum n) ω) (Gb ω 0) (enum n).length ∧
        (cyl ω 0 (enum n)).Nonempty ∧ EndsCCW (Ga ω 0) (σ (enum n) ω) (Gb ω 0)
      rw [hn]
      exact ⟨cutCylinder_not_agreeUpTo hQL hσQ, cutCylinder_not_agreeUpTo hQU hσQ,
        ⟨g, hgQ⟩, hQinside _ hσQ⟩
    obtain ⟨hnL, hnU, hnne, hninside⟩ := PartC.RootedGapAux.firstNat_spec Good ω hex
    have hσN := hσmem ω (enum (N ω)) hnne
    have hnQL := fusionRoute_prefix_ne_of_not_agree (hσN.1.1.trans hL.1.symm) hσN hnL
    have hnQU := fusionRoute_prefix_ne_of_not_agree (hσN.1.1.trans hU.1.symm) hσN hnU
    obtain ⟨hfamily, hmem⟩ := hsel 0 (enum (N ω)) hnne
    exact ⟨hfamily, forall_endsCCW_of_mem_cyl hω hL hU hninside hσN hnQL hnQU _ hmem⟩

end AhlbergHoffman.A2.PartD
