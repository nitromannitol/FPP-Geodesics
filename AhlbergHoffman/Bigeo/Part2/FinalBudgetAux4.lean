/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux3
public import AhlbergHoffman.Bigeo.Part2.TripleLawAux
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux

/-!
# Section 16: the law of the base environment under the law of the triples
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem map_baseEnv_of_tripleLaw (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) (b₀ : ℝ≥0)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P b₀ Q) : Q.map baseEnv = P := by
  have hQp : IsProbabilityMeasure Q := hQ.1.isProbabilityMeasure
  have hfac : IsProbabilityMeasure (tripleFactor P b₀) := tv_factor_probability P b₀ Q hQ
  have hνp := isProbabilityMeasure_edgeLaw P
  have hrest : ((volume.restrict (Icc (0 : ℝ) 1)).prod
      (ProbabilityTheory.cond (edgeLaw P) (Ici b₀))) univ = 1 := by
    have h1 : (tripleFactor P b₀) univ = 1 := measure_univ
    unfold tripleFactor at h1
    rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
    simpa using h1
  have hX : ∀ e : Edge, Q.map (fun ω : TripleConfig => (ω e).1) = edgeLaw P := by
    intro e
    have h1 : Q.map (fun ω : TripleConfig => (ω e).1) = (Q.map fun ω : TripleConfig => ω e).map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_pi_apply e)]; rfl
    rw [h1, (hQ.2 e).map_eq]
    unfold tripleFactor
    rw [Measure.map_fst_prod, hrest, one_smul]
  have hind : ProbabilityTheory.iIndepFun (fun (e : Edge) (ω : TripleConfig) => (ω e).1) Q :=
    hQ.1.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hmap : Q.map baseEnv = Measure.infinitePi (fun e : Edge => Q.map (fun ω : TripleConfig => (ω e).1)) :=
    hind.map_fun_eq_infinitePi_map (fun e => measurable_fst.comp (measurable_pi_apply e))
  rw [show (fun e : Edge => Q.map (fun ω : TripleConfig => (ω e).1)) = fun _ => edgeLaw P from
    funext hX] at hmap
  rw [hmap]
  obtain ⟨F, hFp, hiid, -, -⟩ := hP
  have hedge : edgeLaw P = F := (hiid.2 (hEdge 0)).map_eq
  rw [hedge]
  exact (R418.Shield.eq_infinitePi_of_iid hiid).symm

end AhlbergHoffman.Bigeo.Part2
