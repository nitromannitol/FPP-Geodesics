/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0MeasureCompact
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable

/-!
# The Borel Palm space on a full event

Edge-constrained bin intersections give the
heavy slope graph. On that graph the nonemptiness clause of the heavy event
is automatic, leaving only the measurable cone-height bounds.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F503 (hF303 : Stmt.F303) (hF233 : Stmt.F233)
    (hF301 : Stmt.F301) (hF304 : Stmt.F304) (hF138 : Stmt.F138)
    (hF231 : Stmt.F231) : Stmt.F503 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀
  classical
  obtain ⟨Ω, hΩm, hΩae, hbin⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  obtain ⟨E, hEae, hEm, hE⟩ :=
    (PalmSystemAux.ae_heavy_bin_characterization hF301 hF304 hF138 hF231
      P hP hμ hQ hC hJ.isChartArc).exists_measurable_mem
  let B := {ab : Slope × Slope | IsRationalBin μ Q J ab.1 ab.2}
  have hBc : B.Countable := by
    apply (hQ.2.1.prod hQ.2.1).mono
    intro ab hab
    exact ⟨hab.1, hab.2.2.1⟩
  have hr : Measurable (fun p : Config × Slope => Chart.r p.2) :=
    OneSidedLimitsAux.continuous_r.measurable.comp measurable_snd
  have htest (e : Edge) (he : (0 : Vertex) ∈ (e : Sym2 Vertex)) :
      MeasurableSet (⋂ ab ∈ B, {p : Config × Slope |
        ¬ (Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2) ∨
        p.1 ∈ Ω ∧ ∃ q ∈ Qbi₀ p.1 0 (J.openBin μ ab.1 ab.2), UsesEdge q e}) := by
    apply MeasurableSet.biInter hBc
    intro ab hab
    have hn := (hbin 0 ab.1 ab.2 hab [] ⟨by simp, by simp⟩).2.1 e he
    exact ((measurableSet_lt measurable_const hr).inter
      (measurableSet_lt hr measurable_const)).compl.union (hn.preimage measurable_fst)
  let H : Set (Config × Slope) := ⋃ e : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
    {p | t₀ < (p.1 e.1 : ℝ)} ∩
      ⋂ ab ∈ B, {p : Config × Slope |
        ¬ (Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2) ∨
        p.1 ∈ Ω ∧ ∃ q ∈ Qbi₀ p.1 0 (J.openBin μ ab.1 ab.2), UsesEdge q e.1}
  have hHm : MeasurableSet H := by
    apply MeasurableSet.iUnion
    intro e
    have hw : Measurable (fun p : Config × Slope => (p.1 e.1 : ℝ)) :=
      measurable_coe_nnreal_real.comp ((measurable_pi_apply e.1).comp measurable_fst)
    exact (measurableSet_lt measurable_const hw).inter (htest e.1 e.2)
  have hheight : MeasurableSet {p : Config × Slope |
      ∀ u ∈ boxK 1 0, coneHeight C J p.1 u ≤ ((H₀ : ℝ) : EReal)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_le ((hF233 P hP hμ hQ hC hJ).2 u |>.comp measurable_fst) measurable_const
  refine ⟨Ω ∩ E, hΩm.inter hEm, hΩae.and hEae, ?_⟩
  have hm := ((hΩm.inter hEm).preimage measurable_fst).inter
    ((OneSidedLimitsAux.measurableSet_chart_int μ J).preimage measurable_snd |>.inter
      (hheight.inter hHm))
  convert hm using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hω, hρ, hA, hheavy⟩
    refine ⟨hω, hρ, hA.1, ?_⟩
    obtain ⟨_, e, he, hw, hq⟩ := hheavy
    apply mem_iUnion.mpr
    refine ⟨⟨e, he⟩, hw, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    intro ab hab
    by_cases hh : Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2
    · exact Or.inr ⟨hω.1, (hE p.1 hω.2 0 p.2 hρ e he).mp hq
        ab.1 ⟨hab.1, hab.2.1⟩ ab.2 ⟨hab.2.2.1, hab.2.2.2.1⟩ hh.1 hh.2⟩
    · exact Or.inl hh
  · rintro ⟨hω, hρ, hheight, hH⟩
    obtain ⟨e, hw, hall⟩ := mem_iUnion.mp hH
    have hq := (hE p.1 hω.2 0 p.2 hρ e.1 e.2).mpr (by
      intro a ha b hb h₁ h₂
      have hab : (a, b) ∈ B := ⟨ha.1, ha.2, hb.1, hb.2, h₁.trans h₂⟩
      exact ((mem_iInter.mp (mem_iInter.mp hall (a, b)) hab).resolve_left
        (not_not.mpr ⟨h₁, h₂⟩)).2)
    have hheavy : p.2 ∈ heavyBigeoSlopes μ J t₀ p.1 0 := ⟨hρ, e.1, e.2, hw, hq⟩
    exact ⟨hω, hρ, ⟨hheight, ⟨p.2, hheavy⟩⟩, hheavy⟩

end AhlbergHoffman.A2.PartF
