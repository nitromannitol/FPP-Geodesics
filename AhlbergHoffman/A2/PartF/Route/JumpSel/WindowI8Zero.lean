/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.WindowI8
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.I8ZeroForcing

/-!
# The zero anchored excess window has measure zero

Zero defect forces the canonical rays approaching
from the left in the lowered configuration to use the lowered edge.
Their prefixes converge to the old plus prefix, excluding `E₀`. Apply the resampling count.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace JumpSelAux

theorem F640_of_count (hJ : JumpSelectedCount) (hF636 : Stmt.F636) (hF616 : Stmt.F616) (hF634 : Stmt.F634)
    (hF609 : Stmt.F609) (hF610 : Stmt.F610) (hF635 : Stmt.F635)
    (hF213 : Stmt.F213) (hF218 : Stmt.F218) (hF219 : Stmt.F219) : Stmt.F640 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hchart O hO t δ γ hc A₀ Ms hMs hA₀ w p pp pm hlen hne H hH
  obtain ⟨M, hM, hMP, -, hmwin⟩ := hF636 P hP hμ hQ hC hchart hO hc A₀ Ms hMs w p pp pm hlen hne H hH
  let A : Set Config := M ∩ {ω | ∃ ρ, H ω ρ ∧
    (⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) = 0}
  have hA : MeasurableSet A := hmwin {0} (measurableSet_singleton 0)
  obtain ⟨F, hF, hFP, htail⟩ := hF634 P hP hμ hQ hC hchart hO
  have : Countable Q := hQ.2.1.to_subtype
  have hnet : ∀ᵐ ω ∂P, ∀ q ∈ Q,
      C.G q ω 0 ∈ rays ω 0 ∧ IsBusemann ω (C.G q ω 0) (C.B q ω) := by
    have hh : ∀ q : Q, ∀ᵐ ω ∂P,
        C.G q ω 0 ∈ rays ω 0 ∧ IsBusemann ω (C.G q ω 0) (C.B q ω) := by
      intro q
      filter_upwards [(hC q (hQ.1 q.property)).1.1.2.1,
        (hC q (hQ.1 q.property)).2] with ω hr hB
      exact ⟨hr 0, hB 0⟩
    filter_upwards [ae_all_iff.mpr hh] with ω hω q hq
    exact hω ⟨q, hq⟩
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      (∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y, OneSideSpec C
        (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ) ρ ω x y
        (O.Gm ρ ω x) (O.Gnm ρ ω x) (O.Bm ρ ω x y) (O.Bnm ρ ω x y)) ∧
      (∀ ρ ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x,
        O.Gp ρ ω x = C.G ρ ω x ∧ O.Gm ρ ω x = C.G ρ ω x) ∧
      (∀ ρ ∈ slopeSet P ∩ J.int μ, O.Gp ρ ω 0 ∈ rays ω 0) ∧
      (∀ q ∈ Q, C.G q ω 0 ∈ rays ω 0 ∧ IsBusemann ω (C.G q ω 0) (C.B q ω)) ∧ ω ∈ F := by
    filter_upwards [ae_isMetricConfig P hP, hO, hF218 P hP hμ hQ hC hchart hO,
      hF219 P hP hμ hQ hC hchart hO, hnet, (mem_ae_iff_prob_eq_one hF).2 hFP]
      with ω hm ho hb hcal hn hf
    refine ⟨hm, (fun ρ hρ x y => (ho ρ hρ x y).2),
      (fun ρ hρ x => ⟨(hb ρ hρ x x).1, (hb ρ hρ x x).2.1⟩), ?_, hn, hf⟩
    intro ρ hρ
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1 0
  obtain ⟨E, hE, hEP, hgE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  let N := (max |w.1| |w.2|).toNat + p.length + pp.length
  have hw0 : 0 ≤ max |w.1| |w.2| := (abs_nonneg _).trans (le_max_left _ _)
  have hN : max |w.1| |w.2| + (p.length : ℤ) ≤ (N : ℤ) := by
    dsimp [N]; rw [Int.toNat_of_nonneg hw0]; omega
  have hz := measure_zero_of_anchored_lowering_jump hJ
    hF609 hF610 hF616 hF635 hF219 P hP hμ hQ hC hchart hO hc A₀ Ms hMs hA₀ w p
    A E hA hE hEP
    (fun ω ρ => H ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0),
      (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) = 0)
    (fun ω hω => hω.2) (fun ω ρ hh => by
      obtain ⟨hr, hρ, hp, hne, hl, hj, -⟩ := (hH ω ρ).1 hh.1
      exact ⟨hr, hρ, hp, hne, hl, hj⟩) N hN (by
      intro ω hω ρ hh n hn e s hω' hr' huse hout hs hδ hcap hmem
      obtain ⟨hr, hρ, hp, hnp, hl, hjump, hpp, hpm⟩ := (hH ω ρ).1 hh.1
      have hacc : ρ ∈ accLeft μ (slopeSet P) Q J := by
        by_contra hacc
        have hrQ := ((hF213 P hP hμ hQ hchart.isChartArc).2.1 ⟨hρ, hacc⟩).1
        have hbad : ρ ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ := ⟨Or.inr hrQ, hρ.2⟩
        obtain ⟨hpC, hmC⟩ := (hgE ω hω).2.2.1 ρ hbad 0
        apply hne
        calc pp = PartD.pathPrefix (O.Gp ρ ω 0) pp.length := hpp.symm
             _ = PartD.pathPrefix (O.Gm ρ ω 0) pm.length := by rw [hpC, hmC, hlen]
             _ = pm := hpm
      have hg := (hgE ω hω).2.2.2.1 ρ hρ
      obtain ⟨j, hje⟩ := huse
      have hnpp : max |(0 : Vertex).1| |(0 : Vertex).2| + (pp.length : ℤ) < (n : ℤ) := by
        simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self, zero_add]
        dsimp [N] at hn
        omega
      have hle := AnchoredExcessRedrawAux.prefix_length_le_edge_index hg hje hout hnpp
      have hzero : (passageTime ω 0 (O.Gp ρ ω 0 (j + 1)) : ℝ) -
          O.Bm ρ ω 0 (O.Gp ρ ω 0 (j + 1)) ≤ 0 := by
        apply EReal.coe_le_coe_iff.1
        have hh' : (((passageTime ω 0 (O.Gp ρ ω 0 (j + 1)) : ℝ) -
            O.Bm ρ ω 0 (O.Gp ρ ω 0 (j + 1)) : ℝ) : EReal) ≤
            ⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal) :=
          le_iSup_of_le _ (le_iSup_of_le ⟨j + 1, rfl⟩ le_rfl)
        simpa only [hh.2, EReal.coe_zero] using hh'
      have hprefix := AnchoredExcessRedrawAux.left_prefix_eq_of_zero_defect
        (hgE ω hω).1 (hgE _ hω').1 hs hacc hg
        (fun q hq => ⟨((hgE _ hω').2.2.2.2.1 q hq).1,
          ((hgE ω hω).2.2.2.2.1 q hq).2,
          htail ω (hgE ω hω).2.2.2.2.2 _ (hgE _ hω').2.2.2.2.2 e s rfl hs q hq 0⟩)
        hje hle (hc.2.1.trans hδ) hzero
        (((hgE ω hω).2.1 ρ hρ 0 _).1 hacc).2.1
        (((hgE _ hω').2.1 ρ hρ 0 0).1 hacc).1
      obtain ⟨σ, hσ, -⟩ := hmem.2
      have hσρ : σ = ρ := AnchoredExcessRedrawAux.rhoStar_unique ((hH _ σ).1 hσ).1 hr'
      subst σ
      have hpm' := ((hH _ ρ).1 hσ).2.2.2.2.2.2.2
      apply hne
      calc pp = PartD.pathPrefix (O.Gp ρ ω 0) pp.length := hpp.symm
           _ = PartD.pathPrefix (O.Gm ρ (PartD.lowerEdge ω e s) 0) pp.length := hprefix.symm
           _ = pm := by rw [hlen]; exact hpm')
  have heq : A =ᵐ[P] {ω | ∃ ρ, H ω ρ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω 0),
      (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) = 0} := by
    filter_upwards [(mem_ae_iff_prob_eq_one hM).2 hMP] with ω hω
    exact propext (and_iff_right hω)
  exact (measure_congr heq).symm.trans hz

end JumpSelAux

end AhlbergHoffman.A2.PartF
