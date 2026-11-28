/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.Expectation.GeomMinorArcs
public import AhlbergHoffman.A2.PartC.BracketAux.Geometry

/-! # The six-ray order and the five forward-wedge arcs -/

@[expose] public section

open Filter Set MeasureTheory
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

theorem expectationSix_cyc_order {α : Type*} [LinearOrder α] {Lm Gm Km Kp Gp Lp Gn Gnr E : α}
    (b1 : Cyc Gm Gp Gn) (b2 : Cyc Gp Gn Gnr) (b3 : Cyc Gn Gnr Gm)
    (i1 : Cyc Gm Km Kp) (i2 : Cyc Gm Kp Gp)
    (hLp : Cyc Gp Lp Gn ∨ Lp = Gn) (hLm : Cyc Gnr Lm Gm ∨ Lm = Gnr)
    (hE : Cyc Gn E Gnr) :
    Cyc Gm E Lm ∧ Cyc Km E Lm ∧ Cyc Kp E Lm ∧ Cyc Gp E Lm ∧ Cyc Lp E Lm ∧
    Cyc Km E Gm ∧ Cyc Kp E Gm ∧ Cyc Gp E Gm ∧ Cyc Lp E Gm ∧
    Cyc Kp E Km ∧ Cyc Gp E Km ∧ Cyc Lp E Km ∧
    Cyc Gp E Kp ∧ Cyc Lp E Kp ∧ Cyc Lp E Gp := by
  unfold Cyc at *
  rcases hLp with hLp | hLp <;> rcases hLm with hLm | hLm <;> subst_vars <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem expectation_six_ray_order {ω : Config} (hω : IsMetricConfig ω)
    {Lm Gm Km Kp Gp Lp Gn Gnr E : ℕ → ℤ × ℤ}
    (hLm : Lm ∈ rays ω 0) (hGm : Gm ∈ rays ω 0) (hKm : Km ∈ rays ω 0) (hKp : Kp ∈ rays ω 0)
    (hGp : Gp ∈ rays ω 0) (hLp : Lp ∈ rays ω 0) (hGn : Gn ∈ rays ω 0) (hGnr : Gnr ∈ rays ω 0)
    (hE : E ∈ rays ω 0)
    (hbase1 : EndsCCW Gm Gp Gn) (hbase2 : EndsCCW Gp Gn Gnr) (hbase3 : EndsCCW Gn Gnr Gm)
    (hin1 : EndsCCW Gm Km Kp) (hin2 : EndsCCW Gm Kp Gp)
    (hLpo : EndsCCW Gp Lp Gn ∨ Lp = Gn) (hLmo : EndsCCW Gnr Lm Gm ∨ Lm = Gnr)
    (hEo : EndsCCW Gn E Gnr) :
    ∀ i j : Fin 6, i < j →
      EndsCCW (![Lm, Gm, Km, Kp, Gp, Lp] j) E (![Lm, Gm, Km, Kp, Gp, Lp] i) := by
  have T := fun {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0)
    (hc : c ∈ rays ω 0) (h : EndsCCW a b c) => treeSBtw_of_endsCCW hω ha hb hc h
  have key := expectationSix_cyc_order (Lm := rayCode Lm) (Gm := rayCode Gm) (Km := rayCode Km)
    (Kp := rayCode Kp) (Gp := rayCode Gp) (Lp := rayCode Lp) (Gn := rayCode Gn)
    (Gnr := rayCode Gnr) (E := rayCode E)
    (T hGm hGp hGn hbase1) (T hGp hGn hGnr hbase2) (T hGn hGnr hGm hbase3)
    (T hGm hKm hKp hin1) (T hGm hKp hGp hin2)
    (hLpo.imp (T hGp hLp hGn) (congrArg rayCode))
    (hLmo.imp (T hGnr hLm hGm) (congrArg rayCode)) (T hGn hE hGnr hEo)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := key
  have F := fun {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0)
    (hc : c ∈ rays ω 0) (h : TreeSBtw a b c) => Barrier.endsCCW_of_treeSBtw_at_root hω ha hb hc h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals apply F (by assumption) hE (by assumption)
  exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]

theorem expectation_five_wedge_arcs (P : Measure Config) {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x)
    {w : Plane} {rm rp : Plane →L[ℝ] ℝ} (hrm : IsSupporting μ rm) (hrp : IsSupporting μ rp)
    (hwm : w ∈ contactArc μ rm) (hwp : w ∈ contactArc μ rp)
    (Lm Gm Km Kp Gp Lp : Config → ℕ → ℤ × ℤ)
    (hGm : ∀ᵐ ω ∂P, dir (Gm ω) ⊆ contactArc μ rm)
    (hGp : ∀ᵐ ω ∂P, dir (Gp ω) ⊆ contactArc μ rp)
    (hKm : ∀ᵐ ω ∂P, dir (Km ω) = {w}) (hKp : ∀ᵐ ω ∂P, dir (Kp ω) = {w})
    (hL : ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
      IsConnected A ∧ w ∈ A ∧
      (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
      ∀ᵐ ω ∂P, dir (Lm ω) ⊆ A ∧ dir (Gm ω) ⊆ A)
    (hR : ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
      IsConnected A ∧ w ∈ A ∧
      (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
      ∀ᵐ ω ∂P, dir (Gp ω) ⊆ A ∧ dir (Lp ω) ⊆ A) :
    ∀ α : Fin 5, ∃ A : Set Plane, w ∈ A ∧ A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
      IsConnected A ∧ ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
        ∀ᵐ ω ∂P, dir (![Lm, Gm, Km, Kp, Gp] α ω) ⊆ A ∧ dir (![Gm, Km, Kp, Gp, Lp] α ω) ⊆ A := by
  obtain ⟨Am, hAm1, hAm2, hAm3, hAm4, hAmc, hAmξ⟩ := expectationGeom_arc_of_contactArc hrot hrm hwm
  obtain ⟨Ap, hAp1, hAp2, hAp3, hAp4, hApc, hApξ⟩ := expectationGeom_arc_of_contactArc hrot hrp hwp
  have hbr : ∀ (ξ : ℤ × ℤ) (A : Set Plane), (∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) →
      ∀ z ∈ A, 0 < bracketPairing ξ z := fun ξ A h z hz => by
    simpa [bracketPairing] using h z hz
  intro α
  fin_cases α
  · obtain ⟨A, h1, h2, h3, h4, ⟨ξ, hξ, hξA⟩, h5⟩ := hL
    refine ⟨A, h4, h1, h2, h3, ξ, hξ, hbr ξ A hξA, ?_⟩
    filter_upwards [h5, hKm] with ω h h' using by simpa using h
  · obtain ⟨A, h1, h2, h3, h4, ⟨ξ, hξ, hξA⟩, h5⟩ := hL
    refine ⟨Am, hAm4, hAm1, hAm2, hAm3, hAmξ.choose, hAmξ.choose_spec.1,
      hbr _ _ hAmξ.choose_spec.2, ?_⟩
    filter_upwards [hGm, hKm] with ω h h' using by
      simpa [h'] using ⟨h.trans hAmc, by simpa [h'] using hAm4⟩
  · refine ⟨Am, hAm4, hAm1, hAm2, hAm3, hAmξ.choose, hAmξ.choose_spec.1,
      hbr _ _ hAmξ.choose_spec.2, ?_⟩
    filter_upwards [hKm, hKp] with ω h h' using by
      show dir (Km ω) ⊆ Am ∧ dir (Kp ω) ⊆ Am
      rw [h, h']; simpa using hAm4
  · refine ⟨Ap, hAp4, hAp1, hAp2, hAp3, hApξ.choose, hApξ.choose_spec.1,
      hbr _ _ hApξ.choose_spec.2, ?_⟩
    filter_upwards [hKp, hGp] with ω h h' using by
      simpa [h] using ⟨hAp4, h'.trans hApc⟩
  · obtain ⟨A, h1, h2, h3, h4, ⟨ξ, hξ, hξA⟩, h5⟩ := hR
    refine ⟨A, h4, h1, h2, h3, ξ, hξ, hbr ξ A hξA, ?_⟩
    filter_upwards [h5] with ω h using by simpa using h
