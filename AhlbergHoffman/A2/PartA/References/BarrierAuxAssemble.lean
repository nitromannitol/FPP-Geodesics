/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxSelect

/-! # Assembly of the measurable finite barrier from its cheap cut levels -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_exists_finite_event_of_ae_levels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Config) (Q : Measure Ω)
    {d : Ω → Z2 → Z2} (hd : ∀ z, Measurable fun w => d w z)
    {π : Ω → Config} (hπ : Measurable π) (n : Z2) (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2)
    (hline : ∀ t, Planar.IsLine Planar.squareLattice (c t))
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (hcoord : ∀ t j, transverseCoord n (c t j) = transverseCoord n (c t 0) + j)
    (a b : ℤ) (u : Z2)
    (hrootA : normalCoord n (c 0 a) = cutThickness n)
    (hrootB : normalCoord n u = cutThickness n)
    (hrootC : normalCoord n (c 0 b) = cutThickness n)
    (hab : transverseCoord n (c 0 a) < transverseCoord n u)
    (hbc : transverseCoord n u < transverseCoord n (c 0 b))
    (hgeo : ∀ᵐ w ∂Q, ∀ z, arrowPath (d w) z ∈ rays (π w) z)
    (ht : ∀ᵐ w ∂Q, ∀ z, Tendsto (fun l => normalCoord n (arrowPath (d w) z l)) atTop atTop)
    (hpos : 0 < Q (barrierTripleEvent d n (c 0 a) u (c 0 b)))
    (lam : ℕ → ℝ) (hlam : ∀ t, 0 < lam t)
    (htail : ∀ t e, 0 < P {ω | lam t < (ω e : ℝ)})
    (hlevels : ∀ᵐ w ∂Q, w ∈ barrierTripleEvent d n (c 0 a) u (c 0 b) →
      ∃ (t m : ℕ) (j k : ℤ), cutThickness n < m ∧
        c m j = barrierHit n (arrowPath (d w) (c 0 a)) m ∧
        c m k = barrierHit n (arrowPath (d w) (c 0 b)) m ∧
        barrierCheap c (π w) m a b j k (lam t)) :
    ∃ (N : ℤ) (K : Finset Z2) (o v x : Z2) (F : Finset Edge) (lam : ℝ) (E : Set Ω),
      MeasurableSet E ∧ 0 < Q E ∧ 0 < lam ∧
      (∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)}) ∧ normalCoord n x ≤ N ∧
      ∀ w ∈ E,
        (∀ z ∈ ({o, v, x} : Set Z2), avoidsEdges (arrowPath (d w)) F z) ∧
        ∀ (ω' : Config) (d' : Z2 → Z2), IsMetricConfig ω' →
          (∀ z, arrowPath d' z ∈ rays ω' z) →
          (∀ e, π w e ≤ ω' e) → (∀ e, e ∉ F → ω' e = π w e) →
          (∀ e ∈ F, lam ≤ (ω' e : ℝ)) →
          (∀ z ∈ ({o, v, x} : Set Z2), arrowPath d' z = arrowPath (d w) z) →
          ∀ l : ℕ, ∀ z ∈ ancestors (arrowPath d') (arrowPath d' x l),
            normalCoord n z ≤ N → z ∈ K := by
  classical
  obtain ⟨Good, hGoodAE, hGoodMeas, hGood⟩ := (hgeo.and (ht.and hlevels)).exists_measurable_mem
  have hposGood : 0 < Q (Good ∩ barrierTripleEvent d n (c 0 a) u (c 0 b)) := by
    rw [Measure.measure_inter_eq_of_ae hGoodAE]
    exact hpos
  obtain ⟨m, ia, ic, j, k, lv, x, R, F, t, hEmeas, hEpos⟩ :=
    barrier_exists_selected_record Q hd hπ n hn c a b u hrootA hrootB hrootC Good hGoodMeas
      (fun w hw => (hGood w hw).1) (fun w hw => (hGood w hw).2.1) hposGood lam
      (fun w hw => (hGood w hw).2.2)
  let E := Good ∩ (barrierTripleEvent d n (c 0 a) u (c 0 b) ∩
    {w | cutThickness n < m ∧ w ∈ barrierFiniteEvent d π n c a b u m ia ic j k lv x R F (lam t)})
  change MeasurableSet E at hEmeas
  change 0 < Q E at hEpos
  obtain ⟨w₀, hw₀⟩ := nonempty_of_measure_ne_zero hEpos.ne'
  have hm : cutThickness n < m := hw₀.2.2.1
  have hx : normalCoord n x = m + 1 := hw₀.2.2.2.1
  let K : Finset Z2 := (barrier_finite_slab hn (cutThickness n) (m + 1)
    (R + (m + 1 - cutThickness n))).toFinset
  have hK (z : Z2) : z ∈ K ↔ cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m + 1 ∧
      |transverseCoord n z| ≤ R + (m + 1 - cutThickness n) := Set.Finite.mem_toFinset _
  refine ⟨m + 1, K, c 0 a, c 0 b, x, F, lam t, E, hEmeas, hEpos, hlam t,
    fun e _ => htail t e, hx.le, ?_⟩
  intro w hw
  have hp := barrier_finiteEvent_protection d π n hn c hline hrange hcoord a b u
    hrootA hrootB hrootC hab hbc m hm ia ic j k lv x R F (lam t) (hlam t) K hK w
    (hGood w hw.1).1 (hGood w hw.1).2.1 hw.2.1 hw.2.2.2
  refine ⟨hp.1, ?_⟩
  intro ω' d' _hmetric hgeo' _hmono heq hraise hpres
  exact hp.2 ω' d' hgeo' heq hraise hpres

end AhlbergHoffman.A2.PartA
