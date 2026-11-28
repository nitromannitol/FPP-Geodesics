/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.MidpointSequence

/-!
# Equation `eq:near-midpoint` at `M = 0`
Part III, (4.3) and Section 4.4 (eq:near-midpoint at M = 0; AH 2.1).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Equation `eq:near-midpoint` at `M = 0`** (Part III, (4.3) and Section 4.4). The probability that the
geodesic between two vertices both at sup-distance at least `R` from the origin visits the origin tends to zero
uniformly as `R → ∞`. -/
theorem midpoint_sup_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hcon
  have hfreq := Filter.not_eventually.mp hcon
  rw [Filter.frequently_atTop] at hfreq
  choose R hRn hRlt using hfreq
  have hRlt' : ∀ n : ℕ, ε < ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R n : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support} :=
    fun n => not_le.mp (hRlt n)
  have hex : ∀ n : ℕ, ∃ u v : ℤ × ℤ, (R n : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|) ∧
      ε < P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support} := by
    intro n
    have h := hRlt' n
    rw [lt_iSup_iff] at h
    obtain ⟨u, h⟩ := h
    rw [lt_iSup_iff] at h
    obtain ⟨v, h⟩ := h
    rw [lt_iSup_iff] at h
    obtain ⟨hm, h⟩ := h
    exact ⟨u, v, hm, h⟩
  choose u v hmin hlt using hex
  have hbound : ∀ n : ℕ, (n : ℤ) ≤ min (max |(u n).1| |(u n).2|) (max |(v n).1| |(v n).2|) :=
    fun n => le_trans (by exact_mod_cast hRn n) (hmin n)
  have hu : Tendsto (fun k => max |(u k).1| |(u k).2|) atTop atTop :=
    tendsto_atTop_mono (fun n => (hbound n).trans (min_le_left _ _)) tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun k => max |(v k).1| |(v k).2|) atTop atTop :=
    tendsto_atTop_mono (fun n => (hbound n).trans (min_le_right _ _)) tendsto_natCast_atTop_atTop
  have hseq := tendsto_measure_geodesic_visits_origin P hP u v hu hv
  have hev := (ENNReal.tendsto_nhds_zero.mp hseq) ε hε
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (hlt k) (not_lt.mpr hk)

end AhlbergHoffman.A2.Prescribed
