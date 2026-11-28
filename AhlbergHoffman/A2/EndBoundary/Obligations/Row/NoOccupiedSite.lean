/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.ArmEnds
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.DirectionField
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAuxMain

/-!
# No site is occupied
Part IV, Section 6 (sec:row: eq:excess, eq:transverse-escape, eq:reciprocal and the Fatou argument).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **No site is occupied** (Part IV, Section 6). Given a selection of lines, the
conclusion of `ae_not_three_in_group` and opposite smooth singleton directions for every selected line, the
probability that a fixed site `o` is visited by a bigeodesic is zero. -/
theorem measure_isOccupied_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq)
    (hthree : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (hopp : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → ∃ (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ),
      contactArc μ r₁ = {v} ∧ contactArc μ r₂ = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => q ω o k) r₁ ∧ BusemannLinearTo ω (fun k : ℕ => q ω o (-(k : ℤ))) r₂)
    (o : ℤ × ℤ) :
    P {ω | IsOccupied ω o} = 0 := by
  obtain ⟨d, hdm, hdc, hd⟩ := exists_measurable_directionField P hP μ hμ q hqm hqc hql hopp
  obtain ⟨H, Bf, -, hBm, hAE, hcov⟩ := exists_measurable_armEnds P hP q hqm hqc hql
  have hBb : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (s : ℤ), IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω) := by
    filter_upwards [hAE] with ω h z s hz hs
    exact (h z s hz hs).2.2.1
  have hBc : ∀ᵐ ω ∂P, ∀ (w z : ℤ × ℤ) (s : ℤ), IsOccupied ω (z + w) → (s = 1 ∨ s = -1) →
      ∀ x y, Bf z s (latticeShift w ω) x y = Bf (z + w) s ω (x + w) (y + w) := by
    filter_upwards [hcov] with ω h w z s hz hs
    exact (h w z s hz hs).2
  have hall : ∀ (n : ℤ × ℤ) (a b : ℚ), ∀ᵐ ω ∂P, n ≠ 0 → (a : ℝ) < b →
      ¬ (IsOccupied ω o ∧ d ω o ∈ noOccSite_U n a b) := by
    intro n a b
    by_cases hn : n = 0
    · exact ae_of_all _ fun ω h => absurd hn h
    by_cases hab : (a : ℝ) < b
    · filter_upwards [noOccSite_ae_not_occupied_cell P hP μ hμ q hql hthree d hdm hdc hd Bf hBm
        hBb hBc o n hn a b hab] with ω h _ _ using h
    · exact ae_of_all _ fun ω _ h => absurd h hab
  have hall' : ∀ᵐ ω ∂P, ∀ (n : ℤ × ℤ) (a b : ℚ), n ≠ 0 → (a : ℝ) < b →
      ¬ (IsOccupied ω o ∧ d ω o ∈ noOccSite_U n a b) := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    exact hall n a b
  have hfin : ∀ᵐ ω ∂P, ¬ IsOccupied ω o := by
    filter_upwards [hall', hd] with ω h1 h2 hocc
    obtain ⟨r₁, r₂, hdir, -⟩ := h2 o hocc
    have hmem : d ω o ∈ dir (fun k : ℕ => q ω o k) := by
      rw [hdir]
      exact Set.mem_singleton _
    obtain ⟨n, a, b, hn, hab, hU⟩ := noOccSite_exists_mem_U hmem.1
    exact h1 n a b hn hab ⟨hocc, hU⟩
  exact measure_eq_zero_iff_ae_notMem.2 hfin

end AhlbergHoffman.A2.EndBoundary
