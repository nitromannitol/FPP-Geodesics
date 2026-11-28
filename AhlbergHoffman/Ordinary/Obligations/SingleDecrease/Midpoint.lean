/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.FiniteSquareAvoidance
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MidpointAuxGeometry

/-!
# Theorem 2.1

Source: Part I, Section 9 (finite-square avoidance; 2.1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Theorem 2.1** (Part I, Section 9). Under A1, for deterministic sequences of sites `u_k, v_k` tending to
infinity, the probability that some geodesic walk from `u_k` to `v_k` visits the origin tends to zero. -/
theorem tendsto_measure_isGeodesic_mem_support (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u v : ℕ → ℤ × ℤ) (hu : Tendsto u atTop cofinite) (hv : Tendsto v atTop cofinite) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0) := by
  classical
  obtain ⟨μ, hμ⟩ := Shape.exists_isShapeNorm P hP
  -- subsequence criterion: every subsequence has a further subsequence along which the probabilities tend to `0`
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  -- eventually the terminals are nonzero, so their directions are unit vectors
  have hvns : Tendsto (fun k => v (ns k)) atTop cofinite := hv.comp hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hvns.eventually (eventually_cofinite_ne (0 : ℤ × ℤ)))
  -- a further subsequence along which the directions converge to a unit vector `w`
  obtain ⟨w, φ, hw1, hφ, hlim⟩ :=
    MidpointAux.exists_subseq_tendsto_unitDir (z := fun k => v (ns (k + N))) fun k => hN (k + N) (Nat.le_add_left N k)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  -- a supporting form `f` at `w`, with `w` in its contact arc
  obtain ⟨f, hfw⟩ := Convex.exists_isSupportAt μ.2 hw0
  have hf : IsSupporting μ f := hfw.isSupporting μ.2 hw0
  have hwC : w ∈ contactArc μ f := Convex.mem_contactArc_of_isSupportAt hw1 hfw
  -- the index map of the subsequence tends to infinity
  have hidx : Tendsto (fun k => ns (φ k + N)) atTop atTop :=
    hns.comp (tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) N) hφ.tendsto_atTop)
  refine ⟨fun k => φ k + N, ?_⟩
  -- the starts tend to infinity and the terminals tend to the contact arc
  have hu' : Tendsto (fun k => u (ns (φ k + N))) atTop cofinite := hu.comp hidx
  have hv' : Tendsto (fun k => v (ns (φ k + N))) atTop (toContact (contactArc μ f)) :=
    MidpointAux.tendsto_toContact_of_tendsto_unitDir hwC (hv.comp hidx) hlim
  -- almost surely the origin is eventually not on any geodesic (finite-square avoidance, `S = {0}`)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ω ∉ MidpointAux.MidEvent (u (ns (φ k + N))) (v (ns (φ k + N))) := by
    filter_upwards [ae_eventually_notMem_support P hP μ hμ f hf] with ω hav
    filter_upwards [(hu'.prodMk hv').eventually (hav {0})] with k hk
    rintro ⟨p, hp, h0⟩
    exact hk p hp 0 (Finset.mem_singleton_self 0) h0
  exact MidpointAux.tendsto_measure_zero_of_ae_eventually_notMem
    (fun k => MidpointAux.measurableSet_midEvent _ _) hae

end AhlbergHoffman.Ordinary
