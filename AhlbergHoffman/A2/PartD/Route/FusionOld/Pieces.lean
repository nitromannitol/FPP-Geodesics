/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartA.Obligations.FixedSlope
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R413.Chunk.Corner

/-!
# Fusion pieces: lowered rays and the connector of small continuing excess

Proofs of the identification of lowered rays with the canonical family and of the connector of small
continuing excess.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The identification of lowered rays with the canonical family. -/
theorem ae_lowered_ray_eq_canonical_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G a) :
    ∀ᵐ ω' ∂P, ∀ (ω : Config) (e : Edge) (s : ℝ≥0), ω' = lowerEdge ω e s → s ≤ ω e →
      ∀ g ∈ rays ω 0, g ∈ rays ω' 0 → BusemannLinearTo ω g a → g = G ω' 0 := by
  filter_upwards [AhlbergHoffman.A2.PartA.ae_fixed_slope_unique P hP hG] with ω' h ω e s hω' hs g _ hg' hlin
  subst hω'
  exact (h 0).2 g hg' (busemannLinearTo_lowerEdge_proof hs hg' hlin)

/-- The connector of small continuing excess. -/
theorem exists_connector_small_excess_proof {ω : Config} {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (hh : h ∈ rays ω v) (x : ℤ × ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (π : grid.Walk x (h q)) (m₀ : ℕ), ∀ m ≥ m₀,
      (walkCost ω π : ℝ) + passageTime ω (h q) (h m) < passageTime ω x (h m) + ε := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hh.2
  have hlim := hB x (h 0)
  have hc : Tendsto (fun k => (passageTime ω x (h k) : ℝ) - passageTime ω (h 0) (h k)) atTop
      (𝓝 (B x (h 0))) := hlim
  have hev := (Metric.tendsto_nhds.mp hc) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hq := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hq
  have : Nonempty (grid.Walk x (h N)) := R413.grid_connected.preconnected x (h N)
  have hlt : (passageTime ω x (h N) : ℝ) < passageTime ω x (h N) + ε / 3 := by linarith
  have hlt' : passageTime ω x (h N) < passageTime ω x (h N) + (ε / 3).toNNReal := by
    have : (0 : ℝ≥0) < (ε / 3).toNNReal := by
      rw [Real.toNNReal_pos]; positivity
    exact lt_add_of_pos_right _ this
  obtain ⟨π, hπ⟩ := exists_lt_of_ciInf_lt (f := fun p : grid.Walk x (h N) => walkCost ω p) hlt'
  refine ⟨N, π, N, fun m hm => ?_⟩
  have hπ' : (walkCost ω π : ℝ) < passageTime ω x (h N) + ε / 3 := by
    have := (NNReal.coe_lt_coe).2 hπ
    simpa [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ ε / 3)] using this
  have hcm := hN m hm
  rw [Real.dist_eq, abs_lt] at hcm
  have h1 := R418.passageTime_ray_add hh (i := 0) (j := N) (k := m) (Nat.zero_le N) hm
  linarith [hcm.1, hcm.2, hq.1, hq.2]

end AhlbergHoffman.A2.PartD
