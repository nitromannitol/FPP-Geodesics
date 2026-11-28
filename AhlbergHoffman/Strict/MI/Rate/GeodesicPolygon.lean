/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.Limits
public import AhlbergHoffman.Strict.MI.Rate.Scales
public import AhlbergHoffman.Strict.MI.Rate.Polygon

/-!
# Polygon inclusion along the selected geodesics

The only stochastic inputs beyond weighted BK are the explicitly displayed directional radial and
length limits, and the single-portion lower tail. No simultaneous assertion over uncountably many
clipping levels is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

theorem clippedWalkCost_top (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    clippedWalkCost ω ⊤ path = (walkCost ω path : ℝ) := by
  simp [clippedWalkCost, walkCost, NNReal.coe_list_sum, List.map_map, Function.comp_def]

theorem selected_walkCost_eq {ω : Config} {u v : ℤ × ℤ} {path : grid.Walk u v}
    (h : IsSelectedGeodesic ω ⊤ path) : walkCost ω path = passageTime ω u v := by
  let : Nonempty (grid.Walk u v) := ⟨path⟩
  apply le_antisymm ?_ (Glue.passageTime_le ω path)
  apply le_ciInf
  intro other
  exact_mod_cast (by simpa only [clippedWalkCost_top] using h.2.1 other :
    (walkCost ω path : ℝ) ≤ (walkCost ω other : ℝ))

theorem norm_pos_of_lattice_ne_zero (μ : PlaneNorm) {z : ℤ × ℤ} (hz : z ≠ 0) :
    0 < μ.1 (toPlane z) := by
  apply lt_of_le_of_ne (apply_nonneg μ.1 _)
  intro heq
  exact Shape.toPlane_ne_zero hz (μ.property _ heq.symm)

/-- The source's convex-polygon inclusion, for one direction and one good scale. -/
theorem selected_geodesic_polygon {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (μ : PlaneNorm) (g : (ℤ × ℤ) → ℝ) {p m ε C c : ℝ}
    (hp₂ : p ≤ 2) (hm : 0 ≤ m) (hε : 0 < ε) (hC : 0 < C)
    (hlower : ∀ y, μ.1 (toPlane y) ≤ g y) (hupper : ∀ y, g y ≤ m * latticeL1 y)
    (γ : (z : ℤ × ℤ) → Config → grid.Walk 0 z)
    (hγ : ∀ z, ∀ᵐ ω ∂P, IsSelectedGeodesic ω ⊤ (γ z ω))
    (z : ℤ × ℤ) (hz : z ≠ 0)
    (hradial : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (passageTime ω 0 (N • z) : ℝ) / N)
      atTop (𝓝 (μ.1 (toPlane z))))
    (hlen : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ((γ (N • z) ω).length : ℝ) ≤ (2 * μ.1 (toPlane z) / ε) * N)
    {r : ℕ} (hr : 0 < r)
    (hsingle : ∀ y ∈ displacementSphere r,
      P {ω | (passageTime ω 0 y : ℝ) < g y - C * (2 * (r : ℝ)) ^ chi1 p} ≤
        ENNReal.ofReal (Real.exp (-((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)))))
    (ha : 0 ≤ (c / 2) * (r : ℝ) ^ (1 / 4 : ℝ))
    (hbase : 2 * (displacementSphere r).card *
      Real.exp (-((c / 2) * (r : ℝ) ^ (1 / 4 : ℝ)) * (r : ℝ) ^ (-(1 / 8 : ℝ))) < 1) :
    (μ.1 (toPlane z) + ((2 * m / ε) * (C * 2 ^ chi1 p + 2 * m)) *
      latticeL1 z * (r : ℝ) ^ (-gamma0 p))⁻¹ • toPlane z ∈ polygon (displacementSphere r) g := by
  let S := displacementSphere r
  let t := C * (2 * (r : ℝ)) ^ chi1 p
  let δ := (r : ℝ) ^ (-(1 / 8 : ℝ))
  let K := C * 2 ^ chi1 p + 2 * m
  let L := 2 * m / ε
  let E := (L * K) * latticeL1 z * (r : ℝ) ^ (-gamma0 p)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL hK) (latticeL1_nonneg z))
      (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hB : 0 ≤ 2 * m * r := by positivity
  have hallγ : ∀ᵐ ω ∂P, ∀ N : ℕ, IsSelectedGeodesic ω ⊤ (γ (N • z) ω) :=
    ae_all_iff.2 (fun N => hγ (N • z))
  have hbad := ae_eventually_not_badSkeletonEvent hP S g t ha hsingle hbase
  obtain ⟨ω, hradial, hlen, hγ, hbad⟩ := (hradial.and (hlen.and (hallγ.and hbad))).exists
  have hex (N : ℕ) := exists_walkPieces hr (γ (N • z) ω)
  choose w q tail heq hq hres using hex
  have hqS (N : ℕ) (i : Fin (q N).portions.length) : (q N).displacementFn i ∈ S :=
    (mem_displacementSphere_iff hr _).2 (hq N _ (List.get_mem _ _))
  have hqpath N : (q N).flatten.IsPath := by
    apply SimpleGraph.Walk.IsPath.of_append_left (q := tail N)
    rw [heq N]
    exact (hγ N).1
  have hcounts := tendsto_portion_count hz w q hq hres
  have hcost : ∀ᶠ N : ℕ in atTop,
      (∑ i, g ((q N).displacementFn i)) ≤
        (N : ℝ) * ((passageTime ω 0 (N • z) : ℝ) / N + E) := by
    filter_upwards [hlen, hcounts.eventually hbad, eventually_ge_atTop 1] with N hlenN hbadN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hmean := (q N).sum_mean_le ω (hqpath N) S g ht hB (hqS N)
      (fun y hy => by
        calc g y ≤ m * latticeL1 y := hupper y
          _ ≤ m * (2 * r) := mul_le_mul_of_nonneg_left
            (latticeL1_mem_displacementSphere hr hy).2 hm
          _ = 2 * m * r := by ring) hbadN
    have hparts : (r : ℝ) * (q N).portions.length ≤ ((γ (N • z) ω).length : ℝ) := by
      have hle := (q N).full_length_le (hq N)
      have hl : (q N).flatten.length ≤ (γ (N • z) ω).length := by
        rw [← heq N, SimpleGraph.Walk.length_append]
        exact Nat.le_add_right _ _
      exact_mod_cast hle.trans hl
    have hnorm : μ.1 (toPlane z) ≤ m * latticeL1 z := (hlower z).trans (hupper z)
    have hlen' : ((γ (N • z) ω).length : ℝ) ≤ L * latticeL1 z * N := by
      have h := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2)) hε.le)
        (Nat.cast_nonneg N)
      calc ((γ (N • z) ω).length : ℝ) ≤ (2 * (m * latticeL1 z) / ε) * N := hlenN.trans h
        _ = L * latticeL1 z * N := by dsimp [L]; ring
    have herror : t + (2 * m * r) * δ ≤ (r : ℝ) * K * (r : ℝ) ^ (-gamma0 p) :=
      skeleton_error_le (C := C) hp₂ hm hr1
    have hmul := mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg (q N).portions.length)
    have hlenmul := mul_le_mul_of_nonneg_right (hparts.trans hlen')
      (show 0 ≤ K * (r : ℝ) ^ (-gamma0 p) by positivity)
    have hcostflat : (walkCost ω (q N).flatten : ℝ) ≤ (passageTime ω 0 (N • z) : ℝ) := by
      rw [← selected_walkCost_eq (hγ N), ← heq N, Glue.walkCost_append, NNReal.coe_add]
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    have hbudget : (∑ i, g ((q N).displacementFn i)) ≤
        (passageTime ω 0 (N • z) : ℝ) + (N : ℝ) * E := by
      have herr : (q N).portions.length * (t + (2 * m * r) * δ) ≤ (N : ℝ) * E := by
        calc (q N).portions.length * (t + (2 * m * r) * δ)
            ≤ (q N).portions.length * ((r : ℝ) * K * (r : ℝ) ^ (-gamma0 p)) := hmul
          _ = ((r : ℝ) * (q N).portions.length) * (K * (r : ℝ) ^ (-gamma0 p)) := by ring
          _ ≤ (L * latticeL1 z * N) * (K * (r : ℝ) ^ (-gamma0 p)) := hlenmul
          _ = (N : ℝ) * E := by dsimp [E]; ring
      exact hmean.trans (add_le_add hcostflat herr)
    convert hbudget using 1
    field_simp [hN0.ne']
  apply polygon_inclusion_of_normalized_budget S g
    (fun y hy => (norm_pos_of_lattice_ne_zero μ (by
      intro heq
      have hh := (mem_displacementSphere_iff hr y).1 hy
      simp [heq, latticeLinf] at hh
      omega)).trans_le (hlower y))
    (fun N => (q N).portions.length) (fun N => (q N).displacementFn) hqS
    (add_pos_of_pos_of_nonneg (norm_pos_of_lattice_ne_zero μ hz) hE)
    (fun N => (passageTime ω 0 (N • z) : ℝ) / N + E)
    (hradial.add_const E) (tendsto_scaled_displacements w q hres) hcost

end AhlbergHoffman.Strict.Rate
