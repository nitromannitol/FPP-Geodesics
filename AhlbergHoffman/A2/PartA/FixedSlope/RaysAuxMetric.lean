/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxMetric

/-! # Restricted geodesics and their limiting potentials -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixedRestrictedTime_le_of_isGeodesic {ω : Config} {H : Set Z2} {x y : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : IsGeodesic ω q)
    (hH : ∀ z ∈ q.support, z ∈ H) : fixedMinimizes ω H q := by
  refine ⟨hH, le_antisymm ?_ (fixedRestrictedTime_le_walkCost q hH)⟩
  unfold fixedRestrictedTime
  apply le_iInf
  intro r
  exact ENNReal.coe_le_coe.mpr (hq ▸ Glue.passageTime_le ω r.1)

theorem fixedRestrictedRay_of_isRay {ω : Config} {H : Set Z2} {g : ℕ → H}
    (hg : IsRay ω (fixedUnderlying g)) : fixedRestrictedRay ω H g := by
  obtain ⟨hadj, hgeo⟩ := hg
  refine ⟨hadj, fun i l => (fixedRestrictedTime_le_of_isGeodesic (hgeo i l) ?_).2⟩
  intro z hz
  rw [Glue.support_raySegment, List.mem_map] at hz
  obtain ⟨k, _, rfl⟩ := hz
  exact (g (i + k)).property

theorem fixedMinimizes_take {ω : Config} {H : Set Z2} {x y : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q) (k : ℕ) :
    fixedMinimizes ω H (y := ⟨q.getVert k, hq.1 _ (q.getVert_mem_support k)⟩)
      (q.take k) := by
  have hH : ∀ z ∈ (q.take k).support, z ∈ H := by
    intro z hz
    rw [SimpleGraph.Walk.support_take] at hz
    exact hq.1 z (List.mem_of_mem_take hz)
  refine ⟨hH, le_antisymm ?_ (fixedRestrictedTime_le_walkCost _ hH)⟩
  let w : H := ⟨q.getVert k, hq.1 _ (q.getVert_mem_support k)⟩
  have he := fixedMinimizes_add_of_mem_support hq (w := w) (q.getVert_mem_support k)
  have hd := fixedRestrictedTime_le_walkCost (ω := ω) (H := H) (x := w) (y := y)
    (q.drop k) (fun z hz => hq.1 z (by
      rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
      exact List.mem_of_mem_drop hz))
  have hcost := R418.Trap.walkCost_take_add_drop ω q k
  have hle : (walkCost ω (q.take k) : ℝ≥0∞) + (walkCost ω (q.drop k) : ℝ≥0∞) ≤
      fixedRestrictedTime ω H x w + (walkCost ω (q.drop k) : ℝ≥0∞) := by
    calc
      _ = (walkCost ω q : ℝ≥0∞) := by rw [← ENNReal.coe_add, hcost]
      _ = fixedRestrictedTime ω H x y := hq.2
      _ = fixedRestrictedTime ω H x w + fixedRestrictedTime ω H w y := he.symm
      _ ≤ _ := add_le_add le_rfl hd
  exact (ENNReal.add_le_add_iff_right (by simp)).mp hle

theorem fixedMinimizes_drop {ω : Config} {H : Set Z2} {x y : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q) (k : ℕ) :
    fixedMinimizes ω H (x := ⟨q.getVert k, hq.1 _ (q.getVert_mem_support k)⟩)
      (q.drop k) := by
  have hH : ∀ z ∈ (q.drop k).support, z ∈ H := by
    intro z hz
    rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
    exact hq.1 z (List.mem_of_mem_drop hz)
  refine ⟨hH, le_antisymm ?_ (fixedRestrictedTime_le_walkCost _ hH)⟩
  let w : H := ⟨q.getVert k, hq.1 _ (q.getVert_mem_support k)⟩
  have he := fixedMinimizes_add_of_mem_support hq (w := w) (q.getVert_mem_support k)
  have ht := fixedRestrictedTime_le_walkCost (ω := ω) (H := H) (x := x) (y := w)
    (q.take k) (fixedMinimizes_take hq k).1
  have hcost := R418.Trap.walkCost_take_add_drop ω q k
  have hle : (walkCost ω (q.take k) : ℝ≥0∞) + (walkCost ω (q.drop k) : ℝ≥0∞) ≤
      (walkCost ω (q.take k) : ℝ≥0∞) + fixedRestrictedTime ω H w y := by
    calc
      _ = (walkCost ω q : ℝ≥0∞) := by rw [← ENNReal.coe_add, hcost]
      _ = fixedRestrictedTime ω H x y := hq.2
      _ = fixedRestrictedTime ω H x w + fixedRestrictedTime ω H w y := he.symm
      _ ≤ _ := add_le_add ht le_rfl
  exact (ENNReal.add_le_add_iff_left (by simp)).mp hle

theorem fixedRestrictedTime_ray_add {ω : Config} {H : Set Z2} {g : ℕ → H}
    (hg : fixedRestrictedRay ω H g) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    fixedRestrictedTime ω H (g i) (g k) =
      fixedRestrictedTime ω H (g i) (g j) + fixedRestrictedTime ω H (g j) (g k) := by
  obtain ⟨hadj, hmin⟩ := hg
  have hq : fixedMinimizes ω H (x := g i) (y := g (i + (k - i)))
      (raySegment (fixedUnderlying g) hadj i (k - i)) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Glue.support_raySegment, List.mem_map] at hz
      obtain ⟨l, _, rfl⟩ := hz
      exact (g (i + l)).property
    · exact hmin i (k - i)
  have he : fixedRestrictedTime ω H (g i) (g (i + (k - i))) =
      fixedRestrictedTime ω H (g i) (g j) +
        fixedRestrictedTime ω H (g j) (g (i + (k - i))) := by
    apply (fixedMinimizes_add_of_mem_support hq (w := g j) ?_).symm
    rw [Glue.support_raySegment, List.mem_map]
    refine ⟨j - i, List.mem_range.mpr (by omega), ?_⟩
    simp only [fixedUnderlying, Nat.add_sub_of_le hij]
  simpa only [Nat.add_sub_of_le (hij.trans hjk)] using he

/-- The normalized restricted distance potential along a path. -/
noncomputable def fixedRayPotential {H : Set Z2} (ω : Config) (g : ℕ → H) (x : H) : ℝ :=
  ⨅ k, (fixedRestrictedTime ω H x (g k)).toReal -
    (fixedRestrictedTime ω H (g 0) (g k)).toReal

theorem fixedRayPotential_tendsto {ω : Config} {H : Set Z2}
    (hfin : ∀ x y : H, fixedRestrictedTime ω H x y ≠ ⊤)
    {g : ℕ → H} (hg : fixedRestrictedRay ω H g) (x : H) :
    Tendsto (fun k => (fixedRestrictedTime ω H x (g k)).toReal -
      (fixedRestrictedTime ω H (g 0) (g k)).toReal) atTop
      (𝓝 (fixedRayPotential ω g x)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro k
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x (g k),
      hfin (g k) (g (k + 1))⟩) (fixedRestrictedTime_triangle (ω := ω) x (g k) (g (k + 1)))
    have hadd := congrArg ENNReal.toReal
      (fixedRestrictedTime_ray_add hg (Nat.zero_le k) (Nat.le_succ k))
    rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at htri hadd
    linarith only [htri, hadd]
  · refine ⟨-(fixedRestrictedTime ω H (g 0) x).toReal, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin (g 0) x, hfin x (g k)⟩)
      (fixedRestrictedTime_triangle (ω := ω) (g 0) x (g k))
    rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at htri
    linarith only [htri]

theorem fixedRestrictedLimits_potential {ω : Config} {H : Set Z2}
    (hfin : ∀ x y : H, fixedRestrictedTime ω H x y ≠ ⊤)
    {g : ℕ → H} (hg : fixedRestrictedRay ω H g) :
    fixedRestrictedLimits ω H g (fun x y => fixedRayPotential ω g x - fixedRayPotential ω g y) := by
  intro x y
  exact ((fixedRayPotential_tendsto hfin hg x).sub
    (fixedRayPotential_tendsto hfin hg y)).congr (fun k => by ring)

theorem measurable_fixedRayPotential {H : Set Z2}
    (hT : ∀ x y : H, Measurable (fun ω => fixedRestrictedTime ω H x y))
    {g : Config → ℕ → H} (hg : Measurable g) (x : H) :
    Measurable (fun ω => fixedRayPotential ω (g ω) x) := by
  apply Measurable.iInf
  intro k
  have hD : Measurable (fun q : Config × (H × H) =>
      (fixedRestrictedTime q.1 H q.2.1 q.2.2).toReal) := by
    apply measurable_from_prod_countable_left
    intro y
    exact (hT y.1 y.2).ennreal_toReal
  exact (hD.comp (measurable_id.prodMk (measurable_const.prodMk
    (measurable_pi_iff.mp hg k)))).sub
      (hD.comp (measurable_id.prodMk
        ((measurable_pi_iff.mp hg 0).prodMk (measurable_pi_iff.mp hg k))))

theorem fixedMinimizes_copy {ω : Config} {H : Set Z2} {x y x' y' : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q)
    (hx : (x : Z2) = x') (hy : (y : Z2) = y') :
    fixedMinimizes ω H (q.copy hx hy) := by
  refine ⟨by simpa only [SimpleGraph.Walk.support_copy] using hq.1, ?_⟩
  rw [Glue.walkCost_copy, hq.2, Subtype.ext hx, Subtype.ext hy]

theorem fixedMinimizes_takeUntil {ω : Config} {H : Set Z2} {x y z : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q)
    (hz : (z : Z2) ∈ q.support) : fixedMinimizes ω H (q.takeUntil z hz) := by
  rw [SimpleGraph.Walk.takeUntil_eq_take]
  exact fixedMinimizes_copy (fixedMinimizes_take hq _) rfl _

theorem fixedMinimizes_dropUntil {ω : Config} {H : Set Z2} {x y z : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q)
    (hz : (z : Z2) ∈ q.support) : fixedMinimizes ω H (q.dropUntil z hz) := by
  rw [SimpleGraph.Walk.dropUntil_eq_drop]
  exact fixedMinimizes_copy (fixedMinimizes_drop hq _) _ rfl

/-- Uniqueness propagates membership from an optimal suffix back to the whole walk. -/
theorem fixedMinimizes_propagate_mem {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {x y v : fixedHalfPlane n a} {w : Z2}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω (fixedHalfPlane n a) q)
    (hv : (v : Z2) ∈ q.support) {r : grid.Walk (v : Z2) (y : Z2)}
    (hr : fixedMinimizes ω (fixedHalfPlane n a) r) (hw : w ∈ r.support) :
    w ∈ q.support := by
  have he := ((fixed_restricted_metric hω hties n hn a).2.1 v y).unique
    (fixedMinimizes_dropUntil hq hv) hr
  rw [← he] at hw
  exact SimpleGraph.Walk.support_dropUntil_subset_support q hv hw

theorem fixedMinimizes_mem_of_ray {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {g : ℕ → fixedHalfPlane n a} (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    {q : grid.Walk (g i : Z2) (g k : Z2)}
    (hq : fixedMinimizes ω (fixedHalfPlane n a) q) : (g j : Z2) ∈ q.support := by
  obtain ⟨hadj, hmin⟩ := hg
  let r := (raySegment (fixedUnderlying g) hadj i (k - i)).copy rfl
    (congrArg (fun l => (g l : Z2)) (Nat.add_sub_of_le (hij.trans hjk)))
  have hr : fixedMinimizes ω (fixedHalfPlane n a) r := by
    apply fixedMinimizes_copy (x := g i) (y := g (i + (k - i)))
    refine ⟨?_, hmin i (k - i)⟩
    intro z hz
    rw [Glue.support_raySegment, List.mem_map] at hz
    obtain ⟨l, _, rfl⟩ := hz
    exact (g (i + l)).property
  have he := ((fixed_restricted_metric hω hties n hn a).2.1 (g i) (g k)).unique hq hr
  rw [he]
  simp only [r, SimpleGraph.Walk.support_copy, Glue.support_raySegment, List.mem_map]
  exact ⟨j - i, List.mem_range.mpr (by omega), by simp [fixedUnderlying, Nat.add_sub_of_le hij]⟩

/-- A limit with arbitrarily long minimizing prefixes is a restricted ray. -/
theorem fixedRestrictedRay_of_approx {ω : Config} {H : Set Z2} {g : ℕ → H}
    (happrox : ∀ K, ∃ (y : H) (q : grid.Walk (g 0 : Z2) (y : Z2)),
      fixedMinimizes ω H q ∧ K ≤ q.length ∧ ∀ k ≤ K, q.getVert k = (g k : Z2)) :
    fixedRestrictedRay ω H g := by
  have hadj : ∀ k, grid.Adj (g k : Z2) (g (k + 1) : Z2) := by
    intro k
    obtain ⟨y, q, _, hlen, hagree⟩ := happrox (k + 1)
    rw [← hagree k (by omega), ← hagree (k + 1) le_rfl]
    exact q.adj_getVert_succ (by omega)
  refine ⟨hadj, ?_⟩
  intro i l
  obtain ⟨y, q, hq, hlen, hagree⟩ := happrox (i + l)
  let r : grid.Walk (g i : Z2) (g (i + l) : Z2) :=
    ((q.drop i).take l).copy (hagree i (by omega))
    (by rw [SimpleGraph.Walk.drop_getVert]; exact hagree (i + l) le_rfl)
  have hr : fixedMinimizes ω H (x := g i) (y := g (i + l)) r := by
    exact fixedMinimizes_copy (fixedMinimizes_take (fixedMinimizes_drop hq i) l) _ _
  have he : r = raySegment (fixedUnderlying g) hadj i l := by
    apply SimpleGraph.Walk.ext_getVert_le_length
    · simp only [r, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length, Glue.length_raySegment]
      omega
    · intro k hk
      have hkl : k ≤ l := by
        simpa only [r, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
          SimpleGraph.Walk.drop_length, min_eq_left (by omega : l ≤ q.length - i)] using hk
      have hseg : (raySegment (fixedUnderlying g) hadj i l).getVert k = (g (i + k) : Z2) := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by
          rw [Glue.length_raySegment]; exact hkl)]
        simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range,
          fixedUnderlying]
      rw [hseg]
      dsimp only [r]
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert, min_eq_right hkl]
      exact hagree (i + k) (by omega)
  exact he ▸ hr.2

end AhlbergHoffman.A2.PartA
