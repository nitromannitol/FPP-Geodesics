/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Infra.RayGlue

/-!
# Directional cone estimates for rooted wedges
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

private theorem finite_toPlane_ball_preimage (n : ℕ) :
    {z : ℤ × ℤ | ‖toPlane z‖ ≤ (n : ℝ)}.Finite := by
  apply (Set.finite_Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).subset
  intro z hz
  have h0 : ‖(toPlane z).ofLp 0‖ ≤ (n : ℝ) := (PiLp.norm_apply_le (toPlane z) 0).trans hz
  have h1 : ‖(toPlane z).ofLp 1‖ ≤ (n : ℝ) := (PiLp.norm_apply_le (toPlane z) 1).trans hz
  have hz0 : -(n : ℤ) ≤ z.1 ∧ z.1 ≤ n := by
    have habs : |(z.1 : ℝ)| ≤ (n : ℝ) := by simpa [toPlane, Real.norm_eq_abs] using h0
    exact_mod_cast (abs_le.mp habs)
  have hz1 : -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n := by
    have habs : |(z.2 : ℝ)| ≤ (n : ℝ) := by simpa [toPlane, Real.norm_eq_abs] using h1
    exact_mod_cast (abs_le.mp habs)
  simp only [Set.mem_Icc, Prod.le_def]
  exact ⟨⟨hz0.1, hz1.1⟩, hz0.2, hz1.2⟩

/-- A simple lattice ray eventually has arbitrarily large Euclidean norm. -/
theorem ray_norm_tendsto_atTop {g : ℕ → ℤ × ℤ}
    (hg : AhlbergHoffman.Planar.IsRay AhlbergHoffman.Planar.squareLattice g) :
    Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro r
  obtain ⟨n, hrn⟩ := exists_nat_gt r
  have hfinite := finite_toPlane_ball_preimage n
  have htail : ∀ᶠ k in atTop, g k ∉ {z | ‖toPlane z‖ ≤ (n : ℝ)} :=
    hg.tendsto_cofinite.eventually hfinite.compl_mem_cofinite
  filter_upwards [htail] with k hk
  have hn : (n : ℝ) < ‖toPlane (g k)‖ := lt_of_not_ge (fun h => hk h)
  exact (le_of_lt hrn).trans (le_of_lt hn)

def unitClusterSet (f : ℕ → Plane) : Set Plane :=
  {u | MapClusterPt u atTop f ∧ u ∈ Metric.sphere (0 : Plane) 1}

private theorem unitDir_norm_of_ne_zero {z : ℤ × ℤ} (hz : toPlane z ≠ 0) :
    ‖AhlbergHoffman.unitDir z‖ = 1 := by
  have hpos : 0 < ‖toPlane z‖ := norm_pos_iff.mpr hz
  simp only [AhlbergHoffman.unitDir, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private theorem normalized_sub_le {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ / ‖w‖ := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hab : |‖v‖ - ‖w‖| ≤ ‖v - w‖ := by
    rw [abs_le]
    constructor
    · have h := norm_sub_norm_le w v
      simpa [norm_sub_rev, add_comm] using h
    · exact norm_sub_norm_le v w
  have hscalar : |‖v‖⁻¹ - ‖w‖⁻¹| * ‖v‖ = |‖v‖ - ‖w‖| / ‖w‖ := by
    have heq : ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hvn hwn), abs_sub_comm]
    field_simp
  have hdecomp : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w =
      (‖v‖⁻¹ - ‖w‖⁻¹) • v + ‖w‖⁻¹ • (v - w) := by
    module
  calc
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ =
        ‖(‖v‖⁻¹ - ‖w‖⁻¹) • v + ‖w‖⁻¹ • (v - w)‖ := by rw [hdecomp]
    _ ≤ ‖(‖v‖⁻¹ - ‖w‖⁻¹) • v‖ + ‖‖w‖⁻¹ • (v - w)‖ := norm_add_le _ _
    _ = |‖v‖⁻¹ - ‖w‖⁻¹| * ‖v‖ + ‖w‖⁻¹ * ‖v - w‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwn)]
    _ = |‖v‖ - ‖w‖| / ‖w‖ + ‖v - w‖ / ‖w‖ := by
      rw [hscalar]
      field_simp
    _ ≤ 2 * ‖v - w‖ / ‖w‖ := by
      have := div_le_div_of_nonneg_right hab (le_of_lt hwn)
      calc
        |‖v‖ - ‖w‖| / ‖w‖ + ‖v - w‖ / ‖w‖ ≤
            ‖v - w‖ / ‖w‖ + ‖v - w‖ / ‖w‖ := add_le_add this le_rfl
        _ = 2 * ‖v - w‖ / ‖w‖ := by ring

private theorem grid_adj_cases {a b : ℤ × ℤ} (h : grid.Adj a b) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
      (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · left; simp
    · right; simp
  · rcases h with rfl | rfl
    · left; simp
    · right; simp

private theorem norm_toPlane_sub_of_adj {a b : ℤ × ℤ} (h : grid.Adj a b) :
    ‖toPlane b - toPlane a‖ = 1 := by
  rcases grid_adj_cases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · have hv : toPlane b - toPlane a = !₂[(1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(-1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(0 : ℝ), 1] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  · have hv : toPlane b - toPlane a = !₂[(0 : ℝ), -1] := by
      ext i
      fin_cases i <;> simp [toPlane, h1, h2]
    rw [hv]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num

private theorem dist_le_one_of_mem_adj_segment {a b : ℤ × ℤ} (h : grid.Adj a b)
    {p : Plane} (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) :
    dist p (toPlane a) ≤ 1 := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [dist_eq_norm]
  calc
    ‖toPlane a + t • (toPlane b - toPlane a) - toPlane a‖ =
        ‖t • (toPlane b - toPlane a)‖ := by congr 1; abel
    _ = |t| := by rw [norm_smul, norm_toPlane_sub_of_adj h, mul_one, Real.norm_eq_abs]
    _ ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2

private noncomputable def relativeDir (x p : Plane) : Plane := ‖p - x‖⁻¹ • (p - x)

private theorem relativeDir_norm {x p : Plane} (hp : p - x ≠ 0) :
    ‖relativeDir x p‖ = 1 := by
  have hpos : 0 < ‖p - x‖ := norm_pos_iff.mpr hp
  simp only [relativeDir, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private theorem toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Directions viewed from a fixed lattice root still escape to infinity along a ray. -/
private theorem ray_root_norm_tendsto_atTop {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (hg : g ∈ rays ω x) :
    Tendsto (fun k => ‖toPlane (g k - x)‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro r
  obtain ⟨n, hrn⟩ := exists_nat_gt (r + ‖toPlane x‖)
  have hnorm := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hg.2)
  filter_upwards [hnorm.eventually_ge_atTop n] with k hk
  have hdiff : ‖toPlane (g k)‖ - ‖toPlane x‖ ≤ ‖toPlane (g k - x)‖ := by
    have h := norm_sub_norm_le (toPlane (g k)) (toPlane x)
    rw [← toPlane_sub] at h
    exact h
  nlinarith

private def coneMap (x : Plane) (q : Plane × ℝ) : Plane := x + q.2 • q.1

private def coneRegion (x : Plane) (ρ : ℝ) (N : Set Plane) : Set Plane :=
  coneMap x '' ((Metric.sphere (0 : Plane) 1 \ N) ×ˢ Set.Ici ρ)

private theorem isConnected_coneRegion {ρ : ℝ} {N : Set Plane}
    (hNc : IsConnected (Metric.sphere (0 : Plane) 1 \ N)) (x : Plane) :
    IsConnected (coneRegion x ρ N) := by
  have hr : IsConnected (Set.Ici ρ : Set ℝ) := isConnected_Ici
  exact (hNc.prod hr).image (coneMap x) (by
    change ContinuousOn (fun q : Plane × ℝ => x + q.2 • q.1) _
    fun_prop)

private theorem coneRegion_subset_radial {x : Plane} {ρ : ℝ} {N : Set Plane}
    (hρ : 0 < ρ) :
    coneRegion x ρ N ⊆ {p | ρ ≤ ‖p - x‖ ∧ relativeDir x p ∈ Metric.sphere (0 : Plane) 1 \ N} := by
  rintro p ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
  rcases hu with ⟨huS, huN⟩
  have hrpos : 0 < r := lt_of_lt_of_le hρ hr
  have hunorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huS
  have hnorm : ‖r • u‖ = r := by
    calc
      ‖r • u‖ = |r| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = r := by rw [abs_of_pos hrpos, hunorm]; ring
  have hdir : relativeDir x (x + r • u) = u := by
    rw [relativeDir, show x + r • u - x = r • u by abel, hnorm]
    simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hrpos)]
  constructor
  · change ρ ≤ ‖x + r • u - x‖
    rw [show x + r • u - x = r • u by abel, hnorm]
    exact hr
  · change relativeDir x (x + r • u) ∈ _
    rw [hdir]
    exact ⟨huS, huN⟩

private theorem mem_coneRegion_of_radial {x p : Plane} {ρ : ℝ} {N : Set Plane}
    (hρ : 0 < ρ) (hp : ρ ≤ ‖p - x‖)
    (hdir : relativeDir x p ∈ Metric.sphere (0 : Plane) 1 \ N) :
    p ∈ coneRegion x ρ N := by
  let r : ℝ := ‖p - x‖
  have hrpos : 0 < r := lt_of_lt_of_le hρ (by simpa [r])
  have hform : x + r • relativeDir x p = p := by
    dsimp [relativeDir, r]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrpos)]
    simp
  refine ⟨(relativeDir x p, r), ⟨hdir, ?_⟩, ?_⟩
  simpa [r] using hp
  change x + r • relativeDir x p = p
  exact hform

private theorem exists_exterior_ray_point_in_coneRegion {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm)
    {N : Set Plane} (hEN : ∃ e ∈ dir E, e ∉ closure N)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k, toPlane (E k) ∈ coneRegion (toPlane x) ρ N ∧
      toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
  obtain ⟨e, hedir, heoutside⟩ := hEN
  have hopen : IsOpen ((closure N)ᶜ) := isClosed_closure.isOpen_compl
  have heopen : e ∈ (closure N)ᶜ := heoutside
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds heopen)
  have hhalf : 0 < ε / 2 := by positivity
  have hfreq : ∃ᶠ k in atTop,
      AhlbergHoffman.unitDir (E k) ∈ Metric.ball e (ε / 2) := by
    apply hedir.2.frequently
    exact Metric.ball_mem_nhds e hhalf
  have hroot := ray_root_norm_tendsto_atTop hω hE
  have horigin := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hE.2)
  have hextail : ∀ᶠ k in atTop,
      toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
    exact (eventually_wedgeExterior_eq hω hRm hRp hE hext).mono
      (fun k hk => hk.2.1)
  let D : ℝ := ‖toPlane x‖
  let T : ℝ := max ρ (4 * D / ε + 1)
  have hratio : 4 * D / ε < T := by
    dsimp [T]
    have : 4 * D / ε < 4 * D / ε + 1 := by linarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hTpos : 0 < T := lt_of_lt_of_le hρ (le_max_left _ _)
  have hgood : ∀ᶠ k in atTop,
      1 ≤ ‖toPlane (E k)‖ ∧ T ≤ ‖toPlane (E k - x)‖ ∧
        toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
    filter_upwards [horigin.eventually_ge_atTop 1, hroot.eventually_ge_atTop T,
      hextail] with k hk0 hk1 hk2
    exact ⟨hk0, hk1, hk2⟩
  obtain ⟨k, hk⟩ := hfreq.and_eventually hgood |>.exists
  rcases hk with ⟨hballk, hnonzero, hrootk, hexterior⟩
  have hballrad : relativeDir (toPlane x) (toPlane (E k)) ∈ Metric.ball e ε := by
    have hv : toPlane (E k) ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
    have hw : toPlane (E k - x) ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hTpos hrootk))
    have hdiff : toPlane (E k) - toPlane (E k - x) = toPlane x := by
      rw [toPlane_sub]
      abel
    have hclose : dist (relativeDir (toPlane x) (toPlane (E k)))
        (AhlbergHoffman.unitDir (E k)) < ε / 2 := by
      have hbase : 2 * D / ‖toPlane (E k - x)‖ < ε / 2 := by
        apply (div_lt_iff₀ (lt_of_lt_of_le hTpos hrootk)).2
        have hmul' : 4 * D < ‖toPlane (E k - x)‖ * ε :=
          (div_lt_iff₀ hε).mp (lt_of_lt_of_le hratio hrootk)
        have hmul : 4 * D < ε * ‖toPlane (E k - x)‖ := by nlinarith
        nlinarith
      have hnormclose := normalized_sub_le hv hw
      rw [dist_eq_norm, norm_sub_rev, AhlbergHoffman.unitDir, relativeDir, ← toPlane_sub]
      calc
        ‖‖toPlane (E k)‖⁻¹ • toPlane (E k) -
            ‖toPlane (E k - x)‖⁻¹ • toPlane (E k - x)‖ ≤
            2 * ‖toPlane (E k) - toPlane (E k - x)‖ /
              ‖toPlane (E k - x)‖ := hnormclose
        _ = 2 * D / ‖toPlane (E k - x)‖ := by rw [hdiff]
        _ < ε / 2 := hbase
    have hfirst : dist (relativeDir (toPlane x) (toPlane (E k)))
        (AhlbergHoffman.unitDir (E k)) < ε / 2 := hclose
    have hsecond : dist (AhlbergHoffman.unitDir (E k)) e < ε / 2 :=
      Metric.mem_ball.mp hballk
    apply Metric.mem_ball.mpr
    calc
      dist (relativeDir (toPlane x) (toPlane (E k))) e ≤
          dist (relativeDir (toPlane x) (toPlane (E k))) (AhlbergHoffman.unitDir (E k)) +
            dist (AhlbergHoffman.unitDir (E k)) e := dist_triangle _ _ _
      _ < ε := by linarith
  have hnotclosure : relativeDir (toPlane x) (toPlane (E k)) ∉ closure N := by
    have hb := hball (Metric.mem_ball.mp hballrad)
    exact hb
  have hnotN : relativeDir (toPlane x) (toPlane (E k)) ∉ N := by
    intro hn
    exact hnotclosure (subset_closure hn)
  have hdirnorm : ‖relativeDir (toPlane x) (toPlane (E k))‖ = 1 := by
    apply relativeDir_norm
    have hnorm : ‖toPlane (E k) - toPlane x‖ = ‖toPlane (E k - x)‖ := by
      rw [← toPlane_sub]
    have hpos : 0 < ‖toPlane (E k) - toPlane x‖ := by
      rw [hnorm]
      exact lt_of_lt_of_le hTpos hrootk
    exact norm_ne_zero_iff.mp (ne_of_gt hpos)
  have hdirsphere : relativeDir (toPlane x) (toPlane (E k)) ∈ Metric.sphere (0 : Plane) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hdirnorm
  have hradial : relativeDir (toPlane x) (toPlane (E k)) ∈
      Metric.sphere (0 : Plane) 1 \ N := ⟨hdirsphere, hnotN⟩
  have hradius : ρ ≤ ‖toPlane (E k) - toPlane x‖ := by
    have hnorm : ‖toPlane (E k) - toPlane x‖ = ‖toPlane (E k - x)‖ := by
      rw [← toPlane_sub]
    rw [hnorm]
    exact le_trans (le_max_left _ _) hrootk
  have hcone := mem_coneRegion_of_radial hρ hradius hradial
  refine ⟨k, ?_, hexterior⟩
  exact hcone

private theorem isCompact_unitClusterSet (f : ℕ → Plane) : IsCompact (unitClusterSet f) := by
  have hclosed : IsClosed (unitClusterSet f) := by
    change IsClosed ({u | ClusterPt u (Filter.map f atTop)} ∩ Metric.sphere (0 : Plane) 1)
    exact isClosed_setOfPred_clusterPt.inter Metric.isClosed_sphere
  exact (isCompact_sphere (0 : Plane) 1).of_isClosed_subset hclosed (by
    intro u hu
    exact hu.2)

/-- A sequence that is eventually on the unit circle approaches every neighborhood of its
cluster directions. -/
private theorem tendsto_unitClusterSet (f : ℕ → Plane)
    (hf : ∀ᶠ k in atTop, f k ∈ Metric.sphere (0 : Plane) 1) :
    Tendsto f atTop (nhdsSet (unitClusterSet f)) := by
  exact (isCompact_sphere (0 : Plane) 1).tendsto_nhdsSet_of_mapClusterPt hf
    (by
      intro u hu hcluster
      exact ⟨hcluster, hu⟩)

/-- If all cluster directions of an eventually unit sequence lie in an open set, then a fixed
thickening of the cluster set is contained in that open set and eventually contains the sequence
at a smaller scale. -/
theorem exists_unitCluster_neighborhood (f : ℕ → Plane) (N : Set Plane) (hN : IsOpen N)
    (hf : ∀ᶠ k in atTop, f k ∈ Metric.sphere (0 : Plane) 1)
    (hCN : unitClusterSet f ⊆ N) :
    ∃ δ > 0, (∀ᶠ k in atTop, f k ∈ Metric.thickening (δ / 3) (unitClusterSet f)) ∧
      Metric.cthickening δ (unitClusterSet f) ⊆ N := by
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_unitClusterSet f).exists_cthickening_subset_open hN hCN
  refine ⟨δ, hδ, ?_, hδN⟩
  exact (tendsto_unitClusterSet f hf).eventually
    (Metric.thickening_mem_nhdsSet (unitClusterSet f) (by positivity))

/-- For a ray, compactness of the circle gives a uniform open neighborhood of all its
directions, without using the separate direction-set statement. -/
theorem ray_unitCluster_neighborhood {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (hg : g ∈ rays ω x) (N : Set Plane) (hN : IsOpen N)
    (hdir : dir g ⊆ N) :
    ∃ δ > 0, (∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (g k) ∈ Metric.thickening (δ / 3)
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (g k)))) ∧
      Metric.cthickening δ (unitClusterSet (fun k => AhlbergHoffman.unitDir (g k))) ⊆ N := by
  have hnorm := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hg.2)
  have hsphere : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hnorm.eventually_ge_atTop 1] with k hk
    have hpos : 0 < ‖toPlane (g k)‖ := lt_of_lt_of_le zero_lt_one hk
    rw [Metric.mem_sphere, dist_zero_right]
    apply unitDir_norm_of_ne_zero
    exact norm_ne_zero_iff.mp (ne_of_gt hpos)
  have hcluster : unitClusterSet (fun k => AhlbergHoffman.unitDir (g k)) ⊆ N := by
    intro u hu
    apply hdir
    refine ⟨?_, hu.1⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hu.2
  exact exists_unitCluster_neighborhood _ N hN hsphere hcluster

private theorem isCompact_segment_plane (a b : Plane) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

private theorem close_thickening_cthickening {C : Set Plane} {a b : Plane} {δ : ℝ}
    (hδ : 0 < δ) (ha : a ∈ Metric.thickening (δ / 3) C)
    (hab : dist a b < δ / 3) : b ∈ Metric.cthickening δ C := by
  obtain ⟨c, hc, hac⟩ := Metric.mem_thickening_iff.mp ha
  have hbc : dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
  have hlt : dist b c < δ := by
    rw [dist_comm b a] at hbc
    nlinarith
  apply Metric.mem_cthickening_iff.mpr
  calc
    Metric.infEDist b C ≤ edist b c := Metric.infEDist_le_edist_of_mem hc
    _ = ENNReal.ofReal (dist b c) := edist_dist b c
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hlt.le

private theorem ray_adj_of_mem_rays {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (k : ℕ) : grid.Adj (g k) (g (k + 1)) := by
  obtain ⟨-, hadj, -⟩ := hg
  exact hadj k

private theorem ray_unit_eventually_thickening {ω : Config} {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hg : g ∈ rays ω x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (g k) ∈ Metric.thickening ε
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (g k))) := by
  have hnorm := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hg.2)
  have hsphere : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hnorm.eventually_ge_atTop 1] with k hk
    have hpos : 0 < ‖toPlane (g k)‖ := lt_of_lt_of_le zero_lt_one hk
    rw [Metric.mem_sphere, dist_zero_right]
    exact unitDir_norm_of_ne_zero (norm_ne_zero_iff.mp (ne_of_gt hpos))
  exact (tendsto_unitClusterSet _ hsphere).eventually
    (Metric.thickening_mem_nhdsSet _ hε)

private theorem exists_curve_radial_cone_bound {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hext : EndsCCW Rp E Rm)
    {N : Set Plane} (hN : IsOpen N) (hm : dir Rm ⊆ N) (hp : dir Rp ⊆ N) :
    ∃ R > 0, ∀ p ∈ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm,
      R ≤ ‖p - toPlane x‖ → relativeDir (toPlane x) p ∈ N := by
  obtain ⟨δm, hδm, htm, hcm⟩ := ray_unitCluster_neighborhood hω hRm N hN hm
  obtain ⟨δp, hδp, htp, hcp⟩ := ray_unitCluster_neighborhood hω hRp N hN hp
  let δ : ℝ := min δm δp
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδm hδp
  have htm' : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (Rm k) ∈ Metric.thickening (δ / 3)
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rm k))) := by
    exact ray_unit_eventually_thickening hω hRm (by positivity)
  have htp' : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (Rp k) ∈ Metric.thickening (δ / 3)
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rp k))) := by
    exact ray_unit_eventually_thickening hω hRp (by positivity)
  have hcm' : Metric.cthickening δ
      (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rm k))) ⊆ N :=
    (Metric.cthickening_mono (show δ ≤ δm by dsimp [δ]; exact min_le_left _ _) _).trans hcm
  have hcp' : Metric.cthickening δ
      (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rp k))) ⊆ N :=
    (Metric.cthickening_mono (show δ ≤ δp by dsimp [δ]; exact min_le_right _ _) _).trans hcp
  have hRmNorm := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hRm.2)
  have hRpNorm := ray_norm_tendsto_atTop (AhlbergHoffman.Glue.isRay_planar hω.1 hRp.2)
  have hRmGood : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (Rm k) ∈ Metric.thickening (δ / 3)
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rm k))) ∧
      1 ≤ ‖toPlane (Rm k)‖ := htm'.and (hRmNorm.eventually_ge_atTop 1)
  have hRpGood : ∀ᶠ k in atTop,
      AhlbergHoffman.unitDir (Rp k) ∈ Metric.thickening (δ / 3)
        (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rp k))) ∧
      1 ≤ ‖toPlane (Rp k)‖ := htp'.and (hRpNorm.eventually_ge_atTop 1)
  obtain ⟨Km, hKm⟩ := eventually_atTop.1 hRmGood
  obtain ⟨Kp, hKp⟩ := eventually_atTop.1 hRpGood
  let K := max Km Kp
  let early : Set Plane := ⋃ i : Fin K,
    segment ℝ (toPlane (Rm i)) (toPlane (Rm (i + 1))) ∪
      segment ℝ (toPlane (Rp i)) (toPlane (Rp (i + 1)))
  have hearlyBounded : Bornology.IsBounded early := by
    change Bornology.IsBounded (⋃ i : Fin K,
      segment ℝ (toPlane (Rm i)) (toPlane (Rm (i + 1))) ∪
        segment ℝ (toPlane (Rp i)) (toPlane (Rp (i + 1))))
    rw [Bornology.isBounded_iUnion]
    intro i
    exact (isCompact_segment_plane _ _).isBounded.union (isCompact_segment_plane _ _).isBounded
  obtain ⟨B, hB⟩ := hearlyBounded.exists_norm_le
  let D : ℝ := ‖toPlane x‖ + 1
  let R : ℝ := max (B + ‖toPlane x‖ + 1) (6 * D / δ + 1)
  have hRpos : 0 < R := by
    dsimp [R, D]
    positivity
  have hratio : 6 * D / δ < R := by
    dsimp [R]
    have : 6 * D / δ < 6 * D / δ + 1 := by linarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  refine ⟨R, hRpos, ?_⟩
  intro p hpCurve hpR
  simp only [wedgeCurve, mem_iUnion, exists_prop] at hpCurve
  obtain ⟨k, hk, hseg | hseg⟩ := hpCurve
  · by_cases hkle : k < K
    · have hpearly : p ∈ early := by
        simp only [early, mem_iUnion]
        exact ⟨⟨k, hkle⟩, Or.inl hseg⟩
      have hbound : ‖p - toPlane x‖ ≤ B + ‖toPlane x‖ := by
        calc
          ‖p - toPlane x‖ ≤ ‖p‖ + ‖toPlane x‖ := norm_sub_le _ _
          _ ≤ B + ‖toPlane x‖ := add_le_add_left (hB p hpearly) _
      have hBR : B + ‖toPlane x‖ < R := by
        dsimp [R]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact False.elim (not_le_of_gt hBR (hpR.trans hbound))
    · have hkKm : Km ≤ k :=
          le_of_not_gt (fun hlt => hkle (lt_of_lt_of_le hlt (le_max_left Km Kp)))
      have hmk := (hKm k hkKm).1
      have hmn := (hKm k hkKm).2
      have hroot : 0 < ‖p - toPlane x‖ := lt_of_lt_of_le hRpos hpR
      have hq : toPlane (Rm k) ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
      have hdiff : ‖toPlane (Rm k) - (p - toPlane x)‖ ≤ D := by
        have heq : toPlane (Rm k) - (p - toPlane x) =
            (toPlane (Rm k) - p) + toPlane x := by abel
        rw [heq]
        calc
          ‖(toPlane (Rm k) - p) + toPlane x‖ ≤
              ‖toPlane (Rm k) - p‖ + ‖toPlane x‖ := norm_add_le _ _
          _ = dist p (toPlane (Rm k)) + ‖toPlane x‖ := by rw [dist_eq_norm, norm_sub_rev]
          _ ≤ 1 + ‖toPlane x‖ := by
            exact add_le_add
              (dist_le_one_of_mem_adj_segment (ray_adj_of_mem_rays hRm k) hseg) le_rfl
          _ = D := by dsimp [D]; ring
      have hclose : dist (relativeDir (toPlane x) p) (AhlbergHoffman.unitDir (Rm k)) < δ / 3 := by
        have hbase : 2 * D / ‖p - toPlane x‖ < δ / 3 := by
          apply (div_lt_iff₀ hroot).2
          have hmul : 6 * D < ‖p - toPlane x‖ * δ :=
            (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hratio hpR)
          nlinarith
        rw [dist_eq_norm, norm_sub_rev, AhlbergHoffman.unitDir, relativeDir]
        calc
          ‖‖toPlane (Rm k)‖⁻¹ • toPlane (Rm k) -
              ‖p - toPlane x‖⁻¹ • (p - toPlane x)‖ ≤
              2 * ‖toPlane (Rm k) - (p - toPlane x)‖ / ‖p - toPlane x‖ :=
                normalized_sub_le hq (norm_ne_zero_iff.mp (ne_of_gt hroot))
          _ ≤ 2 * D / ‖p - toPlane x‖ := by gcongr
          _ < δ / 3 := hbase
      have hthick : relativeDir (toPlane x) p ∈ Metric.cthickening δ
          (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rm k))) :=
        close_thickening_cthickening (C := unitClusterSet (fun k => AhlbergHoffman.unitDir (Rm k)))
          (a := AhlbergHoffman.unitDir (Rm k)) (b := relativeDir (toPlane x) p) hδ hmk
          (by simpa only [dist_comm] using hclose)
      exact hcm' hthick
  · by_cases hkle : k < K
    · have hpearly : p ∈ early := by
        simp only [early, mem_iUnion]
        exact ⟨⟨k, hkle⟩, Or.inr hseg⟩
      have hbound : ‖p - toPlane x‖ ≤ B + ‖toPlane x‖ := by
        calc
          ‖p - toPlane x‖ ≤ ‖p‖ + ‖toPlane x‖ := norm_sub_le _ _
          _ ≤ B + ‖toPlane x‖ := add_le_add_left (hB p hpearly) _
      have hBR : B + ‖toPlane x‖ < R := by
        dsimp [R]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact False.elim (not_le_of_gt hBR (hpR.trans hbound))
    · have hkKp : Kp ≤ k :=
          le_of_not_gt (fun hlt => hkle (lt_of_lt_of_le hlt (le_max_right Km Kp)))
      have hpk := (hKp k hkKp).1
      have hpn := (hKp k hkKp).2
      have hroot : 0 < ‖p - toPlane x‖ := lt_of_lt_of_le hRpos hpR
      have hq : toPlane (Rp k) ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
      have hdiff : ‖toPlane (Rp k) - (p - toPlane x)‖ ≤ D := by
        have heq : toPlane (Rp k) - (p - toPlane x) =
            (toPlane (Rp k) - p) + toPlane x := by abel
        rw [heq]
        calc
          ‖(toPlane (Rp k) - p) + toPlane x‖ ≤
              ‖toPlane (Rp k) - p‖ + ‖toPlane x‖ := norm_add_le _ _
          _ = dist p (toPlane (Rp k)) + ‖toPlane x‖ := by rw [dist_eq_norm, norm_sub_rev]
          _ ≤ 1 + ‖toPlane x‖ := by
            exact add_le_add
              (dist_le_one_of_mem_adj_segment (ray_adj_of_mem_rays hRp k) hseg) le_rfl
          _ = D := by dsimp [D]; ring
      have hclose : dist (relativeDir (toPlane x) p) (AhlbergHoffman.unitDir (Rp k)) < δ / 3 := by
        have hbase : 2 * D / ‖p - toPlane x‖ < δ / 3 := by
          apply (div_lt_iff₀ hroot).2
          have hmul : 6 * D < ‖p - toPlane x‖ * δ :=
            (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hratio hpR)
          nlinarith
        rw [dist_eq_norm, norm_sub_rev, AhlbergHoffman.unitDir, relativeDir]
        calc
          ‖‖toPlane (Rp k)‖⁻¹ • toPlane (Rp k) -
              ‖p - toPlane x‖⁻¹ • (p - toPlane x)‖ ≤
              2 * ‖toPlane (Rp k) - (p - toPlane x)‖ / ‖p - toPlane x‖ :=
                normalized_sub_le hq (norm_ne_zero_iff.mp (ne_of_gt hroot))
          _ ≤ 2 * D / ‖p - toPlane x‖ := by gcongr
          _ < δ / 3 := hbase
      have hthick : relativeDir (toPlane x) p ∈ Metric.cthickening δ
          (unitClusterSet (fun k => AhlbergHoffman.unitDir (Rp k))) :=
        close_thickening_cthickening (C := unitClusterSet (fun k => AhlbergHoffman.unitDir (Rp k)))
          (a := AhlbergHoffman.unitDir (Rp k)) (b := relativeDir (toPlane x) p) hδ hpk
          (by simpa only [dist_comm] using hclose)
      exact hcp' hthick

/-- Far points of a rooted wedge eventually have direction in an open set containing the two
boundary-ray direction sets, provided the complementary directions on the unit circle are
connected and the exterior ray has a direction outside the closure of that open set. -/
theorem exists_wedge_dir_mem_aux {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {N : Set Plane} (hNo : IsOpen N)
    (hNc : IsConnected (Metric.sphere (0 : Plane) 1 \ N)) (hm : dir Rm ⊆ N) (hp : dir Rp ⊆ N)
    (hEN : ∃ e ∈ dir E, e ∉ closure N) :
    ∃ R : ℝ, ∀ z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext), R < ‖toPlane (z - x)‖ →
      AhlbergHoffman.unitDir (z - x) ∈ N := by
  have hne : Rm ≠ Rp := hext.left_ne_right.symm
  obtain ⟨Rcurve, hRcurve, hcurve⟩ :=
    exists_curve_radial_cone_bound hω hRm hRp hext hNo hm hp
  let stem : Set (ℤ × ℤ) := wedgeStem Rm Rp hω hRm hRp hne
  have hstemFinite : stem.Finite := finite_wedgeStem hω hRm hRp hne
  let stemPlane : Set Plane := toPlane '' stem
  have hstemPlaneFinite : stemPlane.Finite := hstemFinite.image toPlane
  obtain ⟨B, hB⟩ := hstemPlaneFinite.isBounded.exists_norm_le
  let R : ℝ := max Rcurve (B + ‖toPlane x‖ + 1)
  have hRpos : 0 < R := by
    dsimp [R]
    exact lt_of_lt_of_le hRcurve (le_max_left _ _)
  have hstemRadius : B + ‖toPlane x‖ < R := by
    dsimp [R]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨R, ?_⟩
  intro z hzW hzfar
  by_contra hnotN
  have hzfarPlane : R < ‖toPlane z - toPlane x‖ := by
    simpa only [← toPlane_sub] using hzfar
  have hcurveRadius : Rcurve ≤ ‖toPlane z - toPlane x‖ :=
    le_trans (le_max_left _ _) (le_of_lt hzfarPlane)
  have hrelne : toPlane z - toPlane x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hRcurve hcurveRadius))
  have hdirEq : relativeDir (toPlane x) (toPlane z) = AhlbergHoffman.unitDir (z - x) := by
    simp only [relativeDir, AhlbergHoffman.unitDir]
    rw [← toPlane_sub]
  have hrelNorm : ‖relativeDir (toPlane x) (toPlane z)‖ = 1 := relativeDir_norm hrelne
  have hrelSphere : relativeDir (toPlane x) (toPlane z) ∈ Metric.sphere (0 : Plane) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hrelNorm
  have hrelNotN : relativeDir (toPlane x) (toPlane z) ∉ N := by
    rw [hdirEq]
    exact hnotN
  have hradial : relativeDir (toPlane x) (toPlane z) ∈ Metric.sphere (0 : Plane) 1 \ N :=
    ⟨hrelSphere, hrelNotN⟩
  have hcone : toPlane z ∈ coneRegion (toPlane x) Rcurve N :=
    mem_coneRegion_of_radial hRcurve hcurveRadius hradial
  have hcurveOff : coneRegion (toPlane x) Rcurve N ⊆
      (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
    intro q hq hqcurve
    obtain ⟨hqRadius, hqdir⟩ := coneRegion_subset_radial hRcurve hq
    exact hqdir.2 (hcurve q hqcurve hqRadius)
  obtain ⟨k, hkcone, hkext⟩ :=
    exists_exterior_ray_point_in_coneRegion hω hRm hRp hE hext hEN hRcurve
  have hcomponent : coneRegion (toPlane x) Rcurve N ⊆
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane (E k)) :=
    (isConnected_coneRegion hNc (toPlane x)).isPreconnected.subset_connectedComponentIn
      hkcone (by
        intro q hq
        exact hcurveOff hq)
  have hregionExt : coneRegion (toPlane x) Rcurve N ⊆
      wedgeExterior Rm Rp E hω hRm hRp hE hext := by
    intro q hq
    exact mem_wedgeExterior_of_mem_connectedComponentIn hω hRm hRp hE hext hkext
      (hcomponent hq)
  have hzext : toPlane z ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := hregionExt hcone
  rcases wedge_subset_of_ne hω hRm hRp hE (Or.inr hext) hne hzW with hzstem | hzout
  · have hzInPlane : toPlane z ∈ stemPlane := ⟨z, hzstem, rfl⟩
    have hnormz : ‖toPlane z‖ ≤ B := hB (toPlane z) hzInPlane
    have hfarBound : ‖toPlane (z - x)‖ ≤ B + ‖toPlane x‖ := by
      rw [toPlane_sub]
      calc
        ‖toPlane z - toPlane x‖ ≤ ‖toPlane z‖ + ‖toPlane x‖ := norm_sub_le _ _
        _ ≤ B + ‖toPlane x‖ := add_le_add hnormz le_rfl
    have hzfarContr : R < B + ‖toPlane x‖ := lt_of_lt_of_le hzfar (by simpa only [← toPlane_sub] using hfarBound)
    exact (not_lt_of_ge hstemRadius.le) hzfarContr
  · exact hzout hzext

end AhlbergHoffman.A2.PartC
