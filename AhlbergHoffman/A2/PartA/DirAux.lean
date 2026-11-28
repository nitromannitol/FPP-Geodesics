/- Helper results for the direction set of a ray. -/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

private theorem frequently_between_of_small_steps {q : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hlow : ∃ᶠ n in atTop, q n < d / 4)
    (hhigh : ∃ᶠ n in atTop, 3 * d / 4 < q n)
    (hstep : ∀ᶠ n in atTop, dist (q n) (q (n + 1)) < d / 2) :
    ∃ᶠ n in atTop, d / 4 < q n ∧ q n ≤ 3 * d / 4 := by
  rw [Nat.frequently_atTop_iff_infinite] at hlow hhigh ⊢
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hstep
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨i, hqi, hi⟩ := hlow.exists_gt (max N N₀)
  obtain ⟨j, hqj, hj⟩ := hhigh.exists_gt (i + 1)
  change q i < d / 4 at hqi
  change 3 * d / 4 < q j at hqj
  have hex : ∃ m : ℕ, 3 * d / 4 < q (i + 1 + m) := by
    refine ⟨j - (i + 1), ?_⟩
    rw [Nat.add_sub_of_le hj.le]
    exact hqj
  let m := Nat.find hex
  have hcross : 3 * d / 4 < q (i + 1 + m) := Nat.find_spec hex
  have hprev : q (i + m) ≤ 3 * d / 4 := by
    by_cases hm : m = 0
    · simp [hm]
      linarith
    · have hm' : m - 1 < m := Nat.sub_one_lt hm
      have hnot : ¬ 3 * d / 4 < q (i + 1 + (m - 1)) := Nat.find_min hex hm'
      have hindex : i + 1 + (m - 1) = i + m := by omega
      rw [hindex] at hnot
      exact le_of_not_gt hnot
  have hstep' : dist (q (i + m)) (q (i + m + 1)) < d / 2 :=
    hN₀ (i + m) (by omega)
  have hstep'' : q (i + m + 1) - q (i + m) < d / 2 := by
    rw [Real.dist_eq] at hstep'
    have hAbs : |q (i + m) - q (i + m + 1)| < d / 2 := by
      simpa [abs_sub_comm] using hstep'
    have hAbs' := (abs_lt.mp hAbs).1
    linarith
  have hcross' : 3 * d / 4 < q (i + m + 1) := by
    have hindex : i + 1 + m = i + m + 1 := by omega
    rw [hindex] at hcross
    exact hcross
  have hmiddle : d / 4 < q (i + m) ∧ q (i + m) ≤ 3 * d / 4 := by
    constructor
    · linarith
    · exact hprev
  refine ⟨i + m, hmiddle, ?_⟩
  omega

private theorem clusterSet_isConnected {f : ℕ → Plane}
    (hcompact : IsCompact (Metric.sphere (0 : Plane) 1))
    (hevent : ∀ᶠ n in atTop, f n ∈ Metric.sphere (0 : Plane) 1)
    (hsmall : Tendsto (fun n => dist (f n) (f (n + 1))) atTop (𝓝 0)) :
    IsConnected {u : Plane | MapClusterPt u atTop f} := by
  classical
  let K : Set Plane := {u : Plane | MapClusterPt u atTop f}
  have hKclosed : IsClosed K := by
    simpa only [K, MapClusterPt] using
      (isClosed_setOfPred_clusterPt (f := Filter.map f atTop))
  have hKsub : K ⊆ Metric.sphere (0 : Plane) 1 := by
    intro u hu
    exact Metric.isClosed_sphere.mem_of_mapClusterPt hu hevent
  have hKcompact : IsCompact K := hcompact.of_isClosed_subset hKclosed hKsub
  obtain ⟨u, huS, hu⟩ := hcompact.exists_mapClusterPt (f := atTop) (u := f)
    (tendsto_principal.2 hevent)
  have hKne : K.Nonempty := ⟨u, hu⟩
  refine ⟨hKne, ?_⟩
  apply (isPreconnected_iff_subset_of_disjoint_closed (s := K)).2
  intro A B hAclosed hBclosed hcover hdisj
  by_contra hnot
  have hnotA : ¬ K ⊆ A := fun h => hnot (Or.inl h)
  have hnotB : ¬ K ⊆ B := fun h => hnot (Or.inr h)
  obtain ⟨a, haK, haA⟩ : ∃ a, a ∈ K ∧ a ∉ A := by
    simpa only [not_subset] using hnotA
  obtain ⟨b, hbK, hbB⟩ : ∃ b, b ∈ K ∧ b ∉ B := by
    simpa only [not_subset] using hnotB
  have haB : a ∈ B := by
    rcases hcover haK with ha | ha
    · exact (haA ha).elim
    · exact ha
  have hbA : b ∈ A := by
    rcases hcover hbK with hb | hb
    · exact hb
    · exact (hbB hb).elim
  let KA : Set Plane := K ∩ A
  let KB : Set Plane := K ∩ B
  have hKAcompact : IsCompact KA := hKcompact.inter_right hAclosed
  have hKBcompact : IsCompact KB := hKcompact.inter_right hBclosed
  have hKBclosed : IsClosed KB := hKclosed.inter hBclosed
  have hKABdisj : Disjoint KA KB := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hx : x ∈ K ∩ (A ∩ B) := ⟨hxA.1, hxA.2, hxB.2⟩
    rw [hdisj] at hx
    exact hx
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hKAcompact hKBclosed hKABdisj
  let d : ℝ := r
  have hd : 0 < d := by exact_mod_cast hr
  have hsepDist : ∀ x ∈ KA, ∀ y ∈ KB, d < dist x y := by
    intro x hx y hy
    have hxy := hsep x hx y hy
    have hxy' : (r : ENNReal) < ENNReal.ofReal (dist x y) := by
      simpa [edist_dist] using hxy
    rw [← ENNReal.ofReal_coe_nnreal] at hxy'
    have hxy'' : (r : ℝ) < dist x y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ))).1 hxy'
    simpa [d] using hxy''
  let φ : Plane → ℝ := fun x => Metric.infDist x KA
  let q : ℕ → ℝ := fun n => φ (f n)
  have hKAne : KA.Nonempty := ⟨b, hbK, hbA⟩
  have hφb : φ b = 0 := Metric.infDist_zero_of_mem ⟨hbK, hbA⟩
  have hφa : d ≤ φ a := by
    apply (Metric.le_infDist hKAne).2
    intro x hx
    have hdist : d ≤ dist a x := (hsepDist x hx a ⟨haK, haB⟩).le.trans_eq (by rw [dist_comm])
    exact hdist
  have hqa : MapClusterPt 0 atTop q := by
    have h := hbK.continuousAt_comp (Metric.continuous_infDist_pt KA).continuousAt
    simpa [q, φ, Function.comp_def, hφb] using h
  have hqb : MapClusterPt (φ a) atTop q := by
    have h := haK.continuousAt_comp (Metric.continuous_infDist_pt KA).continuousAt
    simpa [q, φ, Function.comp_def] using h
  have hlow : ∃ᶠ n in atTop, q n < d / 4 :=
    hqa.frequently (Iio_mem_nhds (by linarith : (0 : ℝ) < d / 4))
  have hhigh : ∃ᶠ n in atTop, 3 * d / 4 < q n :=
    hqb.frequently (Ioi_mem_nhds (by linarith : 3 * d / 4 < φ a))
  have hqstep : Tendsto (fun n => dist (q n) (q (n + 1))) atTop (𝓝 0) := by
    have hbound : ∀ n, dist (q n) (q (n + 1)) ≤ dist (f n) (f (n + 1)) := by
      intro n
      rw [Real.dist_eq]
      apply (abs_sub_le_iff).2
      constructor
      · have := Metric.infDist_le_infDist_add_dist (s := KA) (x := f n) (y := f (n + 1))
        dsimp [q, φ] at this ⊢
        linarith
      · have := Metric.infDist_le_infDist_add_dist (s := KA) (x := f (n + 1)) (y := f n)
        dsimp [q, φ] at this ⊢
        linarith [dist_comm (f n) (f (n + 1))]
    exact squeeze_zero' (Eventually.of_forall fun n => dist_nonneg)
      (Eventually.of_forall hbound) hsmall
  have hstep : ∀ᶠ n in atTop, dist (q n) (q (n + 1)) < d / 2 :=
    hqstep.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < d / 2))
  have hmid := frequently_between_of_small_steps hd hlow hhigh hstep
  let S : Set ℕ := {n | d / 4 < q n ∧ q n ≤ 3 * d / 4}
  have hFreq : ∃ᶠ n in atTop, n ∈ S := by
    simpa [S] using hmid
  let F : Filter ℕ := atTop ⊓ 𝓟 S
  have hF : NeBot F := by
    exact frequently_iff_neBot.1 hFreq
  have : NeBot F := hF
  have hSphereF : ∀ᶠ n in F, f n ∈ Metric.sphere (0 : Plane) 1 :=
    hevent.filter_mono inf_le_left
  have hFreqSphere : ∃ᶠ n in F, f n ∈ Metric.sphere (0 : Plane) 1 := hSphereF.frequently
  obtain ⟨v, hvS, hv⟩ := hcompact.exists_mapClusterPt_of_frequently hFreqSphere
  have hvK : v ∈ K := by
    exact hv.mono inf_le_left
  have hvq : MapClusterPt (φ v) F (φ ∘ f) :=
    hv.continuousAt_comp (Metric.continuous_infDist_pt KA).continuousAt
  have hIntervalF : ∀ᶠ n in F, φ (f n) ∈ Set.Icc (d / 4) (3 * d / 4) := by
    have hIntervalP : ∀ᶠ n in 𝓟 S, φ (f n) ∈ Set.Icc (d / 4) (3 * d / 4) := by
      rw [Filter.eventually_principal]
      intro n hn
      exact ⟨hn.1.le, hn.2⟩
    exact hIntervalP.filter_mono inf_le_right
  have hvInterval : φ v ∈ Set.Icc (d / 4) (3 * d / 4) :=
    isClosed_Icc.mem_of_mapClusterPt hvq hIntervalF
  have hvAB : v ∈ KA ∨ v ∈ KB := by
    rcases hcover hvK with hvA | hvB
    · exact Or.inl ⟨hvK, hvA⟩
    · exact Or.inr ⟨hvK, hvB⟩
  rcases hvAB with hvA | hvB
  · have hφv : φ v = 0 := Metric.infDist_zero_of_mem hvA
    rw [hφv] at hvInterval
    change d / 4 ≤ 0 ∧ 0 ≤ 3 * d / 4 at hvInterval
    linarith [hd]
  · have hφv : d ≤ φ v := by
      apply (Metric.le_infDist hKAne).2
      intro x hx
      exact ((hsepDist x hx v hvB).le).trans_eq (by rw [dist_comm])
    linarith [hvInterval.2]

theorem dir_nonempty_isCompact_isConnected_aux {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    (dir g).Nonempty ∧ IsCompact (dir g) ∧ IsConnected (dir g) := by
  classical
  have hesc := AhlbergHoffman.R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hg
  let f : ℕ → Plane := fun k => unitDir (g k)
  have hunit : ∀ᶠ k in atTop, f k ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact AhlbergHoffman.R418.Sector.norm_unitDir hk
  have hclusterNonempty : {u : Plane | MapClusterPt u atTop f}.Nonempty := by
    obtain ⟨u, -, hu⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt
      (f := atTop) (u := f) (tendsto_principal.2 hunit)
    exact ⟨u, hu⟩
  have hclusterClosed : IsClosed {u : Plane | MapClusterPt u atTop f} := by
    simpa only [MapClusterPt] using
      (isClosed_setOfPred_clusterPt (f := Filter.map f atTop))
  have hclusterSubset : {u : Plane | MapClusterPt u atTop f} ⊆ Metric.sphere (0 : Plane) 1 := by
    intro u hu
    exact Metric.isClosed_sphere.mem_of_mapClusterPt hu hunit
  have hclusterCompact : IsCompact {u : Plane | MapClusterPt u atTop f} :=
    (isCompact_sphere (0 : Plane) 1).of_isClosed_subset hclusterClosed hclusterSubset
  have hdirEq : dir g = {u : Plane | MapClusterPt u atTop f} := by
    ext u
    constructor
    · exact And.right
    · intro hu
      exact ⟨mem_sphere_zero_iff_norm.1 (hclusterSubset hu), hu⟩
  have hsmall : Tendsto (fun k => dist (f k) (f (k + 1))) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
      Shape.tendsto_norm_toPlane_cofinite.comp hesc
    have hnormNext : Tendsto (fun k => ‖toPlane (g (k + 1))‖) atTop atTop :=
      hnorm.comp (tendsto_add_atTop_nat 1)
    have hrecip : Tendsto (fun k => (‖toPlane (g (k + 1))‖)⁻¹) atTop (𝓝 0) :=
      hnormNext.inv_tendsto_atTop
    have hupper : Tendsto (fun k => 2 / ‖toPlane (g (k + 1))‖) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hrecip.const_mul 2
    have hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := hg.2.choose
    have hstepNorm : ∀ k, ‖toPlane (g k) - toPlane (g (k + 1))‖ = 1 := by
      intro k
      have hsq : Planar.squareLattice.Adj (g k) (g (k + 1)) := by
        rw [← Glue.grid_eq_squareLattice]
        exact hadj k
      obtain ⟨d, hd⟩ := Planar.adj_iff_exists_unitVec.1 hsq
      have hdiff : g k - g (k + 1) = -Planar.unitVec d := by rw [hd]; abel
      rw [← R418.toPlane_sub, hdiff, R418.toPlane_neg, norm_neg]
      fin_cases d <;> simp [Planar.unitVec, toPlane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hnonzero : ∀ᶠ k in atTop, toPlane (g (k + 1)) ≠ 0 := by
      have hescNext : Tendsto (fun k => g (k + 1)) atTop cofinite :=
        hesc.comp (tendsto_add_atTop_nat 1)
      filter_upwards [hescNext.eventually (eventually_cofinite_ne 0)] with k hk
      exact Shape.toPlane_ne_zero hk
    have hbound : ∀ᶠ k in atTop, dist (f k) (f (k + 1)) ≤
        2 / ‖toPlane (g (k + 1))‖ := by
      filter_upwards [hnonzero] with k hk
      rw [dist_eq_norm]
      have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (g k))
        (b := toPlane (g (k + 1))) hk
      change ‖unitDir (g k) - unitDir (g (k + 1))‖ ≤ _
      rw [hstepNorm k] at h
      simpa [unitDir, div_eq_mul_inv, mul_comm] using h
    exact squeeze_zero' (Eventually.of_forall fun k => dist_nonneg)
      hbound hupper
  have hconn : IsConnected {u : Plane | MapClusterPt u atTop f} :=
    clusterSet_isConnected (isCompact_sphere (0 : Plane) 1) hunit hsmall
  rw [hdirEq]
  exact ⟨hclusterNonempty, hclusterCompact, hconn⟩

end AhlbergHoffman.A2.PartA
