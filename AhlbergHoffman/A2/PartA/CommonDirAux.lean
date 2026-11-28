/- Helper results for the deterministic direction set of a coalescing family. -/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.R418.Trap.Shift
public import Mathlib.Topology.Separation.Regular

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def commonDirBasis : Set (Set Plane) := TopologicalSpace.countableBasis Plane

def commonDirSubBasis (U : Set Plane) : Set (Set Plane) :=
  {V | V ∈ commonDirBasis ∧ closure V ⊆ U}

def commonDirFrequently (f : ℕ → Plane) (V : Set Plane) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ∈ V

def commonDirHitApproxSet (F : Config → ℕ → Plane) (U : Set Plane) : Set Config :=
  ⋃ V ∈ commonDirSubBasis U, {ω | commonDirFrequently (F ω) V}

theorem commonDirSubBasis_countable (U : Set Plane) : (commonDirSubBasis U).Countable := by
  exact (TopologicalSpace.countable_countableBasis Plane).mono fun V hV => hV.1

theorem measurableSet_commonDirHitApproxSet {F : Config → ℕ → Plane}
    (hF : ∀ n, Measurable (fun ω => F ω n)) (U : Set Plane) :
    MeasurableSet (commonDirHitApproxSet F U) := by
  unfold commonDirHitApproxSet
  apply MeasurableSet.biUnion (commonDirSubBasis_countable U)
  intro V hV
  classical
  have hOpen : IsOpen V := (TopologicalSpace.isBasis_countableBasis Plane).isOpen hV.1
  have hFreq : MeasurableSet {ω | commonDirFrequently (F ω) V} := by
    have heq : {ω | commonDirFrequently (F ω) V} =
        ⋂ N : ℕ, ⋃ n : ℕ, {ω | N ≤ n ∧ F ω n ∈ V} := by
      ext ω
      simp [commonDirFrequently]
    rw [heq]
    apply MeasurableSet.iInter
    intro N
    apply MeasurableSet.iUnion
    intro n
    by_cases hN : N ≤ n
    · have hpre : MeasurableSet {ω | F ω n ∈ V} :=
        measurableSet_preimage (hF n) hOpen.measurableSet
      simpa [hN] using hpre
    · simp [hN]
  exact hFreq

theorem mem_commonDirHitApproxSet {F : Config → ℕ → Plane} {U : Set Plane} {ω : Config} :
    ω ∈ commonDirHitApproxSet F U ↔
      ∃ V ∈ commonDirBasis, closure V ⊆ U ∧ commonDirFrequently (F ω) V := by
  simp [commonDirHitApproxSet, commonDirSubBasis, and_assoc]

theorem dirHit_iff_commonDirHitApprox {g : ℕ → ℤ × ℤ} {U : Set Plane}
    (hunit : ∀ᶠ n in atTop, unitDir (g n) ∈ Metric.sphere (0 : Plane) 1)
    (hU : IsOpen U) :
    (∃ u, u ∈ dir g ∧ u ∈ U) ↔
      ∃ V ∈ commonDirBasis, closure V ⊆ U ∧
        commonDirFrequently (fun n => unitDir (g n)) V := by
  constructor
  · rintro ⟨u, huDir, huU⟩
    obtain ⟨V, hV, huV, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis Plane).exists_closure_subset
        (IsOpen.mem_nhds hU huU)
    refine ⟨V, hV, hVU, ?_⟩
    have hmem : ∀ᶠ y in 𝓝 u, y ∈ V :=
      (TopologicalSpace.isBasis_countableBasis Plane).mem_nhds hV huV
    have hfreq := huDir.2.frequently hmem
    rw [Filter.frequently_atTop] at hfreq
    exact hfreq
  · rintro ⟨V, hV, hVU, hfreq⟩
    let F : Filter ℕ := atTop ⊓ 𝓟 {n | unitDir (g n) ∈ V}
    have hF : NeBot F := by
      apply frequently_iff_neBot.mp
      exact Filter.frequently_atTop.mpr hfreq
    let : NeBot F := hF
    have hunitF : ∀ᶠ n in F, unitDir (g n) ∈ Metric.sphere (0 : Plane) 1 :=
      hunit.filter_mono inf_le_left
    obtain ⟨u, huS, hu⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt
      (f := F) (u := fun n => unitDir (g n)) (tendsto_principal.2 hunitF)
    have hVevent : ∀ᶠ n in F, unitDir (g n) ∈ V := by
      change {n | unitDir (g n) ∈ V} ∈
        (atTop ⊓ 𝓟 {n | unitDir (g n) ∈ V})
      exact Filter.mem_inf_of_right (by simp)
    have huV : u ∈ closure V :=
      isClosed_closure.mem_of_mapClusterPt hu (hVevent.mono fun _ hn => subset_closure hn)
    refine ⟨u, ?_, hVU huV⟩
    refine ⟨mem_sphere_zero_iff_norm.1 huS, hu.mono inf_le_left⟩

theorem dir_eq_of_coalesce {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : dir g = dir h := by
  obtain ⟨i, j, hij⟩ := hc
  have hshift (m : ℕ) : Filter.map (fun n : ℕ => n + m) atTop = atTop :=
    map_add_atTop_eq_nat m
  have htail (f : ℕ → Plane) (m : ℕ) (u : Plane) :
      MapClusterPt u atTop (fun n => f (n + m)) ↔ MapClusterPt u atTop f := by
    change ClusterPt u (Filter.map (fun n => f (n + m)) atTop) ↔
      ClusterPt u (Filter.map f atTop)
    rw [show (fun n => f (n + m)) = f ∘ (fun n => n + m) by rfl,
      ← Filter.map_map, hshift]
  ext u
  simp only [dir]
  constructor
  · rintro ⟨hu, hcl⟩
    refine ⟨hu, ?_⟩
    have hcl' := (htail (fun n => unitDir (g n)) i u).2 hcl
    have heq : (fun n => unitDir (g (n + i))) =ᶠ[atTop]
        (fun n => unitDir (h (n + j))) := by
      filter_upwards [] with n
      simpa [Nat.add_comm] using congrArg unitDir (hij n)
    exact (htail (fun n => unitDir (h n)) j u).1 (hcl'.congrFun heq)
  · rintro ⟨hu, hcl⟩
    refine ⟨hu, ?_⟩
    have hcl' := (htail (fun n => unitDir (h n)) j u).2 hcl
    have heq : (fun n => unitDir (h (n + j))) =ᶠ[atTop]
        (fun n => unitDir (g (n + i))) := by
      filter_upwards [] with n
      simpa [Nat.add_comm] using (congrArg unitDir (hij n)).symm
    exact (htail (fun n => unitDir (g n)) i u).1 (hcl'.congrFun heq)

theorem mapClusterPt_of_dist_tendsto_zero {f g : ℕ → Plane} {u : Plane}
    (hfg : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0))
    (hf : MapClusterPt u atTop f) : MapClusterPt u atTop g := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_ball.mem_iff.mp hs
  have hnear : ∃ᶠ n in atTop, dist (f n) u < ε / 2 := by
    exact hf.frequently (Metric.ball_mem_nhds u (half_pos hε))
  have hclose : ∀ᶠ n in atTop, dist (f n) (g n) < ε / 2 := by
    exact hfg.eventually (Iio_mem_nhds (by positivity))
  have hnear' := hnear.and_eventually hclose
  refine hnear'.mono fun n hn => hεs ?_
  change dist (g n) u < ε
  have htriangle := dist_triangle (g n) (f n) u
  rw [dist_comm (g n) (f n)] at htriangle
  linarith

theorem dir_eq_of_dist_tendsto_zero {g h : ℕ → ℤ × ℤ}
    (hd : Tendsto (fun n => dist (unitDir (g n)) (unitDir (h n))) atTop (𝓝 0)) :
    dir g = dir h := by
  ext u
  simp only [dir]
  constructor
  · rintro ⟨hu, hg⟩
    exact ⟨hu, mapClusterPt_of_dist_tendsto_zero hd hg⟩
  · rintro ⟨hu, hh⟩
    have hd' : Tendsto (fun n => dist (unitDir (h n)) (unitDir (g n))) atTop (𝓝 0) := by
      simpa [dist_comm] using hd
    exact ⟨hu, mapClusterPt_of_dist_tendsto_zero hd' hh⟩

theorem dir_eq_of_sub_of_escape {g : ℕ → ℤ × ℤ} (z : ℤ × ℤ)
    (hesc : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop) :
    dir (fun n => g n - z) = dir g := by
  have hnorm : ∀ᶠ n in atTop, toPlane (g n) ≠ 0 := by
    filter_upwards [hesc.eventually (eventually_gt_atTop 0)] with n hn
    exact norm_pos_iff.mp hn
  have hinv : Tendsto (fun n => (‖toPlane (g n)‖)⁻¹) atTop (𝓝 0) := hesc.inv_tendsto_atTop
  have hbound : ∀ᶠ n in atTop,
      dist (unitDir (g n - z)) (unitDir (g n)) ≤ 2 * ‖toPlane z‖ * (‖toPlane (g n)‖)⁻¹ := by
    filter_upwards [hnorm] with n hn
    rw [dist_eq_norm]
    have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (g n - z))
      (b := toPlane (g n)) hn
    have heq : toPlane (g n - z) - toPlane (g n) = -toPlane z := by
      rw [R418.toPlane_sub]
      abel
    change ‖‖toPlane (g n - z)‖⁻¹ • toPlane (g n - z) -
      ‖toPlane (g n)‖⁻¹ • toPlane (g n)‖ ≤ _
    rw [heq, norm_neg] at h
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hup : Tendsto (fun n => 2 * ‖toPlane z‖ * (‖toPlane (g n)‖)⁻¹) atTop (𝓝 0) := by
    simpa [mul_comm] using hinv.const_mul (2 * ‖toPlane z‖)
  have hd : Tendsto (fun n => dist (unitDir (g n - z)) (unitDir (g n))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hup
  exact dir_eq_of_dist_tendsto_zero hd

end AhlbergHoffman.A2.PartA
