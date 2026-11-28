/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeNeighborhoods

/-! # Excluding an endpoint direction from a back wedge

A compact set on the circle missing one direction has an open angular neighborhood whose
circle complement is connected and whose closure still misses that direction. The outer-cone
lemma then excludes a convergent escaping endpoint sequence when the exterior reference has
that direction. No symmetry or smoothness is assumed in this deterministic statement.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

/-- A compact set of directions avoiding `w` has an open angular neighborhood with connected
circle complement and closure avoiding `w`. -/
theorem exists_open_angular_neighborhood_avoiding {S : Set Plane} (hSc : IsCompact S)
    (hSne : S.Nonempty) (hSs : S ⊆ Metric.sphere (0 : Plane) 1)
    {w : Plane} (hw : ‖w‖ = 1) (hwS : w ∉ S) :
    ∃ N : Set Plane, IsOpen N ∧ IsConnected (Metric.sphere (0 : Plane) 1 \ N) ∧
      S ⊆ N ∧ w ∉ closure N := by
  let T := directionCircle '' S
  let p := directionCircle w
  have hnorm (s : Plane) (hs : s ∈ S) : ‖s‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hSs hs)
  have hc : ContinuousOn directionCircle S := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_directionCircle
    intro he
    have hn := hnorm s hs
    rw [he, norm_zero] at hn
    norm_num at hn
  have hTc : IsCompact T := hSc.image_of_continuousOn hc
  have hTne : T.Nonempty := hSne.image directionCircle
  have hp (s : Circle) (hs : s ∈ T) : s ≠ p := by
    rcases hs with ⟨v, hv, rfl⟩
    intro he
    apply hwS
    have he' := congrArg planeOfCircle he
    rw [planeOfCircle_directionCircle (hnorm v hv), planeOfCircle_directionCircle hw] at he'
    exact he' ▸ hv
  have hangle : ContinuousOn (Circle.angleDiff p) T := fun s hs =>
    (continuousAt_angleDiff p s (hp s hs)).continuousWithinAt
  obtain ⟨sm, hsm, hm⟩ := hTc.exists_isMinOn hTne hangle
  obtain ⟨sM, hsM, hM⟩ := hTc.exists_isMaxOn hTne hangle
  have hmin : 0 < Circle.angleDiff p sm := by
    refine lt_of_le_of_ne (Circle.angleDiff_nonneg p sm) fun he => ?_
    have he' := Circle.exp_angleDiff_mul (x := p) (y := sm)
    rw [← he, Circle.exp_zero, one_mul] at he'
    exact hp sm hsm he'.symm
  have hmax := Circle.angleDiff_lt_two_pi p sM
  let l := Circle.angleDiff p sm / 2
  let u := (Circle.angleDiff p sM + 2 * Real.pi) / 2
  have hl : 0 < l := by dsimp only [l]; linarith only [hmin]
  have hlu : l < u := by
    have hle : Circle.angleDiff p sm ≤ Circle.angleDiff p sM := hm hsM
    dsimp only [l, u]
    linarith only [hmin, hmax, hle]
  have hu : u < 2 * Real.pi := by dsimp only [u]; linarith only [hmax]
  let O := circleArc p l u
  refine ⟨angularRegion O, isOpen_angularRegion (isOpen_circleArc p l u), ?_, ?_, ?_⟩
  · rw [sphere_diff_angularRegion]
    exact (isConnected_compl_circleArc p hl hlu hu).image _ continuous_planeOfCircle.continuousOn
  · intro v hv
    refine ⟨?_, ?_⟩
    · intro he
      have hn := hnorm v hv
      rw [he, norm_zero] at hn
      norm_num at hn
    · have hsv : directionCircle v ∈ T := mem_image_of_mem directionCircle hv
      have hlow : Circle.angleDiff p sm ≤ Circle.angleDiff p (directionCircle v) := hm hsv
      have hhigh : Circle.angleDiff p (directionCircle v) ≤ Circle.angleDiff p sM := hM hsv
      refine ⟨hp _ hsv, ?_, ?_⟩
      · dsimp only [l]
        linarith only [hlow, hmin]
      · dsimp only [u]
        linarith only [hhigh, hmax]
  · rw [← planeOfCircle_directionCircle hw]
    apply notMem_closure_angularRegion
    apply notMem_closure_circleArc p p hl hu
    left
    simpa only [Circle.angleDiff, le_refl, ↓reduceIte, sub_self] using hl

/-- The outer-cone estimate excludes an escaping sequence converging to a direction outside
the closure of the permitted angular region. -/
theorem eventually_not_mem_wedge_of_outer_cone {ω : Config} (hω : IsMetricConfig ω)
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω 0) (hRp : Rp ∈ rays ω 0)
    (hE : E ∈ rays ω 0) (hext : EndsCCW Rp E Rm)
    {N : Set Plane} (hNo : IsOpen N) (hNc : IsConnected (Metric.sphere (0 : Plane) 1 \ N))
    (hm : dir Rm ⊆ N) (hp : dir Rp ⊆ N) (hEN : ∃ e ∈ dir E, e ∉ closure N)
    {v : ℕ → ℤ × ℤ} (hesc : Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop)
    {w : Plane} (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) (hwN : w ∉ closure N) :
    ∀ᶠ k in atTop, v k ∉ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  obtain ⟨R, hR⟩ := exists_wedge_dir_mem_aux hω hRm hRp hE hext hNo hNc hm hp hEN
  have hnot : ∀ᶠ k in atTop, unitDir (v k) ∉ closure N :=
    hv.eventually (isClosed_closure.isOpen_compl.mem_nhds hwN)
  filter_upwards [hesc.eventually_gt_atTop R, hnot] with k hk hkw hmem
  have hdir := hR (v k) hmem (by simpa only [sub_zero] using hk)
  exact hkw (subset_closure (by simpa only [sub_zero] using hdir))

/-- If the boundary directions miss `w` and the exterior reference has `w` as an accumulation
direction, the back wedge eventually misses every escaping endpoint sequence converging to `w`. -/
theorem eventually_not_mem_wedge_of_reference_dir {ω : Config} (hω : IsMetricConfig ω)
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω 0) (hRp : Rp ∈ rays ω 0)
    (hE : E ∈ rays ω 0) (hext : EndsCCW Rp E Rm)
    (hmc : IsCompact (dir Rm)) (hpc : IsCompact (dir Rp)) (hmne : (dir Rm).Nonempty)
    {w : Plane} (hw : ‖w‖ = 1) (hmw : w ∉ dir Rm) (hpw : w ∉ dir Rp) (hEw : w ∈ dir E)
    {v : ℕ → ℤ × ℤ} (hesc : Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, v k ∉ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  have hSs : dir Rm ∪ dir Rp ⊆ Metric.sphere (0 : Plane) 1 := by
    rintro s (hs | hs)
    · exact mem_sphere_zero_iff_norm.mpr hs.1
    · exact mem_sphere_zero_iff_norm.mpr hs.1
  obtain ⟨N, hNo, hNc, hSN, hwN⟩ := exists_open_angular_neighborhood_avoiding
    (hmc.union hpc) (hmne.mono subset_union_left) hSs hw
    (by simpa only [mem_union, not_or] using And.intro hmw hpw)
  exact eventually_not_mem_wedge_of_outer_cone hω hRm hRp hE hext hNo hNc
    (fun _ hs => hSN (Or.inl hs)) (fun _ hs => hSN (Or.inr hs)) ⟨w, hEw, hwN⟩ hesc hv hwN

end AhlbergHoffman.A2.PartC.Barrier
