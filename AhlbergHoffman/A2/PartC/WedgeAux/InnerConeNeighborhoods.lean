/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeAngles

/-! # Separating compact sets of directions by open angular neighborhoods -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.InnerCone

def angularRegion (O : Set Circle) : Set Plane := {v | v ≠ 0 ∧ directionCircle v ∈ O}

theorem isOpen_angularRegion {O : Set Circle} (hO : IsOpen O) : IsOpen (angularRegion O) := by
  have hc : ContinuousOn directionCircle ({0}ᶜ : Set Plane) := fun v hv =>
    (continuousAt_directionCircle hv).continuousWithinAt
  exact hc.isOpen_inter_preimage isClosed_singleton.isOpen_compl hO

theorem sphere_diff_angularRegion (O : Set Circle) :
    Metric.sphere (0 : Plane) 1 \ angularRegion O = planeOfCircle '' Oᶜ := by
  ext v
  constructor
  · rintro ⟨hv, hnot⟩
    have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := by intro he; simp only [he, norm_zero] at hn; norm_num at hn
    exact ⟨directionCircle v, fun h => hnot ⟨hv0, h⟩, planeOfCircle_directionCircle hn⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.mpr (norm_planeOfCircle q), ?_⟩
    rintro ⟨-, h⟩
    rw [directionCircle_planeOfCircle] at h
    exact hq h

theorem notMem_closure_angularRegion {O : Set Circle} {q : Circle}
    (hq : q ∉ closure O) : planeOfCircle q ∉ closure (angularRegion O) := by
  intro h
  have hne : planeOfCircle q ≠ 0 := by
    intro he
    have hn := norm_planeOfCircle q
    rw [he, norm_zero] at hn
    norm_num at hn
  have hmap := mem_closure_image (continuousAt_directionCircle hne) h
  have hsub : directionCircle '' angularRegion O ⊆ O := by
    rintro s ⟨v, hv, rfl⟩
    exact hv.2
  have hmem := closure_mono hsub hmap
  rw [directionCircle_planeOfCircle] at hmem
  exact hq hmem

/-- A compact subset of a strict circular interval has an open angular neighborhood with
connected circle complement, whose closure misses both endpoints. -/
theorem exists_open_angular_neighborhood {S : Set Circle} (hSc : IsCompact S)
    (hSne : S.Nonempty) {p q : Circle} (hord : ∀ s ∈ S, ArgCCW p s q) :
    ∃ N : Set Plane, IsOpen N ∧ IsConnected (Metric.sphere (0 : Plane) 1 \ N) ∧
      planeOfCircle '' S ⊆ N ∧ planeOfCircle p ∉ closure N ∧ planeOfCircle q ∉ closure N := by
  have hp (s : Circle) (hs : s ∈ S) : s ≠ p := by
    intro he
    have h := (argCCW_iff_angleDiff.mp (hord s hs)).1
    simp only [he, Circle.angleDiff, le_refl, ↓reduceIte, sub_self, lt_self_iff_false] at h
  have hc : ContinuousOn (Circle.angleDiff p) S := fun s hs =>
    (continuousAt_angleDiff p s (hp s hs)).continuousWithinAt
  obtain ⟨sm, hsm, hm⟩ := hSc.exists_isMinOn hSne hc
  obtain ⟨sM, hsM, hM⟩ := hSc.exists_isMaxOn hSne hc
  have hmin := argCCW_iff_angleDiff.mp (hord sm hsm)
  have hmax := argCCW_iff_angleDiff.mp (hord sM hsM)
  let l := Circle.angleDiff p sm / 2
  let u := (Circle.angleDiff p sM + Circle.angleDiff p q) / 2
  have hl : 0 < l := by dsimp [l]; linarith only [hmin.1]
  have hlu : l < u := by
    have hle : Circle.angleDiff p sm ≤ Circle.angleDiff p sM := hm hsM
    dsimp [l, u]
    linarith only [hmin.1, hmax.2, hle]
  have huq : u < Circle.angleDiff p q := by dsimp [u]; linarith only [hmax.2]
  have hu : u < 2 * Real.pi := huq.trans (Circle.angleDiff_lt_two_pi p q)
  let O := circleArc p l u
  refine ⟨angularRegion O, isOpen_angularRegion (isOpen_circleArc p l u), ?_, ?_, ?_, ?_⟩
  · rw [sphere_diff_angularRegion]
    exact (isConnected_compl_circleArc p hl hlu hu).image _ continuous_planeOfCircle.continuousOn
  · rintro v ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · intro he
      have hn := norm_planeOfCircle s
      rw [he, norm_zero] at hn
      norm_num at hn
    · rw [directionCircle_planeOfCircle]
      have hlow : Circle.angleDiff p sm ≤ Circle.angleDiff p s := hm hs
      have hhigh : Circle.angleDiff p s ≤ Circle.angleDiff p sM := hM hs
      exact ⟨hp s hs, by dsimp [l]; linarith only [hlow, hmin.1],
        by dsimp [u]; linarith only [hhigh, hmax.2]⟩
  · apply notMem_closure_angularRegion
    apply notMem_closure_circleArc p p hl hu
    left
    simpa only [Circle.angleDiff, le_refl, ↓reduceIte, sub_self] using hl
  · exact notMem_closure_angularRegion (notMem_closure_circleArc p q hl hu (Or.inr huq))

theorem coe_directionCircle {v : Plane} (hv : ‖v‖ = 1) :
    (directionCircle v : ℂ) = complexOfPlane v := by
  have h := congrArg complexOfPlane (planeOfCircle_directionCircle hv)
  simpa only [planeOfCircle, LinearIsometryEquiv.apply_symm_apply] using h

theorem exists_open_angular_neighborhood_plane {S : Set Plane} (hSc : IsCompact S)
    (hSne : S.Nonempty) (hSs : S ⊆ Metric.sphere (0 : Plane) 1)
    {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hord : ∀ s ∈ S, ArgCCW (complexOfPlane p) (complexOfPlane s) (complexOfPlane q)) :
    ∃ N : Set Plane, IsOpen N ∧ IsConnected (Metric.sphere (0 : Plane) 1 \ N) ∧
      S ⊆ N ∧ p ∉ closure N ∧ q ∉ closure N := by
  have hnorm (s : Plane) (hs : s ∈ S) : ‖s‖ = 1 := mem_sphere_zero_iff_norm.mp (hSs hs)
  have hc : ContinuousOn directionCircle S := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_directionCircle
    intro he
    have hn := hnorm s hs
    rw [he, norm_zero] at hn
    norm_num at hn
  have hdirOrder : ∀ s ∈ directionCircle '' S,
      ArgCCW (directionCircle p) s (directionCircle q) := by
    rintro s ⟨v, hv, rfl⟩
    rw [coe_directionCircle hp, coe_directionCircle hq, coe_directionCircle (hnorm v hv)]
    exact hord v hv
  obtain ⟨N, hNo, hNc, hSN, hpN, hqN⟩ :=
    exists_open_angular_neighborhood (hSc.image_of_continuousOn hc) (hSne.image directionCircle) hdirOrder
  rw [planeOfCircle_directionCircle hp] at hpN
  rw [planeOfCircle_directionCircle hq] at hqN
  refine ⟨N, hNo, hNc, ?_, hpN, hqN⟩
  intro v hv
  apply hSN
  exact ⟨directionCircle v, mem_image_of_mem directionCircle hv, planeOfCircle_directionCircle (hnorm v hv)⟩

end AhlbergHoffman.A2.PartC.InnerCone
