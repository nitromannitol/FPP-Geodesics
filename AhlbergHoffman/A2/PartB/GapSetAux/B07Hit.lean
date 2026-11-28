/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.GapRayClass
public import AhlbergHoffman.A2.PartA.CommonDirAux
public import AhlbergHoffman.A2.PartA.DirAux

/-!
# Angular hitting sets of rays

`hitSet O` is the set of paths whose direction set meets `O`. For open `O` it is Borel, it is invariant
under translation of rays and under coalescence.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.B07

/-- The paths whose direction set meets `O`. -/
def hitSet (O : Set Plane) : Set (ℕ → ℤ × ℤ) := {g | (dir g ∩ O).Nonempty}

theorem unitDir_ne_zero {z : ℤ × ℤ} (h : unitDir z ≠ 0) : z ≠ 0 := by
  rintro rfl
  apply h
  simp [unitDir, Shape.toPlane_zero]

theorem hitSet_iff {O : Set Plane} (hO : IsOpen O) (g : ℕ → ℤ × ℤ) :
    g ∈ hitSet O ↔ ∃ W ∈ TopologicalSpace.countableBasis Plane, closure W ⊆ O ∧
      ∃ᶠ k in atTop, g k ≠ 0 ∧ unitDir (g k) ∈ closure W := by
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, huO⟩
    obtain ⟨t, ht, htc, htO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds huO)
    obtain ⟨W, hW, huW, hWt⟩ :=
      (TopologicalSpace.isBasis_countableBasis Plane).mem_nhds_iff.1 ht
    refine ⟨W, hW, (closure_minimal hWt htc).trans htO, ?_⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hn : W ∩ {v | v ≠ 0} ∈ 𝓝 u :=
      Filter.inter_mem (((TopologicalSpace.isBasis_countableBasis Plane).isOpen hW).mem_nhds huW)
        (isOpen_ne.mem_nhds hu0)
    have := (mapClusterPt_iff_frequently.1 hu2) _ hn
    refine this.mono fun k hk => ⟨unitDir_ne_zero hk.2, subset_closure hk.1⟩
  · rintro ⟨W, -, hWO, hfreq⟩
    have hS : IsCompact (closure W ∩ Metric.sphere (0 : Plane) 1) :=
      (isCompact_sphere (0 : Plane) 1).inter_left isClosed_closure
    set f : ℕ → Plane := fun k => unitDir (g k) with hf
    have hfr : ∃ᶠ k in atTop, f k ∈ closure W ∩ Metric.sphere (0 : Plane) 1 :=
      hfreq.mono fun k hk => ⟨hk.2, by
        rw [mem_sphere_zero_iff_norm]; exact R418.Sector.norm_unitDir hk.1⟩
    have : (atTop ⊓ 𝓟 {k | f k ∈ closure W ∩ Metric.sphere (0 : Plane) 1}).NeBot :=
      Filter.frequently_iff_neBot.1 hfr
    obtain ⟨u, hu, hcl⟩ := hS.exists_mapClusterPt (f := atTop ⊓ 𝓟 {k | f k ∈ closure W ∩
      Metric.sphere (0 : Plane) 1}) (u := f)
      (tendsto_principal.2 (mem_inf_of_right (mem_principal_self _)))
    exact ⟨u, ⟨mem_sphere_zero_iff_norm.1 hu.2, hcl.mono inf_le_left⟩, hWO hu.1⟩

theorem measurableSet_hitSet {O : Set Plane} (hO : IsOpen O) : MeasurableSet (hitSet O) := by
  have h : hitSet O = ⋃ W ∈ TopologicalSpace.countableBasis Plane, ⋃ (_ : closure W ⊆ O),
      ⋂ N : ℕ, ⋃ k ≥ N, {g : ℕ → ℤ × ℤ | g k ≠ 0 ∧ unitDir (g k) ∈ closure W} := by
    ext g
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    rw [show g ∈ hitSet O ↔ _ from hitSet_iff hO g]
    refine exists_congr fun W => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Filter.frequently_atTop]
  rw [h]
  refine MeasurableSet.biUnion (TopologicalSpace.countable_countableBasis Plane) fun W _ => ?_
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun N => ?_
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  exact (MeasurableSet.of_discrete (s := {z : ℤ × ℤ | z ≠ 0 ∧
    unitDir z ∈ closure W})).preimage (measurable_pi_apply k)

end AhlbergHoffman.A2.PartB.B07
