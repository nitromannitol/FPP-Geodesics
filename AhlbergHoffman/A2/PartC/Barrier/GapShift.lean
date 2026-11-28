/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.GapSelection
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.R418.Trap.Shift

/-! # Translating the event that a rooted gap contains a ray -/

@[expose] public section

open Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem exists_ray_endsCCW_iff_treeSBtw {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) :
    (∃ g ∈ rays ω x, EndsCCW a g b) ↔ ∃ g ∈ rays ω x, TreeSBtw a g b := by
  constructor
  · rintro ⟨g, hg, horder⟩
    exact ⟨g, hg, treeSBtw_of_endsCCW hω ha hg hb horder⟩
  · rintro ⟨g, hg, htree⟩
    obtain ⟨h1, h2, h3⟩ := treeSBtw_distinct_paths htree
    exact ⟨g, hg, (endsCCW_iff_treeSBtw hω ha hg hb h1 h2 h3).mpr htree⟩

theorem exists_ray_treeSBtw_latticeShift_iff {ω : Config} (z : ℤ × ℤ)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : Ga (latticeShift z ω) 0 = fun k => Ga ω z k - z)
    (hGb : Gb (latticeShift z ω) 0 = fun k => Gb ω z k - z) :
    (∃ g ∈ rays (latticeShift z ω) 0,
      TreeSBtw (Ga (latticeShift z ω) 0) g (Gb (latticeShift z ω) 0)) ↔
      ∃ g ∈ rays ω z, TreeSBtw (Ga ω z) g (Gb ω z) := by
  have henv : latticeShift z ω = R418.envAct z ω := by rw [latticeShift_eq_shift]
  constructor
  · rintro ⟨g, hg, htree⟩
    have hg' := (R418.Trap.mem_rays_envAct_iff z ω 0 g).mp (henv ▸ hg)
    have htree' : TreeSBtw (fun k => Ga (latticeShift z ω) 0 k + z)
        (fun k => g k + z) (fun k => Gb (latticeShift z ω) 0 k + z) := by
      simpa only [TreeSBtw, rayCode_add] using htree
    refine ⟨fun k => g k + z, by simpa only [zero_add] using hg', ?_⟩
    simpa only [hGa, hGb, sub_add_cancel] using htree'
  · rintro ⟨g, hg, htree⟩
    have hg' : (fun k => g k - z) ∈ rays (R418.envAct z ω) 0 := by
      apply (R418.Trap.mem_rays_envAct_iff z ω 0 (fun k => g k - z)).mpr
      simpa only [sub_add_cancel, zero_add] using hg
    have htree' : TreeSBtw (fun k => Ga ω z k - z) (fun k => g k - z)
        (fun k => Gb ω z k - z) := by
      simpa only [TreeSBtw, sub_eq_add_neg, rayCode_add] using htree
    exact ⟨fun k => g k - z, henv.symm ▸ hg', by rwa [hGa, hGb]⟩

end AhlbergHoffman.A2.PartC.Barrier
