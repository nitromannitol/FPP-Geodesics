/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# Measurability of ray membership at a selected root
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- Ray membership remains measurable when the starting point is the selected path's first vertex. -/
theorem measurableSet_mem_rays_at_start {α : Type*} [MeasurableSpace α]
    {w : α → Config} {g : α → ℕ → ℤ × ℤ} (hw : Measurable w) (hg : Measurable g) :
    MeasurableSet {z | g z ∈ rays (w z) (g z 0)} := by
  have hroot (x : ℤ × ℤ) : MeasurableSet {z | g z 0 = x ∧ g z ∈ rays (w z) x} := by
    exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp hg) measurable_const).inter
      (AhlbergHoffman.A2.PartB.Transfer.measurableSet_mem_rays hw hg x)
  have hUnion : MeasurableSet (⋃ x : ℤ × ℤ,
      {z | g z 0 = x ∧ g z ∈ rays (w z) x}) := MeasurableSet.iUnion hroot
  have hEq : {z | g z ∈ rays (w z) (g z 0)} =
      ⋃ x : ℤ × ℤ, {z | g z 0 = x ∧ g z ∈ rays (w z) x} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      exact ⟨g z 0, rfl, hz⟩
    · rintro ⟨x, hx, hr⟩
      subst x
      exact hr
  rw [hEq]
  exact hUnion

/-- A measurable canonical family can be evaluated at the first vertex of a measurable path. -/
theorem measurable_canonicalFamily_at_start {P : Measure Config}
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    Measurable (fun p : Config × (ℕ → ℤ × ℤ) => G p.1 (p.2 0)) := by
  have hFam : Measurable (fun p : Config × (ℤ × ℤ) => G p.1 p.2) :=
    measurable_from_prod_countable_left fun x => (measurable_pi_iff.mp hG.1.1) x
  exact hFam.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))

/-- Measurability of the event that a selected ray lies in the reference sector at its own root. -/
theorem measurableSet_mem_sectorRays_at_start {α : Type*} [MeasurableSpace α]
    {w : α → Config} {g FL FU : α → ℕ → ℤ × ℤ}
    (hw : Measurable w) (hg : Measurable g) (hFL : Measurable FL) (hFU : Measurable FU) :
    MeasurableSet {z | g z ∈ rays (w z) (g z 0) ∧
      EndsIcc (FL z) (FU z) (g z)} := by
  have hRay := measurableSet_mem_rays_at_start hw hg
  have hCoalL : MeasurableSet {z | Coalesce (g z) (FL z)} :=
    AhlbergHoffman.A2.PartB.Transfer.measurableSet_coalesce hg hFL
  have hCoalU : MeasurableSet {z | Coalesce (g z) (FU z)} :=
    AhlbergHoffman.A2.PartB.Transfer.measurableSet_coalesce hg hFU
  have hCCW : MeasurableSet {z | EndsCCW (FL z) (g z) (FU z)} :=
    AhlbergHoffman.A2.PartB.Transfer.measurableSet_endsCCW hFL hg hFU
  have hIcc : MeasurableSet {z | EndsIcc (FL z) (FU z) (g z)} := by
    change MeasurableSet {z | Coalesce (g z) (FL z) ∨ Coalesce (g z) (FU z) ∨
      EndsCCW (FL z) (g z) (FU z)}
    exact hCoalL.union (hCoalU.union hCCW)
  exact hRay.inter hIcc

end AhlbergHoffman.A2.PartB.GapSetAux
