/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedLocality
public import AhlbergHoffman.Strict.Roads.BlockTracking
public import AhlbergHoffman.Strict.Roads.BlockRecordLocality
public import AhlbergHoffman.Strict.Roads.BlockPeriod
public import AhlbergHoffman.Strict.Roads.FiniteRegion

/-! # The covariant rule obtained from the confined first minima -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

variable (V : Finset (ℤ × ℤ)) (z : ℤ × ℤ) [Nonempty (RestrictedPath V 0 z)]

def restrictedPatches (ω : Config) (k : ℤ) : grid.Walk 0 z :=
  (restrictedMinimum V 0 z (ω ∘ Bridge.edgeShift (k • z))).val

def restrictedPatchWalk (hz : z ≠ 0) (m : ℕ+) (ω : Config) : ParametrizedWalk :=
  scaleClock (concatenatedWalk hz (restrictedPatches V z ω)) m

local instance (w : ℤ × ℤ) : MeasurableSpace (grid.Walk 0 w) := ⊤

theorem measurable_restrictedPatches (k : ℤ) : Measurable (fun ω => restrictedPatches V z ω k) := by
  classical
  let : MeasurableSpace (RestrictedPath V 0 z) := ⊤
  have hs : Measurable (restrictedMinimum V 0 z) := by
    apply measurable_to_countable'
    intro path
    exact measurableSet_restrictedMinimum_eq V 0 z path
  have hshift : Measurable (fun ω : Config => ω ∘ Bridge.edgeShift (k • z)) :=
    Measurable.of_eval (fun e => measurable_pi_apply _)
  exact ((measurable_of_countable (fun path : RestrictedPath V 0 z => path.val)).comp hs).comp hshift

theorem measurable_restrictedPatchWalk (hz : z ≠ 0) (m : ℕ+) :
    Measurable (fun ω => (restrictedPatchWalk V z hz m ω).val) :=
  measurable_scaleClock (measurable_concatenatedWalk hz (measurable_restrictedPatches V z)) m

theorem restrictedPatches_mem (ω : Config) (k : ℤ) {x : ℤ × ℤ}
    (hx : x ∈ (restrictedPatches V z ω k).support) : x ∈ V :=
  (restrictedMinimum V 0 z (ω ∘ Bridge.edgeShift (k • z))).property.2 x hx

theorem restrictedPatches_shift (ω : Config) (j k : ℤ) :
    restrictedPatches V z (ω ∘ Bridge.edgeShift (k • z)) j = restrictedPatches V z ω (j + k) := by
  apply congrArg (fun ω => (restrictedMinimum V 0 z ω).val)
  funext e
  change ω (Bridge.edgeShift (k • z) (Bridge.edgeShift (j • z) e)) =
    ω (Bridge.edgeShift ((j + k) • z) e)
  rw [show (j + k) • z = k • z + j • z by module, Bridge.edgeShift_add, Equiv.Perm.mul_apply]

theorem restrictedPatchWalk_reindex (hz : z ≠ 0) (m : ℕ+) (ω : Config) (k : ℤ) :
    ∃ K : ℤ,
      (∀ j : ℤ, (restrictedPatchWalk V z hz m ω).1.1 (j + K) =
        (restrictedPatchWalk V z hz m (ω ∘ Bridge.edgeShift (k • z))).1.1 j + k • z) ∧
      ∀ u : ℝ, (restrictedPatchWalk V z hz m ω).1.2 (u + K) =
        (restrictedPatchWalk V z hz m (ω ∘ Bridge.edgeShift (k • z))).1.2 u + (k : ℝ) / m := by
  have hπ : ∀ j, restrictedPatches V z ω (j + k) =
      restrictedPatches V z (ω ∘ Bridge.edgeShift (k • z)) j :=
    fun j => (restrictedPatches_shift V z ω j k).symm
  refine ⟨blockStart (patchLengths hz (restrictedPatches V z ω)) k, ?_, ?_⟩
  · intro j
    exact blockVertex_reindex hz k hπ j
  · intro u
    change blockClock (patchLengths hz (restrictedPatches V z ω))
      (u + blockStart (patchLengths hz (restrictedPatches V z ω)) k) / m = _
    have hl : ∀ j, patchLengths hz (restrictedPatches V z ω) (j + k) =
        patchLengths hz (restrictedPatches V z (ω ∘ Bridge.edgeShift (k • z))) j := by
      intro j
      apply Subtype.ext
      exact congrArg SimpleGraph.Walk.length (hπ j)
    rw [blockClock_reindex k hl]
    change (blockClock (patchLengths hz (restrictedPatches V z (ω ∘ Bridge.edgeShift (k • z)))) u +
      (k : ℝ)) / m = blockClock (patchLengths hz (restrictedPatches V z (ω ∘ Bridge.edgeShift (k • z)))) u / m +
        (k : ℝ) / m
    ring

theorem measurable_restrictedPatches_cylinder (S : Set Edge) (k : ℤ)
    (hS : ∀ e ∈ regionEdges V, Bridge.edgeShift (k • z) e ∈ S) :
    Measurable[cylinderEvents S] (fun ω => restrictedPatches V z ω k) := by
  classical
  let : MeasurableSpace (RestrictedPath V 0 z) := ⊤
  have hsnormal : Measurable (restrictedMinimum V 0 z) := by
    apply measurable_to_countable'
    intro path
    exact measurableSet_restrictedMinimum_eq V 0 z path
  have hs : Measurable[cylinderEvents (regionEdges V)] (restrictedMinimum V 0 z) :=
    Shape.measurable_cylinderEvents_of_dependsOn hsnormal (restrictedMinimum_dependsOn V 0 z)
  have hshift : Measurable[cylinderEvents S, cylinderEvents (regionEdges V)]
      (fun ω : Config => ω ∘ Bridge.edgeShift (k • z)) := by
    let : MeasurableSpace Config := cylinderEvents S
    apply measurable_cylinderEvents_iff.2
    intro e he
    exact measurable_cylinderEvent_apply (hS e he)
  exact ((measurable_of_countable (fun path : RestrictedPath V 0 z => path.val)).comp hs).comp hshift

theorem measurable_restrictedPatchRecord_cylinder (hz : z ≠ 0) (m : ℕ+)
    (S : Set Edge) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ k ∈ Finset.Icc ⌊a * m⌋ ⌊b * m⌋,
      ∀ e ∈ regionEdges V, Bridge.edgeShift (k • z) e ∈ S) :
    Measurable[cylinderEvents S, borel _]
      (fun ω => roadRecord (restrictedPatchWalk V z hz m ω) a b hab) := by
  let : MeasurableSpace Config := cylinderEvents S
  have π₀ := (Classical.choice (inferInstance : Nonempty (RestrictedPath V 0 z))).val
  exact measurable_roadRecord_scaledConcatenated hz π₀ m hab
    (fun k hk => measurable_restrictedPatches_cylinder V z S k (hS k hk))

end AhlbergHoffman.Strict.Roads
