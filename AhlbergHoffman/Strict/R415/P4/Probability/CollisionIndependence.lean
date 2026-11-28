/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeNeighbors
public import AhlbergHoffman.Strict.R415.P4.Probability.Collisions
public import AhlbergHoffman.Strict.R415.P4.Probability.Supports
import Mathlib.Tactic

/-! # Mutual independence of collision observations within finitely many classes -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

theorem measurable_collisionValue_local {Ω ι : Type*} [MeasurableSpace Ω]
    (Y : ι → Ω → ℝ≥0) (N : ι → Finset ι) (z : ι)
    (hz : Measurable (Y z)) (hN : ∀ w ∈ N z, Measurable (Y w)) :
    Measurable (collisionValue Y N z) := by
  classical
  have heq : {ω | ∃ w ∈ N z, Y z ω ≤ Y w ω} =
      ⋃ w ∈ N z, {ω | Y z ω ≤ Y w ω} := by ext ω; simp
  have hm : MeasurableSet {ω | ∃ w ∈ N z, Y z ω ≤ Y w ω} := by
    rw [heq]
    exact (N z).measurableSet_biUnion (fun w hw => measurableSet_le hz (hN w hw))
  exact hz.piecewise hm measurable_const

/-- The finite partition depends only on the lattice and radius. Arbitrary
iid laws, including atoms, give mutually independent collision values
within each class. -/
theorem collision_independence_partition
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {R : ℝ} (hR : 0 ≤ R) :
    ∃ q : ℕ+, ∃ col : Λ → Fin (q : ℕ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ Y : Λ → Ω → ℝ≥0,
      (∀ z, Measurable (Y z)) → iIndepFun Y Q → ∀ r : Fin (q : ℕ),
      iIndepFun (fun z : {z : Λ // col z = r} => collisionValue Y (latticeNeighbors Λ R) z) Q := by
  classical
  obtain ⟨q,col,hdisj⟩ := lattice_disjoint_neighborhoods Λ R
  refine ⟨q,col,fun {Ω} mΩ Q _ Y hY hind r => ?_⟩
  let m : Λ → MeasurableSpace Ω := fun z => MeasurableSpace.comap (Y z) inferInstance
  have hm : ∀ z, m z ≤ mΩ := fun z => (hY z).comap_le
  have hi : iIndep m Q := by
    exact (iIndepFun_iff_iIndep (fun _ => inferInstance) Y Q).1 hind
  let S (z : {z : Λ // col z = r}) : Set Λ := {w | ‖(w : Plane)-z.val‖ ≤ R}
  apply iIndepFun_of_disjoint_supports m hm hi S (hdisj r)
  intro z
  have hloc (w : Λ) (hw : w ∈ S z) :
      Measurable[⨆ i ∈ S z, m i] (Y w) :=
    measurable_iff_comap_le.2 (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  apply @measurable_collisionValue_local Ω Λ (⨆ i ∈ S z, m i) Y (latticeNeighbors Λ R) z
  · exact hloc z (by change ‖(z.val : Plane)-z.val‖ ≤ R; simpa only [sub_self,norm_zero] using hR)
  · intro w hw
    exact hloc w ((mem_latticeNeighbors Λ R z w).1 hw).2

end AhlbergHoffman.Strict.R415.P4
