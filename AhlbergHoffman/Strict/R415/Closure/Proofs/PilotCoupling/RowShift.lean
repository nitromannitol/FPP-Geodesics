/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.RowCoupling
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.KernelShift
import Mathlib.Tactic

/-! # The completed row shift on coordinates and product kernels

`T = completedRowShift I w o q` reads the weight at `(k, e)` from `(k', e + z)` (`k'` the
re-paired key), the seed of `(r, i)` from `(r + z, i + z)`, and the phase at `(v, x)` from the
same key, with value lowered by `ρ = q mod m` (`rowShift_inl`, `rowShift_seed`,
`rowShift_phase`). The re-pairing is an involution (`completedWeightKey_neg`), so `T` is a
measurable equivalence (`rowShiftEquiv`), and it commutes with merges along the inverse
relabeling (`merge_rowShift`). Hence a product kernel at `T ω` is the kernel at `ω` of the
shifted function on the relabeled coordinates (`signedKernel_rowShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The row vector -/

theorem transverse_eq_rev (o : Fin 2) : Gauges.transverse o = o.rev := by
  fin_cases o <;> rfl

/-- With the phase divisibility the row vector is exactly `q` phase steps. -/
theorem rowVector_eq (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o) (q : ℤ) :
    rowVector I o q = q • Recipes.Primary.phaseStep I o := by
  have hw : I.periods (Gauges.transverse o) = Recipes.Primary.wallPeriod I o := by
    rw [transverse_eq_rev]
    rfl
  apply Prod.ext
  · change q * (I.periods (Gauges.transverse o)).1 / ((I.plan.phaseSize : ℕ) : ℤ) =
      q * ((Recipes.Primary.wallPeriod I o).1 / ((I.plan.phaseSize : ℕ) : ℤ))
    rw [hw]
    exact Int.mul_ediv_assoc q h.1
  · change q * (I.periods (Gauges.transverse o)).2 / ((I.plan.phaseSize : ℕ) : ℤ) =
      q * ((Recipes.Primary.wallPeriod I o).2 / ((I.plan.phaseSize : ℕ) : ℤ))
    rw [hw]
    exact Int.mul_ediv_assoc q h.2

/-! ### The row shift on coordinates -/

theorem rowShift_inl (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (k : Option WorldKey) (e : Edge) :
    completedRowShift I w o q ω (.inl (k, e)) =
      ω (.inl (completedWeightKey (Gauges.retained I w) w (rowVector I o q) e k,
        Bridge.edgeShift (rowVector I o q) e)) := rfl

theorem rowShift_seed (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index) :
    completedRowShift I w o q ω (.inr (.inl (r, i))) =
      ω (.inr (.inl (copyShift KeyShift.fixed (rowVector I o q) r,
        I.U.shift (rowVector I o q) i))) := rfl

theorem rowShift_phase (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (v : WorldKey) (x : ℤ × ℤ) :
    completedRowShift I w o q ω (.inr (.inr (v, x))) =
      (finCycle (rowResidue I q)).symm (ω (.inr (.inr (v, x)))) := by
  change (finCycle (rowResidue I q)).symm
    (ω (.inr (.inr (v, x + -rowVector I o q + rowVector I o q)))) = _
  rw [neg_add_cancel_right]

/-- The completed environment is read from the weights alone, which the phase maps keep. -/
theorem environment_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (T : Set Edge)
    (v : WorldKey) (ω : I.Ω) :
    World.environment T v (completedRowShift I w o q ω) =
      World.environment T v (completedLatticeShift I w (rowVector I o q) ω) := rfl

theorem seeds_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index) :
    World.seeds r (completedRowShift I w o q ω) i =
      World.seeds (copyShift KeyShift.fixed (rowVector I o q) r) ω
        (I.U.shift (rowVector I o q) i) := rfl

theorem phases_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (v : WorldKey) (x : ℤ × ℤ) :
    World.phases v (completedRowShift I w o q ω) x =
      (finCycle (rowResidue I q)).symm (World.phases v ω x) :=
  rowShift_phase I w o q ω v x

/-! ### The inverse shift -/

theorem edgeShift_neg_apply' (z : ℤ × ℤ) (e : Edge) :
    Bridge.edgeShift z (Bridge.edgeShift (-z) e) = e := by
  simpa only [neg_neg] using edgeShift_neg_apply (-z) e

/-- The re-pairing of keys is undone by the re-pairing of the opposite shift. -/
theorem completedWeightKey_neg (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge)
    (k : Option WorldKey) :
    completedWeightKey T w z (Bridge.edgeShift (-z) e) (completedWeightKey T w (-z) e k) = k := by
  have hc : (Bridge.edgeShift (-z) e ∈ T ↔ Bridge.edgeShift z (Bridge.edgeShift (-z) e) ∈ T) ↔
      (e ∈ T ↔ Bridge.edgeShift (-z) e ∈ T) := by
    rw [edgeShift_neg_apply']
    exact Iff.comm
  unfold completedWeightKey
  by_cases h : (e ∈ T ↔ Bridge.edgeShift (-z) e ∈ T)
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]
    rcases k with _ | v
    · simp
    · by_cases hv : v = w
      · subst hv
        simp
      · simp [hv]

theorem completedWeightKey_neg' (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge)
    (k : Option WorldKey) :
    completedWeightKey T w (-z) (Bridge.edgeShift z e) (completedWeightKey T w z e k) = k := by
  simpa only [neg_neg] using completedWeightKey_neg T w (-z) e k

/-- The inverse of the row shift. -/
def rowShiftInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) : I.Ω → I.Ω :=
  completedLatticeShift I w (-rowVector I o q) ∘ phaseSiteShift I (fun _ => rowVector I o q) ∘
    phaseMap I (fun _ => finCycle (rowResidue I q))

theorem rowShiftInv_inl (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (k : Option WorldKey) (e : Edge) :
    rowShiftInv I w o q ω (.inl (k, e)) =
      ω (.inl (completedWeightKey (Gauges.retained I w) w (-rowVector I o q) e k,
        Bridge.edgeShift (-rowVector I o q) e)) := rfl

theorem rowShiftInv_seed (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index) :
    rowShiftInv I w o q ω (.inr (.inl (r, i))) =
      ω (.inr (.inl (copyShift KeyShift.fixed (-rowVector I o q) r,
        I.U.shift (-rowVector I o q) i))) := rfl

theorem rowShiftInv_phase (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω)
    (v : WorldKey) (x : ℤ × ℤ) :
    rowShiftInv I w o q ω (.inr (.inr (v, x))) =
      finCycle (rowResidue I q) (ω (.inr (.inr (v, x)))) := by
  change finCycle (rowResidue I q)
    (ω (.inr (.inr (v, x + -rowVector I o q + rowVector I o q)))) = _
  rw [neg_add_cancel_right]

theorem rowShiftInv_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω) :
    rowShiftInv I w o q (completedRowShift I w o q ω) = ω := by
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x⟩)
  · rw [rowShiftInv_inl, rowShift_inl, edgeShift_neg_apply', completedWeightKey_neg]
  · rw [rowShiftInv_seed, rowShift_seed]
    have h1 : copyShift KeyShift.fixed (rowVector I o q)
        (copyShift KeyShift.fixed (-rowVector I o q) r) = r := by
      simpa only [neg_neg] using copyShift_neg_apply KeyShift.fixed (-rowVector I o q) r
    have h2 : I.U.shift (rowVector I o q) (I.U.shift (-rowVector I o q) i) = i := by
      simpa only [neg_neg] using shift_neg_apply I.U (-rowVector I o q) i
    rw [h1, h2]
  · rw [rowShiftInv_phase, rowShift_phase]
    exact (finCycle (rowResidue I q)).apply_symm_apply _

theorem rowShift_rowShiftInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (ω : I.Ω) :
    completedRowShift I w o q (rowShiftInv I w o q ω) = ω := by
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x⟩)
  · rw [rowShift_inl, rowShiftInv_inl, edgeShift_neg_apply, completedWeightKey_neg']
  · rw [rowShift_seed, rowShiftInv_seed, copyShift_neg_apply, shift_neg_apply]
  · rw [rowShift_phase, rowShiftInv_phase]
    exact (finCycle (rowResidue I q)).symm_apply_apply _

theorem measurable_completedLatticeShift (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    Measurable (completedLatticeShift I w z) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x⟩) <;> exact measurable_pi_apply _

theorem measurable_phaseMap' (I : Run P p S)
    (e : (WorldKey × (ℤ × ℤ)) → Equiv.Perm (Fin (I.plan.phaseSize : ℕ))) :
    Measurable (phaseMap I e) := by
  have hm (i : I.Coord) : Measurable (phaseSampleMap I e i) := by
    rcases i with _ | _ | k
    · exact measurable_id
    · exact measurable_id
    · change Measurable (e k)
      exact measurable_of_finite _
  exact measurable_pi_iff.mpr fun i => (hm i).comp (measurable_pi_apply i)

theorem measurable_phaseSiteShift' (I : Run P p S) (v : WorldKey → ℤ × ℤ) :
    Measurable (phaseSiteShift I v) :=
  measurable_pi_iff.mpr fun i => (phaseSiteCast I v i).measurable.comp (measurable_pi_apply _)

theorem measurable_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) :
    Measurable (completedRowShift I w o q) :=
  (measurable_phaseMap' I _).comp
    ((measurable_phaseSiteShift' I _).comp (measurable_completedLatticeShift I w _))

theorem measurable_rowShiftInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) :
    Measurable (rowShiftInv I w o q) :=
  (measurable_completedLatticeShift I w _).comp
    ((measurable_phaseSiteShift' I _).comp (measurable_phaseMap' I _))

/-- The row shift as a measurable equivalence. -/
def rowShiftEquiv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) : I.Ω ≃ᵐ I.Ω where
  toFun := completedRowShift I w o q
  invFun := rowShiftInv I w o q
  left_inv := rowShiftInv_rowShift I w o q
  right_inv := rowShift_rowShiftInv I w o q
  measurable_toFun := measurable_rowShift I w o q
  measurable_invFun := measurable_rowShiftInv I w o q

/-! ### Merges and kernels -/

/-- The coordinate relabeling inverse to the one read by the row shift. -/
def rowCoordInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) : I.Coord → I.Coord
  | .inl (k, e) => .inl (completedWeightKey (Gauges.retained I w) w (-rowVector I o q) e k,
      Bridge.edgeShift (-rowVector I o q) e)
  | .inr (.inl (r, i)) => .inr (.inl (copyShift KeyShift.fixed (-rowVector I o q) r,
      I.U.shift (-rowVector I o q) i))
  | .inr (.inr v) => .inr (.inr v)

theorem merge_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (A : Set I.Coord)
    (x y : I.Ω) :
    Access.merge A (completedRowShift I w o q x) (completedRowShift I w o q y) =
      completedRowShift I w o q (Access.merge {i | rowCoordInv I w o q i ∈ A} x y) := by
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x'⟩)
  · have hi : rowCoordInv I w o q
        (.inl (completedWeightKey (Gauges.retained I w) w (rowVector I o q) e k,
          Bridge.edgeShift (rowVector I o q) e)) = .inl (k, e) := by
      simp only [rowCoordInv, edgeShift_neg_apply, completedWeightKey_neg']
    by_cases h : (Sum.inl (k, e) : I.Coord) ∈ A <;>
      simp only [Access.merge, rowShift_inl, mem_ofPred_eq, hi, h, ↓reduceIte] <;> rfl
  · have hi : rowCoordInv I w o q (.inr (.inl (copyShift KeyShift.fixed (rowVector I o q) r,
        I.U.shift (rowVector I o q) i))) = .inr (.inl (r, i)) := by
      simp only [rowCoordInv, copyShift_neg_apply, shift_neg_apply]
    by_cases h : (Sum.inr (Sum.inl (r, i)) : I.Coord) ∈ A <;>
      simp only [Access.merge, rowShift_seed, mem_ofPred_eq, hi, h, ↓reduceIte] <;> rfl
  · have hi : rowCoordInv I w o q (.inr (.inr (v, x'))) = .inr (.inr (v, x')) := rfl
    by_cases h : (Sum.inr (Sum.inr (v, x')) : I.Coord) ∈ A <;>
      simp only [Access.merge, rowShift_phase, mem_ofPred_eq, hi, h, ↓reduceIte] <;> rfl

section Kernels

variable {F : Measure ℝ≥0}

/-- **A product kernel at the row-shifted sample** is the kernel of the shifted function on the
relabeled coordinates. -/
theorem signedKernel_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ)
    (hmp : MeasurePreserving (completedRowShift I w o q) (I.Q F) (I.Q F))
    (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω) :
    Access.signedKernel (I.Q F) A f (completedRowShift I w o q ω) =
      Access.signedKernel (I.Q F) {i | rowCoordInv I w o q i ∈ A}
        (fun ω' => f (completedRowShift I w o q ω')) ω := by
  have hmp' : MeasurePreserving (rowShiftEquiv I w o q) (I.Q F) (I.Q F) := hmp
  unfold Access.signedKernel
  rw [← hmp'.integral_comp' (fun y => f (Access.merge A (completedRowShift I w o q ω) y))]
  congr 1
  funext y
  exact congrArg f (merge_rowShift I w o q A ω y)

end Kernels

theorem phaseCoordinates_rowCoordInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) :
    {i | rowCoordInv I w o q i ∈ Fields.phaseCoordinates (I := I)} =
      Fields.phaseCoordinates (I := I) := by
  ext i
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x⟩)
  · simp [rowCoordInv, Fields.phaseCoordinates]
  · simp [rowCoordInv, Fields.phaseCoordinates]
  · exact ⟨fun _ => ⟨v, x, rfl⟩, fun _ => ⟨v, x, rfl⟩⟩

/-- Spatial primitives are moved back by the row vector. -/
theorem primitiveLocation_rowCoordInv (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ)
    (i : I.Coord) (hi : i ∉ Fields.phaseCoordinates (I := I)) :
    Gauges.primitiveLocation I (rowCoordInv I w o q i) =
      Gauges.primitiveLocation I i + toPlane (-rowVector I o q) := by
  rcases i with ⟨k, e⟩ | (⟨r, i⟩ | ⟨v, x⟩)
  · simp only [rowCoordInv, Gauges.primitiveLocation]
    rw [Bridge.coe_edgeShift]
    generalize (e : Sym2 (ℤ × ℤ)) = s
    induction s using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk, R418.toPlane_add]
      module
  · simp only [rowCoordInv, Gauges.primitiveLocation, I.U.location_shift]
  · exact absurd ⟨v, x, rfl⟩ hi

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
