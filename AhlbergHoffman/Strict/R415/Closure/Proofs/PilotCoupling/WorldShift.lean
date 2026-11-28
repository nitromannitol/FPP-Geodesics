/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowShift
import Mathlib.Tactic

/-! # A coupling of two completed worlds

`worldSwap I W0 W1 v` reads every coordinate translated by `v`, with the world keys `W0` and `W1`
exchanged. On an edge whose retained membership differs between `W0` (at `e`) and `W1`
(at `e + v`), the original weight and the private weight of `W1` are re-paired.
Then the completed environment of `W0` at `M ω` is that of `W1` at `ω`, translated by `v`.
The seeds of a `W0` copy are those of the exchanged copy moved by `v`, and the phases of `W0` are
those of `W1` at the translated sites (`environment_worldSwap`, `seeds_worldSwap`,
`phases_worldSwap`). It is a measure-preserving relabeling of coordinates
(`measurePreserving_worldSwap`), invertible (`worldSwapEquiv`), so product kernels transport
along the inverse relabeling (`signedKernel_worldSwap`). Spatial primitives move back by `v`. Each comparison world is an independent completion of the same law.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Keys -/

/-- Exchange the private keys of `W0` and `W1`. -/
def swapKey (W0 W1 : WorldKey) (k : Option WorldKey) : Option WorldKey :=
  Option.map (Equiv.swap W0 W1) k

/-- Re-pair the original weight and the private weight of `W1` on an edge whose retained
membership differs between `W0` at `e` and `W1` at `e + v`. -/
def repairKey (T0 T1 : Set Edge) (W1 : WorldKey) (v : ℤ × ℤ) (e : Edge) (k : Option WorldKey) :
    Option WorldKey :=
  if (e ∈ T0 ↔ Bridge.edgeShift v e ∈ T1) then k
  else if k = none then some W1 else if k = some W1 then none else k

theorem swapKey_swapKey (W0 W1 : WorldKey) (k : Option WorldKey) :
    swapKey W0 W1 (swapKey W0 W1 k) = k := by
  rcases k with _ | w
  · rfl
  · simp only [swapKey, Option.map_some, Equiv.swap_apply_self]

theorem repairKey_repairKey (T0 T1 : Set Edge) (W1 : WorldKey) (v : ℤ × ℤ) (e : Edge)
    (k : Option WorldKey) : repairKey T0 T1 W1 v e (repairKey T0 T1 W1 v e k) = k := by
  unfold repairKey
  by_cases h : (e ∈ T0 ↔ Bridge.edgeShift v e ∈ T1)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rcases k with _ | w
    · simp
    · by_cases hw : w = W1
      · subst hw
        simp
      · simp [hw]

/-- The key read by `W0` is mapped to the key read by `W1` at the translated edge. -/
theorem repairKey_worldKey (T0 T1 : Set Edge) (W0 W1 : WorldKey) (v : ℤ × ℤ) (e : Edge) :
    repairKey T0 T1 W1 v e (swapKey W0 W1 (if e ∈ T0 then none else some W0)) =
      if Bridge.edgeShift v e ∈ T1 then none else some W1 := by
  unfold repairKey swapKey
  by_cases h0 : e ∈ T0 <;> by_cases h1 : Bridge.edgeShift v e ∈ T1 <;>
    simp [h0, h1, Equiv.swap_apply_left]

/-- Exchange the world key of a copy. -/
def swapCopy (W0 W1 : WorldKey) {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (r : RoadCopy d m) : RoadCopy d m :=
  ((Equiv.swap W0 W1 r.1.1, r.1.2), r.2)

theorem swapCopy_swapCopy (W0 W1 : WorldKey) {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (r : RoadCopy d m) :
    swapCopy W0 W1 (swapCopy W0 W1 r) = r := by
  simp only [swapCopy, Equiv.swap_apply_self]

/-! ### The coordinate relabeling -/

/-- The coordinate read by the coupling. -/
def worldIndex (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) : I.Coord → I.Coord
  | .inl q => .inl (repairKey (Gauges.retained I W0) (Gauges.retained I W1) W1 v q.2
      (swapKey W0 W1 q.1), Bridge.edgeShift v q.2)
  | .inr (.inl q) => .inr (.inl (copyShift KeyShift.fixed v (swapCopy W0 W1 q.1), I.U.shift v q.2))
  | .inr (.inr q) => .inr (.inr (Equiv.swap W0 W1 q.1, q.2 + v))

/-- The inverse relabeling. -/
def worldIndexInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) : I.Coord → I.Coord
  | .inl q => .inl (swapKey W0 W1 (repairKey (Gauges.retained I W0) (Gauges.retained I W1) W1 v
      (Bridge.edgeShift (-v) q.2) q.1), Bridge.edgeShift (-v) q.2)
  | .inr (.inl q) => .inr (.inl (swapCopy W0 W1 (copyShift KeyShift.fixed (-v) q.1),
      I.U.shift (-v) q.2))
  | .inr (.inr q) => .inr (.inr (Equiv.swap W0 W1 q.1, q.2 + -v))

theorem worldIndexInv_worldIndex (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (i : I.Coord) :
    worldIndexInv I W0 W1 v (worldIndex I W0 W1 v i) = i := by
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · simp only [worldIndex, worldIndexInv, edgeShift_neg_apply, repairKey_repairKey, swapKey_swapKey]
  · simp only [worldIndex, worldIndexInv, copyShift_neg_apply, swapCopy_swapCopy, shift_neg_apply]
  · simp only [worldIndex, worldIndexInv, Equiv.swap_apply_self, add_neg_cancel_right]

theorem worldIndex_injective (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) :
    Function.Injective (worldIndex I W0 W1 v) :=
  Function.LeftInverse.injective (worldIndexInv_worldIndex I W0 W1 v)

def worldCast (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (i : I.Coord) :
    Sample I.U (worldIndex I W0 W1 v i) ≃ᵐ Sample I.U i := by
  rcases i with q | q | q <;> exact MeasurableEquiv.refl _

def worldCastInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (i : I.Coord) :
    Sample I.U (worldIndexInv I W0 W1 v i) ≃ᵐ Sample I.U i := by
  rcases i with q | q | q <;> exact MeasurableEquiv.refl _

/-- **The coupling of two worlds.** -/
def worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) : I.Ω :=
  fun i => worldCast I W0 W1 v i (ω (worldIndex I W0 W1 v i))

def worldSwapInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) : I.Ω :=
  fun i => worldCastInv I W0 W1 v i (ω (worldIndexInv I W0 W1 v i))

theorem worldSwap_inl (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω)
    (k : Option WorldKey) (e : Edge) :
    worldSwap I W0 W1 v ω (.inl (k, e)) =
      ω (.inl (repairKey (Gauges.retained I W0) (Gauges.retained I W1) W1 v e (swapKey W0 W1 k),
        Bridge.edgeShift v e)) := rfl

theorem worldSwap_seed (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) (j : I.U.Index) :
    worldSwap I W0 W1 v ω (.inr (.inl (r, j))) =
      ω (.inr (.inl (copyShift KeyShift.fixed v (swapCopy W0 W1 r), I.U.shift v j))) := rfl

theorem worldSwap_phase (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) (w : WorldKey)
    (x : ℤ × ℤ) :
    worldSwap I W0 W1 v ω (.inr (.inr (w, x))) = ω (.inr (.inr (Equiv.swap W0 W1 w, x + v))) := rfl

theorem worldSwapInv_inl (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω)
    (k : Option WorldKey) (e : Edge) :
    worldSwapInv I W0 W1 v ω (.inl (k, e)) =
      ω (.inl (swapKey W0 W1 (repairKey (Gauges.retained I W0) (Gauges.retained I W1) W1 v
        (Bridge.edgeShift (-v) e) k), Bridge.edgeShift (-v) e)) := rfl

theorem worldSwapInv_seed (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) (j : I.U.Index) :
    worldSwapInv I W0 W1 v ω (.inr (.inl (r, j))) =
      ω (.inr (.inl (swapCopy W0 W1 (copyShift KeyShift.fixed (-v) r), I.U.shift (-v) j))) := rfl

theorem worldSwapInv_phase (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) (w : WorldKey)
    (x : ℤ × ℤ) :
    worldSwapInv I W0 W1 v ω (.inr (.inr (w, x))) = ω (.inr (.inr (Equiv.swap W0 W1 w, x + -v))) :=
  rfl

theorem worldSwapInv_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) :
    worldSwapInv I W0 W1 v (worldSwap I W0 W1 v ω) = ω := by
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · rw [worldSwapInv_inl, worldSwap_inl, edgeShift_neg_apply', swapKey_swapKey, repairKey_repairKey]
  · rw [worldSwapInv_seed, worldSwap_seed, swapCopy_swapCopy]
    have h1 : copyShift KeyShift.fixed v (copyShift KeyShift.fixed (-v) r) = r := by
      simpa only [neg_neg] using copyShift_neg_apply KeyShift.fixed (-v) r
    have h2 : I.U.shift v (I.U.shift (-v) j) = j := by
      simpa only [neg_neg] using shift_neg_apply I.U (-v) j
    rw [h1, h2]
  · rw [worldSwapInv_phase, worldSwap_phase, Equiv.swap_apply_self, neg_add_cancel_right]

theorem worldSwap_worldSwapInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) :
    worldSwap I W0 W1 v (worldSwapInv I W0 W1 v ω) = ω := by
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · rw [worldSwap_inl, worldSwapInv_inl, edgeShift_neg_apply, repairKey_repairKey, swapKey_swapKey]
  · rw [worldSwap_seed, worldSwapInv_seed, copyShift_neg_apply, swapCopy_swapCopy, shift_neg_apply]
  · rw [worldSwap_phase, worldSwapInv_phase, Equiv.swap_apply_self, add_neg_cancel_right]

theorem measurable_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) :
    Measurable (worldSwap I W0 W1 v) :=
  measurable_pi_iff.mpr fun i => (worldCast I W0 W1 v i).measurable.comp (measurable_pi_apply _)

theorem measurable_worldSwapInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) :
    Measurable (worldSwapInv I W0 W1 v) :=
  measurable_pi_iff.mpr fun i => (worldCastInv I W0 W1 v i).measurable.comp (measurable_pi_apply _)

/-- The coupling as a measurable equivalence. -/
def worldSwapEquiv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) : I.Ω ≃ᵐ I.Ω where
  toFun := worldSwap I W0 W1 v
  invFun := worldSwapInv I W0 W1 v
  left_inv := worldSwapInv_worldSwap I W0 W1 v
  right_inv := worldSwap_worldSwapInv I W0 W1 v
  measurable_toFun := measurable_worldSwap I W0 W1 v
  measurable_invFun := measurable_worldSwapInv I W0 W1 v

section Law

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **The coupling preserves the world law.** -/
theorem measurePreserving_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) :
    MeasurePreserving (worldSwap I W0 W1 v) (I.Q F) (I.Q F) := by
  have hm (i : I.Coord) : Measurable (fun ω : I.Ω => worldSwap I W0 W1 v ω i) :=
    (worldCast I W0 W1 v i).measurable.comp (measurable_pi_apply _)
  have hi := (iIndepFun_infinitePi
    (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (X := fun _ x => x) (fun _ => measurable_id)).precomp (worldIndex_injective I W0 W1 v)
  have hc := hi.comp (fun i => worldCast I W0 W1 v i) (fun i => (worldCast I W0 W1 v i).measurable)
  refine ⟨measurable_pi_iff.mpr hm, ?_⟩
  have he : (I.Q F).map (worldSwap I W0 W1 v) =
      Measure.infinitePi (fun i => (I.Q F).map (fun ω => worldSwap I W0 W1 v ω i)) :=
    hc.map_fun_eq_infinitePi_map hm
  rw [he]
  change Measure.infinitePi _ = Measure.infinitePi _
  congr 1
  funext i
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · change (I.Q F).map (fun ω => ω (.inl (repairKey (Gauges.retained I W0) (Gauges.retained I W1)
      W1 v e (swapKey W0 W1 k), Bridge.edgeShift v e))) =
      World.coordinateLaw I.U I.periods I.plan.phaseSize F (.inl (k, e))
    exact Measure.infinitePi_map_eval _ _
  · change (I.Q F).map (fun ω => ω (.inr (.inl (copyShift KeyShift.fixed v (swapCopy W0 W1 r),
      I.U.shift v j)))) = World.coordinateLaw I.U I.periods I.plan.phaseSize F (.inr (.inl (r, j)))
    rw [show (I.Q F) = Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F)
      from rfl, Measure.infinitePi_map_eval]
    exact I.U.law_shift v j
  · change (I.Q F).map (fun ω => ω (.inr (.inr (Equiv.swap W0 W1 w, x + v)))) =
      World.phaseLaw I.plan.phaseSize
    exact Measure.infinitePi_map_eval _ _

/-- The law of a function of the coupled sample is its law. -/
theorem map_comp_equiv {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {Q : Measure Ω}
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e Q Q) (f : Ω → β) :
    Q.map (fun ω => f (e ω)) = Q.map f := by
  by_cases hf : AEMeasurable f Q
  · have hf' : AEMeasurable f (Q.map e) := by
      rw [he.map_eq]
      exact hf
    show Q.map (f ∘ e) = Q.map f
    rw [← AEMeasurable.map_map_of_aemeasurable hf' e.measurable.aemeasurable, he.map_eq]
  · have hf' : ¬ AEMeasurable (fun ω => f (e ω)) Q := by
      intro h
      apply hf
      have := (aemeasurable_map_equiv_iff e (μ := Q) (f := f)).mpr h
      rwa [he.map_eq] at this
    by_cases hQ : Q = 0
    · subst hQ
      simp only [Measure.map_zero]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hQ,
        Measure.map_of_not_aemeasurable_of_ne_zero hf' hQ]

end Law

/-! ### Merges and kernels -/

theorem merge_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (A : Set I.Coord)
    (x y : I.Ω) :
    Access.merge A (worldSwap I W0 W1 v x) (worldSwap I W0 W1 v y) =
      worldSwap I W0 W1 v (Access.merge {i | worldIndexInv I W0 W1 v i ∈ A} x y) := by
  funext i
  have hi := worldIndexInv_worldIndex I W0 W1 v i
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x'⟩)
  · by_cases h : (Sum.inl (k, e) : I.Coord) ∈ A <;>
      simp only [Access.merge, worldSwap_inl, mem_ofPred_eq, worldIndex] at hi ⊢ <;>
      simp only [hi, h, ↓reduceIte] <;> rfl
  · by_cases h : (Sum.inr (Sum.inl (r, j)) : I.Coord) ∈ A <;>
      simp only [Access.merge, worldSwap_seed, mem_ofPred_eq, worldIndex] at hi ⊢ <;>
      simp only [hi, h, ↓reduceIte] <;> rfl
  · by_cases h : (Sum.inr (Sum.inr (w, x')) : I.Coord) ∈ A <;>
      simp only [Access.merge, worldSwap_phase, mem_ofPred_eq, worldIndex] at hi ⊢ <;>
      simp only [hi, h, ↓reduceIte] <;> rfl

section Kernels

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **A product kernel at the coupled sample.** -/
theorem signedKernel_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (A : Set I.Coord)
    (f : I.Ω → ℝ) (ω : I.Ω) :
    Access.signedKernel (I.Q F) A f (worldSwap I W0 W1 v ω) =
      Access.signedKernel (I.Q F) {i | worldIndexInv I W0 W1 v i ∈ A}
        (fun ω' => f (worldSwap I W0 W1 v ω')) ω := by
  have hmp' : MeasurePreserving (worldSwapEquiv I W0 W1 v) (I.Q F) (I.Q F) :=
    measurePreserving_worldSwap I W0 W1 v
  unfold Access.signedKernel
  rw [← hmp'.integral_comp' (fun y => f (Access.merge A (worldSwap I W0 W1 v ω) y))]
  congr 1
  funext y
  exact congrArg f (merge_worldSwap I W0 W1 v A ω y)

end Kernels

theorem phaseCoordinates_worldIndexInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) :
    {i | worldIndexInv I W0 W1 v i ∈ Fields.phaseCoordinates (I := I)} =
      Fields.phaseCoordinates (I := I) := by
  ext i
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · simp [worldIndexInv, Fields.phaseCoordinates]
  · simp [worldIndexInv, Fields.phaseCoordinates]
  · exact ⟨fun _ => ⟨w, x, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩

/-- Every primitive is moved back by `v`. -/
theorem primitiveLocation_worldIndexInv (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ)
    (i : I.Coord) :
    Gauges.primitiveLocation I (worldIndexInv I W0 W1 v i) =
      Gauges.primitiveLocation I i + toPlane (-v) := by
  rcases i with ⟨k, e⟩ | (⟨r, j⟩ | ⟨w, x⟩)
  · simp only [worldIndexInv, Gauges.primitiveLocation]
    rw [Bridge.coe_edgeShift]
    generalize (e : Sym2 (ℤ × ℤ)) = s
    induction s using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk, R418.toPlane_add]
      module
  · simp only [worldIndexInv, Gauges.primitiveLocation, I.U.location_shift]
  · simp only [worldIndexInv, Gauges.primitiveLocation, R418.toPlane_add]

/-! ### Environments, seeds and phases -/

/-- The completed environment of `W0` at the coupled sample is that of `W1`, translated. -/
theorem environment_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) :
    Gauges.environment I W0 (worldSwap I W0 W1 v ω) =
      Shape.shift v (Gauges.environment I W1 ω) := by
  funext e
  rw [Shape.shift_apply_apply]
  change worldSwap I W0 W1 v ω (.inl (if e ∈ Gauges.retained I W0 then none else some W0, e)) =
    ω (.inl (if Bridge.edgeShift v e ∈ Gauges.retained I W1 then none else some W1,
      Bridge.edgeShift v e))
  rw [worldSwap_inl, repairKey_worldKey _ _ W0 W1]

theorem seeds_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω)
    (r : RoadCopy I.periods I.plan.phaseSize) :
    World.seeds r (worldSwap I W0 W1 v ω) =
      Roads.privateShift I.U v (World.seeds (copyShift KeyShift.fixed v (swapCopy W0 W1 r)) ω) :=
  rfl

theorem phases_worldSwap (I : Run P p S) (W0 W1 : WorldKey) (v : ℤ × ℤ) (ω : I.Ω) (x : ℤ × ℤ) :
    World.phases W0 (worldSwap I W0 W1 v ω) x = World.phases W1 ω (x + v) := by
  change ω (.inr (.inr (Equiv.swap W0 W1 W0, x + v))) = _
  rw [Equiv.swap_apply_left]
  rfl

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
