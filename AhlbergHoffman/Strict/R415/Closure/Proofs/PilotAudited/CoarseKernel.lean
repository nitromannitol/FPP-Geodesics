/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.RoadCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GaugeShift
import Mathlib.Tactic

/-! # Product kernels under the completed coarse shift

The completed coarse shift `T = completedCoarseShift w d` reads the sample at relabeled
coordinates (`ccsCoord`): weights at the translated edge with the completed key re-pairing,
private seeds at the shifted copy and index, phases at the site moved by `Δ` minus the
longitudinal correction. The relabeling is invertible (`ccsEquiv`) and, by
`measurePreserving_completedLatticeShift'`, preserves the
world law. Hence a product kernel at the shifted sample is the kernel of the shifted function on
the relabeled coordinates (`signedKernel_ccs`). Phases go to phases, and the cells of the other
coordinates move by the integer mesh shift of `Δ` (`window_ccs`). Kernels of functions that agree
on a phase-free full-measure set agree at every sample, with any phases, off a null set
(`ae_signedKernel_eq_phaseFree`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem completedWeightKey_invol (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge)
    (k : Option WorldKey) : completedWeightKey T w z e (completedWeightKey T w z e k) = k := by
  unfold completedWeightKey
  by_cases h : (e ∈ T ↔ Bridge.edgeShift z e ∈ T)
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rcases k with _ | k
    · simp
    · by_cases hk : k = w
      · subst hk
        simp
      · simp [hk]

theorem edgeShift_pos_neg_apply (z : ℤ × ℤ) (e : Edge) :
    Bridge.edgeShift z (Bridge.edgeShift (-z) e) = e := by
  have h := PilotReplacement.edgeShift_neg_apply (-z) e
  rwa [neg_neg] at h

theorem shift_pos_neg_apply (U : PrivateField) (z : ℤ × ℤ) (i : U.Index) :
    U.shift z (U.shift (-z) i) = i := by
  have h := PilotReplacement.shift_neg_apply U (-z) i
  rwa [neg_neg] at h

theorem copyShift_pos_neg_apply {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (κ : Output.KeyShift) (z : ℤ × ℤ)
    (r : RoadCopy d m) : Output.copyShift κ z (Output.copyShift κ (-z) r) = r := by
  have h := PilotReplacement.copyShift_neg_apply κ (-z) r
  rwa [neg_neg] at h

section Relabel

variable (I : Run P p S) (w : WorldKey) (d : Site)

/-- The coordinate read by the completed coarse shift. -/
def ccsCoord : I.Coord → I.Coord
  | .inl (k, e) => .inl (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d) e k,
      Bridge.edgeShift (siteDisplacement I d) e)
  | .inr (.inl (r, i)) => .inr (.inl (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d) r,
      I.U.shift (siteDisplacement I d) i))
  | .inr (.inr (v, x)) => .inr (.inr (v, x + -wallLongitudinalDisplacement I d v +
      siteDisplacement I d))

/-- The inverse relabeling. -/
def ccsCoordInv : I.Coord → I.Coord
  | .inl (k, e) => .inl (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d)
      (Bridge.edgeShift (-siteDisplacement I d) e) k, Bridge.edgeShift (-siteDisplacement I d) e)
  | .inr (.inl (r, i)) => .inr (.inl (Output.copyShift Output.KeyShift.fixed
      (-siteDisplacement I d) r, I.U.shift (-siteDisplacement I d) i))
  | .inr (.inr (v, x)) => .inr (.inr (v, x - (-wallLongitudinalDisplacement I d v +
      siteDisplacement I d)))

theorem ccsCoord_inv (q : I.Coord) : ccsCoord I w d (ccsCoordInv I w d q) = q := by
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩
  · simp only [ccsCoordInv, ccsCoord, completedWeightKey_invol, edgeShift_pos_neg_apply]
  · simp only [ccsCoordInv, ccsCoord, copyShift_pos_neg_apply, shift_pos_neg_apply]
  · simp only [ccsCoordInv, ccsCoord]
    congr 3
    abel

theorem ccsCoordInv_coord (q : I.Coord) : ccsCoordInv I w d (ccsCoord I w d q) = q := by
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩
  · simp only [ccsCoordInv, ccsCoord, PilotReplacement.edgeShift_neg_apply,
      completedWeightKey_invol]
  · simp only [ccsCoordInv, ccsCoord, PilotReplacement.copyShift_neg_apply,
      PilotReplacement.shift_neg_apply]
  · simp only [ccsCoordInv, ccsCoord]
    congr 3
    abel

theorem ccsCoord_injective : Function.Injective (ccsCoord I w d) := fun q q' h => by
  rw [← ccsCoordInv_coord I w d q, h, ccsCoordInv_coord]

/-- The inverse of the completed coarse shift. -/
def ccsInv (ω : I.Ω) : I.Ω := fun q =>
  match q with
  | .inl (k, e) => ω (.inl (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d)
      (Bridge.edgeShift (-siteDisplacement I d) e) k, Bridge.edgeShift (-siteDisplacement I d) e))
  | .inr (.inl (r, i)) => ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed
      (-siteDisplacement I d) r, I.U.shift (-siteDisplacement I d) i)))
  | .inr (.inr (v, x)) => ω (.inr (.inr (v, x - (-wallLongitudinalDisplacement I d v +
      siteDisplacement I d))))

theorem measurable_completedCoarseShift : Measurable (completedCoarseShift I w d) := by
  refine measurable_pi_iff.mpr fun q => ?_
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩ <;> exact measurable_pi_apply _

theorem measurable_ccsInv : Measurable (ccsInv I w d) := by
  refine measurable_pi_iff.mpr fun q => ?_
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩ <;> exact measurable_pi_apply _

/-- The completed coarse shift as a measurable equivalence. -/
def ccsEquiv : I.Ω ≃ᵐ I.Ω where
  toFun := completedCoarseShift I w d
  invFun := ccsInv I w d
  left_inv ω := by
    funext q
    rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩
    · change ω (.inl (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d)
          (Bridge.edgeShift (-siteDisplacement I d) e)
          (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d)
            (Bridge.edgeShift (-siteDisplacement I d) e) k),
          Bridge.edgeShift (siteDisplacement I d) (Bridge.edgeShift (-siteDisplacement I d) e))) = _
      rw [completedWeightKey_invol, edgeShift_pos_neg_apply]
    · change ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d)
          (Output.copyShift Output.KeyShift.fixed (-siteDisplacement I d) r),
          I.U.shift (siteDisplacement I d) (I.U.shift (-siteDisplacement I d) i)))) = _
      rw [copyShift_pos_neg_apply, shift_pos_neg_apply]
    · change ω (.inr (.inr (v, x - (-wallLongitudinalDisplacement I d v + siteDisplacement I d) +
          -wallLongitudinalDisplacement I d v + siteDisplacement I d))) = _
      congr 3
      abel
  right_inv ω := by
    funext q
    rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩
    · change ω (.inl (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d)
          (Bridge.edgeShift (-siteDisplacement I d) (Bridge.edgeShift (siteDisplacement I d) e))
          (completedWeightKey (Gauges.retained I w) w (siteDisplacement I d) e k),
          Bridge.edgeShift (-siteDisplacement I d) (Bridge.edgeShift (siteDisplacement I d) e))) = _
      rw [PilotReplacement.edgeShift_neg_apply, completedWeightKey_invol]
    · change ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed (-siteDisplacement I d)
          (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d) r),
          I.U.shift (-siteDisplacement I d) (I.U.shift (siteDisplacement I d) i)))) = _
      rw [PilotReplacement.copyShift_neg_apply, PilotReplacement.shift_neg_apply]
    · change ω (.inr (.inr (v, x + -wallLongitudinalDisplacement I d v + siteDisplacement I d -
          (-wallLongitudinalDisplacement I d v + siteDisplacement I d)))) = _
      congr 3
      abel
  measurable_toFun := measurable_completedCoarseShift I w d
  measurable_invFun := measurable_ccsInv I w d

/-- The relabeled coordinate set. -/
def ccsSet (A : Set I.Coord) : Set I.Coord := {q | ∃ i ∈ A, ccsCoord I w d i = q}

theorem mem_ccsSet_coord (A : Set I.Coord) (q : I.Coord) :
    ccsCoord I w d q ∈ ccsSet I w d A ↔ q ∈ A := by
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [← ccsCoord_injective I w d h]
  · exact fun h => ⟨q, h, rfl⟩

theorem merge_ccs (A : Set I.Coord) (x y : I.Ω) :
    Access.merge A (completedCoarseShift I w d x) (completedCoarseShift I w d y) =
      completedCoarseShift I w d (Access.merge (ccsSet I w d A) x y) := by
  funext q
  have hq := mem_ccsSet_coord I w d A q
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x'⟩
  · change (if Sum.inl (k, e) ∈ A then x (ccsCoord I w d (.inl (k, e)))
        else y (ccsCoord I w d (.inl (k, e)))) =
      (if ccsCoord I w d (.inl (k, e)) ∈ ccsSet I w d A then x (ccsCoord I w d (.inl (k, e)))
        else y (ccsCoord I w d (.inl (k, e))))
    rw [hq]
  · change (if Sum.inr (Sum.inl (r, i)) ∈ A then x (ccsCoord I w d (.inr (.inl (r, i))))
        else y (ccsCoord I w d (.inr (.inl (r, i))))) =
      (if ccsCoord I w d (.inr (.inl (r, i))) ∈ ccsSet I w d A
        then x (ccsCoord I w d (.inr (.inl (r, i)))) else y (ccsCoord I w d (.inr (.inl (r, i)))))
    rw [hq]
  · change (if Sum.inr (Sum.inr (v, x')) ∈ A then x (ccsCoord I w d (.inr (.inr (v, x'))))
        else y (ccsCoord I w d (.inr (.inr (v, x'))))) =
      (if ccsCoord I w d (.inr (.inr (v, x'))) ∈ ccsSet I w d A
        then x (ccsCoord I w d (.inr (.inr (v, x')))) else y (ccsCoord I w d (.inr (.inr (v, x')))))
    rw [hq]

section Kernels

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem measurePreserving_completedCoarseShift
    (h076 : MeasurePreserving (completedLatticeShift I w (siteDisplacement I d)) (I.Q F) (I.Q F)) :
    MeasurePreserving (completedCoarseShift I w d) (I.Q F) (I.Q F) :=
  (measurePreserving_phaseSiteShift I _).comp h076

/-- **A product kernel at the shifted sample** is the kernel of the shifted function on the
relabeled coordinates. -/
theorem signedKernel_ccs
    (h076 : MeasurePreserving (completedLatticeShift I w (siteDisplacement I d)) (I.Q F) (I.Q F))
    (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω) :
    Access.signedKernel (I.Q F) A f (completedCoarseShift I w d ω) =
      Access.signedKernel (I.Q F) (ccsSet I w d A) (fun ω' => f (completedCoarseShift I w d ω')) ω := by
  unfold Access.signedKernel
  have hm : MeasurePreserving (ccsEquiv I w d) (I.Q F) (I.Q F) :=
    measurePreserving_completedCoarseShift I w d h076
  rw [← hm.integral_comp' (fun y => f (Access.merge A (completedCoarseShift I w d ω) y))]
  congr 1
  funext y
  exact congrArg f (merge_ccs I w d A ω y)

end Kernels

/-! ### Coordinate sets under the relabeling -/

theorem ccsSet_phaseCoordinates :
    ccsSet I w d (Fields.phaseCoordinates (I := I)) = Fields.phaseCoordinates (I := I) := by
  ext q
  constructor
  · rintro ⟨i, ⟨v, x, rfl⟩, rfl⟩
    exact ⟨v, _, rfl⟩
  · rintro ⟨v, x, rfl⟩
    refine ⟨ccsCoordInv I w d (.inr (.inr (v, x))), ⟨v, _, rfl⟩, ccsCoord_inv I w d _⟩

theorem primitiveLocation_ccsCoord (q : I.Coord) (hq : q ∉ Fields.phaseCoordinates (I := I)) :
    Gauges.primitiveLocation I (ccsCoord I w d q) =
      Gauges.primitiveLocation I q + toPlane (siteDisplacement I d) := by
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩
  · simp only [ccsCoord, Gauges.primitiveLocation]
    rw [Bridge.coe_edgeShift]
    generalize (e : Sym2 (ℤ × ℤ)) = s
    induction s using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk, R418.toPlane_add]
      module
  · simp only [ccsCoord, Gauges.primitiveLocation, I.U.location_shift]
  · exact absurd ⟨v, x, rfl⟩ hq

theorem meshPoint_add_siteDisplacement (v : WorldKey) (x : Plane) :
    Gauges.meshPoint I v (x + toPlane (siteDisplacement I d)) =
      Gauges.meshPoint I v x + ((siteCoord d (Gauges.orientation v) : ℝ),
        (siteCoord d (Gauges.transverse (Gauges.orientation v)) : ℝ)) := by
  have hab : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) =
      (siteCoord d 0 : ℝ) • Pi.single 0 1 + (siteCoord d 1 : ℝ) • Pi.single 1 1 := by
    unfold siteDisplacement
    rw [R418.toPlane_add, smul_add, map_add, PilotOutput.abFrame_zsmul_period,
      PilotOutput.abFrame_zsmul_period]
  have hlin : abFrame I.plan.g ((1 / (I.n : ℝ)) • (x + toPlane (siteDisplacement I d) -
      toPlane (Gauges.origin v))) = abFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin v))) +
      abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) := by
    rw [← map_add, ← smul_add]
    congr 2
    abel
  unfold Gauges.meshPoint
  simp only
  rw [hlin, hab]
  have hc : ∀ o' : Fin 2, ((siteCoord d 0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) o' +
      ((siteCoord d 1 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) o' = (siteCoord d o' : ℝ) := by
    intro o'
    fin_cases o' <;> simp
  refine Prod.ext ?_ ?_
  · simp only [Pi.add_apply, Prod.fst_add]
    rw [hc]
  · simp only [Pi.add_apply, Prod.snd_add]
    rw [hc]

/-- The mesh shift of `Δ` in the world `v`. -/
def meshShift (v : WorldKey) : ℤ × ℤ :=
  (siteCoord d (Gauges.orientation v), siteCoord d (Gauges.transverse (Gauges.orientation v)))

theorem cell_ccsCoord (v : WorldKey) (b : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord)
    (hq : q ∉ Fields.phaseCoordinates (I := I)) :
    Gauges.cell I v b (ccsCoord I w d q) = Gauges.cell I v b q + meshShift d v := by
  unfold Gauges.cell meshShift
  rw [primitiveLocation_ccsCoord I w d q hq, meshPoint_add_siteDisplacement]
  apply Prod.ext
  · simp only [Prod.fst_add]
    rw [Int.floor_add_intCast]
  · simp only [Prod.snd_add]
    rw [show (Gauges.meshPoint I v (Gauges.primitiveLocation I q)).2 +
        (siteCoord d (Gauges.transverse (Gauges.orientation v)) : ℝ) - Gauges.phaseFraction I b =
      (Gauges.meshPoint I v (Gauges.primitiveLocation I q)).2 - Gauges.phaseFraction I b +
        (siteCoord d (Gauges.transverse (Gauges.orientation v)) : ℝ) by ring, Int.floor_add_intCast]

theorem ccsCoord_mem_phase_iff (q : I.Coord) :
    ccsCoord I w d q ∈ Fields.phaseCoordinates (I := I) ↔ q ∈ Fields.phaseCoordinates (I := I) := by
  have h := mem_ccsSet_coord I w d (Fields.phaseCoordinates (I := I)) q
  rwa [ccsSet_phaseCoordinates] at h

/-- **The gauge window under the completed coarse shift.** -/
theorem window_ccs (v : WorldKey) (b : Fin (I.plan.phaseSize : ℕ)) (R : ℕ) (z : ℤ × ℤ) :
    ccsSet I w d ({i | Gauges.cell I v b i ∈ Fields.square R z} ∪ Fields.phaseCoordinates (I := I)) =
      {i | Gauges.cell I v b i ∈ Fields.square R (z + meshShift d v)} ∪
        Fields.phaseCoordinates (I := I) := by
  ext q
  have hq := ccsCoord_inv I w d q
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hi with hi | hi
    · by_cases hph : i ∈ Fields.phaseCoordinates (I := I)
      · exact Or.inr ((ccsCoord_mem_phase_iff I w d i).2 hph)
      · left
        change Gauges.cell I v b (ccsCoord I w d i) ∈ Fields.square R (z + meshShift d v)
        rw [cell_ccsCoord I w d v b i hph]
        have hi' : Gauges.cell I v b i ∈ Fields.square R z := hi
        simp only [Fields.square, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
          add_sub_add_right_eq_sub] at hi' ⊢
        exact hi'
    · exact Or.inr ((ccsCoord_mem_phase_iff I w d i).2 hi)
  · intro h
    refine ⟨ccsCoordInv I w d q, ?_, hq⟩
    by_cases hph : ccsCoordInv I w d q ∈ Fields.phaseCoordinates (I := I)
    · exact Or.inr hph
    · left
      rcases h with h | h
      · change Gauges.cell I v b (ccsCoordInv I w d q) ∈ Fields.square R z
        have h' : Gauges.cell I v b (ccsCoord I w d (ccsCoordInv I w d q)) ∈
            Fields.square R (z + meshShift d v) := by rw [hq]; exact h
        rw [cell_ccsCoord I w d v b _ hph] at h'
        simp only [Fields.square, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
          add_sub_add_right_eq_sub] at h' ⊢
        exact h'
      · exact absurd ((ccsCoord_mem_phase_iff I w d _).1 (by rw [hq]; exact h)) hph

end Relabel

/-! ### Kernels of functions agreeing on a phase-free set -/

section PhaseFree

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **Kernels at any phases.** If `f = g` on a phase-free set of full measure, then almost surely
their kernels agree at every sample with the same non-phase coordinates. -/
theorem ae_signedKernel_eq_phaseFree (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ}
    (E : Set I.Ω) (hE : ∀ᵐ ω ∂I.Q F, ω ∈ E)
    (hfree : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → x ∈ E → y ∈ E)
    (hfg : ∀ x ∈ E, f x = g x) :
    ∀ᵐ ω ∂I.Q F, ∀ ξ : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → ξ i = ω i) →
      Access.signedKernel (I.Q F) A f ξ = Access.signedKernel (I.Q F) A g ξ := by
  have hm : MeasurePreserving (fun q : I.Ω × I.Ω => Access.merge A q.1 q.2)
      ((I.Q F).prod (I.Q F)) (I.Q F) :=
    Access.measurePreserving_merge (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A
  have h2 : ∀ᵐ q ∂(I.Q F).prod (I.Q F), Access.merge A q.1 q.2 ∈ E := hm.quasiMeasurePreserving.ae hE
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with ω hω ξ hξ
  refine integral_congr_ae (hω.mono fun y hy => hfg _ (hfree _ _ (fun i hi => ?_) hy))
  by_cases hiA : i ∈ A
  · simp only [Access.merge, hiA, ite_true]
    exact (hξ i hi).symm
  · simp only [Access.merge, hiA, ite_false]

end PhaseFree

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
