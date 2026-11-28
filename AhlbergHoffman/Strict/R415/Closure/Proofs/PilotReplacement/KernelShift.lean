/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionShift
import Mathlib.Tactic

/-! # Product kernels under the slot shift

The world shift is a relabeling of coordinates (`coordShift`), invertible (`slotShiftEquiv`), and
preserves the world law. Hence a product kernel at the shifted sample is the kernel of the shifted
function on the relabeled coordinate set (`signedKernel_slotShift`). Kernels of almost surely equal
functions agree almost surely (`ae_signedKernel_congr`), and subtracting a phase-free centered
function does not change a phase kernel (`signedKernel_phase_sub`). Meshes, cells and gauge windows
move by the column offset `colShift` (`meshPoint_slotShift`, `cell_coordShift`,
`window_slotShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Inverse laws of the coordinate actions -/

theorem edgeShift_neg_apply (z : ℤ × ℤ) (e : Edge) :
    Bridge.edgeShift (-z) (Bridge.edgeShift z e) = e := by
  rw [← Equiv.Perm.mul_apply, ← Bridge.edgeShift_add, neg_add_cancel, Bridge.edgeShift_zero,
    Equiv.Perm.one_apply]

theorem act_neg_apply (κ : KeyShift) (z : ℤ × ℤ) (w : WorldKey) : κ.act (-z) (κ.act z w) = w := by
  rw [← κ.act_add, neg_add_cancel, κ.act_zero]

theorem shift_neg_apply (U : PrivateField) (z : ℤ × ℤ) (i : U.Index) :
    U.shift (-z) (U.shift z i) = i := by
  rw [← U.shift_add, neg_add_cancel, U.shift_zero, Equiv.refl_apply]

theorem copyShift_copyShift {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (κ : KeyShift) (z z' : ℤ × ℤ)
    (r : RoadCopy d m) : copyShift κ z' (copyShift κ z r) = copyShift κ (z' + z) r := by
  obtain ⟨⟨w, b⟩, pos⟩ := r
  simp only [copyShift, positionShift, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
    κ.act_add]
  cases pos <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_addRight,
    QuotientAddGroup.mk_add, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] <;> abel

theorem copyShift_zero_apply {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (κ : KeyShift) (r : RoadCopy d m) :
    copyShift κ 0 r = r := by
  obtain ⟨⟨w, b⟩, pos⟩ := r
  simp only [copyShift, positionShift, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
    κ.act_zero]
  cases pos <;> simp

theorem copyShift_neg_apply {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (κ : KeyShift) (z : ℤ × ℤ)
    (r : RoadCopy d m) : copyShift κ (-z) (copyShift κ z r) = r := by
  rw [copyShift_copyShift, neg_add_cancel, copyShift_zero_apply]

/-! ### The world shift -/

theorem worldShift_worldShift (I : Run P p S) (κ : KeyShift) (z z' : ℤ × ℤ) (ω : I.Ω) :
    worldShift I.U I.periods I.plan.phaseSize κ z (worldShift I.U I.periods I.plan.phaseSize κ z' ω) =
      worldShift I.U I.periods I.plan.phaseSize κ (z' + z) ω := by
  funext q
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · change ω (.inl (none, Bridge.edgeShift z' (Bridge.edgeShift z e))) =
      ω (.inl (none, Bridge.edgeShift (z' + z) e))
    rw [Bridge.edgeShift_add, Equiv.Perm.mul_apply]
  · change ω (.inl (some (κ.act z' (κ.act z w)), Bridge.edgeShift z' (Bridge.edgeShift z e))) =
      ω (.inl (some (κ.act (z' + z) w), Bridge.edgeShift (z' + z) e))
    rw [Bridge.edgeShift_add, Equiv.Perm.mul_apply, κ.act_add]
  · change ω (.inr (.inl (copyShift κ z' (copyShift κ z r), I.U.shift z' (I.U.shift z i)))) =
      ω (.inr (.inl (copyShift κ (z' + z) r, I.U.shift (z' + z) i)))
    rw [copyShift_copyShift, I.U.shift_add]
  · change ω (.inr (.inr (κ.act z' (κ.act z w), x + z + z'))) =
      ω (.inr (.inr (κ.act (z' + z) w, x + (z' + z))))
    rw [κ.act_add, add_assoc, add_comm z z']

theorem worldShift_zero (I : Run P p S) (κ : KeyShift) (ω : I.Ω) :
    worldShift I.U I.periods I.plan.phaseSize κ 0 ω = ω := by
  funext q
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · change ω (.inl (none, Bridge.edgeShift 0 e)) = ω (.inl (none, e))
    rw [Bridge.edgeShift_zero, Equiv.Perm.one_apply]
  · change ω (.inl (some (κ.act 0 w), Bridge.edgeShift 0 e)) = ω (.inl (some w, e))
    rw [Bridge.edgeShift_zero, Equiv.Perm.one_apply, κ.act_zero]
  · change ω (.inr (.inl (copyShift κ 0 r, I.U.shift 0 i))) = ω (.inr (.inl (r, i)))
    rw [copyShift_zero_apply, I.U.shift_zero, Equiv.refl_apply]
  · change ω (.inr (.inr (κ.act 0 w, x + 0))) = ω (.inr (.inr (w, x)))
    rw [κ.act_zero, add_zero]

/-- The slot shift as a measurable equivalence. -/
def slotShiftEquiv (I : Run P p S) (o : Fin 2) (k : ℤ) : I.Ω ≃ᵐ I.Ω where
  toFun := slotShift I o k
  invFun := worldShift I.U I.periods I.plan.phaseSize transitionKeyShift (-(k • I.periods o))
  left_inv ω := by
    change worldShift _ _ _ _ (-(k • I.periods o)) (worldShift _ _ _ _ (k • I.periods o) ω) = ω
    rw [worldShift_worldShift, add_neg_cancel, worldShift_zero]
  right_inv ω := by
    change worldShift _ _ _ _ (k • I.periods o) (worldShift _ _ _ _ (-(k • I.periods o)) ω) = ω
    rw [worldShift_worldShift, neg_add_cancel, worldShift_zero]
  measurable_toFun := measurable_worldShift _ _ _ _ _
  measurable_invFun := measurable_worldShift _ _ _ _ _

/-- The coordinate read by the world shift by `z` at `q`. -/
def coordShift (I : Run P p S) (z : ℤ × ℤ) : I.Coord → I.Coord
  | .inl (none, e) => .inl (none, Bridge.edgeShift z e)
  | .inl (some w, e) => .inl (some (transitionKeyShift.act z w), Bridge.edgeShift z e)
  | .inr (.inl (r, i)) => .inr (.inl (copyShift transitionKeyShift z r, I.U.shift z i))
  | .inr (.inr (w, x)) => .inr (.inr (transitionKeyShift.act z w, x + z))

theorem coordShift_neg (I : Run P p S) (z : ℤ × ℤ) (q : I.Coord) :
    coordShift I (-z) (coordShift I z q) = q := by
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩) <;>
    simp only [coordShift, edgeShift_neg_apply, act_neg_apply, copyShift_neg_apply, shift_neg_apply,
      add_neg_cancel_right]

theorem merge_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (A : Set I.Coord) (x y : I.Ω) :
    Access.merge A (slotShift I o k x) (slotShift I o k y) =
      slotShift I o k (Access.merge {q | coordShift I (-(k • I.periods o)) q ∈ A} x y) := by
  funext q
  have hq := coordShift_neg I (k • I.periods o) q
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x'⟩)
  · change (if Sum.inl (none, e) ∈ A then x (.inl (none, Bridge.edgeShift (k • I.periods o) e))
        else y (.inl (none, Bridge.edgeShift (k • I.periods o) e))) =
      (if coordShift I (-(k • I.periods o)) (coordShift I (k • I.periods o) (.inl (none, e))) ∈ A
        then x (.inl (none, Bridge.edgeShift (k • I.periods o) e))
        else y (.inl (none, Bridge.edgeShift (k • I.periods o) e)))
    rw [hq]
  · change (if Sum.inl (some w, e) ∈ A then
          x (.inl (some (transitionKeyShift.act (k • I.periods o) w),
            Bridge.edgeShift (k • I.periods o) e))
        else y (.inl (some (transitionKeyShift.act (k • I.periods o) w),
            Bridge.edgeShift (k • I.periods o) e))) =
      (if coordShift I (-(k • I.periods o)) (coordShift I (k • I.periods o) (.inl (some w, e))) ∈ A
        then x (.inl (some (transitionKeyShift.act (k • I.periods o) w),
            Bridge.edgeShift (k • I.periods o) e))
        else y (.inl (some (transitionKeyShift.act (k • I.periods o) w),
            Bridge.edgeShift (k • I.periods o) e)))
    rw [hq]
  · change (if Sum.inr (Sum.inl (r, i)) ∈ A then
          x (.inr (.inl (copyShift transitionKeyShift (k • I.periods o) r,
            I.U.shift (k • I.periods o) i)))
        else y (.inr (.inl (copyShift transitionKeyShift (k • I.periods o) r,
            I.U.shift (k • I.periods o) i)))) =
      (if coordShift I (-(k • I.periods o)) (coordShift I (k • I.periods o) (.inr (.inl (r, i)))) ∈ A
        then x (.inr (.inl (copyShift transitionKeyShift (k • I.periods o) r,
            I.U.shift (k • I.periods o) i)))
        else y (.inr (.inl (copyShift transitionKeyShift (k • I.periods o) r,
            I.U.shift (k • I.periods o) i))))
    rw [hq]
  · change (if Sum.inr (Sum.inr (w, x')) ∈ A then
          x (.inr (.inr (transitionKeyShift.act (k • I.periods o) w, x' + k • I.periods o)))
        else y (.inr (.inr (transitionKeyShift.act (k • I.periods o) w, x' + k • I.periods o)))) =
      (if coordShift I (-(k • I.periods o)) (coordShift I (k • I.periods o) (.inr (.inr (w, x')))) ∈ A
        then x (.inr (.inr (transitionKeyShift.act (k • I.periods o) w, x' + k • I.periods o)))
        else y (.inr (.inr (transitionKeyShift.act (k • I.periods o) w, x' + k • I.periods o))))
    rw [hq]

section Kernels

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem measurePreserving_slotShiftEquiv (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (k : ℤ) : MeasurePreserving (slotShiftEquiv I o k) (I.Q F) (I.Q F) :=
  measurePreserving_slotShift hPF I o k

/-- **A product kernel at the shifted sample** is the kernel of the shifted function on the
relabeled coordinates. -/
theorem signedKernel_slotShift (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (k : ℤ)
    (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω) :
    Access.signedKernel (I.Q F) A f (slotShift I o k ω) =
      Access.signedKernel (I.Q F) {q | coordShift I (-(k • I.periods o)) q ∈ A}
        (fun ω' => f (slotShift I o k ω')) ω := by
  unfold Access.signedKernel
  rw [← (measurePreserving_slotShiftEquiv hPF I o k).integral_comp'
    (fun y => f (Access.merge A (slotShift I o k ω) y))]
  congr 1
  funext y
  exact congrArg f (merge_slotShift I o k A ω y)

/-- **Kernels of almost surely equal functions agree almost surely.** -/
theorem ae_signedKernel_congr (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ}
    (hfg : f =ᵐ[I.Q F] g) :
    ∀ᵐ ω ∂I.Q F, Access.signedKernel (I.Q F) A f ω = Access.signedKernel (I.Q F) A g ω := by
  have hm : MeasurePreserving (fun q : I.Ω × I.Ω => Access.merge A q.1 q.2)
      ((I.Q F).prod (I.Q F)) (I.Q F) :=
    Access.measurePreserving_merge (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A
  have h2 : (fun q : I.Ω × I.Ω => f (Access.merge A q.1 q.2)) =ᵐ[(I.Q F).prod (I.Q F)]
      (fun q => g (Access.merge A q.1 q.2)) :=
    hm.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with ω hω
  exact integral_congr_ae hω

omit [IsProbabilityMeasure F] in
/-- **Subtracting a phase-free centered function leaves a phase kernel unchanged.** -/
theorem signedKernel_phase_sub (I : Run P p S) (f c : I.Ω → ℝ)
    (hc : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → c x = c y)
    (hci : Integrable c (I.Q F)) (hc0 : ∫ ω, c ω ∂I.Q F = 0) (ω : I.Ω) :
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I)) (fun ω' => f ω' - c ω') ω =
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I)) f ω := by
  have hmc : ∀ y, c (Access.merge (Fields.phaseCoordinates (I := I)) ω y) = c y := fun y =>
    hc _ _ fun i hi => by simp only [Access.merge, hi, ite_false]
  unfold Access.signedKernel
  simp only [hmc]
  by_cases hf : Integrable (fun y => f (Access.merge (Fields.phaseCoordinates (I := I)) ω y)) (I.Q F)
  · rw [integral_sub hf hci, hc0, sub_zero]
  · have hn : ¬ Integrable
        (fun y => f (Access.merge (Fields.phaseCoordinates (I := I)) ω y) - c y) (I.Q F) := by
      intro h
      apply hf
      refine (h.add hci).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply, sub_add_cancel]
    rw [integral_undef hn, integral_undef hf]

end Kernels

/-! ### Coordinate sets under the relabeling -/

theorem phaseCoordinates_coordShift (I : Run P p S) (z : ℤ × ℤ) :
    {q | coordShift I z q ∈ Fields.phaseCoordinates (I := I)} = Fields.phaseCoordinates (I := I) := by
  ext q
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · simp [coordShift, Fields.phaseCoordinates]
  · simp [coordShift, Fields.phaseCoordinates]
  · simp [coordShift, Fields.phaseCoordinates]
  · exact ⟨fun _ => ⟨w, x, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩

theorem primitiveLocation_coordShift (I : Run P p S) (z : ℤ × ℤ) (q : I.Coord) :
    Gauges.primitiveLocation I (coordShift I z q) = Gauges.primitiveLocation I q + toPlane z := by
  rcases q with ⟨_ | w, e⟩ | (⟨r, i⟩ | ⟨w, x⟩)
  · simp only [coordShift, Gauges.primitiveLocation]
    rw [Bridge.coe_edgeShift]
    generalize (e : Sym2 (ℤ × ℤ)) = s
    induction s using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk, R418.toPlane_add]
      module
  · simp only [coordShift, Gauges.primitiveLocation]
    rw [Bridge.coe_edgeShift]
    generalize (e : Sym2 (ℤ × ℤ)) = s
    induction s using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk, R418.toPlane_add]
      module
  · simp only [coordShift, Gauges.primitiveLocation, I.U.location_shift]
  · simp only [coordShift, Gauges.primitiveLocation, R418.toPlane_add]

/-! ### Meshes and cells under the slot shift -/

/-- The column offset of the slot shift in world `w`: `k` for a fixed key, `0` for a translated
transition world. -/
def colShift (w : WorldKey) (k : ℤ) : ℤ := if w.1 ∈ transKinds then 0 else k

theorem meshPoint_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (q : Plane) :
    Gauges.meshPoint I (transitionKeyShift.act (k • I.periods o) w) (q + toPlane (k • I.periods o)) =
      ((Gauges.meshPoint I w q).1 + colShift w k, (Gauges.meshPoint I w q).2) := by
  rw [worldKey_of_orientation w hw]
  set x := Gauges.origin w
  set kind := w.1
  rw [keyShift_worldKey, meshPoint_general, meshPoint_general]
  have hδ := slabCoord_zsmul_periods I o k
  have hδ' : transCoord I o (toPlane (k • I.periods o)) = 0 := by
    rw [R418.toPlane_zsmul, transCoord_smul, transCoord_periods, mul_zero]
  have hcs : colShift (Gauges.worldKey kind o x) k = if kind ∈ transKinds then 0 else k := rfl
  rw [hcs]
  split_ifs with hk
  · have h1 : q + toPlane (k • I.periods o) - toPlane (x + k • I.periods o) = q - toPlane x := by
      rw [R418.toPlane_add]; abel
    rw [h1]
    simp
  · have h1 : q + toPlane (k • I.periods o) - toPlane x =
        (q - toPlane x) + toPlane (k • I.periods o) := by abel
    rw [h1, slabCoord_add, transCoord_add, hδ, hδ', add_zero]

theorem originColumn_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) :
    Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) =
      Gauges.originColumn I w + ((k - colShift w k : ℤ) : ℝ) := by
  rw [worldKey_of_orientation w hw]
  set x := Gauges.origin w
  set kind := w.1
  have hcs : colShift (Gauges.worldKey kind o x) k = if kind ∈ transKinds then 0 else k := rfl
  rw [keyShift_worldKey, originColumn_worldKey, originColumn_worldKey, hcs]
  split_ifs with hk
  · rw [R418.toPlane_add, slabCoord_add, slabCoord_zsmul_periods]
    push_cast
    ring
  · push_cast
    ring

theorem absoluteStartColumn_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) :
    Gauges.absoluteStartColumn I (transitionKeyShift.act (k • I.periods o) w) =
      Gauges.absoluteStartColumn I w + (k - colShift w k) := by
  unfold Gauges.absoluteStartColumn
  rw [originColumn_slotShift I o k w hw, add_right_comm, Int.floor_add_intCast]

theorem cell_coordShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (b : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord) :
    Gauges.cell I (transitionKeyShift.act (k • I.periods o) w) b q =
      Gauges.cell I w b (coordShift I (-(k • I.periods o)) q) + (colShift w k, 0) := by
  have hl : Gauges.primitiveLocation I q =
      Gauges.primitiveLocation I (coordShift I (-(k • I.periods o)) q) +
        toPlane (k • I.periods o) := by
    rw [primitiveLocation_coordShift, R418.toPlane_neg, neg_add_cancel_right]
  simp only [Gauges.cell]
  rw [hl, meshPoint_slotShift I o k w hw]
  simp only [Int.floor_add_intCast, Prod.mk_add_mk, add_zero]

/-- The gauge window square, translated. -/
theorem mem_square_add (R : ℕ) (u z : ℤ × ℤ) (A : ℤ) :
    u + (A, 0) ∈ Fields.square R (z + (A, 0)) ↔ u ∈ Fields.square R z := by
  simp only [Fields.square, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero,
    add_sub_add_right_eq_sub]

/-- **The gauge window of the slot shift.** -/
theorem window_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (b : Fin (I.plan.phaseSize : ℕ)) (R : ℕ) (z : ℤ × ℤ) :
    {q | coordShift I (-(k • I.periods o)) q ∈
        ({i | Gauges.cell I w b i ∈ Fields.square R z} ∪ Fields.phaseCoordinates (I := I))} =
      {i | Gauges.cell I (transitionKeyShift.act (k • I.periods o) w) b i ∈
        Fields.square R (z + (colShift w k, 0))} ∪ Fields.phaseCoordinates (I := I) := by
  ext q
  have hph := Set.ext_iff.mp (phaseCoordinates_coordShift I (-(k • I.periods o))) q
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hph ⊢
  rw [hph, cell_coordShift I o k w hw b q, mem_square_add]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
