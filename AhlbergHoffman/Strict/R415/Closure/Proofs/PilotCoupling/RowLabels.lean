/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowWalls
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GaugeShift
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # Labels, registrations, references and windows under the row shift

In the world `W` of orientation `o` the row vector `z` is `q/m` in the second mesh coordinate
(`meshPoint_add_rowVector`). The cut `K` of wall `J` at `T ω` is the cut `K + c_J` at `ω`
translated by `−z` (`anchor_wall_rowShift`), so its potential drops by the centered calibration
increment (`potential_wall_rowShift`). The row shift permutes the offset meshes by
`b ↦ b'' = b + ρ`, with carry `d_b`, where `b + q = b'' + d_b m` (`meshCarry_spec`):
* registrations move by `(0, −d_b)` (`phasedRegistration_wall_rowShift`);
* references become those of `b''` at the shifted row, with the cut lowered by the reference
  wall's carry (`phasedReference_rowShift`);
* gauge windows become those of `b''` (`window_rowShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Mesh coordinates -/

theorem transverse_ne_self (o : Fin 2) : Gauges.transverse o ≠ o := by
  fin_cases o <;> decide

theorem abFrame_directionB_geometry' (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I o)) =
      Pi.single (Gauges.transverse o) 1 := by
  fin_cases o
  · simp only [Recipes.Primary.geometry, Fin.zero_eta, ↓reduceIte, abFrame_directionB]
    rfl
  · simp only [Recipes.Primary.geometry, Fin.mk_one, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionB_swapGeometry, abFrame_directionA]
    rfl

theorem abFrame_rowVector (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (q : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (rowVector I o q)) =
      ((q : ℝ) / (I.plan.phaseSize : ℝ)) • Pi.single (Gauges.transverse o) 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [rowVector_eq I o h q, R418.toPlane_zsmul, Recipes.Primary.toPlane_phaseStep I o h, smul_smul,
    smul_smul, map_smul, abFrame_directionB_geometry']
  congr 1
  field_simp

theorem abFrame_wallPeriod (I : Run P p S) (o : Fin 2) (c : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (c • I.periods o.rev)) =
      (c : ℝ) • Pi.single (Gauges.transverse o) 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [show I.periods o.rev = Recipes.Primary.wallPeriod I o from rfl, R418.toPlane_zsmul,
    Recipes.Primary.toPlane_wallPeriod, smul_smul, smul_smul, map_smul, abFrame_directionB_geometry']
  congr 1
  field_simp

theorem meshPoint_add_vec (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (y v : Plane)
    (t : ℝ) (hv : abFrame I.plan.g ((1 / (I.n : ℝ)) • v) = t • Pi.single (Gauges.transverse o) 1) :
    Gauges.meshPoint I (Gauges.worldKey kind o x) (y + v) =
      ((Gauges.meshPoint I (Gauges.worldKey kind o x) y).1,
        (Gauges.meshPoint I (Gauges.worldKey kind o x) y).2 + t) := by
  simp only [Gauges.meshPoint, Gauges.orientation_worldKey, add_sub_right_comm, smul_add, map_add,
    Pi.add_apply, hv, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (transverse_ne_self o).symm, smul_eq_mul, mul_zero, add_zero, mul_one]

theorem meshPoint_add_rowVector (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q : ℤ) (y : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o x) (y + toPlane (-rowVector I o q)) =
      ((Gauges.meshPoint I (Gauges.worldKey kind o x) y).1,
        (Gauges.meshPoint I (Gauges.worldKey kind o x) y).2 - (q : ℝ) / (I.plan.phaseSize : ℝ)) := by
  rw [meshPoint_add_vec I kind o x y _ (-((q : ℝ) / (I.plan.phaseSize : ℝ)))
    (by rw [R418.toPlane_neg, smul_neg, map_neg, abFrame_rowVector I o h q, neg_smul]),
    ← sub_eq_add_neg]

theorem meshPoint_add_period (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (c : ℤ)
    (y : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o x) (y + toPlane (c • I.periods o.rev)) =
      ((Gauges.meshPoint I (Gauges.worldKey kind o x) y).1,
        (Gauges.meshPoint I (Gauges.worldKey kind o x) y).2 + c) :=
  meshPoint_add_vec I kind o x y _ c (abFrame_wallPeriod I o c)

/-! ### Mesh carries -/

/-- The mesh `b` becomes the mesh `b + ρ`, with carry `d_b = rowCarry (b + ρ)`. -/
theorem meshCarry_spec (I : Run P p S) (q : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    ((b : ℕ) : ℤ) + q = ((finCycle (rowResidue I q) b : ℕ) : ℤ) +
      rowCarry I q (finCycle (rowResidue I q) b) * ((I.plan.phaseSize : ℕ) : ℤ) := by
  have := rowCarry_spec I q (finCycle (rowResidue I q) b)
  simpa only [rowPhase, Equiv.symm_apply_apply] using this

theorem phaseFraction_meshCarry (I : Run P p S) (q : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.phaseFraction I b + (q : ℝ) / (I.plan.phaseSize : ℝ) =
      Gauges.phaseFraction I (finCycle (rowResidue I q) b) +
        (rowCarry I q (finCycle (rowResidue I q) b) : ℝ) := by
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  have h := meshCarry_spec I q b
  have h' : ((b : ℕ) : ℝ) + (q : ℝ) = ((finCycle (rowResidue I q) b : ℕ) : ℝ) +
      (rowCarry I q (finCycle (rowResidue I q) b) : ℝ) * ((I.plan.phaseSize : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [Gauges.phaseFraction]
  change ((b : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) + (q : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) =
    ((finCycle (rowResidue I q) b : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) +
      (rowCarry I q (finCycle (rowResidue I q) b) : ℝ)
  field_simp
  linarith

/-! ### Anchors and potentials -/

theorem walkPointGraph_reindex {R S : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ i, R.1.1 (i + k) = S.1.1 i + z) (u : ℝ) :
    Roads.walkPointGraph R (u + k) = PilotReplacement.translatePoint z (Roads.walkPointGraph S u) := by
  apply Subtype.ext
  change walkPoint R (u + k) = walkPoint S u + toPlane z
  exact Roads.walkPoint_reindex k z hv u

/-- The cut `K` of a wall at the row-shifted sample is its cut `K + c` translated back. -/
theorem anchor_wall_rowShift (I : Run P p S) (W : WorldKey) (o : Fin 2) (q J K : ℤ) (ω : I.Ω)
    {k c : ℤ}
    (hv : ∀ i, (Links.wall I W J ω).1.1 (i + k) =
      (Links.wall I W J (completedRowShift I W o q ω)).1.1 i + rowVector I o q)
    (hc : ∀ t : ℝ, (Links.wall I W J ω).1.2 (t + k) =
      (Links.wall I W J (completedRowShift I W o q ω)).1.2 t + c) :
    Gauges.anchor I (W, Gauges.wallCopy I W J, K, 0) (completedRowShift I W o q ω) =
      PilotReplacement.translatePoint (-rowVector I o q)
        (Gauges.anchor I (W, Gauges.wallCopy I W J, K + c, 0) ω) := by
  have hcut : cutParameter (Links.wall I W J ω) (((K + c : ℤ) : ℝ)) =
      cutParameter (Links.wall I W J (completedRowShift I W o q ω)) (K : ℝ) + k := by
    rw [Int.cast_add]
    exact PilotReplacement.cutParameter_reindex k c hc _
  unfold Gauges.anchor
  rw [Gauges.anchorParameter_zero, Gauges.anchorParameter_zero]
  change Roads.walkPointGraph (Links.wall I W J (completedRowShift I W o q ω))
      (cutParameter (Links.wall I W J (completedRowShift I W o q ω)) (K : ℝ)) =
    PilotReplacement.translatePoint (-rowVector I o q)
      (Roads.walkPointGraph (Links.wall I W J ω) (cutParameter (Links.wall I W J ω) ((K + c : ℤ) : ℝ)))
  rw [hcut, walkPointGraph_reindex k _ hv, PilotReplacement.translatePoint_neg]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Potentials of wall cuts under the row shift.** -/
theorem potential_wall_rowShift (I : Run P p S) (W : WorldKey) (o : Fin 2) (q : ℤ)
    (henv : ∀ ω, Gauges.environment I W (completedRowShift I W o q ω) =
      Shape.shift (rowVector I o q) (Gauges.environment I W ω))
    (J K : ℤ) (ω : I.Ω) {k c : ℤ}
    (hv : ∀ i, (Links.wall I W J ω).1.1 (i + k) =
      (Links.wall I W J (completedRowShift I W o q ω)).1.1 i + rowVector I o q)
    (hc : ∀ t : ℝ, (Links.wall I W J ω).1.2 (t + k) =
      (Links.wall I W J (completedRowShift I W o q ω)).1.2 t + c)
    (hgood : PilotReplacement.CalGood hPF hp hMoment hμ I W ω) :
    Gauges.potential hPF hp hMoment hμ I (W, Gauges.wallCopy I W J, K, 0)
        (completedRowShift I W o q ω) =
      Gauges.potential hPF hp hMoment hμ I (W, Gauges.wallCopy I W J, K + c, 0) ω -
        PilotReplacement.calIncrement hPF hp hMoment hμ I W (rowVector I o q) ω :=
  PilotReplacement.potential_shift hPF hp hMoment hμ I (rowVector I o q) (henv ω)
    (anchor_wall_rowShift I W o q J K ω hv hc) hgood

end Gauged

/-! ### Registrations and references -/

theorem phasedNominalPoint_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (J K : ℤ) (ω : I.Ω) :
    phasedNominalPoint I (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J,
        K, 0) ω =
      toPlane (wallOrigin I o J (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) +
        K • I.periods o.rev) := by
  unfold phasedNominalPoint
  rw [displacement_wall I kind o x h J ω]
  change toPlane (_ + K • I.periods (Gauges.copyOrientation I
    (Gauges.wallCopy I (Gauges.worldKey kind o x) J))) = _
  rw [PilotPrimary.copyOrientation_wallCopy]

theorem wallOrigin_rowShift' (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (q J : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (K : ℤ) :
    wallOrigin I o J (rowPhase I q a) + K • I.periods o.rev =
      wallOrigin I o J a + (K + rowCarry I q a) • I.periods o.rev + -rowVector I o q := by
  have hO := wallOrigin_rowShift I o h q J a
  rw [add_smul]
  calc wallOrigin I o J (rowPhase I q a) + K • I.periods o.rev
      = (wallOrigin I o J (rowPhase I q a) + rowVector I o q) + K • I.periods o.rev +
          -rowVector I o q := by abel
    _ = _ := by rw [hO]; abel

theorem phasedNominalPoint_wall_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (x : ℤ × ℤ) (h : Recipes.Primary.PhaseExact I o) (q J K : ℤ) (ω : I.Ω) :
    phasedNominalPoint I (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J,
        K, 0) (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      phasedNominalPoint I (Gauges.worldKey kind o x,
          Gauges.wallCopy I (Gauges.worldKey kind o x) J,
          K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω), 0) ω +
        toPlane (-rowVector I o q) := by
  rw [phasedNominalPoint_wall I kind o x h, phasedNominalPoint_wall I kind o x h,
    phase_wall_rowShift, wallOrigin_rowShift' I o h q J _ K, R418.toPlane_add]

/-- **Registrations of wall cuts under the row shift.** -/
theorem phasedRegistration_wall_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (x : ℤ × ℤ) (h : Recipes.Primary.PhaseExact I o) (q J K : ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    phasedRegistration I b (Gauges.worldKey kind o x,
        Gauges.wallCopy I (Gauges.worldKey kind o x) J, K, 0)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      phasedRegistration I (finCycle (rowResidue I q) b) (Gauges.worldKey kind o x,
          Gauges.wallCopy I (Gauges.worldKey kind o x) J,
          K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω), 0) ω -
        (0, rowCarry I q (finCycle (rowResidue I q) b)) := by
  have hf := phaseFraction_meshCarry I q b
  unfold phasedRegistration
  simp only [labelWorld]
  rw [phasedNominalPoint_wall_rowShift I kind o x h q J K ω]
  change (⌈(Gauges.meshPoint I (Gauges.worldKey kind o x) (_ + toPlane (-rowVector I o q))).1 - 1 / 2⌉,
      ⌈(Gauges.meshPoint I (Gauges.worldKey kind o x) (_ + toPlane (-rowVector I o q))).2 -
        Gauges.phaseFraction I b - 1 / 2⌉) = _
  rw [meshPoint_add_rowVector I kind o x h q]
  apply Prod.ext
  · simp only [Prod.fst_sub, sub_zero]
  · simp only [Prod.snd_sub]
    rw [← Int.ceil_sub_intCast]
    congr 1
    linarith

/-- **References under the row shift**: the same wall, at the mesh `b''` and the row moved by
the carry, with its cut lowered by the reference wall's own carry. -/
theorem phasedReference_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ)
    (ω : I.Ω) :
    ∃ idx : ℤ,
      phasedReference I (Gauges.worldKey kind o x) (finCycle (rowResidue I q) b)
          (Z + (0, rowCarry I q (finCycle (rowResidue I q) b))) ω =
        (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x)
          (Z.1 + Gauges.absoluteStartColumn I (Gauges.worldKey kind o x)), idx, 0) ∧
      phasedReference I (Gauges.worldKey kind o x) b Z
          (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
        (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x)
          (Z.1 + Gauges.absoluteStartColumn I (Gauges.worldKey kind o x)),
          idx - rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x)
            (Z.1 + Gauges.absoluteStartColumn I (Gauges.worldKey kind o x))) ω), 0) := by
  set J := Z.1 + Gauges.absoluteStartColumn I (Gauges.worldKey kind o x) with hJ
  have hf := phaseFraction_meshCarry I q b
  have hd : Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o x) J)
      (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      wallOrigin I o J (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) +
        rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) •
          I.periods o.rev + -rowVector I o q := by
    rw [displacement_wall I kind o x h J, phase_wall_rowShift]
    simpa only [zero_smul, add_zero, zero_add] using wallOrigin_rowShift' I o h q J
      (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) 0
  refine ⟨⌈((Z.2 + rowCarry I q (finCycle (rowResidue I q) b) : ℤ) : ℝ) +
      Gauges.phaseFraction I (finCycle (rowResidue I q) b) -
      (Gauges.meshPoint I (Gauges.worldKey kind o x) (toPlane (wallOrigin I o J
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω)))).2 - 1 / 2⌉, ?_, ?_⟩
  · unfold phasedReference
    simp only [Prod.fst_add, add_zero, Prod.snd_add, ← hJ]
    rw [displacement_wall I kind o x h J]
  · unfold phasedReference
    simp only [← hJ]
    rw [hd, R418.toPlane_add, R418.toPlane_add, meshPoint_add_rowVector I kind o x h q,
      meshPoint_add_period I kind o x]
    simp only
    rw [← Int.ceil_sub_intCast]
    have hAB : (Z.2 : ℝ) + Gauges.phaseFraction I b -
          ((Gauges.meshPoint I (Gauges.worldKey kind o x) (toPlane (wallOrigin I o J
            (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω)))).2 +
            (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) : ℝ) -
            (q : ℝ) / (I.plan.phaseSize : ℝ)) - 1 / 2 =
        ((Z.2 + rowCarry I q (finCycle (rowResidue I q) b) : ℤ) : ℝ) +
            Gauges.phaseFraction I (finCycle (rowResidue I q) b) -
          (Gauges.meshPoint I (Gauges.worldKey kind o x) (toPlane (wallOrigin I o J
            (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω)))).2 - 1 / 2 -
          (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω) : ℝ) := by
      push_cast
      linarith
    rw [hAB]

/-! ### Gauge windows -/

theorem cell_rowCoordInv (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) (i : I.Coord)
    (hi : i ∉ Fields.phaseCoordinates (I := I)) :
    Gauges.cell I (Gauges.worldKey kind o x) b (rowCoordInv I (Gauges.worldKey kind o x) o q i) =
      Gauges.cell I (Gauges.worldKey kind o x) (finCycle (rowResidue I q) b) i -
        (0, rowCarry I q (finCycle (rowResidue I q) b)) := by
  have hf := phaseFraction_meshCarry I q b
  unfold Gauges.cell
  simp only
  rw [primitiveLocation_rowCoordInv I _ o q i hi, meshPoint_add_rowVector I kind o x h q]
  apply Prod.ext
  · simp only [Prod.fst_sub, sub_zero]
  · simp only [Prod.snd_sub]
    rw [← Int.floor_sub_intCast]
    congr 1
    linarith

theorem mem_square_sub_snd (R : ℕ) (u Z : ℤ × ℤ) (d : ℤ) :
    u - (0, d) ∈ Fields.square R Z ↔ u ∈ Fields.square R (Z + (0, d)) := by
  simp only [Fields.square, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, sub_zero, add_zero]
  rw [sub_sub, add_comm d]

/-- **The gauge windows under the row shift.** -/
theorem window_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) (R : ℕ)
    (Z : ℤ × ℤ) :
    {i | rowCoordInv I (Gauges.worldKey kind o x) o q i ∈
        ({j | Gauges.cell I (Gauges.worldKey kind o x) b j ∈ Fields.square R Z} ∪
          Fields.phaseCoordinates (I := I))} =
      {j | Gauges.cell I (Gauges.worldKey kind o x) (finCycle (rowResidue I q) b) j ∈
          Fields.square R (Z + (0, rowCarry I q (finCycle (rowResidue I q) b)))} ∪
        Fields.phaseCoordinates (I := I) := by
  ext i
  have hph := Set.ext_iff.mp (phaseCoordinates_rowCoordInv I (Gauges.worldKey kind o x) o q) i
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hph ⊢
  by_cases hi : i ∈ Fields.phaseCoordinates (I := I)
  · exact ⟨fun _ => Or.inr hi, fun _ => Or.inr (hph.mpr hi)⟩
  · rw [hph, cell_rowCoordInv I kind o x h q b i hi, mem_square_sub_snd]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
