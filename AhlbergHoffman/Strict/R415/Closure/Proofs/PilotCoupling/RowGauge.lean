/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowLabels
import Mathlib.Tactic

/-! # The phased gauges under the row shift

`ae_phasedGauge_transport` is the kernel algebra behind it, for any sample map `T` that:
* transports product kernels along a coordinate relabeling `σ⁻¹` fixing the phase coordinates;
* permutes the gauge windows of the offset meshes by `b ↦ e b`, with row moves `δ b`.

It also needs the potential of the label `l` at `T ω` to equal that of a phase-dependent label
`l' ω` up to a phase-free centered function, together with the corresponding potential
differences and registrations. Then the summand of mesh `b` of the gauge of `l` at `T ω` is the
summand of mesh `e b` of the gauge of `l' ω` at `ω`, and the sum is a permutation of the mesh
sum.

For the row shift (`ae_phasedGauge_rowShift`), the cut `K` of wall `J` at `T ω` has the gauge of
the cut `K + c_J(ω)` at `ω`. The average over offsets has exact covariance under row translations.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

omit [IsProbabilityMeasure F] in
theorem signedKernel_congr_merge (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ} (ω : I.Ω)
    (hfg : ∀ y, f (Access.merge A ω y) = g (Access.merge A ω y)) :
    Access.signedKernel (I.Q F) A f ω = Access.signedKernel (I.Q F) A g ω := by
  unfold Access.signedKernel
  congr 1
  funext y
  exact hfg y

theorem phase_merge (I : Run P p S) (A : Set I.Coord)
    (hA : Fields.phaseCoordinates (I := I) ⊆ A) (r : RoadCopy I.periods I.plan.phaseSize)
    (ω y : I.Ω) : Gauges.phase I r (Access.merge A ω y) = Gauges.phase I r ω := by
  unfold Gauges.phase
  split_ifs
  · change Access.merge A ω y (.inr (.inr (r.1.1, Gauges.copyOrigin I r))) =
      ω (.inr (.inr (r.1.1, Gauges.copyOrigin I r)))
    unfold Access.merge
    rw [ite_eq_left (hA ⟨_, _, rfl⟩)]
  · rfl

/-- **Transport of a phased gauge** along a sample map that relabels coordinates, fixes the
phases and permutes the offset meshes. -/
theorem ae_phasedGauge_transport (I : Run P p S) (W : WorldKey) (T : I.Ω → I.Ω)
    (σinv : I.Coord → I.Coord) (e : Equiv.Perm (Fin (I.plan.phaseSize : ℕ)))
    (δ : Fin (I.plan.phaseSize : ℕ) → ℤ)
    (hK : ∀ (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω),
      Access.signedKernel (I.Q F) A f (T ω) =
        Access.signedKernel (I.Q F) {i | σinv i ∈ A} (fun ω' => f (T ω')) ω)
    (hΦ : {i | σinv i ∈ Fields.phaseCoordinates (I := I)} = Fields.phaseCoordinates (I := I))
    (hwin : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      {i | σinv i ∈ ({j | Gauges.cell I W b j ∈ Fields.square (phasedRadius I) Z} ∪
          Fields.phaseCoordinates (I := I))} =
        {j | Gauges.cell I W (e b) j ∈ Fields.square (phasedRadius I) (Z + (0, δ b))} ∪
          Fields.phaseCoordinates (I := I))
    (l : I.Λ) (hl : labelWorld l = W) (l' : I.Ω → I.Λ) (hl' : ∀ ω, labelWorld (l' ω) = W)
    (hl'm : ∀ (A : Set I.Coord), Fields.phaseCoordinates (I := I) ⊆ A →
      ∀ ω y, l' (Access.merge A ω y) = l' ω)
    (hreg : ∀ ω b, phasedRegistration I b l (T ω) =
      phasedRegistration I (e b) (l' ω) ω - (0, δ b))
    (c : I.Ω → ℝ)
    (hc : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → c x = c y)
    (hci : Integrable c (I.Q F)) (hc0 : ∫ ω, c ω ∂I.Q F = 0)
    (hV : (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I (l' ω) ω - c ω)
    (hΔ : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
        Gauges.potential hPF hp hMoment hμ I
          (phasedReference I W b (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) (T ω))
          (T ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I (l' ω) ω -
        Gauges.potential hPF hp hMoment hμ I
          (phasedReference I W (e b)
            (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (0, δ b)) ω) ω) :
    ∀ᵐ ω ∂I.Q F, phasedGauge hPF hp hMoment hμ I l (T ω) =
      phasedGauge hPF hp hMoment hμ I (l' ω) ω := by
  have h2 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      Access.signedKernel (I.Q F)
          ({j | Gauges.cell I W (e b) j ∈ Fields.square (phasedRadius I) (Z + (0, δ b))} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I W b (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)))
                (T ω)) (T ω)) ω =
        Access.signedKernel (I.Q F)
          ({j | Gauges.cell I W (e b) j ∈ Fields.square (phasedRadius I) (Z + (0, δ b))} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I (l' ω) ω -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I W (e b)
                (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (0, δ b)) ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun Z =>
      PilotReplacement.ae_signedKernel_congr I _ (hΔ b Z)
  have h3 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I W b (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)))
                (T ω)) (T ω)) ω =
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I (l' ω) ω -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I W (e b)
                (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (0, δ b)) ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun Z =>
      PilotReplacement.ae_signedKernel_congr I _ (hΔ b Z)
  filter_upwards [PilotReplacement.ae_signedKernel_congr I (Fields.phaseCoordinates (I := I)) hV,
    h2, h3] with ω h1 h2 h3
  simp only [phasedGauge]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hl, hl' ω, hreg ω b, hK, hK, hK, hΦ, hwin, h1,
    PilotReplacement.signedKernel_phase_sub I _ c hc hci hc0 ω, h2 b _, h3 b _]
  have hZ1 : phasedRegistration I (e b) (l' ω) ω - (0, δ b) + (0, δ b) =
      phasedRegistration I (e b) (l' ω) ω := sub_add_cancel _ _
  have hZ2 : phasedRegistration I (e b) (l' ω) ω - (0, δ b) +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (0, δ b) =
      phasedRegistration I (e b) (l' ω) ω +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) := by abel
  rw [hZ2, hZ1]
  have hA : ∀ A : Set I.Coord, Fields.phaseCoordinates (I := I) ⊆ A →
      ∀ g : I.Λ → I.Ω → ℝ,
        Access.signedKernel (I.Q F) A (fun ω' => g (l' ω') ω') ω =
          Access.signedKernel (I.Q F) A (g (l' ω)) ω := fun A hA g =>
    signedKernel_congr_merge I A ω fun y => by rw [hl'm A hA ω y]
  rw [hA _ le_rfl (fun l₀ ω' => Gauges.potential hPF hp hMoment hμ I l₀ ω'),
    hA _ subset_union_right (fun l₀ ω' => Gauges.potential hPF hp hMoment hμ I l₀ ω' -
      Gauges.potential hPF hp hMoment hμ I (phasedReference I W (e b)
        (phasedRegistration I (e b) (l' ω) ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω') ω'),
    hA _ le_rfl (fun l₀ ω' => Gauges.potential hPF hp hMoment hμ I l₀ ω' -
      Gauges.potential hPF hp hMoment hμ I (phasedReference I W (e b)
        (phasedRegistration I (e b) (l' ω) ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω') ω')]

/-- **The phased gauge of a wall cut under the row shift.** -/
theorem ae_phasedGauge_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (q : ℤ)
    (h : Recipes.Primary.PhaseExact I o)
    (hmp : MeasurePreserving (completedRowShift I (Gauges.worldKey kind o x) o q) (I.Q F) (I.Q F))
    (henv : ∀ ω, Gauges.environment I (Gauges.worldKey kind o x)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      Shape.shift (rowVector I o q) (Gauges.environment I (Gauges.worldKey kind o x) ω))
    (J K : ℤ) :
    ∀ᵐ ω ∂I.Q F, phasedGauge hPF hp hMoment hμ I
        (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J, K, 0)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      phasedGauge hPF hp hMoment hμ I
        (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J,
          K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω), 0)
        ω := by
  have hE : ∀ᵐ ω ∂I.Q F, (∀ J' : ℤ, PilotReplacement.RoadShiftRel
      (Links.wall I (Gauges.worldKey kind o x) J' ω)
      (Links.wall I (Gauges.worldKey kind o x) J' (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q)
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J') ω))) ∧
      PilotReplacement.CalGood hPF hp hMoment hμ I (Gauges.worldKey kind o x) ω := by
    filter_upwards [ae_wall_rowShift hPF I kind o x q h henv,
      PilotReplacement.ae_calGood hPF hp hMoment hμ I (Gauges.worldKey kind o x)] with ω h1 h2
    exact ⟨h1, h2⟩
  have hpot : ∀ ω, (∀ J' : ℤ, PilotReplacement.RoadShiftRel
      (Links.wall I (Gauges.worldKey kind o x) J' ω)
      (Links.wall I (Gauges.worldKey kind o x) J' (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q)
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J') ω))) →
      PilotReplacement.CalGood hPF hp hMoment hμ I (Gauges.worldKey kind o x) ω →
      ∀ J' K' : ℤ, Gauges.potential hPF hp hMoment hμ I
          (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J', K', 0)
          (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
        Gauges.potential hPF hp hMoment hμ I
          (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J',
            K' + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J') ω),
            0) ω -
          PilotReplacement.calIncrement hPF hp hMoment hμ I (Gauges.worldKey kind o x)
            (rowVector I o q) ω := by
    intro ω hw hg J' K'
    obtain ⟨k, hv, hc⟩ := hw J'
    exact potential_wall_rowShift hPF hp hMoment hμ I _ o q henv J' K' ω hv hc hg
  refine ae_phasedGauge_transport hPF hp hMoment hμ I (Gauges.worldKey kind o x)
    (completedRowShift I (Gauges.worldKey kind o x) o q) (rowCoordInv I (Gauges.worldKey kind o x) o q)
    (finCycle (rowResidue I q)) (fun b => rowCarry I q (finCycle (rowResidue I q) b))
    (signedKernel_rowShift I _ o q hmp) (phaseCoordinates_rowCoordInv I _ o q)
    (fun b Z => window_rowShift I kind o x h q b (phasedRadius I) Z) _ rfl
    (fun ω => (Gauges.worldKey kind o x, Gauges.wallCopy I (Gauges.worldKey kind o x) J,
      K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω), 0))
    (fun ω => rfl) (fun A hA ω y => by rw [phase_merge I A hA])
    (fun ω b => phasedRegistration_wall_rowShift I kind o x h q J K b ω)
    (PilotReplacement.calIncrement hPF hp hMoment hμ I (Gauges.worldKey kind o x) (rowVector I o q))
    (PilotReplacement.calIncrement_phaseFree hPF hp hMoment hμ I _ _)
    (PilotReplacement.integrable_calIncrement hPF hp hMoment hμ I _ _)
    (PilotReplacement.integral_calIncrement hPF hp hMoment hμ I _ _) ?_ ?_
  · filter_upwards [hE] with ω hω
    exact hpot ω hω.1 hω.2 J K
  · intro b Z
    filter_upwards [hE] with ω hω
    obtain ⟨idx, h1, h2⟩ := phasedReference_rowShift I kind o x h q b
      (Z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω
    rw [h2, h1, hpot ω hω.1 hω.2 J K, hpot ω hω.1 hω.2 _ _, sub_add_cancel]
    ring

/-- **The marked wall gauges under the row shift.** -/
theorem ae_markedGauge_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (q : ℤ)
    (h : Recipes.Primary.PhaseExact I o)
    (hmp : MeasurePreserving (completedRowShift I (Gauges.worldKey kind o x) o q) (I.Q F) (I.Q F))
    (henv : ∀ ω, Gauges.environment I (Gauges.worldKey kind o x)
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      Shape.shift (rowVector I o q) (Gauges.environment I (Gauges.worldKey kind o x) ω)) :
    ∀ᵐ ω ∂I.Q F, ∀ J K : ℤ, phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) J
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o x) J ω
        (K + rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) J) ω)) := by
  rw [ae_all_iff]
  intro J
  rw [ae_all_iff]
  intro K
  exact ae_phasedGauge_rowShift hPF hp hMoment hμ I kind o x q h hmp henv J K

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
