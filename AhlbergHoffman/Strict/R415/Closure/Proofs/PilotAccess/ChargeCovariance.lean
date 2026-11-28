/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.LocalUCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CutIndependence
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ObjectiveMean
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateKernels
import Mathlib.Tactic

/-! # The charge under the completed coarse shift

The charge at `z` is a kernel, on the test cells and all phases, of the local envelopes at the two
endpoint cells. Its kernel set moves with the shift: the relabeled set at `z` is the set at
`z + relativeSite o d` (`ccsSet_chargeCells`, the test cells move by the mesh shift). Since it keeps
every phase, the kernel at a phase template is the kernel of the function at the template
(`spatialKernel_withPhases`). The local envelopes read only spatial coordinates and the phases of
finitely many wall keys (`dep_of_neighborhood`, `completedCoarseShift_agree`), so the almost sure
covariance of the local envelopes holds at
every phase template (`ae_withPhases_of_ae`: a finite phase pattern has positive probability), and the
two charges agree almost surely (`charge_ccs`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Almost sure equalities at a phase template -/

/-- **Almost sure equalities at a phase template.** If `f = g` almost surely, and both read only
spatial coordinates and the phases of the keys of a finite set `K`, then `f = g` almost surely at
every phase template. -/
theorem ae_withPhases_of_ae (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {f g : I.Ω → ℝ≥0∞}
    (K : Finset (WorldKey × (ℤ × ℤ)))
    (hf : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) →
      (∀ k ∈ K, x (.inr (.inr k)) = y (.inr (.inr k))) → f x = f y)
    (hg : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) →
      (∀ k ∈ K, x (.inr (.inr k)) = y (.inr (.inr k))) → g x = g y)
    (hfg : f =ᵐ[I.Q F] g) :
    (fun ω => f (withPhases I π ω)) =ᵐ[I.Q F] fun ω => g (withPhases I π ω) := by
  set A : Set I.Coord := (fun k => (Sum.inr (Sum.inr k) : I.Coord)) '' ↑K with hA
  have hmerge : ∀ x ω : I.Ω, (∀ k ∈ K, x (.inr (.inr k)) = π k) →
      f (withPhases I π ω) = f (merge A x ω) ∧ g (withPhases I π ω) = g (merge A x ω) := by
    intro x ω hx
    have h1 : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → withPhases I π ω i = merge A x ω i := by
      intro i hi
      have hiA : i ∉ A := by
        rintro ⟨k, -, rfl⟩
        exact hi ⟨k.1, k.2, rfl⟩
      rw [withPhases_of_not_mem I π ω hi]
      simp only [merge, hiA, ite_false]
    have h2 : ∀ k ∈ K, withPhases I π ω (.inr (.inr k)) = merge A x ω (.inr (.inr k)) := by
      intro k hk
      have hkA : (Sum.inr (Sum.inr k) : I.Coord) ∈ A := ⟨k, hk, rfl⟩
      simp only [merge, hkA, ite_true]
      exact (hx k hk).symm
    exact ⟨hf _ _ h1 h2, hg _ _ h1 h2⟩
  have hmp := measurePreserving_merge (World.coordinateLaw (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) F) A
  have h2 : ∀ᵐ q ∂(I.Q F).prod (I.Q F), f (merge A q.1 q.2) = g (merge A q.1 q.2) := by
    rw [Q_eq_infinitePi I] at hfg ⊢
    exact hmp.quasiMeasurePreserving.ae hfg
  have h3 := Measure.ae_ae_of_ae_prod h2
  obtain ⟨x, hxgood, hxπ⟩ : ∃ x : I.Ω, (∀ᵐ y ∂I.Q F, f (merge A x y) = g (merge A x y)) ∧
      ∀ k ∈ K, x (.inr (.inr k)) = π k := by
    by_contra hne
    apply measure_phasePattern_ne_zero (F := F) I π K
    exact measure_mono_null (fun x hx hgood => hne ⟨x, hgood, hx⟩) (ae_iff.mp h3)
  filter_upwards [hxgood] with ω hω
  rw [(hmerge x ω hxπ).1, (hmerge x ω hxπ).2]
  exact hω

/-! ### The local envelopes read finitely many phases -/

theorem phaseSet_eq_phaseCoordinates (I : Run P p S) :
    phaseSet I = Fields.phaseCoordinates (I := I) := rfl

theorem neighborhood_phase (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) {i : I.Coord}
    (hi : i ∈ RealizedAccess.neighborhood I o R c) (hp : i ∈ Fields.phaseCoordinates (I := I)) :
    ∃ j, i = Sum.inr (Sum.inr (RealizedAccess.keys I o R c j)) := by
  rcases hi with ⟨-, hsp⟩ | ⟨k, ⟨j, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl⟩ := hp
    exact absurd rfl (hsp (a, b))
  · exact ⟨j, rfl⟩

/-- A function reading only the neighbourhood reads only spatial coordinates and its wall keys. -/
theorem dep_of_neighborhood (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) {f : I.Ω → ℝ≥0∞}
    (hf : DependsOn I f (RealizedAccess.neighborhood I o R c)) :
    ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) →
      (∀ k ∈ Finset.univ.image (RealizedAccess.keys I o R c),
        x (.inr (.inr k)) = y (.inr (.inr k))) → f x = f y := by
  intro x y hsp hph
  refine hf x y fun i hi => ?_
  by_cases hp : i ∈ Fields.phaseCoordinates (I := I)
  · obtain ⟨j, rfl⟩ := neighborhood_phase I o R c hi hp
    exact hph _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact hsp i hp

/-- Samples agreeing on the relabeled set have shifts agreeing on the set. -/
theorem completedCoarseShift_agree (I : Run P p S) (w : WorldKey) (d : Site) {A : Set I.Coord}
    {x y : I.Ω} (hxy : ∀ i ∈ PilotAudited.ccsSet I w d A, x i = y i) :
    ∀ q ∈ A, completedCoarseShift I w d x q = completedCoarseShift I w d y q := by
  intro q hq
  have h := hxy _ ⟨q, hq, rfl⟩
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x'⟩ <;> exact h

/-! ### The kernel set of the charge -/

theorem mem_testCells_add (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z z' : Site) (c' : ℤ × ℤ) :
    c' ∈ RealizedAccess.testCells D I o ty (z + z') ↔
      c' - siteVec z' ∈ RealizedAccess.testCells D I o ty z := by
  have e1 : c'.1 - (siteVec (z + z')).1 = (c' - siteVec z').1 - (siteVec z).1 := by
    rw [PilotAudited.siteVec_add, Prod.fst_add, Prod.fst_sub]
    ring
  have e2 : c'.2 - (siteVec (z + z')).2 = (c' - siteVec z').2 - (siteVec z).2 := by
    rw [PilotAudited.siteVec_add, Prod.snd_add, Prod.snd_sub]
    ring
  simp only [RealizedAccess.testCells, Set.mem_ofPred_eq, mem_cellBox, e1, e2]

/-- **The relabeled kernel set of the charge** at `z` is that at `z + relativeSite o d`. -/
theorem ccsSet_chargeCells (D : AccessDesign) (I : Run P p S) (o : Fin 2) (d : Site)
    (ty : TestType) (z : Site) :
    PilotAudited.ccsSet I (RealizedAccess.world o) d
        (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∪ phaseSet I) =
      RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty
        (z + RealizedAccess.relativeSite o d) ∪ phaseSet I := by
  set w := RealizedAccess.world o with hw
  set v := siteVec (RealizedAccess.relativeSite o d) with hv
  have hms : PilotAudited.meshShift d w = v := by
    simp only [PilotAudited.meshShift, hw, RealizedAccess.world, Gauges.orientation_worldKey, hv,
      PilotAudited.siteVec_relativeSite]
  have hcell : ∀ q, q ∉ Fields.phaseCoordinates (I := I) →
      RealizedAccess.cell I o (PilotAudited.ccsCoord I w d q) = RealizedAccess.cell I o q + v := by
    intro q hq
    rw [← hms]
    exact PilotAudited.cell_ccsCoord I w d w _ q hq
  rw [phaseSet_eq_phaseCoordinates]
  ext q
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hp : i ∈ Fields.phaseCoordinates (I := I)
    · exact Or.inr ((PilotAudited.ccsCoord_mem_phase_iff I w d i).2 hp)
    · rcases hi with hi | hi
      · left
        show RealizedAccess.cell I o (PilotAudited.ccsCoord I w d i) ∈
          RealizedAccess.testCells D I o ty (z + RealizedAccess.relativeSite o d)
        rw [hcell i hp, mem_testCells_add, ← hv, add_sub_cancel_right]
        exact hi
      · exact absurd hi hp
  · intro hq
    refine ⟨PilotAudited.ccsCoordInv I w d q, ?_, PilotAudited.ccsCoord_inv I w d q⟩
    by_cases hp : q ∈ Fields.phaseCoordinates (I := I)
    · right
      rw [← PilotAudited.ccsCoord_inv I w d q] at hp
      exact (PilotAudited.ccsCoord_mem_phase_iff I w d _).1 hp
    · rcases hq with hq | hq
      · have hnp : PilotAudited.ccsCoordInv I w d q ∉ Fields.phaseCoordinates (I := I) := by
          intro h
          apply hp
          rw [← PilotAudited.ccsCoord_inv I w d q]
          exact (PilotAudited.ccsCoord_mem_phase_iff I w d _).2 h
        left
        have h1 := hcell _ hnp
        rw [PilotAudited.ccsCoord_inv] at h1
        have hq' : RealizedAccess.cell I o q ∈
            RealizedAccess.testCells D I o ty (z + RealizedAccess.relativeSite o d) := hq
        rw [mem_testCells_add, h1, ← hv, add_sub_cancel_right] at hq'
        exact hq'
      · exact absurd hq hp

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The charge at a phase template is covariant under the completed coarse
shift**, given the covariance of the local envelopes. -/
theorem charge_ccs (D : AccessDesign) (I : Run P p S) (o : Fin 2) (d : Site) (z : Site)
    (ty : TestType) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hU : ∀ c : ℤ × ℤ, (fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o
        (c + siteVec (RealizedAccess.relativeSite o d)) ω) =ᵐ[I.Q F]
      fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o c
        (completedCoarseShift I (RealizedAccess.world o) d ω)) :
    (fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o ty
        (z + RealizedAccess.relativeSite o d) (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o ty z
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) := by
  set w := RealizedAccess.world o with hw
  set rd := RealizedAccess.relativeSite o d with hrd
  set A' := RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty (z + rd) ∪ phaseSet I
    with hA'
  set R := RealizedAccess.envelopeRadius D I.plan.H with hR
  have hphase : phaseSet I ⊆ A' := subset_union_right
  -- the template covariance of the local envelopes, at the two endpoint cells
  have hloc : ∀ c : ℤ × ℤ, ∀ᵐ ω ∂I.Q F,
      spatialKernel (I.Q F) A' (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o (c + siteVec rd)
        (withPhases I π ω')) ω =
      spatialKernel (I.Q F) A' (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o c
        (completedCoarseShift I w d (withPhases I π ω'))) ω := by
    intro c
    refine spatialKernel_congr_ae (F := F) I A' ?_
    refine ae_withPhases_of_ae (F := F) I π
      (Finset.univ.image (RealizedAccess.keys I o R (c + siteVec rd)))
      (dep_of_neighborhood I o R _ (spatialKernel_dependsOn I _ _ _)) ?_ (hU c)
    refine dep_of_neighborhood I o R (c + siteVec rd) fun x y hxy => ?_
    have hxy' : ∀ i ∈ PilotAudited.ccsSet I w d (RealizedAccess.neighborhood I o R c), x i = y i := by
      rw [ccsSet_neighborhood I o d R c]
      exact hxy
    exact spatialKernel_dependsOn I _ _ _ _ _ (completedCoarseShift_agree I w d hxy')
  have hin : ty.inCell + siteVec (z + rd) = (ty.inCell + siteVec z) + siteVec rd := by
    rw [PilotAudited.siteVec_add]
    abel
  have hout : ty.outCell + siteVec (z + rd) = (ty.outCell + siteVec z) + siteVec rd := by
    rw [PilotAudited.siteVec_add]
    abel
  filter_upwards [hloc (ty.inCell + siteVec z), hloc (ty.outCell + siteVec z)] with ω h1 h2
  unfold RealizedAccess.charge
  rw [spatialKernel_ccs, spatialKernel_ccs, ccsSet_chargeCells, hin, hout,
    spatialKernel_withPhases I (I.Q F) π hphase, spatialKernel_withPhases I (I.Q F) π hphase,
    spatialKernel_withPhases I (I.Q F) π hphase, spatialKernel_withPhases I (I.Q F) π hphase, h1, h2]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
