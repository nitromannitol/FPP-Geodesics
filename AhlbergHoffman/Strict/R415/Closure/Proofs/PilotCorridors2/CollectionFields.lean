/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.H3Routes
import Mathlib.Tactic

/-! # The realized collection fields at one phase assignment

Fix one phase assignment `π`. The realized rewards, charges and attachment envelopes of the
sparse tests are evaluated at `withPhases π`.
* A template reward equals the reward at every assignment that agrees with the template on its
  keys (`rewardTemplate_eq_withPhases`), because the reward's kernel keeps only those phases.
* The rewards and the charges are measurable for the observation of the sparse test cells
  (`measurable_reward_observed`, `measurable_charge_observed`).
* **The charge is the conditional mean of the attachment envelope** given that observation
  (`setIntegral_attach_eq`). The envelope `localU` reads only cells within `envelopeRadius` of its
  center, and the sparse spacing keeps them away from the other tests' cells
  (`disjoint_sparse_offset`).
* **Unobserved terms keep their means** (`setIntegral_le_of_ae_eq_kernel`): a term equal a.e. to
  its kernel on the unobserved coordinates has conditional mean equal to its mean.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

section Fields

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A template reward is the reward at any assignment agreeing with the template on its keys. -/
theorem rewardTemplate_eq_withPhases (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ν : Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ))
    (z : Site) (t : Fin D.τ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hπ : ∀ i, π (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) i) =
      ν i) (ω : I.Ω) :
    rewardTemplate hPF hp hMoment hμ D I o ν z t ω =
      RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π ω) := by
  unfold rewardTemplate RealizedAccess.reward
  congr 1
  apply spatialKernel_eq_of_agree
  rintro i (⟨-, hi⟩ | ⟨k, ⟨j, rfl⟩, rfl⟩)
  · rw [withPhases_spatial I _ ω hi, withPhases_spatial I _ ω hi]
  · rw [withPhases_phase, withPhases_phase]
    have h : ∃ j', RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j' =
        RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j := ⟨j, rfl⟩
    simp only [indexedTemplate, h, dite_true]
    rw [← hπ (Classical.choose h), Classical.choose_spec h]

theorem dependsOn_reward (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (t : Fin D.τ) :
    DependsOn I (RealizedAccess.reward hPF hp hMoment hμ D I o z t)
      (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t) z ∩ spatialSet I ∪
        phaseCoord I '' Set.range
          (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z))) := by
  intro x y h
  unfold RealizedAccess.reward
  rw [spatialKernel_eq_of_agree _ _ _ h]

theorem eq_phaseCoord_of_notMem_spatialSet (I : Run P p S) {i : I.Coord}
    (hs : i ∉ spatialSet I) : ∃ k, i = phaseCoord I k := by
  obtain ⟨k, hk⟩ := not_forall.1 hs
  exact ⟨k, not_not.1 hk⟩

theorem dependsOn_charge (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) :
    DependsOn I (RealizedAccess.charge hPF hp hMoment hμ D I o ty z)
      (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∩ spatialSet I ∪
        phaseCoord I '' univ) := by
  intro x y h
  have h' : ∀ i ∈ RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∪ phaseSet I,
      x i = y i := by
    intro i hi
    by_cases hs : i ∈ spatialSet I
    · refine h i (Or.inl ⟨hi.resolve_right ?_, hs⟩)
      rintro ⟨w, x', hwx⟩
      exact hs (w, x') hwx
    · obtain ⟨k, rfl⟩ := eq_phaseCoord_of_notMem_spatialSet I hs
      exact h _ (Or.inr ⟨k, trivial, rfl⟩)
  unfold RealizedAccess.charge
  rw [spatialKernel_eq_of_agree _ _ _ h', spatialKernel_eq_of_agree _ _ _ h']

theorem dependsOn_localU (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) :
    DependsOn I (RealizedAccess.localU hPF hp hMoment hμ D I o c)
      (RealizedAccess.cell I o ⁻¹' ↑(cellBox c (RealizedAccess.envelopeRadius D I.plan.H)) ∩
          spatialSet I ∪
        phaseCoord I '' Set.range
          (RealizedAccess.keys I o (RealizedAccess.envelopeRadius D I.plan.H) c)) :=
  fun _ _ h => spatialKernel_eq_of_agree _ _ _ h

theorem measurable_localU (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (hU : Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c)) :
    Measurable (RealizedAccess.localU hPF hp hMoment hμ D I o c) :=
  measurable_spatialKernel _ _ hU

theorem measurable_charge (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c)) :
    Measurable (RealizedAccess.charge hPF hp hMoment hμ D I o ty z) := by
  unfold RealizedAccess.charge
  exact (((measurable_spatialKernel _ _ (measurable_localU hPF hp hMoment hμ D I o _
    (hU _))).ennreal_toNNReal.coe_nnreal_real).add (measurable_spatialKernel _ _
    (measurable_localU hPF hp hMoment hμ D I o _ (hU _))).ennreal_toNNReal.coe_nnreal_real).div_const _

/-- The cells of a sparse test lie in its observed set. -/
theorem mem_observed {D : AccessDesign} {I : Run P p S} {o : Fin 2} {ty : TestType} {Sp : ℕ+}
    {v : Fin 2 → Fin (Sp : ℕ)} {w : Site} {i : I.Coord}
    (hi : i ∈ RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty (sparseSite Sp v w) ∩
      spatialSet I) :
    i ∈ RealizedAccess.observed D I o ty Sp v :=
  ⟨hi.2, w, hi.1⟩

theorem measurable_reward_observed (D : AccessDesign) (I : Run P p S) (o : Fin 2) (t : Fin D.τ)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (w : Site) (hm : Measurable (RealizedAccess.reward hPF hp hMoment hμ D I o (sparseSite Sp v w) t)) :
    Measurable[World.observation (RealizedAccess.observed D I o (D.type t) Sp v)]
      (fun ω => (RealizedAccess.reward hPF hp hMoment hμ D I o (sparseSite Sp v w) t
        (withPhases I π ω) : ℝ)) := by
  have y₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  have h := measurable_observation_of_dependsOn I (hm.comp (measurable_withPhases I π))
    (dependsOn_withPhases I (dependsOn_reward hPF hp hMoment hμ D I o (sparseSite Sp v w) t) π) y₀
  exact (h.mono (observation_mono I fun i hi => mem_observed hi) le_rfl).coe_nnreal_real

theorem measurable_charge_observed (D : AccessDesign) (I : Run P p S) (o : Fin 2) (t : Fin D.τ)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (w : Site) (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c)) :
    Measurable[World.observation (RealizedAccess.observed D I o (D.type t) Sp v)]
      (fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) (sparseSite Sp v w)
        (withPhases I π ω)) := by
  have y₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  have h := measurable_observation_of_dependsOn I
    ((measurable_charge hPF hp hMoment hμ D I o _ _ hU).comp (measurable_withPhases I π))
    (dependsOn_withPhases I (dependsOn_charge hPF hp hMoment hμ D I o (D.type t)
      (sparseSite Sp v w)) π) y₀
  exact h.mono (observation_mono I fun i hi => mem_observed hi) le_rfl

/-! ### Integrability -/

theorem integrable_localU_withPhases (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hU : Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hfin : ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≠ ∞) :
    Integrable (fun ω => (RealizedAccess.localU hPF hp hMoment hμ D I o c
      (withPhases I π ω)).toReal) (I.Q F) :=
  integrable_toReal_of_lintegral_ne_top
    ((measurable_localU hPF hp hMoment hμ D I o c hU).comp (measurable_withPhases I π)).aemeasurable
    hfin

/-- The charge at a phase assignment, as the kernels of the template envelopes. -/
theorem charge_withPhases_eq (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    RealizedAccess.charge hPF hp hMoment hμ D I o ty z (withPhases I π ω) =
      ((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∪
          phaseSet I) (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o
            (ty.inCell + siteVec z) (withPhases I π ω')) ω).toReal +
        (spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∪
          phaseSet I) (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o
            (ty.outCell + siteVec z) (withPhases I π ω')) ω).toReal) / I.β := by
  unfold RealizedAccess.charge
  rw [spatialKernel_withPhases, spatialKernel_withPhases, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.coe_toNNReal_eq_toReal]

theorem integrable_charge_withPhases (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ty : TestType) (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hfin : ∀ c, ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≠ ∞) :
    Integrable (fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o ty z (withPhases I π ω))
      (I.Q F) := by
  have hK : ∀ c, Integrable (fun ω => (spatialKernel (I.Q F)
      (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o ty z ∪ phaseSet I)
      (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω')) ω).toReal)
      (I.Q F) := by
    intro c
    have hm : Measurable (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o c
        (withPhases I π ω')) :=
      (measurable_localU hPF hp hMoment hμ D I o c (hU c)).comp (measurable_withPhases I π)
    refine integrable_toReal_of_lintegral_ne_top (measurable_spatialKernel _ _ hm).aemeasurable ?_
    rw [show I.Q F = Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F)
      from rfl, lintegral_spatialKernel _ _ hm]
    exact hfin c
  simp_rw [charge_withPhases_eq hPF hp hMoment hμ D I o ty z π]
  exact ((hK _).add (hK _)).div_const _

/-! ### The charge is the conditional mean of the attachment envelope -/

/-- The sparse spacing exceeds an endpoint offset, the envelope radius and the halo box. -/
theorem envelope_spacing (D : AccessDesign) (H : ℕ) (t : Fin D.τ) {o : ℤ × ℤ}
    (ho : o = (D.type t).inCell ∨ o = (D.type t).outCell) :
    max |o.1| |o.2| + (RealizedAccess.envelopeRadius D H : ℕ) +
      (((D.type t).box + D.margin : ℕ) : ℤ) < ((corridorSpacing D H : ℕ) : ℤ) := by
  set M := Finset.univ.sup (fun t : Fin D.τ =>
    (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) with hM
  have hle : (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs ≤ M :=
    Finset.le_sup (f := fun t : Fin D.τ =>
      (D.type t).box + (D.type t).window +
        ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
        ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
        (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  have hT : RealizedAccess.testRadius D H = RealizedAccess.envelopeRadius D H + D.margin +
      D.supportRadius + M + 10 := rfl
  have hS : ((corridorSpacing D H : ℕ) : ℤ) = 200 * ((RealizedAccess.testRadius D H : ℤ) + 1) := by
    have h : ((corridorSpacing D H : ℕ) : ℤ) =
        ((200 * (RealizedAccess.testRadius D H + 1) : ℕ) : ℤ) := rfl
    rw [h]
    push_cast
    ring
  have hmax : max |o.1| |o.2| ≤ (o.1.natAbs : ℤ) + o.2.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact max_le (by omega) (by omega)
  have hleN : (D.type t).box + o.1.natAbs + o.2.natAbs ≤ M := by
    rcases ho with rfl | rfl <;> omega
  have hle' : ((D.type t).box : ℤ) + o.1.natAbs + o.2.natAbs ≤ M := by exact_mod_cast hleN
  have h1 : (0 : ℤ) ≤ RealizedAccess.envelopeRadius D H := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ D.margin := Nat.cast_nonneg _
  have h3 : (0 : ℤ) ≤ D.supportRadius := Nat.cast_nonneg _
  have h4 : (0 : ℤ) ≤ M := Nat.cast_nonneg _
  rw [hS, hT]
  push_cast
  linarith

/-- On the observed set the envelope kernel of a sparse test sees only its own test cells. -/
theorem spatialKernel_localU_observed (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (t : Fin D.τ) (v : Fin 2 → Fin (corridorSpacing D I.plan.H : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {c₀ : ℤ × ℤ}
    (hc₀ : c₀ = (D.type t).inCell ∨ c₀ = (D.type t).outCell) (ω : I.Ω) :
    spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t)
        (sparseSite (corridorSpacing D I.plan.H) v w) ∪ phaseSet I)
        (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o
          (c₀ + siteVec (sparseSite (corridorSpacing D I.plan.H) v w)) (withPhases I π ω')) ω =
      spatialKernel (I.Q F) ((RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t)
        (sparseSite (corridorSpacing D I.plan.H) v w) ∪ phaseSet I) ∪
          RealizedAccess.observed D I o (D.type t) (corridorSpacing D I.plan.H) v)
        (fun ω' => RealizedAccess.localU hPF hp hMoment hμ D I o
          (c₀ + siteVec (sparseSite (corridorSpacing D I.plan.H) v w)) (withPhases I π ω')) ω := by
  apply spatialKernel_congr (I.Q F) (M := RealizedAccess.cell I o ⁻¹'
    ↑(cellBox (c₀ + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
      (RealizedAccess.envelopeRadius D I.plan.H)) ∩ spatialSet I)
  · ext i
    simp only [mem_inter_iff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, h2⟩
      · obtain ⟨-, w', hw'⟩ := h1
        by_cases hww : w' = w
        · subst hww
          exact ⟨Or.inl hw', h2⟩
        · exfalso
          have hd := disjoint_sparse_offset (corridorSpacing D I.plan.H) v (Ne.symm hww) c₀
            (RealizedAccess.envelopeRadius D I.plan.H) ((D.type t).box + D.margin)
            (envelope_spacing D I.plan.H t hc₀)
          exact Finset.disjoint_left.1 hd (Finset.mem_coe.1 h2.1) hw'.1
  · exact dependsOn_withPhases I (dependsOn_localU hPF hp hMoment hμ D I o _) π

/-- **The charge is the conditional mean of the attachment envelope** given the observation of
all sparse test cells. -/
theorem setIntegral_attach_eq (D : AccessDesign) (I : Run P p S) (o : Fin 2) (t : Fin D.τ)
    (v : Fin 2 → Fin (corridorSpacing D I.plan.H : ℕ)) (w : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hfin : ∀ c, ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≠ ∞)
    {E : Set I.Ω} (hE : MeasurableSet[World.observation
      (RealizedAccess.observed D I o (D.type t) (corridorSpacing D I.plan.H) v)] E) :
    ∫ ω in E, ((RealizedAccess.localU hPF hp hMoment hμ D I o
        ((D.type t).inCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
          (withPhases I π ω)).toReal +
      (RealizedAccess.localU hPF hp hMoment hμ D I o
        ((D.type t).outCell + siteVec (sparseSite (corridorSpacing D I.plan.H) v w))
          (withPhases I π ω)).toReal) / I.β ∂I.Q F =
      ∫ ω in E, RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
        (sparseSite (corridorSpacing D I.plan.H) v w) (withPhases I π ω) ∂I.Q F := by
  set z := sparseSite (corridorSpacing D I.plan.H) v w with hz
  set O := RealizedAccess.observed D I o (D.type t) (corridorSpacing D I.plan.H) v with hO
  set A := RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t) z ∪ phaseSet I
  have hEm : MeasurableSet E := observation_le I O _ hE
  have hE' : ∀ y y' : I.Ω, (∀ i ∈ A ∪ O, y i = y' i) → (y ∈ E ↔ y' ∈ E) :=
    fun y y' h => mem_iff_of_measurableSet_iSup_comap hE fun i hi => h i (Or.inr hi)
  set f : (ℤ × ℤ) → I.Ω → ℝ≥0∞ := fun c ω =>
    RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω)
  have hfm : ∀ c, Measurable (f c) := fun c =>
    (measurable_localU hPF hp hMoment hμ D I o c (hU c)).comp (measurable_withPhases I π)
  have hset : ∀ c, ∫ ω in E, (spatialKernel (I.Q F) (A ∪ O) (f c) ω).toReal ∂I.Q F =
      ∫ ω in E, (f c ω).toReal ∂I.Q F := fun c =>
    setIntegral_toReal_spatialKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) hEm hE'
      (hfm c) (hfin c)
  have hcharge : ∀ ω, RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) z
      (withPhases I π ω) =
      ((spatialKernel (I.Q F) (A ∪ O) (f ((D.type t).inCell + siteVec z)) ω).toReal +
        (spatialKernel (I.Q F) (A ∪ O) (f ((D.type t).outCell + siteVec z)) ω).toReal) / I.β := by
    intro ω
    rw [charge_withPhases_eq hPF hp hMoment hμ D I o (D.type t) z π ω,
      spatialKernel_localU_observed hPF hp hMoment hμ D I o t v w π (Or.inl rfl) ω,
      spatialKernel_localU_observed hPF hp hMoment hμ D I o t v w π (Or.inr rfl) ω]
  have hKi : ∀ c, Integrable (fun ω => (spatialKernel (I.Q F) (A ∪ O) (f c) ω).toReal) (I.Q F) := by
    intro c
    refine integrable_toReal_of_lintegral_ne_top
      (measurable_spatialKernel _ _ (hfm c)).aemeasurable ?_
    rw [show I.Q F = Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F)
      from rfl, lintegral_spatialKernel _ _ (hfm c)]
    exact hfin c
  have hfi : ∀ c, Integrable (fun ω => (f c ω).toReal) (I.Q F) := fun c =>
    integrable_toReal_of_lintegral_ne_top (hfm c).aemeasurable (hfin c)
  simp_rw [hcharge]
  rw [integral_div, integral_div, integral_add (hfi _).integrableOn (hfi _).integrableOn,
    integral_add (hKi _).integrableOn (hKi _).integrableOn, hset, hset]

/-! ### Unobserved terms keep their means -/

omit [IsProbabilityMeasure F] in
/-- A signed kernel on the complement of `O` reads only the coordinates outside `O`. -/
theorem signedKernel_compl_eq (I : Run P p S) (O : Set I.Coord) (g : I.Ω → ℝ) {x y : I.Ω}
    (h : ∀ i, i ∉ O → x i = y i) :
    signedKernel (I.Q F) Oᶜ g x = signedKernel (I.Q F) Oᶜ g y := by
  unfold signedKernel
  congr 1
  funext y'
  congr 1
  funext i
  by_cases hi : i ∈ Oᶜ
  · simp only [merge, hi, ite_true, h i hi]
  · simp only [merge, hi, ite_false]

/-- **Unobserved terms keep their means.** If `g` equals a.e. its kernel on
the coordinates outside `O`, its integral over an event observed on `O` is at most `C Q(E)`, as
soon as its mean is at most `C`. -/
theorem setIntegral_le_of_ae_eq_kernel (I : Run P p S) (O : Set I.Coord) {g : I.Ω → ℝ}
    (hg : Integrable g (I.Q F)) (hk : signedKernel (I.Q F) Oᶜ g =ᵐ[I.Q F] g) {C : ℝ}
    (hC : ∫ ω, g ω ∂I.Q F ≤ C) {E : Set I.Ω} (hE : MeasurableSet[World.observation O] E) :
    ∫ ω in E, g ω ∂I.Q F ≤ C * (I.Q F E).toReal := by
  have hEm : MeasurableSet E := observation_le I O _ hE
  have h := setIntegral_eq_measure_mul_integral
    (World.coordinateLaw I.U I.periods I.plan.phaseSize F) (A := O) hEm
    (fun y y' h => mem_iff_of_measurableSet_iSup_comap hE h)
    (hg.aestronglyMeasurable.congr hk.symm) (fun y y' h => signedKernel_compl_eq I O g h)
  change ∫ ω in E, signedKernel (I.Q F) Oᶜ g ω ∂I.Q F =
    (I.Q F E).toReal * ∫ ω, signedKernel (I.Q F) Oᶜ g ω ∂I.Q F at h
  rw [setIntegral_congr_ae hEm (hk.mono fun ω hω _ => hω.symm), h, integral_congr_ae hk,
    mul_comm]
  exact mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg

end Fields

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
