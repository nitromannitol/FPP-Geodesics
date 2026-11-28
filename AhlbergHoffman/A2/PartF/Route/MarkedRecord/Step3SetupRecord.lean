/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3Setup
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3SetupAeReturn
public import AhlbergHoffman.A2.PartE.Route.StepCocycle

/-!
# Record returns of the step cocycle

For `P_σ`-almost every `χ ∈ U` the cocycle `K_U^{(m)}(χ)` tends to `±∞`
and satisfies `K_U^{(i+j)}(χ) = K_U^{(i)}(χ) + K_U^{(j)}(S_U^i χ)`, so the pure logic of the stationary case
(`PartE.stepCoc_frequently_mem_of_cocycle`) gives infinitely many forward and backward visits of the `S_U`-orbit
to `Ũ = {χ ∈ U : K_U^{(m)}(χ) ≥ 1, m ≥ 1}`; the backward orbit is the orbit of the two-sided return times
(`MarkedRecordAux.ae_firstReturn_spec`). `S_U` preserves `P_U = P_σ(· | U)`, so `P_σ(Ũ) > 0`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Generic

variable {X : Type*} [MeasurableSpace X]

/-- The pure logic of the record returns at almost every point: the orbit `F n = S^{n_n(x)} x` visits
`W = {x ∈ U : K x m ≥ 1, m ≥ 1}` forward and backward infinitely often when `K` is a cocycle over `F`
tending to `±∞`. -/
theorem ae_frequently_mem_of_cocycle {ν : Measure X} {T R : X → X} {U W : Set X} {K : X → ℤ → ℤ}
    {iter : ℤ → X → X} {idx : X → ℤ → ℤ}
    (hW : ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ m : ℕ, 1 ≤ m → 1 ≤ K x m)
    (hae : ∀ᵐ x ∂ν, x ∈ U →
      (∀ m : ℤ, iter (idx x m) x ∈ U) ∧
      (∀ m : ℕ, (PartE.inducedMap T U)^[m] x = iter (idx x m) x) ∧
      (∀ m : ℕ, (PartE.inducedBack R U)^[m] x = iter (idx x (-(m : ℤ))) x) ∧
      (∀ i j : ℤ, K x (i + j) = K x i + K (iter (idx x i) x) j) ∧
      Tendsto (fun m : ℕ => K x (m : ℤ)) atTop atTop ∧
      Tendsto (fun m : ℕ => K x (-(m : ℤ))) atTop atBot) :
    ∀ᵐ x ∂ν, x ∈ U → (∃ᶠ m : ℕ in atTop, (PartE.inducedMap T U)^[m] x ∈ W) ∧
      ∃ᶠ m : ℕ in atTop, (PartE.inducedBack R U)^[m] x ∈ W := by
  filter_upwards [hae] with x h hxU
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h hxU
  obtain ⟨hr, hl⟩ := PartE.stepCoc_frequently_mem_of_cocycle (fun n : ℤ => K x n)
    (fun n : ℤ => iter (idx x n) x) K U W hW h1 h4 h5 h6
  refine ⟨hr.mono fun m hm => ?_, hl.mono fun m hm => ?_⟩
  · rw [h2 m]; exact hm
  · rw [h3 m]; exact hm

/-- If `f` preserves `ν(· | U)` and almost every point of `U` enters `W` under some iterate, then `ν W > 0`. -/
theorem measure_pos_of_ae_exists_iterate {ν : Measure X} [IsFiniteMeasure ν] {f : X → X} {U W : Set X}
    (hU : NullMeasurableSet U ν) (hpos : 0 < ν U) (hf : AEMeasurable f (ν[|U]))
    (hmap : Measure.map f (ν[|U]) = ν[|U]) (hae : ∀ᵐ x ∂ν, x ∈ U → ∃ m : ℕ, f^[m] x ∈ W) :
    0 < ν W := by
  have hprob : IsProbabilityMeasure (ν[|U]) := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  by_contra hcon
  have h0 : ν W = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hcon)
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null h0
  have hc0 : ν[|U] t = 0 := ProbabilityTheory.cond_absolutelyContinuous ht0
  have hit : ∀ m : ℕ, AEMeasurable (f^[m]) (ν[|U]) ∧ Measure.map (f^[m]) (ν[|U]) = ν[|U] := by
    intro m
    induction m with
    | zero => exact ⟨aemeasurable_id, Measure.map_id⟩
    | succ m ih =>
      rw [Function.iterate_succ]
      have hg : AEMeasurable (f^[m]) (Measure.map f (ν[|U])) := by rw [hmap]; exact ih.1
      refine ⟨hg.comp_aemeasurable hf, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hg hf, hmap]
      exact ih.2
  have hpre : ∀ m : ℕ, ν[|U] (f^[m] ⁻¹' t) = 0 := fun m => by
    rw [← Measure.map_apply_of_aemeasurable (hit m).1 htm, (hit m).2]
    exact hc0
  have hae1 : ∀ᵐ x ∂(ν[|U]), ∀ m : ℕ, f^[m] x ∉ t :=
    ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (hpre m)
  have hae2 : ∀ᵐ x ∂(ν[|U]), x ∈ U := ProbabilityTheory.ae_cond_mem₀ hU
  have hae3 : ∀ᵐ x ∂(ν[|U]), x ∈ U → ∃ m : ℕ, f^[m] x ∈ W :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hae
  obtain ⟨x, hx1, hx2, hx3⟩ := (hae1.and (hae2.and hae3)).exists
  obtain ⟨m, hm⟩ := hx3 hx2
  exact hx1 m (hsub hm)

end Generic

section Marked

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ}
  {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows}

/-- `K_U^{(m)}` with the junk value `0` off the domain of `u_σ`. -/
noncomputable def stepCocycleOrZero (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ)
    (ξ : MarkedState D) (m : ℤ) : ℤ :=
  if h : markedSideDomain C J O D σ ξ then markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h m else 0

theorem stepCocycleOrZero_eq {ι σ : Bool} {R₀ : ℕ} {ξ : MarkedState D} (h : markedSideDomain C J O D σ ξ)
    (m : ℤ) :
    stepCocycleOrZero P μ C J O Ms Xb D G ι σ R₀ ξ m = markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h m := by
  simp [stepCocycleOrZero, h]

/-- The side domain holds on the cross-section (`U ⊆ Σ_σ`, where `Λ_*^σ` is nonempty). -/
theorem markedSideDomain_of_mem_crossSection {ι σ : Bool} {R₀ : ℕ} {ξ : MarkedState D}
    (hξ : ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) : markedSideDomain C J O D σ ξ := by
  obtain ⟨v, h, -⟩ := (markedBase_subset_markedSigmaSide P μ Ms Xb ι σ R₀
    (markedCrossSection_subset_markedBase P μ Ms Xb ι σ R₀ hξ)).2
  exact h

/-- `Ũ` is the set of points of `U` with `K_U^{(m)} ≥ 1` for all `m ≥ 1` (with the junk value off the domain). -/
theorem mem_markedRecordSet_iff {ι σ : Bool} {R₀ : ℕ} (ξ : MarkedState D) :
    ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ ↔
      ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ ∧
        ∀ m : ℕ, 1 ≤ m → 1 ≤ stepCocycleOrZero P μ C J O Ms Xb D G ι σ R₀ ξ m := by
  constructor
  · rintro ⟨hU, h, hh⟩
    exact ⟨hU, fun m hm => by rw [stepCocycleOrZero_eq h]; exact hh m hm⟩
  · rintro ⟨hU, hh⟩
    have h := markedSideDomain_of_mem_crossSection hU
    exact ⟨hU, h, fun m hm => by have := hh m hm; rwa [stepCocycleOrZero_eq h] at this⟩

end Marked

end MarkedRecordAux

theorem Route.F861 (hF860 : Stmt.F860) (hF859 : Stmt.F859) (hF857 : Stmt.F857) (hF856 : Stmt.F856) :
    Stmt.F861 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
    R₀ hR₀
  have h856 := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  have h857 := (hF857 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ).2 R₀ hR₀
  have h859 := hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have h860 := hF860 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  obtain ⟨hprob, -, ⟨hSm, hBm, hSmap, hBmap⟩, hinv, -⟩ := h856
  have := hprob
  obtain ⟨hmeas, -, hidx⟩ := MarkedRecordAux.ae_firstReturn_spec hSm hBm hSmap hBmap hinv h859.2.1
  have hvisit : ∀ᵐ ξ ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ),
      ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ →
      (∃ᶠ m : ℕ in atTop, (PartE.inducedMap (markedStep D)
          (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[m] ξ ∈
        markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ∧
      ∃ᶠ m : ℕ in atTop, (PartE.inducedBack (markedBack D)
          (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[m] ξ ∈
        markedRecordSet P μ C J O Ms Xb D G ι σ R₀ := by
    refine MarkedRecordAux.ae_frequently_mem_of_cocycle
      (K := MarkedRecordAux.stepCocycleOrZero P μ C J O Ms Xb D G ι σ R₀) (iter := markedIter D)
      (idx := fun ξ m => PartE.returnIndex (markedStep D) (markedBack D)
        (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m)
      (fun ξ => MarkedRecordAux.mem_markedRecordSet_iff ξ) ?_
    filter_upwards [hidx, h859.2.2.2.2, h860] with ξ h1 h2 h3 hξ
    obtain ⟨a1, -, -, -, a5, a6, -⟩ := h1 hξ
    have hdom := MarkedRecordAux.markedSideDomain_of_mem_crossSection hξ
    obtain ⟨-, b2, b3⟩ := h3 hξ hdom
    refine ⟨a1, a5, a6, fun i j => ?_, ?_, ?_⟩
    · have hdom' : markedSideDomain C J O D σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D)
          (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) :=
        MarkedRecordAux.markedSideDomain_of_mem_crossSection (a1 i)
      rw [MarkedRecordAux.stepCocycleOrZero_eq (ι := ι) (R₀ := R₀) hdom,
        MarkedRecordAux.stepCocycleOrZero_eq (ι := ι) (R₀ := R₀) hdom',
        MarkedRecordAux.stepCocycleOrZero_eq (ι := ι) (R₀ := R₀) hdom]
      exact h2 hξ hdom i j hdom'
    · simpa only [MarkedRecordAux.stepCocycleOrZero_eq hdom] using b2
    · simpa only [MarkedRecordAux.stepCocycleOrZero_eq hdom] using b3
  refine ⟨hvisit, ?_⟩
  exact MarkedRecordAux.measure_pos_of_ae_exists_iterate h859.2.1 h857.2.2.1 hmeas.1 hmeas.2.2.1
    (hvisit.mono fun ξ h hξ => (h hξ).1.exists)

end AhlbergHoffman.A2.PartF
