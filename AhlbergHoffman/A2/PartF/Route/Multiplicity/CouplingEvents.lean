/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# The edge-bin event is Borel; the covariant event family `B_I`

* The event `A^I_{e₀}(H₀) = heavyConeEvent ∩ {∃ q ∈ Qbi_{0,I}, e₀ ∈ E(q)}` is the intersection of the heavy cone
  event (a finite intersection of Borel events, `coneHeight` being Borel) with the Borel set of the bigeodesic-through-an-edge event (for
  `x = 0`, the empty prefix and the edge `e₀ ∋ 0`), so it is Borel on its full event `Ω₁`.
* Take a shift-invariant Borel full event `E` inside the almost sure event `Ω₁ ∩ {covariance of H_J}` and put
  `B_I(0) = E ∩ {H_J(0) ≤ H} ∩ {Ω₁ ∩ Qbi_{0,I} ≠ ∅}`, `B_I(x) = θ_x⁻¹ B_I(0)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- The path `(0)` with no prefix is a simple path from `0`. -/
theorem isSimplePathFrom_zero_nil : IsSimplePathFrom (0 : Vertex) [] := by
  simp [IsSimplePathFrom]

/-- The heavy cone event is Borel when `H_J(u; ·)` is Borel for every vertex `u`. -/
theorem measurableSet_heavyConeEvent {C : Canon} {J : Chart}
    (hmeas : ∀ z : Vertex, Measurable fun ω => coneHeight C J ω z) (t₀ H₀ : ℝ) (e₀ : Edge) :
    MeasurableSet (heavyConeEvent C J t₀ H₀ e₀) := by
  have h1 : MeasurableSet {ω : Config | t₀ < (ω e₀ : ℝ)} :=
    measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp (measurable_pi_apply e₀))
  have h2 : MeasurableSet {ω : Config | ∀ u ∈ boxK 1 0, coneHeight C J ω u ≤ (H₀ : EReal)} := by
    have : {ω : Config | ∀ u ∈ boxK 1 0, coneHeight C J ω u ≤ (H₀ : EReal)} =
        ⋂ u ∈ boxK 1 0, {ω : Config | coneHeight C J ω u ≤ (H₀ : EReal)} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun u _ =>
      measurableSet_le (hmeas u) measurable_const
  exact h1.inter h2

/-- A bigeodesic of `Qbi_{x,I}` gives a slope of `Sbi(x) ∩ I`. -/
theorem nonempty_bigeoSlopes_inter_of_Qbi {ω : Config} {x : Vertex} {I : Set Slope}
    (h : (Qbi ω x I []).Nonempty) : (bigeoSlopes ω x ∩ I).Nonempty := by
  obtain ⟨q, hq0, hinj, hbi, ⟨ρ, hρI, hlin⟩, -⟩ := h
  exact ⟨ρ, ⟨q, hinj, hbi, hq0, hlin⟩, hρI⟩

/-- A slope of `Sbi(x) ∩ I` gives a bigeodesic of `Qbi_{x,I}`. -/
theorem Qbi_nonempty_of_bigeoSlopes_inter {ω : Config} {x : Vertex} {I : Set Slope}
    (h : (bigeoSlopes ω x ∩ I).Nonempty) : (Qbi ω x I []).Nonempty := by
  obtain ⟨ρ, ⟨q, hinj, hbi, hq0, hlin⟩, hρI⟩ := h
  exact ⟨q, hq0, hinj, hbi, ⟨ρ, hρI, hlin⟩, rfl⟩

/-- Translation covariance (one inclusion): if `θ_x ω` has a bigeodesic of `Qbi_{0,I}`, then `ω` has one of
`Qbi_{x,I}`. -/
theorem Qbi_nonempty_of_shift {ω : Config} {x : Vertex} {I : Set Slope}
    (h : (Qbi (latticeShift x ω) 0 I []).Nonempty) : (Qbi ω x I []).Nonempty := by
  obtain ⟨q, hq⟩ := h
  have := DetourCostAux.Qbi_translate ω x 0 q I [] hq
  simp only [zero_add, List.map_nil] at this
  exact ⟨_, this⟩

end MultiplicityAux

open MultiplicityAux

/-- **The edge-bin event is Borel**: the event `A^I_{e₀}(H₀)` is Borel on `Ω₁`. -/
theorem Route.F330 (hF303 : Stmt.F303) (hF233 : Stmt.F233) : Stmt.F330 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc
  obtain ⟨Ω₁, hΩ₁m, hΩ₁, hrest⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  obtain ⟨-, hmeas⟩ := hF233 P hP hμ hQ hC hJ
  refine ⟨Ω₁, hΩ₁m, hΩ₁, fun H₀ _ e₀ h0 α β hαβ => ?_⟩
  obtain ⟨-, hedge, -⟩ := hrest 0 α β hαβ [] isSimplePathFrom_zero_nil
  have hE := hedge e₀ h0
  have heq : Ω₁ ∩ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) =
      heavyConeEvent C J t₀ H₀ e₀ ∩ {ω | ω ∈ Ω₁ ∧ ∃ q ∈ Qbi ω 0 (J.openBin μ α β) [], UsesEdge q e₀} := by
    ext ω
    simp only [edgeBinEvent, Qbi₀, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact (measurableSet_heavyConeEvent hmeas t₀ H₀ e₀).inter hE

/-- **The covariant event family**: the covariant Borel event family
`B_I`. -/
theorem Route.F333 (hF303 : Stmt.F303) (hF233 : Stmt.F233) : Stmt.F333 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H hH
  obtain ⟨Ω₁, hΩ₁m, hΩ₁, hrest⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  obtain ⟨hcov, hmeas⟩ := hF233 P hP hμ hQ hC hJ
  obtain ⟨hQbiMeas, -, -⟩ := hrest 0 α β hαβ [] isSimplePathFrom_zero_nil
  obtain ⟨E, hEm, hEnull, hEinv, hE⟩ := PartD.exists_invariant_measurableSet_of_ae hP.ergodic.1
    (p := fun ω => ω ∈ Ω₁ ∧ ∀ z : Vertex, coneHeight C J ω z = coneHeight C J (latticeShift z ω) 0)
    (by
      filter_upwards [hΩ₁, hcov] with ω h1 h2
      exact ⟨h1, h2⟩)
  set B₀ : Set Config := E ∩ {ω | coneHeight C J ω 0 ≤ (H : EReal)} ∩
    {ω | ω ∈ Ω₁ ∧ (Qbi ω 0 (J.openBin μ α β) []).Nonempty} with hB₀
  have hB₀m : MeasurableSet B₀ :=
    (hEm.inter (measurableSet_le (hmeas 0) measurable_const)).inter hQbiMeas
  have hshift0 : latticeShift 0 = id := funext latticeShift_zero
  refine ⟨fun x => latticeShift x ⁻¹' B₀, ?_, ?_⟩
  · intro x _
    refine ⟨hB₀m.preimage (measurable_latticeShift x), ?_, ?_⟩
    · intro ω hω
      obtain ⟨⟨hωE, hcone⟩, -, hne⟩ := hω
      have hωE' : ω ∈ E := by
        rw [← hEinv x]
        exact hωE
      refine ⟨?_, nonempty_bigeoSlopes_inter_of_Qbi (Qbi_nonempty_of_shift hne)⟩
      rw [(hE ω hωE').2 x]
      exact hcone
    · show latticeShift x ⁻¹' B₀ = latticeShift x ⁻¹' (latticeShift 0 ⁻¹' B₀)
      rw [hshift0]
      rfl
  · have hEae : ∀ᵐ ω ∂P, ω ∈ E := mem_ae_iff.2 hEnull
    filter_upwards [hEae] with ω hωE
    have hωΩ : ω ∈ Ω₁ := (hE ω hωE).1
    change ω ∈ latticeShift 0 ⁻¹' B₀ ↔ _
    rw [hshift0]
    constructor
    · rintro ⟨⟨-, hcone⟩, -, hne⟩
      exact ⟨hcone, nonempty_bigeoSlopes_inter_of_Qbi hne⟩
    · rintro ⟨hcone, hne⟩
      exact ⟨⟨hωE, hcone⟩, hωΩ, Qbi_nonempty_of_bigeoSlopes_inter hne⟩

end AhlbergHoffman.A2.PartF
