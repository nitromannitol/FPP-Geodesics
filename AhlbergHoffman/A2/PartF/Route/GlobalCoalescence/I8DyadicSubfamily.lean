/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.I8DyadicCovariance
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.I8DyadicNull
public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# A covariant Borel version of the anchored coalescent family

Choose a Borel Palm subset, use the Palm
counting identity to exclude its null difference at every lattice shift,
and restrict to an invariant Borel full event for covariance and measurability.
A statement giving a Borel graph is an additional input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

open GlobalCoalescenceAux in
/-- The recurrent anchored family admits an almost surely equal Borel covariant version. -/
theorem Route.F656 (hF544 : Stmt.F544) (hF515 : Stmt.F515) (hF502 : Stmt.F502)
    (hF735 : Stmt.F735) : Stmt.F656 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t δ γ hc A Ms hMs hA
    H hH hheavy X hX R hR Q₀ hQ₀ Xint hXint Y hY
  have hMsnonneg : 0 ≤ Ms := by
    rw [hMs, Mstar]
    linarith only [le_max_left t (4 * A / γ), hc.1]
  have hNM : NullMeasurableSet Xint Q₀ := by
    rw [hXint]
    exact (hF544 P hP hμ hQ hC hJ hO hc H hH hheavy hX hR hQ₀).2.1
  obtain ⟨Xb, hsub, hXm, heq⟩ := hNM.exists_measurable_subset_ae_eq
  have hdiff : Q₀ (Xint \ Xb) = 0 := ae_le_set.1 heq.symm.le
  let N := toMeasurable Q₀ (Xint \ Xb)
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hQN : Q₀ N = 0 := (measure_toMeasurable (μ := Q₀) _).trans hdiff
  obtain ⟨E₀, hE₀, hE₀ae, hEP, _⟩ := hF515 P hP hμ hQ hC hJ hO hc H hH
  have havoid := ae_avoid_palm_null hQ₀ hE₀ae hEP hN hQN
  have heqbase : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ Xint ↔ (ω, ρ) ∈ Xb := by
    filter_upwards [havoid] with ω ha ρ
    refine ⟨fun hx => ?_, fun hx => hsub hx⟩
    by_contra hn
    have hp : (ω, ρ) ∈ palmIntPlus μ C J t (H : ℝ) O :=
      palmIntPlusRec_subset (hXint ▸ hx)
    exact ha ρ hp (subset_toMeasurable Q₀ (Xint \ Xb) ⟨hx, hn⟩)
  have heqall : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ ρ, (latticeShift z ω, ρ) ∈ Xint ↔
      (latticeShift z ω, ρ) ∈ Xb :=
    ae_all_iff.2 fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae heqbase
  have hfamily : ∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω = jumpSetIntPlus P μ J O Ms Xint ω := by
    filter_upwards [heqall] with ω he
    ext ρ
    simp only [jumpSetIntPlus, mem_ofPred_eq]
    have hsat : (∃ z : Vertex, (latticeShift z ω, ρ) ∈ Xb) ↔
        ∃ z : Vertex, (latticeShift z ω, ρ) ∈ Xint :=
      ⟨fun ⟨z, hz⟩ => ⟨z, (he z ρ).2 hz⟩, fun ⟨z, hz⟩ => ⟨z, (he z ρ).1 hz⟩⟩
    rw [hsat]
  obtain ⟨E, hEm, hEnull, hgraph⟩ := hF735 P hP hμ hQ hC hJ hO Ms Xb hXm
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := ae_iff.2 hEnull
  obtain ⟨Ω, hΩm, hΩnull, hΩinv, hgood⟩ :=
    PartD.exists_invariant_measurableSet_of_ae hP.ergodic.1
      (hEae.and (hF502 P hP hμ hQ hC hJ hO))
  have hΩae : ∀ᵐ ω ∂P, ω ∈ Ω := ae_iff.2 hΩnull
  have hΩprob : P Ω = 1 := (mem_ae_iff_prob_eq_one hΩm).1 hΩae
  have hinv (z : Vertex) (ω : Config) : latticeShift z ω ∈ Ω ↔ ω ∈ Ω := by
    change ω ∈ latticeShift z ⁻¹' Ω ↔ ω ∈ Ω
    rw [hΩinv z]
  have forward {ω : Config} (hω : ω ∈ Ω) (z : Vertex) {ρ : Slope}
      (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω) :
      ρ ∈ jumpSetIntPlus P μ J O Ms Xb (latticeShift z ω) := by
    have hv := (hgood ω hω).2 z
    exact mem_jumpSetIntPlus_shift hMsnonneg
      (fun ρ hr x => (hv ρ hr 0 x).1)
      (fun ρ hr x => (hv ρ hr 0 x).2.1)
      (fun ρ hr x y => (hv ρ hr x y).2.2.2.2.1)
      (fun ρ hr x y => (hv ρ hr x y).2.2.2.2.2.1) hρ
  refine ⟨Xb, Ω, hXm, hsub, hdiff, hΩm, hΩprob, hinv, ?_, hfamily⟩
  refine ⟨fun ω ρ hρ => hρ.2.1, ?_, ?_⟩
  · intro z ω
    ext ρ
    change (latticeShift z ω ∈ Ω ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb (latticeShift z ω)) ↔
      ω ∈ Ω ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω
    constructor
    · rintro ⟨hωz, hρ⟩
      refine ⟨(hinv z ω).1 hωz, ?_⟩
      have hh := forward hωz (-z) hρ
      simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using hh
    · rintro ⟨hω, hρ⟩
      exact ⟨(hinv z ω).2 hω, forward hω z hρ⟩
  · have heq : {p : Config × Slope | p.1 ∈ Ω ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xb p.1} =
        Prod.fst ⁻¹' Ω ∩ {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xb p.1} := by
      ext p
      exact ⟨fun h => ⟨h.1, (hgood p.1 h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    change MeasurableSet {p : Config × Slope | p.1 ∈ Ω ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xb p.1}
    rw [heq]
    exact (hΩm.preimage measurable_fst).inter hgraph

end AhlbergHoffman.A2.PartF
