/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Almost sure nonemptiness of the anchored jump family

Project the Borel version of the family, use full-group
zero-one, and rule out zero probability by the positive Palm mass.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- The Borel jump subfamily agrees almost surely with the original family. -/
theorem ae_restricted_jump_family_eq {P : Measure Config} [IsProbabilityMeasure P]
    {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    {Xb Xint : Set (Config × Slope)} {E : Set Config}
    (hE : MeasurableSet E) (hEP : P E = 1)
    (heq : ∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω = jumpSetIntPlus P μ J O Ms Xint ω) :
    ∀ᵐ ω ∂P, {ρ | ω ∈ E ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω} =
      jumpSetIntPlus P μ J O Ms Xint ω := by
  filter_upwards [(ae_iff.mpr ((prob_compl_eq_zero_iff hE).2 hEP) : ∀ᵐ ω ∂P, ω ∈ E), heq] with ω hω h
  ext ρ
  simp only [mem_ofPred_eq, hω, true_and, h]

/-- Positive mass survives removal of a null subset. -/
theorem measure_pos_of_diff_null {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B : Set α} (h : 0 < ν A) (hd : ν (A \ B) = 0) : 0 < ν B := by
  apply h.trans_le
  calc
    ν A ≤ ν (B ∪ (A \ B)) := measure_mono (by intro x hx; by_cases hb : x ∈ B <;> simp_all)
    _ ≤ ν B + ν (A \ B) := measure_union_le _ _
    _ = ν B := by rw [hd, add_zero]

end GlobalCoalescenceAux

/-- Ergodicity upgrades positive Palm mass to almost sure nonemptiness. -/
theorem Route.F657 (hF655 : Stmt.F655) (hF656 : Stmt.F656)
    (hF544 : Stmt.F544) (hF506 : Stmt.F506) : Stmt.F657 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xint hXint Y hY hpos
  obtain ⟨Xb, E, _, _, _, hE, hEP, _, hfamily, heq⟩ :=
    hF656 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY
  let F : Config → Set Slope := fun ω => {ρ | ω ∈ E ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}
  have hFeq : ∀ᵐ ω ∂P, F ω = jumpSetIntPlus P μ J O Ms Xint ω :=
    GlobalCoalescenceAux.ae_restricted_jump_family_eq hE hEP heq
  let N : Set Config := {ω | (F ω).Nonempty}
  have hN : NullMeasurableSet N P := by
    have hp := nullMeasurableSet_image_fst hfamily.2.2 P
    have hs : Prod.fst '' {p : Config × Slope | p.2 ∈ F p.1} = N := by
      ext ω
      constructor
      · rintro ⟨⟨ω', ρ⟩, hρ, rfl⟩
        exact ⟨ρ, hρ⟩
      · rintro ⟨ρ, hρ⟩
        exact ⟨(ω, ρ), hρ, rfl⟩
    exact hs ▸ hp
  have hinv : ∀ z : Vertex, latticeShift z ⁻¹' N =ᵐ[P] N := by
    intro z
    apply Filter.Eventually.of_forall
    intro ω
    change (F (latticeShift z ω)).Nonempty = (F ω).Nonempty
    exact congrArg Set.Nonempty (hfamily.2.1 z ω)
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have hXpos : 0 < Q₀ Xint := by
    apply GlobalCoalescenceAux.measure_pos_of_diff_null hpos
    rw [hXint]
    exact (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.2
  rcases PartD.measure_eq_zero_or_one_of_nullMeasurableSet hP.ergodic hN hinv with hn | hn
  · have hnP : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hn
    have hnQ : ∀ᵐ z ∂Q₀, z.1 ∉ N :=
      ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le hnP)
    have heqQ : ∀ᵐ z ∂Q₀, F z.1 = jumpSetIntPlus P μ J O Ms Xint z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le hFeq)
    have hzero : Q₀ Xint = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hnQ, heqQ,
        hF655 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY]
        with z hnz he hz hzin
      apply hnz
      exact ⟨z.2, he.symm ▸ hz hzin⟩
    exact False.elim ((ne_of_gt hXpos) hzero)
  · have ha : ∀ᵐ ω ∂P, ω ∈ N := ae_iff.mpr ((prob_compl_eq_zero_iff₀ hN).2 hn)
    filter_upwards [ha, hFeq] with ω hω he
    exact he ▸ hω

end AhlbergHoffman.A2.PartF
