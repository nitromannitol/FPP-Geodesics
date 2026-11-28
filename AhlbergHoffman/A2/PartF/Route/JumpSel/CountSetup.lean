/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartD.Route.FusionLowering

/-!
# Preparations for the jump-selected count

Deterministic jump estimates, the measurable cylinder selector, and the
empty-eligibility case of the resampling count. No slope preservation is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

theorem exists_count_slope_selector (hF604 : Stmt.F604) (hF605 : Stmt.F605)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (w : Vertex) (p : List Vertex) :
    ∃ E : Set Config, MeasurableSet E ∧ P E = 1 ∧ ∃ r : Config → Slope,
      Measurable r ∧ ∀ ω ∈ E, ∀ ρ, IsRhoStar C J ω w p ρ → r ω = ρ := by
  obtain ⟨E, hE, hEP, D, hD, _, hdom, r, hr, hmr⟩ :=
    AnchoredExcessRedrawAux.exists_measurable_selection_on_domain
      hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨r', hmr', hrr⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend hmr
    (fun _ => inferInstance)
  refine ⟨E, hE, hEP, r', hmr', ?_⟩
  intro ω hω ρ hρ
  have hd := (hdom ω).2 ⟨hω, ρ, hρ⟩
  exact (congrFun hrr ⟨ω, hd⟩).trans
    (AnchoredExcessRedrawAux.rhoStar_unique (hr ω hd) hρ)

theorem mem_jumpSet_of_positive_difference {P : Measure Config} {μ : PlaneNorm} {J : Chart}
    {O : OneSided} {ω : Config} {ρ : Slope} {a b : Vertex}
    (hρ : ρ ∈ slopeSet P ∩ J.int μ) (h : 0 < O.Bp ρ ω a b - O.Bm ρ ω a b) :
    ρ ∈ jumpSet P μ J O ω := by
  refine ⟨hρ.1, hρ.2, fun heq => ?_⟩
  have hh := congrFun (congrFun heq a) b
  linarith

theorem count_jump_difference_bounds {bp bm cp cm d : ℝ}
    (hp : |cp - bp| ≤ d) (hm : |cm - bm| ≤ d) :
    bp - bm - 2 * d ≤ cp - cm ∧ cp - cm - 2 * d ≤ bp - bm := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  constructor <;> linarith

theorem count_eq_of_encard_lt_two {α : Type*} {S : Set α} (h : ¬ (2 : ℕ∞) ≤ S.encard)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  classical
  by_contra hne
  apply h
  rw [← Set.encard_pair hne]
  exact Set.encard_mono (by simp only [pair_subset_iff]; exact ⟨ha, hb⟩)

theorem count_zero_of_negative_cap (P : Measure Config) [IsProbabilityMeasure P]
    {A : Set Config} (hA : MeasurableSet A) {Cn : ℕ → Set Config}
    (hCn : ∀ n, MeasurableSet (Cn n))
    (hlim : Tendsto (fun n => P (Cn n)) atTop (𝓝 1))
    (elig : ℕ → Edge → Set Config) (helig : ∀ n e, MeasurableSet (elig n e))
    {Ms a : ℝ} (hMs : Ms < 0) (ha : 0 < a)
    (hcap : ∀ n e, ∀ ω ∈ elig n e, (ω e : ℝ) ≤ Ms)
    (hcount : ∀ n, ∀ ω ∈ A ∩ Cn n, ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card) : P A = 0 := by
  have hempty n e : elig n e = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact (not_lt_of_ge (le_trans (ω e).coe_nonneg (hcap n e ω hω))) hMs
  apply PartB.measure_eq_zero_of_resampling_count P hA hCn hlim ha
    (b := 1) (p := 1) zero_lt_one zero_lt_one elig helig (fun _ _ => ∅)
    (fun _ _ => MeasurableSet.empty) (fun _ _ => empty_subset _) hcount
  · intro n ω F hF
    have hzero : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => (hF e he).2
    simp only [hzero, Finset.card_empty, Nat.cast_zero, one_mul]
    positivity
  · intro n e hout
    simp only [hempty, inter_empty, indicator_empty, one_mul]
    exact Filter.Eventually.of_forall fun _ => le_rfl

end JumpSelAux
end AhlbergHoffman.A2.PartF
