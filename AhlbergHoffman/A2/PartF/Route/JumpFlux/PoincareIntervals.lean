/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareSelection

/-! # Measurable selection of the unique large jump in a rational interval -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux
open PartB.CornerFlux OneSidedLimitsAux

/-- The large jumps tested by a directed pair, threshold, and interval. -/
def intervalJumps (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (x y : Vertex) (n : ℕ) (a b : ℚ) (ω : Config) : Set Slope :=
  {s | s ∈ slopeSet P ∩ J.int μ ∧ (a : ℝ) < Chart.r s ∧ Chart.r s < b ∧
    1 / ((n : ℝ) + 1) < |O.Bp s ω x y - O.Bm s ω x y|}

theorem exists_interval_selector (hF533 : Stmt.F533) (hF222 : Stmt.F222)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (x y : Vertex) (n : ℕ) (a b : ℚ)
    (ha : Chart.r J.ρl ≤ a) (hab : a < b) (hb : (b : ℝ) ≤ Chart.r J.ρr) :
    ∃ (Ω dom : Set Config) (f : Config → Slope), MeasurableSet Ω ∧ (∀ᵐ ω ∂P, ω ∈ Ω) ∧
      MeasurableSet dom ∧ Measurable f ∧ ∀ ω ∈ Ω, ∀ s,
        (ω ∈ dom ∧ f ω = s) ↔
          s ∈ intervalJumps P μ J O x y n a b ω ∧
            (intervalJumps P μ J O x y n a b ω).Subsingleton := by
  classical
  obtain ⟨E, hE, hEnull, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨Ω, hΩ, hΩae, hM⟩ := hF533 P hP hμ hQ hC hJ hO x y n 2 a b ha hab hb
  let A := intervalJumps P μ J O x y n a b
  let M : Set Config := {ω | ω ∈ Ω ∧ (2 : ℕ∞) ≤ (A ω).encard}
  have hMm : MeasurableSet M := hM
  let S := slopeSet P ∩ J.int μ
  have hS : MeasurableSet S :=
    (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter (measurableSet_chart_int μ J)
  let : StandardBorelSpace E := hE.standardBorel
  let : StandardBorelSpace S := hS.standardBorel
  let D : Set (E × S) := {p | p.1.val ∈ Ω \ M ∧
    (a : ℝ) < Chart.r p.2.val ∧ Chart.r p.2.val < b ∧
      1 / ((n : ℝ) + 1) < |O.Bp p.2.val p.1.val x y - O.Bm p.2.val p.1.val x y|}
  have hD : MeasurableSet D := by
    have hr : Measurable (fun p : E × S => Chart.r p.2.val) :=
      continuous_r.measurable.comp (measurable_subtype_coe.comp measurable_snd)
    exact ((hΩ.diff hMm).preimage (measurable_subtype_coe.comp measurable_fst)).inter
      ((measurableSet_lt measurable_const hr).inter ((measurableSet_lt hr measurable_const).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((hjoint x y).2.2.1.sub (hjoint x y).2.2.2.1)))))
  let c : E × S → Config × Slope := fun p => (p.1.val, p.2.val)
  have hcm : Measurable c :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have hci : Function.Injective c := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hsub (ω : Config) (hω : ω ∈ Ω \ M) : (A ω).Subsingleton := by
    apply encard_le_one_iff_subsingleton.mp
    apply ENat.lt_two_iff.mp
    exact lt_of_not_ge (fun hn => hω.2 ⟨hω.1, hn⟩)
  have hchar (ω : Config) (s : Slope) : (ω, s) ∈ c '' D ↔
      ω ∈ E ∩ Ω ∧ s ∈ A ω ∧ (A ω).Subsingleton := by
    constructor
    · rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, he⟩
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      change w.val = ω at he1
      change t.val = s at he2
      subst ω
      subst s
      exact ⟨⟨w.property, hw.1⟩, ⟨t.property, ht⟩, hsub _ hw⟩
    · rintro ⟨⟨hωE, hωΩ⟩, hs, hss⟩
      have hnot : ω ∉ M := by
        intro hm
        have hle := encard_le_one_iff_subsingleton.mpr hss
        exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hm.2.trans hle)
      exact ⟨(⟨ω, hωE⟩, ⟨s, hs.1⟩), ⟨⟨hωΩ, hnot⟩, hs.2⟩, rfl⟩
  obtain ⟨dom, f, hdom, hf, hsel⟩ := exists_measurable_singleton_section
    (hD.image_of_measurable_injOn hcm hci.injOn) (by
      intro ω s t hs ht
      have hs' := (hchar ω s).mp hs
      have ht' := (hchar ω t).mp ht
      exact hs'.2.2 hs'.2.1 ht'.2.1)
  refine ⟨E ∩ Ω, dom, f, hE.inter hΩ, (ae_iff.mpr hEnull).and hΩae, hdom, hf, ?_⟩
  intro ω hω s
  rw [hsel, hchar]
  exact and_iff_right hω

end JumpFluxAux
end AhlbergHoffman.A2.PartF
