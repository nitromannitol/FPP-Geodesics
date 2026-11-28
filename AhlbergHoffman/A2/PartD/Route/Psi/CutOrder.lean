/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.Reference
public import AhlbergHoffman.A2.PartB.GapSetAux.SlopeSector
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# The cut order and the slope order of `G_{-a}, G_a, G_b` (in the proof of the flow-label proposition)
-/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartD

theorem endsLE_congr {E E' g g' h h' : ℕ → ℤ × ℤ} (hE : Coalesce E E') (hg : Coalesce g g')
    (hh : Coalesce h h') : EndsLE E g h ↔ EndsLE E' g' h' := by
  have key : ∀ {E E' g g' h h' : ℕ → ℤ × ℤ}, Coalesce E E' → Coalesce g g' → Coalesce h h' →
      EndsLE E g h → EndsLE E' g' h' := fun hE hg hh H =>
    flowOrd_endsLE_cut hE
      (flowOrd_endsLE_left (PartA.coalesce_symmetric hg) (flowOrd_endsLE_right hh H))
  exact ⟨key hE hg hh, key (PartA.coalesce_symmetric hE) (PartA.coalesce_symmetric hg)
    (PartA.coalesce_symmetric hh)⟩

theorem EndsLE.trans {E g h k : ℕ → ℤ × ℤ} (h₁ : EndsLE E g h) (h₂ : EndsLE E h k) :
    EndsLE E g k :=
  flowOrd_endsLE_trans h₁ h₂

private theorem cutOrder_not_third {E g h : ℕ → ℤ × ℤ} (hc : Coalesce h E) (H : EndsCCW E g h) :
    False :=
  PartA.not_endsCCW_same (flowOrd_third hc H)

theorem EndsLE.trans_endsLT {E g h k : ℕ → ℤ × ℤ} (h₁ : EndsLE E g h) (h₂ : EndsLT E h k) :
    EndsLT E g k := by
  rcases h₁ with h | h | h
  · rcases h₂ with ⟨h2, h3⟩ | h2
    · exact Or.inl ⟨PartA.coalesce_trans h h2, h3⟩
    · exact Or.inr (flowOrd_second (PartA.coalesce_symmetric h) h2)
  · rcases h₂ with ⟨_, h3⟩ | h2
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inl ⟨h, fun hk => cutOrder_not_third hk h2⟩
  · rcases h₂ with ⟨h2, _⟩ | h2
    · exact (cutOrder_not_third h2 h).elim
    · exact Or.inr (PartB.B09.endsCCW_trans_cut h h2)

theorem EndsLT.not_endsLE {E g h : ℕ → ℤ × ℤ} (hlt : EndsLT E g h) : ¬ EndsLE E h g := by
  intro hle
  rcases hlt with ⟨h1, h2⟩ | h1
  · rcases hle with h | h | h
    · exact h2 (PartA.coalesce_trans h h1)
    · exact h2 h
    · exact cutOrder_not_third h1 h
  · rcases hle with h | h | h
    · exact (PartA.endsCCW_pairwise_ne (flowOrd_third h h1)).2.1 rfl
    · exact cutOrder_not_third h h1
    · exact h1.not_swap h

theorem coalesce_of_endsLE_of_endsLE {E g h : ℕ → ℤ × ℤ} (h₁ : EndsLE E g h)
    (h₂ : EndsLE E h g) : Coalesce g h := by
  rcases h₁ with h | h | h
  · exact h
  · rcases h₂ with h' | h' | h'
    · exact PartA.coalesce_symmetric h'
    · exact PartA.coalesce_trans h (PartA.coalesce_symmetric h')
    · exact (cutOrder_not_third h h').elim
  · rcases h₂ with h' | h' | h'
    · exact PartA.coalesce_symmetric h'
    · exact (cutOrder_not_third h' h).elim
    · exact (h.not_swap h').elim

theorem endsLE_or_endsLT {ω : Config} (hω : IsMetricConfig ω) {E g h : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω (E 0)) (hg : g ∈ rays ω (g 0)) (hh : h ∈ rays ω (h 0)) :
    EndsLE E g h ∨ EndsLT E h g := by
  by_cases h1 : Coalesce g h
  · exact Or.inl (Or.inl h1)
  by_cases h2 : Coalesce g E
  · exact Or.inl (Or.inr (Or.inl h2))
  by_cases h3 : Coalesce h E
  · exact Or.inr (Or.inl ⟨h3, h2⟩)
  rcases PartA.endsCCW_or_endsCCW hω hE hg hh (fun c => h2 (PartA.coalesce_symmetric c))
    h1 (fun c => h3 (PartA.coalesce_symmetric c)) with H | H
  · exact Or.inl (Or.inr (Or.inr H))
  · exact Or.inr (Or.inr H)

theorem slopeCCW_neg_left_of_isGap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) : SlopeCCW (-a) a b := by
  obtain ⟨μ, hμ, -, -⟩ := A2.exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨Ga, hGa⟩ := (show a ∈ slopeSet P from hab.1)
  obtain ⟨Gb, hGb⟩ := (show b ∈ slopeSet P from hab.2.1)
  have haS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hbS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  obtain ⟨qU, rE, FU0, FE, hFU0, hFE, hqU, hrE⟩ := PartB.exists_rotated_reference_families P
    (show a ∈ slopeSet P from hab.1)
    (fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs)
  have hqUD : qU ∈ slopeSet P := ⟨FU0, hFU0⟩
  have hqUS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hFU0
  have hqUeq : qU = PartB.quarterRotateSlope (PartB.quarterRotateSlope
      (PartB.quarterRotateSlope a)) := by
    ext x
    simp [PartB.quarterRotateSlope, hqU, PartA.planeRotL_apply]
  have hrEeq : rE = PartB.quarterRotateSlope (PartB.quarterRotateSlope a) := by
    ext x
    simp [PartB.quarterRotateSlope, hrE, PartA.planeRotL_apply]
  have hrEneg : rE = -a := by
    ext x
    rw [hrE]
    have : planeRot (planeRot x) = -x := by
      ext i
      fin_cases i <;> simp [planeRot]
    rw [this]
    simp
  have hsect : SlopeCCW qU rE a := by
    rw [hqUeq, hrEeq]
    exact PartB.slopeCCW_rot3_rot2_self_of_supporting haS
  have hsect' : SlopeCCW rE a qU := ArgCCW.rotate (show ArgCCW _ _ _ from hsect)
  have hau : a ≠ qU := by
    intro h
    have hz := PartA.slopeNormal_ne_zero_of_supporting haS
    have h3 : PartA.slopeNormal qU = (-Complex.I) * ((-Complex.I) * ((-Complex.I) *
        PartA.slopeNormal a)) := by
      rw [hqUeq, PartB.slopeNormal_quarterRotate, PartB.slopeNormal_quarterRotate,
        PartB.slopeNormal_quarterRotate]
    rw [← h] at h3
    have h4 : (1 - Complex.I) * PartA.slopeNormal a = 0 := by
      linear_combination h3 + (-(Complex.I * PartA.slopeNormal a)) * Complex.I_sq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have := congrArg Complex.im h5
      simp at this
    · exact hz h5
  rw [← hrEneg]
  rcases PartB.gap_endpoint_before_reference hab hqUD haS hbS hqUS hau with hbq | hsl
  · rw [hbq]; exact hsect'
  · have h1 : SlopeCCW a b rE := PartA.slopeCCW_trans hsl
      (ArgCCW.rotate (ArgCCW.rotate (show ArgCCW _ _ _ from hsect)))
    exact ArgCCW.rotate (ArgCCW.rotate (show ArgCCW _ _ _ from h1))

theorem ae_endsCCW_neg_left_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x) := by
  filter_upwards [PartA.ae_endsCCW_iff_slopeCCW P hP hGm hGa hGb] with ω h x
  exact (h x).2 (slopeCCW_neg_left_of_isGap P hP hab)

end AhlbergHoffman.A2.PartD
