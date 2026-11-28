/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.UnmarkedSource
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Defs.SourceDesign
import Mathlib.Tactic

/-! # The test polygon of a source piece

* In source coordinates the face form is `h(x) = ξ₀ a + ξ₁ b` with `a = h(A)`, `b = h(B)` the
  face values of the two road directions (`h_source`). For the chosen frame both endpoints of the face give
  `0 < a, b` and `1/2 ≤ a + b ≤ 3` (`face_coeffs`).
* The polygon is convex (`segmentPoint_mem_polygon`).
* A vertex of a piece that is not bad (no `h`-drop of `n`), within `2K` of the first cut, lies in
  the polygon of the source type with in-cell `0` and out-cell `c₊ − c₋`
  (`vertex_mem_polygon`).
* The source inventory contains the type whose labels are the two contact labels: a road
  through a vertex has index adjacent to the vertex's cell (`exists_sourceType`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

section Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The face form in source coordinates. -/
theorem h_source (I : Run P p S) (o : Fin 2) (x : Plane) :
    I.f.h x = sourceFrame I o x 0 * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
      sourceFrame I o x 1 *
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) := by
  have hdir := sourceFrame_outputDirection I o
  have hx : x = sourceFrame I o x 0 • Recipes.Output.outputDirection I.plan.g o +
      sourceFrame I o x 1 • Recipes.Output.outputDirection I.plan.g (Gauges.transverse o) := by
    apply (sourceFrame I o).injective
    rw [map_add, map_smul, map_smul, hdir.1, hdir.2]
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem convex_comb_le {x y U θ : ℝ} (hx : x ≤ U) (hy : y ≤ U) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * x + θ * y ≤ U := by
  nlinarith

theorem le_convex_comb {x y L θ : ℝ} (hx : L ≤ x) (hy : L ≤ y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    L ≤ (1 - θ) * x + θ * y := by
  nlinarith

theorem abs_convex_comb_le {x y U θ : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ U) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : |(1 - θ) * x + θ * y| ≤ U := by
  rw [abs_le] at hx hy ⊢
  constructor
  · have := le_convex_comb hx.1 hy.1 h0 h1
    linarith
  · exact convex_comb_le hx.2 hy.2 h0 h1

/-- **The test polygon is convex.** -/
theorem segmentPoint_mem_polygon (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    {a b : Plane} (ha : a ∈ RealizedAccess.polygon I o ty z)
    (hb : b ∈ RealizedAccess.polygon I o ty z) (θ : unitInterval) :
    Links.segmentPoint (a, b) θ ∈ RealizedAccess.polygon I o ty z := by
  obtain ⟨θ, h0, h1⟩ := θ
  simp only [RealizedAccess.polygon, Set.mem_ofPred_eq, Links.segmentPoint] at ha hb ⊢
  set A := I.f.h (Recipes.Output.outputDirection I.plan.g o)
  set B := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  have hξ : ∀ i, sourceFrame I o ((1 / (I.n : ℝ)) • ((1 - θ) • a + θ • b)) i =
      (1 - θ) * sourceFrame I o ((1 / (I.n : ℝ)) • a) i +
        θ * sourceFrame I o ((1 / (I.n : ℝ)) • b) i := by
    intro i
    rw [smul_add, smul_comm (1 / (I.n : ℝ)) (1 - θ) a, smul_comm (1 / (I.n : ℝ)) θ b, map_add,
      map_smul, map_smul]
    simp [smul_eq_mul]
  rw [hξ 0, hξ 1]
  set a0 := sourceFrame I o ((1 / (I.n : ℝ)) • a) 0
  set a1 := sourceFrame I o ((1 / (I.n : ℝ)) • a) 1
  set b0 := sourceFrame I o ((1 / (I.n : ℝ)) • b) 0
  set b1 := sourceFrame I o ((1 / (I.n : ℝ)) • b) 1
  set s1 : ℝ := ((siteVec z).1 : ℝ)
  set s2 : ℝ := ((siteVec z).2 : ℝ)
  have e0 : (1 - θ) * a0 + θ * b0 - s1 = (1 - θ) * (a0 - s1) + θ * (b0 - s1) := by ring
  have e1 : (1 - θ) * a1 + θ * b1 - s2 = (1 - θ) * (a1 - s2) + θ * (b1 - s2) := by ring
  have et : ((1 - θ) * a0 + θ * b0 - s1) * A + ((1 - θ) * a1 + θ * b1 - s2) * B =
      (1 - θ) * ((a0 - s1) * A + (a1 - s2) * B) + θ * ((b0 - s1) * A + (b1 - s2) * B) := by
    ring
  rw [et, e0, e1]
  exact ⟨abs_convex_comb_le ha.1 hb.1 h0 h1, abs_convex_comb_le ha.2.1 hb.2.1 h0 h1,
    le_convex_comb ha.2.2.1 hb.2.2.1 h0 h1, convex_comb_le ha.2.2.2 hb.2.2.2 h0 h1⟩

/-- **A vertex of a good piece lies in the polygon.** Here `ξ` is the source position, the
first cut is `x` with cell `cx = ⌊ξ x⌋`, the second `y` with cell `cy`. -/
theorem vertex_mem_polygon (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    {x y w : Plane} {cx cy : ℤ × ℤ} {K : ℝ} (hz : siteVec z = cx)
    (hcx : cx = (⌊sourceFrame I o ((1 / (I.n : ℝ)) • x) 0⌋,
      ⌊sourceFrame I o ((1 / (I.n : ℝ)) • x) 1⌋))
    (hcy : cy = (⌊sourceFrame I o ((1 / (I.n : ℝ)) • y) 0⌋,
      ⌊sourceFrame I o ((1 / (I.n : ℝ)) • y) 1⌋))
    (ha : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g o))
    (hb : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))
    (hab : I.f.h (Recipes.Output.outputDirection I.plan.g o) +
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ≤ 3)
    (hbox : 2 * K + 1 ≤ (ty.box : ℝ))
    (hdist : ‖sourceFrame I o ((1 / (I.n : ℝ)) • w) - sourceFrame I o ((1 / (I.n : ℝ)) • x)‖ ≤
      2 * K)
    (hlow : (ty.slabLow : ℝ) ≤ -1)
    (hhigh : ((cy.1 - cx.1 : ℤ) : ℝ) * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
      ((cy.2 - cx.2 : ℤ) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) + 4 ≤
      (ty.slabHigh : ℝ))
    (h1 : -((I.n : ℕ) : ℝ) < I.f.h (w - x)) (h2 : -((I.n : ℕ) : ℝ) < I.f.h (y - w)) :
    w ∈ RealizedAccess.polygon I o ty z := by
  have hn : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  simp only [RealizedAccess.polygon, Set.mem_ofPred_eq]
  rw [hz]
  set A := I.f.h (Recipes.Output.outputDirection I.plan.g o)
  set B := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  set ξw := sourceFrame I o ((1 / (I.n : ℝ)) • w)
  set ξx := sourceFrame I o ((1 / (I.n : ℝ)) • x)
  set ξy := sourceFrame I o ((1 / (I.n : ℝ)) • y)
  have hw := h_source I o ((1 / (I.n : ℝ)) • w)
  have hxs := h_source I o ((1 / (I.n : ℝ)) • x)
  have hys := h_source I o ((1 / (I.n : ℝ)) • y)
  have hscale : ∀ v : Plane, I.f.h ((1 / (I.n : ℝ)) • v) = (1 / ((I.n : ℕ) : ℝ)) * I.f.h v := by
    intro v
    rw [map_smul, smul_eq_mul]
  rw [hscale] at hw hxs hys
  have hd1 : (1 / ((I.n : ℕ) : ℝ)) * I.f.h (w - x) > -1 := by
    have := mul_lt_mul_of_pos_left h1 (one_div_pos.mpr hn)
    rw [mul_neg, one_div_mul_cancel hn.ne'] at this
    linarith
  have hd2 : (1 / ((I.n : ℕ) : ℝ)) * I.f.h (y - w) > -1 := by
    have := mul_lt_mul_of_pos_left h2 (one_div_pos.mpr hn)
    rw [mul_neg, one_div_mul_cancel hn.ne'] at this
    linarith
  rw [map_sub, mul_sub] at hd1 hd2
  have fx0 := Int.floor_le (ξx 0)
  have fx1 := Int.floor_le (ξx 1)
  have fy0 := Int.lt_floor_add_one (ξy 0)
  have fy1 := Int.lt_floor_add_one (ξy 1)
  have hc0 := (abs_le.mp ((norm_le_pi_norm (ξw - ξx) 0).trans hdist))
  have hc1 := (abs_le.mp ((norm_le_pi_norm (ξw - ξx) 1).trans hdist))
  simp only [Pi.sub_apply] at hc0 hc1
  have fx0' := Int.lt_floor_add_one (ξx 0)
  have fx1' := Int.lt_floor_add_one (ξx 1)
  subst hcx hcy
  simp only at hhigh ⊢
  push_cast at hhigh
  have hpx : ((⌊ξx 0⌋ : ℤ) : ℝ) * A + ((⌊ξx 1⌋ : ℤ) : ℝ) * B ≤ ξx 0 * A + ξx 1 * B := by
    have := mul_le_mul_of_nonneg_right fx0 ha.le
    have := mul_le_mul_of_nonneg_right fx1 hb.le
    linarith
  have hpy : ξy 0 * A + ξy 1 * B ≤
      (((⌊ξy 0⌋ : ℤ) : ℝ) + 1) * A + (((⌊ξy 1⌋ : ℤ) : ℝ) + 1) * B := by
    have := mul_le_mul_of_nonneg_right fy0.le ha.le
    have := mul_le_mul_of_nonneg_right fy1.le hb.le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have e : (ξw 0 - ((⌊ξx 0⌋ : ℤ) : ℝ)) * A + (ξw 1 - ((⌊ξx 1⌋ : ℤ) : ℝ)) * B =
        (ξw 0 * A + ξw 1 * B) - (((⌊ξx 0⌋ : ℤ) : ℝ) * A + ((⌊ξx 1⌋ : ℤ) : ℝ) * B) := by ring
    rw [e]
    linarith
  · have e : (ξw 0 - ((⌊ξx 0⌋ : ℤ) : ℝ)) * A + (ξw 1 - ((⌊ξx 1⌋ : ℤ) : ℝ)) * B =
        (ξw 0 * A + ξw 1 * B) - (((⌊ξx 0⌋ : ℤ) : ℝ) * A + ((⌊ξx 1⌋ : ℤ) : ℝ) * B) := by ring
    rw [e]
    have e2 : (((⌊ξy 0⌋ : ℤ) : ℝ) + 1) * A + (((⌊ξy 1⌋ : ℤ) : ℝ) + 1) * B -
        (((⌊ξx 0⌋ : ℤ) : ℝ) * A + ((⌊ξx 1⌋ : ℤ) : ℝ) * B) =
        (((⌊ξy 0⌋ : ℤ) : ℝ) - ((⌊ξx 0⌋ : ℤ) : ℝ)) * A +
          (((⌊ξy 1⌋ : ℤ) : ℝ) - ((⌊ξx 1⌋ : ℤ) : ℝ)) * B + (A + B) := by ring
    linarith

/-- The transverse coordinate of a label's cell. -/
abbrev labelCoord (l : RoadLabel) (c : ℤ × ℤ) : ℤ := if l.family = 0 then c.2 else c.1

theorem sourceType_window {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) : (sourceType g o Q i).window = 2 := rfl

theorem sourceType_box {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) : (sourceType g o Q i).box = 4 * Q + 100 := rfl

theorem sourceType_slabLow {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) : (sourceType g o Q i).slabLow =
      ⌊((sourceType g o Q i).inCell.1 : ℝ) * f.h (Output.outputDirection g o) +
        ((sourceType g o Q i).inCell.2 : ℝ) * f.h (Output.outputDirection g
          (Gauges.transverse o))⌋ - 10 := rfl

theorem sourceType_slabHigh {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) : (sourceType g o Q i).slabHigh =
      ⌈((sourceType g o Q i).outCell.1 : ℝ) * f.h (Output.outputDirection g o) +
        ((sourceType g o Q i).outCell.2 : ℝ) * f.h (Output.outputDirection g
          (Gauges.transverse o))⌉ + 10 := rfl

theorem testInt_mk (Q : ℕ) {v : ℤ} (h0 : 0 ≤ v + Q) (h1 : (v + Q).toNat < 2 * Q + 1) :
    testInt Q ⟨(v + Q).toNat, h1⟩ = v := by
  unfold testInt
  simp only
  rw [Int.toNat_of_nonneg h0]
  ring

/-- **The source inventory contains the type of a piece.** Its in-cell is the first cut's cell,
its out-cell the second cut's, and its two labels are the given adjacent labels. -/
theorem exists_sourceType {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    {lm lp : RoadLabel} {cx cy : ℤ × ℤ} (z : Site) (hz : siteVec z = cx)
    (hm0 : 0 ≤ lm.index - labelCoord lm cx) (hm1 : lm.index - labelCoord lm cx ≤ 1)
    (hp0 : 0 ≤ lp.index - labelCoord lp cy) (hp1 : lp.index - labelCoord lp cy ≤ 1)
    (hd1 : |cy.1 - cx.1| ≤ Q) (hd2 : |cy.2 - cx.2| ≤ Q) :
    ∃ i : TestIndex Q, (sourceType g o Q i).inCell = 0 ∧
      (sourceType g o Q i).outCell = cy - cx ∧
      shiftLabel (sourceType g o Q i).incoming z = lm ∧
      shiftLabel (sourceType g o Q i).outgoing z = lp := by
  have hd1' := abs_le.mp hd1
  have hd2' := abs_le.mp hd2
  have hq0 : Q < 2 * Q + 1 := by omega
  have hq1 : (cy.1 - cx.1 + Q).toNat < 2 * Q + 1 := by omega
  have hq2 : (cy.2 - cx.2 + Q).toNat < 2 * Q + 1 := by omega
  have hb1 : (lm.index - labelCoord lm cx).toNat < 2 := by omega
  have hb2 : (lp.index - labelCoord lp cy).toNat < 2 := by omega
  have hQ : testInt Q ⟨Q, hq0⟩ = 0 := by unfold testInt; simp
  have hx1 := testInt_mk Q (v := cy.1 - cx.1) (by omega) hq1
  have hx2 := testInt_mk Q (v := cy.2 - cx.2) (by omega) hq2
  refine ⟨(![⟨Q, hq0⟩, ⟨Q, hq0⟩, ⟨(cy.1 - cx.1 + Q).toNat, hq1⟩,
      ⟨(cy.2 - cx.2 + Q).toNat, hq2⟩],
    ![lm.family, lp.family, ⟨(lm.index - labelCoord lm cx).toNat, hb1⟩,
      ⟨(lp.index - labelCoord lp cy).toNat, hb2⟩]), ?_, ?_, ?_, ?_⟩
  · show (testInt Q ⟨Q, hq0⟩, testInt Q ⟨Q, hq0⟩) = 0
    rw [hQ]; rfl
  · show (testInt Q ⟨(cy.1 - cx.1 + Q).toNat, hq1⟩, testInt Q ⟨(cy.2 - cx.2 + Q).toNat, hq2⟩) =
      cy - cx
    rw [hx1, hx2]; rfl
  · obtain ⟨fm, im⟩ := lm
    show shiftLabel ⟨fm, (if fm = 0 then testInt Q ⟨Q, hq0⟩ else testInt Q ⟨Q, hq0⟩) +
      (((⟨(im - labelCoord ⟨fm, im⟩ cx).toNat, hb1⟩ : Fin 2) : ℕ) : ℤ)⟩ z = ⟨fm, im⟩
    rw [hQ]
    simp only [shiftLabel, hz, RoadLabel.mk.injEq, true_and]
    simp only [labelCoord] at hm0 hm1 ⊢
    rw [Int.toNat_of_nonneg hm0]
    split_ifs <;> ring
  · obtain ⟨fp, ip⟩ := lp
    show shiftLabel ⟨fp, (if fp = 0 then testInt Q ⟨(cy.2 - cx.2 + Q).toNat, hq2⟩
      else testInt Q ⟨(cy.1 - cx.1 + Q).toNat, hq1⟩) +
      (((⟨(ip - labelCoord ⟨fp, ip⟩ cy).toNat, hb2⟩ : Fin 2) : ℕ) : ℤ)⟩ z = ⟨fp, ip⟩
    rw [hx1, hx2]
    simp only [shiftLabel, hz, RoadLabel.mk.injEq, true_and]
    simp only [labelCoord] at hp0 hp1 ⊢
    rw [Int.toNat_of_nonneg hp0]
    split_ifs <;> ring

end Generic

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The face endpoint's first source coordinate is at most `2`. -/
theorem endpoint_source_le (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    sourceFrame I o (orientEnd I.f o) 0 ≤ 2 := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hb := sourceFrameBudget_pos I.f
  have hprec := sourceFramePrecision_le hPF hp hMoment hμ I.f I.request
  have hδ : ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ <
      sourceFramePrecision hPF hp hMoment hμ I.f I.request := by
    obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
    · simpa [orientEnd] using hpred.2.1
    · simpa [orientEnd] using hpred.2.2.1
  have hsmall : ‖sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)‖ ≤
      1 / 10000 := by
    refine (norm_sourceFrame_le hPF hp hMoment hμ I hpred o _).trans ?_
    have h1 : sourceFrameBudget I.f * ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ ≤
        sourceFrameBudget I.f * sourceFramePrecision hPF hp hMoment hμ I.f I.request :=
      mul_le_mul_of_nonneg_left hδ.le hb.le
    have h2 : sourceFrameBudget I.f * sourceFramePrecision hPF hp hMoment hμ I.f I.request ≤
        sourceFrameBudget I.f * (1 / (10000 * (sourceFrameBudget I.f + 1) ^ 6)) :=
      mul_le_mul_of_nonneg_left hprec hb.le
    have h3 : sourceFrameBudget I.f * (1 / (10000 * (sourceFrameBudget I.f + 1) ^ 6)) ≤
        1 / 10000 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5 : sourceFrameBudget I.f + 1 ≤ (sourceFrameBudget I.f + 1) ^ 6 :=
        le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  have hsplit : orientEnd I.f o = I.plan.g.frame.symm (Pi.single o 1) -
      (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o) := by abel
  obtain ⟨hb0, -⟩ := sourceFrame_basis hPF hp hMoment hμ I o
  have hc0 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o
    (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)) 0).trans hsmall)
  rw [hsplit, map_sub, Pi.sub_apply, hb0]
  have hD : 15 / 16 ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (1 - (I.plan.g.s : ℝ) ^ 2) ≤ 16 / 15 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

theorem orientEnd_h (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    I.f.h (orientEnd I.f o) = 1 := by
  have h := Roads.face_form_endpoints I.f
  unfold orientEnd
  split_ifs
  · exact h.1
  · exact h.2

theorem transverse_transverse (o : Fin 2) : Gauges.transverse (Gauges.transverse o) = o := by
  fin_cases o <;> rfl

/-- **The face values of the road directions**: both positive, with sum in `[1/2, 3]`. -/
theorem face_coeffs (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    0 < I.f.h (Recipes.Output.outputDirection I.plan.g o) ∧
      0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ∧
      I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ≤ 3 ∧
      1 / 2 ≤ I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) := by
  have ha := PilotCorridors.h_outputDirection_pos I.plan.g o
  have hb := PilotCorridors.h_outputDirection_pos I.plan.g (Gauges.transverse o)
  have e1 := h_source I o (orientEnd I.f o)
  have e2 := h_source I (Gauges.transverse o) (orientEnd I.f (Gauges.transverse o))
  rw [transverse_transverse, orientEnd_h] at e2
  rw [orientEnd_h] at e1
  obtain ⟨hA, hB⟩ := endpoint_source_sharp hPF hp hMoment hμ I hpred o
  obtain ⟨hA', hB'⟩ := endpoint_source_sharp hPF hp hMoment hμ I hpred (Gauges.transverse o)
  have hAu := endpoint_source_le hPF hp hMoment hμ I hpred o
  set a := I.f.h (Recipes.Output.outputDirection I.plan.g o)
  set b := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  set A := sourceFrame I o (orientEnd I.f o) 0
  set B := sourceFrame I o (orientEnd I.f o) 1
  set A' := sourceFrame I (Gauges.transverse o) (orientEnd I.f (Gauges.transverse o)) 0
  set B' := sourceFrame I (Gauges.transverse o) (orientEnd I.f (Gauges.transverse o)) 1
  have hB2 := abs_le.mp hB
  have hB2' := abs_le.mp hB'
  have p1 := mul_le_mul_of_nonneg_right hA ha.le
  have p2 := mul_le_mul_of_nonneg_right hB2.1 hb.le
  have p3 := mul_le_mul_of_nonneg_right hA' hb.le
  have p4 := mul_le_mul_of_nonneg_right hB2'.1 ha.le
  have p5 := mul_le_mul_of_nonneg_right hAu ha.le
  have p6 := mul_le_mul_of_nonneg_right hB2.2 hb.le
  refine ⟨ha, hb, ?_, ?_⟩
  · linarith
  · linarith

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
