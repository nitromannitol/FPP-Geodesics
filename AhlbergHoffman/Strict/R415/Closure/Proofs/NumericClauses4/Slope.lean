/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Cone
public import AhlbergHoffman.Infra.Convex.Basic
import Mathlib.Tactic

/-! # The slopes of the road directions and the multiplicity `m₀`

The face endpoints `a, b` are linearly independent (`h a = h b = 1`, `a ≠ b`), so the face matrix
`E = [a b]` is invertible and `μ(e_x), μ(e_y) ≤ 2 ‖E⁻¹‖ ≤ fb/50`. Hence `|h d| ≤ μ(d) ≤ (fb/25) ‖d‖`.
For the chosen frame the basis images `frame⁻¹ eᵢ` are within `prec` of `a, b`, so
`|h(frame⁻¹ eᵢ)| ≤ 1 + 1/250000` and `|h(A)|, |h(B)| ≤ (1 + s)(1 + 1/250000) ≤ 3/2`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
open Integrator Recipes Recipes.Access Extraction NumericClauses3

section Face

variable {μ : PlaneNorm}

theorem face_det_ne (f : FlatFace μ) : f.a 0 * f.b 1 - f.b 0 * f.a 1 ≠ 0 := by
  intro hD
  obtain ⟨hha, hhb⟩ := Roads.face_form_endpoints f
  have key : ∀ l k : ℝ, l • f.a + k • f.b = 0 → l = 0 ∧ k = 0 := by
    intro l k hlk
    have h1 : l + k = 0 := by
      have := congrArg f.h hlk
      rw [map_add, map_smul, map_smul, hha, hhb, map_zero, smul_eq_mul, smul_eq_mul] at this
      linarith
    have hk : k = -l := by linarith
    subst hk
    have hl : l • (f.a - f.b) = 0 := by
      rw [smul_sub]
      rw [neg_smul, ← sub_eq_add_neg] at hlk
      exact hlk
    rcases smul_eq_zero.1 hl with h | h
    · exact ⟨h, by rw [h, neg_zero]⟩
    · exact absurd (sub_eq_zero.1 h) f.a_ne_b
  have ha0 : f.a ≠ 0 := fun h => by
    have := f.norm_a
    rw [h, map_zero] at this
    norm_num at this
  by_cases h1 : f.b 1 = 0 ∧ f.a 1 = 0
  · obtain ⟨hb1, ha1⟩ := h1
    have hz : f.b 0 • f.a + (-f.a 0) • f.b = 0 := by
      ext i
      fin_cases i <;> simp [ha1, hb1]
      ring
    obtain ⟨hl, hk⟩ := key _ _ hz
    apply ha0
    ext i
    fin_cases i <;> simp [ha1]
    linarith
  · have hz : f.b 1 • f.a + (-f.a 1) • f.b = 0 := by
      ext i
      fin_cases i <;> simp <;> linarith
    obtain ⟨hl, hk⟩ := key _ _ hz
    exact h1 ⟨hl, by linarith⟩

theorem planeL1_le_two_norm (x : Plane) : planeL1 x ≤ 2 * ‖x‖ := by
  unfold planeL1
  have h0 := Convex.abs_apply_le_norm x 0
  have h1 := Convex.abs_apply_le_norm x 1
  linarith

/-- The shape norm of the standard basis vectors is controlled by the face budget. -/
theorem muMax_le_budget (f : FlatFace μ) : muMax μ ≤ sourceFrameBudget f / 50 := by
  have hD := face_det_ne f
  set D := f.a 0 * f.b 1 - f.b 0 * f.a 1 with hDdef
  set E : P4.PlaneMatrix := !![f.a 0, f.b 0; f.a 1, f.b 1] with hE
  have hinv : E⁻¹ = D⁻¹ • !![f.b 1, -f.b 0; -f.a 1, f.a 0] := by
    rw [hE, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv']
  have hnorm : ‖P4.matrixMap E⁻¹‖ ≤ sourceFrameBudget f / 100 := by
    unfold sourceFrameBudget
    dsimp only
    have := norm_nonneg (P4.matrixMap E)
    linarith
  have hent : ∀ i j, |E⁻¹ i j| ≤ ‖P4.matrixMap E⁻¹‖ := by
    intro i j
    have h1 := (P4.matrixMap E⁻¹).le_opNorm (Pi.single j 1)
    have h2 : ‖(Pi.single j (1:ℝ) : Fin 2 → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    have h3 := norm_le_pi_norm (P4.matrixMap E⁻¹ (Pi.single j 1)) i
    rw [Real.norm_eq_abs] at h3
    have h4 : (P4.matrixMap E⁻¹ (Pi.single j 1)) i = E⁻¹ i j := by
      simp [P4.matrixMap_apply, Matrix.mulVec, dotProduct_single]
    rw [h4] at h3
    rw [h2, mul_one] at h1
    linarith
  have e00 : E⁻¹ 0 0 = f.b 1 / D := by rw [hinv]; simp [div_eq_inv_mul]
  have e10 : E⁻¹ 1 0 = -f.a 1 / D := by rw [hinv]; simp [div_eq_inv_mul]
  have e01 : E⁻¹ 0 1 = -f.b 0 / D := by rw [hinv]; simp [div_eq_inv_mul]
  have e11 : E⁻¹ 1 1 = f.a 0 / D := by rw [hinv]; simp [div_eq_inv_mul]
  have hx : toPlane (1, 0) = (f.b 1 / D) • f.a + (-f.a 1 / D) • f.b := by
    ext i
    fin_cases i <;> simp [toPlane] <;> field_simp <;> ring
  have hy : toPlane (0, 1) = (-f.b 0 / D) • f.a + (f.a 0 / D) • f.b := by
    ext i
    fin_cases i <;> simp [toPlane] <;> field_simp <;> ring
  have hμx : μ.1 (toPlane (1, 0)) ≤ |f.b 1 / D| + |-f.a 1 / D| := by
    rw [hx]
    refine (map_add_le_add μ.1 _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, f.norm_a, f.norm_b, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one]
  have hμy : μ.1 (toPlane (0, 1)) ≤ |-f.b 0 / D| + |f.a 0 / D| := by
    rw [hy]
    refine (map_add_le_add μ.1 _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, f.norm_a, f.norm_b, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one]
  have b00 := hent 0 0
  have b10 := hent 1 0
  have b01 := hent 0 1
  have b11 := hent 1 1
  rw [e00] at b00
  rw [e10] at b10
  rw [e01] at b01
  rw [e11] at b11
  unfold muMax
  refine max_le ?_ ?_ <;> linarith

theorem abs_h_le_budget (f : FlatFace μ) (d : Plane) :
    |f.h d| ≤ sourceFrameBudget f / 25 * ‖d‖ := by
  have h1 := abs_h_le_mu f d
  have h2 := AllPairs.seminorm_le_muMax μ d
  have h3 := planeL1_le_two_norm d
  have h4 := muMax_le_budget f
  have h5 := AllPairs.muMax_nonneg μ
  have h6 : muMax μ * planeL1 d ≤ (sourceFrameBudget f / 50) * (2 * ‖d‖) :=
    mul_le_mul h4 h3 (by unfold planeL1; positivity) (by linarith)
  linarith

end Face

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)
  (hex : ∃ g : RoadGeometry f,
    sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

theorem shape_m₀ : ((SOD).shape f r o).m₀ = ⌈1000000*(sourceFrameBudget f+1)^2⌉₊ := rfl

include hex in
theorem abs_h_basis (i : Fin 2) :
    |f.h (((SOD).schedule.plan f r).g.frame.symm (Pi.single i 1))| ≤ 1 + 1/250000 := by
  have hspec := chosen_spec hPF hp hMoment hμ f r hex
  obtain ⟨-, ha, hb, -, -⟩ := hspec
  have hu := prec_le_one hPF hp hMoment hμ f r
  have hfb := sourceFrameBudget_pos f
  obtain ⟨hha, hhb⟩ := Roads.face_form_endpoints f
  set g := ((SOD).schedule.plan f r).g
  set prec := sourceFramePrecision hPF hp hMoment hμ f r
  -- the endpoint matched by the basis vector
  have hd : ∃ e : Plane, f.h e = 1 ∧ ‖g.frame.symm (Pi.single i 1) - e‖ < prec := by
    fin_cases i
    · exact ⟨f.a, hha, ha⟩
    · exact ⟨f.b, hhb, hb⟩
  obtain ⟨e, he, hde⟩ := hd
  have hsplit : f.h (g.frame.symm (Pi.single i 1)) =
      1 + f.h (g.frame.symm (Pi.single i 1) - e) := by
    rw [map_sub, he]
    ring
  have hbd := abs_h_le_budget f (g.frame.symm (Pi.single i 1) - e)
  have hB : 1 ≤ (sourceFrameBudget f + 1)^6 := one_le_pow₀ (by linarith)
  have hB6 : sourceFrameBudget f + 1 ≤ (sourceFrameBudget f + 1)^6 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hsmall : sourceFrameBudget f / 25 * ‖g.frame.symm (Pi.single i 1) - e‖ ≤ 1/250000 := by
    have h1 : sourceFrameBudget f / 25 * ‖g.frame.symm (Pi.single i 1) - e‖ ≤
        sourceFrameBudget f / 25 * (1 / (10000*(sourceFrameBudget f+1)^6)) :=
      mul_le_mul_of_nonneg_left (hde.le.trans hu) (by positivity)
    have h2 : sourceFrameBudget f / 25 * (1 / (10000*(sourceFrameBudget f+1)^6)) ≤ 1/250000 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  linarith

include hex in
theorem abs_h_directions :
    |f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
      |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))| ≤ 3 := by
  have h0 := abs_h_basis hPF hp hMoment hμ f r hex 0
  have h1 := abs_h_basis hPF hp hMoment hμ f r hex 1
  have hs := s_lt_quarter ((SOD).schedule.plan f r).g
  have hs0 := s_pos' ((SOD).schedule.plan f r).g
  set g := ((SOD).schedule.plan f r).g
  have hA : |f.h (Roads.directionA g)| ≤ 3/2 := by
    unfold Roads.directionA
    rw [map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs0]
    nlinarith
  have hB : |f.h (Roads.directionB g)| ≤ 3/2 := by
    unfold Roads.directionB
    rw [map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs0]
    nlinarith
  have hsum : |f.h (Output.outputDirection g o)| +
      |f.h (Output.outputDirection g (Gauges.transverse o))| =
      |f.h (Roads.directionA g)| + |f.h (Roads.directionB g)| := by
    fin_cases o
    · rfl
    · exact add_comm _ _
  rw [hsum]
  linarith

include hex in
/-- The multiplicity `m₀` is at least `4 + 64 (|h A| + |h B|)(ρs + 1)/K`. -/
theorem m₀_bound :
    4 + 64 * (|f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
        |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))|) *
        (((SOD).fine f r o).ρs + 1) / ((SOD).fine f r o).K ≤ (((SOD).shape f r o).m₀ : ℝ) := by
  have hX := abs_h_directions hPF hp hMoment hμ f r o hex
  have hX0 : 0 ≤ |f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
      |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))| := by
    positivity
  have hρ := ρs_le hPF hp hMoment hμ f r o hex
  have hρ0 := fine_ρs_nonneg hPF hp hMoment hμ f r o
  have hK := fine_K_ge hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  have hm : 1000000*(sourceFrameBudget f+1)^2 ≤ (((SOD).shape f r o).m₀ : ℝ) := by
    rw [shape_m₀]
    exact Nat.le_ceil _
  have e1 : 64 * (|f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
        |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))|) *
        (((SOD).fine f r o).ρs + 1) ≤ 64 * 3 * (4 * sourceFrameBudget f + 4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have e2 : 64 * (|f.h (Output.outputDirection ((SOD).schedule.plan f r).g o)| +
        |f.h (Output.outputDirection ((SOD).schedule.plan f r).g (Gauges.transverse o))|) *
        (((SOD).fine f r o).ρs + 1) / ((SOD).fine f r o).K ≤
      64 * 3 * (4 * sourceFrameBudget f + 4) / 100 := by
    calc _ ≤ 64 * 3 * (4 * sourceFrameBudget f + 4) / ((SOD).fine f r o).K :=
          div_le_div_of_nonneg_right e1 (by linarith)
      _ ≤ 64 * 3 * (4 * sourceFrameBudget f + 4) / 100 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hK
  nlinarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
