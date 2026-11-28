/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Plan
import Mathlib.Tactic

/-! # Shared arithmetic for the numeric clauses of `Clauses3`

The fields of the explicit witness `sourceOrderedData` are the `let`-bound values of
`sourceRequestData`; the lemmas below read them off by `rfl` and record the elementary facts
(exponents, positivity of the cascade of tolerances) shared by several clauses.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
open Integrator Recipes Recipes.Access Extraction

/-! ### Exponents -/

theorem chi_pos {q : ℝ} (hq : 1 < q) : 0 < chi q := by
  unfold chi
  exact div_pos (by norm_num) (by linarith)

theorem chi_lt_one' {q : ℝ} (hq : 1 < q) : chi q < 1 := by
  unfold chi
  rw [div_lt_one (by linarith)]
  linarith

theorem one_lt_min_two {p : ℝ} (hp : 1 < p) : 1 < min p 2 := lt_min hp (by norm_num)

theorem extractionChi_pos {q : ℝ} (hq : 1 < q) : 0 < Geometry.extractionChi q := by
  unfold Geometry.extractionChi
  linarith [chi_pos hq]

theorem extractionChi_lt_one {q : ℝ} (hq : 1 < q) : Geometry.extractionChi q < 1 := by
  unfold Geometry.extractionChi
  linarith [chi_lt_one' hq]

/-- `(L + 1) χ < L` for `L = ⌈2/(1 - χ)⌉₊ + 2` and `0 ≤ χ < 1`. -/
theorem power_mul_chi_lt {χ : ℝ} (h1 : χ < 1) :
    (((⌈2 / (1 - χ)⌉₊ + 2 : ℕ) : ℝ) + 1) * χ < ((⌈2 / (1 - χ)⌉₊ + 2 : ℕ) : ℝ) := by
  have ha : 0 < 1 - χ := by linarith
  have hc : 2 ≤ (⌈2 / (1 - χ)⌉₊ : ℝ) * (1 - χ) := by
    have h := Nat.le_ceil (2 / (1 - χ))
    rwa [div_le_iff₀ ha] at h
  push_cast
  nlinarith

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Fields of the witness -/

theorem plan_lengthPower (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) :
    ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower = sourcePower p := rfl

theorem fine_K (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).K =
      100 * ((candidateRadius 66 (sourceCandidates p) : ℝ) + 1) := rfl

theorem sourcePower_mul_lt (hp : 1 < p) :
    ((sourcePower p : ℝ) + 1) * Geometry.extractionChi (min p 2) < (sourcePower p : ℝ) :=
  power_mul_chi_lt (extractionChi_lt_one (one_lt_min_two hp))

/-! ### Cone margins (`source_cone_margin_exists`) and the derived tolerances -/

theorem fine_c₁ (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ =
      (sourceConeMargin f (sourceRequestData hPF hp hMoment hμ f r).1.g
        ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o).1 := rfl

theorem fine_κ' (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' =
      (sourceConeMargin f (sourceRequestData hPF hp hMoment hμ f r).1.g
        ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o).2 := rfl

theorem fine_θh (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh =
      min (1/2) (min (((sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' /
        (100*(4*matAbsSum ((sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹ +
          ((sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' + 1)))
        (1/(100*(8*(|f.h (Output.outputDirection
            ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)| +
          |f.h (Output.outputDirection ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g
            (Gauges.transverse o))|)+1)))) := rfl

theorem fine_lam (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).lam =
      min (((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁/2) 1 *
        ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh/100 := rfl

theorem fine_B (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    ((sourceOrderedData hPF hp hMoment hμ).fine f r o).B = 100*(muMax μ+‖f.h‖+1) := rfl

/-- Both cone margins are positive once they exist (`source_cone_margin_exists`). -/
theorem margin_pos (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2)
    (hex : ∃ pair : ℝ × ℝ, sourceConeMarginPredicate f (sourceRequestData hPF hp hMoment hμ f r).1.g
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o pair) :
    0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ ∧
      0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' := by
  have h := Classical.epsilon_spec hex
  rw [fine_c₁, fine_κ']
  exact ⟨h.1, h.2.1⟩

theorem fine_θh_pos (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2)
    (hκ : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).κ') :
    0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh := by
  rw [fine_θh]
  have hm := matAbsSum_nonneg (((sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹)
  refine lt_min (by norm_num) (lt_min (div_pos hκ (by linarith)) (div_pos one_pos (by positivity)))

theorem fine_lam_nonneg (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2)
    (hc : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁)
    (hθ : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh) :
    0 ≤ ((sourceOrderedData hPF hp hMoment hμ).fine f r o).lam := by
  rw [fine_lam]
  exact div_nonneg (mul_nonneg (le_min (by linarith) zero_le_one) hθ.le) (by norm_num)

theorem six_lam_lt (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2)
    (hc : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁)
    (hθ : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh) :
    6 * ((sourceOrderedData hPF hp hMoment hμ).fine f r o).lam <
      min (((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ / 2) 1 *
        ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh := by
  rw [fine_lam]
  have hm : 0 < min (((sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ / 2) 1 :=
    lt_min (by linarith) one_pos
  have := mul_pos hm hθ
  linarith

/-! ### The norm–functional gap at a nearest lattice vertex -/

theorem abs_h_le_mu (f : FlatFace μ) (x : Plane) : |f.h x| ≤ μ.1 x := by
  refine abs_le.2 ⟨?_, f.dominated x⟩
  have h := f.dominated (-x)
  rw [map_neg, map_neg_eq_map] at h
  linarith

theorem abs_mu_sub_h_nearestVertex_le (f : FlatFace μ) (o : Fin 2) {S : ℝ} (hS : 0 ≤ S) :
    |μ.1 (toPlane (Geometry.nearestVertex (S • orientEnd f o))) -
        f.h (toPlane (Geometry.nearestVertex (S • orientEnd f o)))| ≤ 2 * muMax μ := by
  set y := S • orientEnd f o
  set v := toPlane (Geometry.nearestVertex y)
  have hμy : μ.1 y = S := by
    rw [map_smul_eq_mul, norm_orientEnd, Real.norm_eq_abs, abs_of_nonneg hS, mul_one]
  have hhy : f.h y = S := by rw [map_smul, h_orientEnd, smul_eq_mul, mul_one]
  have hd : μ.1 (v - y) ≤ muMax μ := by
    have e1 := AllPairs.seminorm_le_muMax μ (v - y)
    have e2 : planeL1 (v - y) ≤ 1 := Geometry.nearestVertex_l1 y
    have e3 := AllPairs.muMax_nonneg μ
    have e4 : muMax μ * planeL1 (v - y) ≤ muMax μ * 1 := mul_le_mul_of_nonneg_left e2 e3
    linarith
  have h1 : μ.1 v ≤ μ.1 y + μ.1 (v - y) := by
    simpa only [add_sub_cancel] using map_add_le_add μ.1 y (v - y)
  have h2 : μ.1 y ≤ μ.1 v + μ.1 (v - y) := by
    have := map_add_le_add μ.1 v (y - v)
    rwa [add_sub_cancel, ← map_neg_eq_map μ.1 (y - v), neg_sub] at this
  have h3 : |f.h (v - y)| ≤ μ.1 (v - y) := abs_h_le_mu f (v - y)
  have h4 : f.h v = f.h y + f.h (v - y) := by rw [map_sub]; ring
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith

theorem fine_B_nonneg (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2) :
    0 ≤ ((sourceOrderedData hPF hp hMoment hμ).fine f r o).B := by
  rw [fine_B]
  have := AllPairs.muMax_nonneg μ
  have := norm_nonneg f.h
  linarith

theorem nearestVertex_gap_le_B (f : FlatFace μ)
    (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f)) (o : Fin 2)
    {S : ℝ} (hS : 0 ≤ S) :
    |μ.1 (toPlane (Geometry.nearestVertex (S • orientEnd f o))) -
        f.h (toPlane (Geometry.nearestVertex (S • orientEnd f o)))| ≤
      ((sourceOrderedData hPF hp hMoment hμ).fine f r o).B := by
  rw [fine_B]
  have h := abs_mu_sub_h_nearestVertex_le f o hS
  have := AllPairs.muMax_nonneg μ
  have := norm_nonneg f.h
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3
