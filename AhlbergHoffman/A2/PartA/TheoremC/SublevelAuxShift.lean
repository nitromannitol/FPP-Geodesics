/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BusemannAux
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxLimits
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.PartA.EndTranslateAux

/-!
# Shifts of rays, line values and end orders

Translating a configuration by a lattice vector translates its rays, leaves the line values of a ray unchanged up
to the uniform shape estimate, and moves the end order of rays with a common root by the same vector.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_mem_rays_latticeShift_iff {z x : Z2} {ω : Config} {g : ℕ → Z2} :
    g ∈ rays (latticeShift z ω) x ↔ (fun k => g k + z) ∈ rays ω (x + z) := by
  constructor
  · intro h
    exact mem_rays_map_configMap (gridTranslate z) ω h
  · intro h
    have hc : configMap (gridTranslate (-z)) (latticeShift z ω) = ω := by
      change latticeShift (-z) (latticeShift z ω) = ω
      rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
    have h' : (fun k => g k + z) ∈ rays (configMap (gridTranslate (-z)) (latticeShift z ω)) (x + z) := by
      rw [hc]; exact h
    have := mem_rays_map_configMap (gridTranslate (-z)) (latticeShift z ω) h'
    simpa [gridTranslate] using this


theorem theoremC_quotient_diff_tendsto {μ : PlaneNorm} {ω : Config} (hU : R418.UniformShape μ ω)
    {g' : ℕ → Z2} {B : Z2 → Z2 → ℝ} (hB : IsBusemann ω g' B) {z : Z2} (Bθ : Z2 → ℝ)
    (hBθ : ∀ y, Bθ y = B z (y + z)) (w : Z2) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun n : ℕ => Bθ ((σ * ((n + 1 : ℕ) : ℤ)) • w) / ((σ * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) -
      B 0 ((σ * ((n + 1 : ℕ) : ℤ)) • w) / ((σ * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨q, hyq, habs⟩ : ∃ q : Z2, (∀ n : ℕ, (σ * ((n + 1 : ℕ) : ℤ)) • w = (n + 1 : ℕ) • q) ∧
      ∀ n : ℕ, |((σ * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    rcases hσ with rfl | rfl
    · refine ⟨w, fun n => by rw [one_mul, natCast_zsmul], fun n => ?_⟩
      rw [one_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    · refine ⟨-w, fun n => by rw [neg_one_mul, neg_smul, natCast_zsmul, smul_neg], fun n => ?_⟩
      rw [neg_one_mul, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hT := (R418.tendsto_passageTime_div_of_uniformShape hU q z).comp (tendsto_add_atTop_nat 1)
  have hC : Tendsto (fun n : ℕ => (passageTime ω z 0 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hCT := hC.add hT
  rw [add_zero] at hCT
  refine squeeze_zero_norm (fun n => ?_) hCT
  have hs : ((σ * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := by
    intro h0
    have := habs n
    rw [h0, abs_zero] at this
    have : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  rw [← sub_div, Real.norm_eq_abs, abs_div, habs n, hyq n]
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h1 : Bθ ((n + 1 : ℕ) • q) - B 0 ((n + 1 : ℕ) • q) =
      B z 0 + B ((n + 1 : ℕ) • q) ((n + 1 : ℕ) • q + z) := by
    rw [hBθ, R418.isBusemann_add hB z 0 ((n + 1 : ℕ) • q + z),
      R418.isBusemann_add hB 0 ((n + 1 : ℕ) • q) ((n + 1 : ℕ) • q + z)]
    ring
  have h2 := R418.isBusemann_abs_le hB z 0
  have h3 := R418.isBusemann_abs_le hB ((n + 1 : ℕ) • q) ((n + 1 : ℕ) • q + z)
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add h2 h3)


theorem theoremC_lineValue_shift {μ : PlaneNorm} {ω : Config} (hU : R418.UniformShape μ ω)
    {z : Z2} {g : ℕ → Z2} (hg : IsRay ω (fun k => g k + z)) (w : Z2) (positive upper : Bool) :
    theoremCLineValue (latticeShift z ω) g w positive upper =
      theoremCLineValue ω (fun k => g k + z) w positive upper := by
  have hB := theoremC_busemann_and_line_data.2.1 ω _ hg
  have hshift : ∀ y, theoremCBusemann (latticeShift z ω) g 0 y =
      theoremCBusemann ω (fun k => g k + z) z (y + z) := by
    intro y
    unfold theoremCBusemann
    simp only [passageTime_latticeShift, zero_add]
  have hσ : theoremCSign positive = 1 ∨ theoremCSign positive = -1 := by
    cases positive <;> simp [theoremCSign]
  have hd := theoremC_quotient_diff_tendsto hU hB
    (fun y => theoremCBusemann (latticeShift z ω) g 0 y) hshift w _ hσ
  have hclose : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      |theoremCQuotient (latticeShift z ω) g w positive n -
        theoremCQuotient ω (fun k => g k + z) w positive n| ≤ ε := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hd) ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  unfold theoremCLineValue
  cases upper
  · simpa using real_liminf_eq_of_close hclose
  · simpa using real_limsup_eq_of_close hclose

theorem theoremC_endsCCW_shift_iff {ω : Config} (hω : IsMetricConfig ω) {z x : Z2}
    {A B g : ℕ → Z2} (hA : A ∈ rays ω x) (hB : B ∈ rays ω x) (hg : g ∈ rays ω x) :
    EndsCCW (fun k => A k - z) (fun k => g k - z) (fun k => B k - z) ↔ EndsCCW A g B := by
  have := endsCCW_add_const_iff_of_mem_rays hω hA hg hB (-z)
  simpa [sub_eq_add_neg] using this

end AhlbergHoffman.A2.PartA
