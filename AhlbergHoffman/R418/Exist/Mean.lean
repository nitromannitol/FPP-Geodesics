/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.Hitting
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Statements.IsSupporting

/-!
# The existence proposition: the mean hitting distance

For a supporting `ρ` let `f(t) = E h_t(0)` (`meanHit`). Then `f` is nondecreasing, vanishes for
`t ≤ 0`, `E h_t(z) = f(t - ρ(z))` (`integral_hit`), and `f(t) / t → 1`
(`tendsto_meanHit_div`):

* upper bound: a lattice `q` with `ρ(q) > 0` and `E T(0, q) ≤ (1 + ε) ρ(q)`
  exists, because `μ(v) = inf_n E T(0, n v) / n` (Kingman's radial limits, identified with the shape
  norm) and `μ(v) / ρ(v)` is close to `1` for lattice `v` near a contact direction; subadditivity
  gives `f(t) ≤ ⌈t / ρ(q)⌉ E T(0, q)`;
* lower bound: on `{R_{εc} ≤ ε t}` (the excess of `Metric.Moving`),
  `h_t(0) ≥ (1 - 2ε) t`, since `T(0, z) ≥ (1 - ε) μ(z) - R ≥ (1 - ε) ρ(z) - R`.

Finally `N⁻¹ ∫₀ᴺ (f(t) - f(t - r)) dt → r` (`tendsto_average_meanHit_sub`), by monotonicity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ}

/-! ### Lattice points in half-planes -/

theorem exists_lattice_pos (hρ : ρ ≠ 0) : ∃ z : ℤ × ℤ, 0 < ρ (toPlane z) := by
  by_contra h
  push Not at h
  apply hρ
  have h0 : ρ (toPlane (1, 0)) = 0 := le_antisymm (h _) (by
    have := h (-(1, 0)); rw [toPlane_neg, map_neg] at this; linarith)
  have h1 : ρ (toPlane (0, 1)) = 0 := le_antisymm (h _) (by
    have := h (-(0, 1)); rw [toPlane_neg, map_neg] at this; linarith)
  ext v
  rw [Convex.decomp v, map_add, map_smul, map_smul]
  have e0 : Convex.e0 = toPlane (1, 0) := by rw [Convex.eq_iff]; simp [toPlane]
  have e1 : Convex.e1 = toPlane (0, 1) := by rw [Convex.eq_iff]; simp [toPlane]
  rw [e0, e1, h0, h1]
  simp

theorem exists_lattice_ge (hρ : ρ ≠ 0) (t : ℝ) : ∃ z : ℤ × ℤ, t ≤ ρ (toPlane z) := by
  obtain ⟨z, hz⟩ := exists_lattice_pos hρ
  obtain ⟨n, hn⟩ := exists_nat_ge (t / ρ (toPlane z))
  refine ⟨n • z, ?_⟩
  rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul]
  rwa [div_le_iff₀ hz] at hn

theorem ne_zero_of_isSupporting {μ : PlaneNorm} (hρ : IsSupporting μ ρ) : ρ ≠ 0 := by
  rintro rfl
  obtain ⟨p, -, hp, -⟩ := hρ
  simp at hp

/-! ### The mean hitting distance -/

variable {P : Measure Config} {μ : PlaneNorm}

theorem hit_nonneg (t : ℝ) (ω : Config) (x : ℤ × ℤ) : 0 ≤ hit ρ t ω x := ENNReal.toReal_nonneg

theorem hit_le_passageTime {t : ℝ} (ω : Config) (x : ℤ × ℤ) {z : ℤ × ℤ}
    (hz : t ≤ ρ (toPlane z)) : hit ρ t ω x ≤ passageTime ω x z := by
  have := hitE_le_passageTime (ρ := ρ) ω x hz
  calc hit ρ t ω x ≤ ((passageTime ω x z : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono ENNReal.coe_ne_top this
    _ = passageTime ω x z := ENNReal.coe_toReal _

theorem hit_mono (hρ : ρ ≠ 0) {t t' : ℝ} (htt' : t ≤ t') (ω : Config) (x : ℤ × ℤ) :
    hit ρ t ω x ≤ hit ρ t' ω x := by
  refine ENNReal.toReal_mono (hitE_ne_top (exists_lattice_ge hρ t') ω x) ?_
  refine iInf_mono fun z => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact le_top
  · exact absurd (htt'.trans h2) h1
  · exact le_rfl

theorem hit_eq_zero {t : ℝ} (ω : Config) {x : ℤ × ℤ} (hx : t ≤ ρ (toPlane x)) :
    hit ρ t ω x = 0 := by
  rw [hit, hitE_eq_zero ω hx, ENNReal.toReal_zero]

theorem hit_envAct (t : ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) :
    hit ρ t (envAct z ω) x = hit ρ (t + ρ (toPlane z)) ω (x + z) := by
  rw [hit, hit, hitE_envAct]

theorem measurable_hit_fixed (t : ℝ) (x : ℤ × ℤ) : Measurable fun ω => hit ρ t ω x :=
  (measurable_hit x).comp (measurable_const.prodMk measurable_id)

theorem integrable_hit [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hρ : ρ ≠ 0) (t : ℝ)
    (x : ℤ × ℤ) : Integrable (fun ω => hit ρ t ω x) P := by
  obtain ⟨z, hz⟩ := exists_lattice_ge hρ t
  refine (integrable_passageTime_of_assumptionA1 hP x z).mono'
    (measurable_hit_fixed t x).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (hit_nonneg t ω x)]
  exact hit_le_passageTime ω x hz

/-- `f(t) = E h_t(0)`. -/
noncomputable def meanHit (P : Measure Config) (ρ : Plane →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∫ ω, hit ρ t ω 0 ∂P

theorem meanHit_mono [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hρ : ρ ≠ 0) :
    Monotone (meanHit P ρ) := fun t t' htt' =>
  integral_mono (integrable_hit hP hρ t 0) (integrable_hit hP hρ t' 0) fun ω =>
    hit_mono hρ htt' ω 0

theorem meanHit_nonneg (t : ℝ) : 0 ≤ meanHit P ρ t :=
  integral_nonneg fun ω => hit_nonneg t ω 0

theorem meanHit_eq_zero {t : ℝ} (ht : t ≤ 0) : meanHit P ρ t = 0 := by
  rw [meanHit]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω => hit_eq_zero ω ?_)
  simpa [toPlane_zero'] using ht

/-- Stationarity of the metric: `E h_t(z) = f(t - ρ(z))`. -/
theorem integral_hit [IsProbabilityMeasure P] (hP : AssumptionA1 P) (t : ℝ)
    (z : ℤ × ℤ) : ∫ ω, hit ρ t ω z ∂P = meanHit P ρ (t - ρ (toPlane z)) := by
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  rw [meanHit, ← integral_comp_eq (Shape.measurePreserving_shift hiid z)
    (measurable_hit_fixed _ 0).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show hit ρ t ω z = hit ρ (t - ρ (toPlane z)) (envAct z ω) 0
  rw [hit_envAct, sub_add_cancel, zero_add]

end AhlbergHoffman.R418.Exist
