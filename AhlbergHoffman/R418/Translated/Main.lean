/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Cshape

/-!
# The `translated` lemma: translated confinement

`Translated.translated`: let `A` be a family of rays, one from each root, with a common Busemann
function `b` asymptotic to a supporting `α`, in a configuration satisfying the uniform shape
estimate (`UniformShape`). For every `δ > 0` and every open `U ⊇ S_α`, for all
sufficiently large `|x|`, every vertex `y ∈ A(x)` with `|y - x| ≥ δ|x|` has direction
`(y - x)/|y - x| ∈ U`.

Proof: calibration and additivity give
`T(x, y) = b(x, y) = b(0, y) - b(0, x) ≤ α(y - x) + η(|x| + |y|) + K_η`, the uniform
shape estimate gives `T(x, y) ≥ μ(y - x) - ε(|x| + |y|) - K_ε`, and `μ - α` is bounded below by a
positive constant on the compact set of unit directions outside `U`. The lemma is pathwise; no
measurability is involved.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Translated

variable {μ : PlaneNorm} {ω : Config}

/-- The minimum of `μ - α` over the unit directions outside an open set containing `S_α` is
positive. -/
theorem exists_gap {α : Plane →L[ℝ] ℝ} (hα : IsSupporting μ α) {U : Set Plane} (hU : IsOpen U)
    (hSU : contactArc μ α ⊆ U) :
    ∃ c > 0, ∀ v : Plane, ‖v‖ = 1 → v ∉ U → c ≤ μ.1 v - α v := by
  set K := sphere (0 : Plane) 1 \ U
  have hK : IsCompact K := (isCompact_sphere 0 1).diff hU
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun v hv hvU => ?_⟩
    have : v ∈ K := ⟨mem_sphere_zero_iff_norm.2 hv, hvU⟩
    rw [hKe] at this
    exact this.elim
  have hcont : ContinuousOn (fun v => μ.1 v - α v) K :=
    ((Convex.continuous_seminorm μ.1).sub α.continuous).continuousOn
  obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hle : ∀ q, α q ≤ μ.1 q := Convex.IsSupporting.le (μ := μ.1) μ.2 hα
  have hpos : 0 < μ.1 v₀ - α v₀ := by
    rcases (sub_nonneg.2 (hle v₀)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hv₀.2
      apply hSU
      exact ⟨mem_sphere_zero_iff_norm.1 hv₀.1, by linarith⟩
  exact ⟨_, hpos, fun v hv hvU => isMinOn_iff.1 hmin v ⟨mem_sphere_zero_iff_norm.2 hv, hvU⟩⟩

/-- **The `translated` lemma.** -/
theorem translated (hshape : UniformShape μ ω) {A : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : ∀ x, A x ∈ rays ω x) {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hb : ∀ x, IsBusemann ω (A x) b)
    {α : Plane →L[ℝ] ℝ} (hα : IsSupporting μ α) (hlin : AsympLinearTo (b 0) α)
    {δ : ℝ} (hδ : 0 < δ) {U : Set Plane} (hU : IsOpen U) (hSU : contactArc μ α ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℤ × ℤ, R ≤ ‖toPlane x‖ → ∀ k,
      δ * ‖toPlane x‖ ≤ ‖toPlane (A x k - x)‖ → unitDir (A x k - x) ∈ U := by
  obtain ⟨c, hc, hgap⟩ := exists_gap hα hU hSU
  set C := 2 / δ + 1
  have hC : 0 < C := by positivity
  set η := c / (4 * C)
  have hη : 0 < η := by positivity
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_of_tendsto hlin hη
  obtain ⟨Ks, hKs0, hKs⟩ := hshape η hη
  set K' := 2 * Kb + Ks
  refine ⟨2 * K' / (c * δ) + 1, by positivity, fun x hx k hk => ?_⟩
  set y := A x k
  set d := y - x
  have hxpos : 0 < ‖toPlane x‖ := by
    have : 0 ≤ 2 * K' / (c * δ) := by positivity
    linarith
  have hdpos : 0 < ‖toPlane d‖ := lt_of_lt_of_le (by positivity) hk
  -- the two passage-time bounds
  have hcal : b x y = passageTime ω x y := by
    have := isBusemann_calibration (hb x) (hA x).2 (Nat.zero_le k)
    rwa [(hA x).1] at this
  have hadd : b 0 y = b 0 x + b x y := isBusemann_add (hb x) 0 x y
  have h1 := hKb y
  have h2 := hKb x
  have h3 := hKs x y
  have hαd : α (toPlane d) = α (toPlane y) - α (toPlane x) := by
    rw [toPlane_sub, map_sub]
  have hyd : ‖toPlane y‖ ≤ ‖toPlane x‖ + ‖toPlane d‖ := by
    have : toPlane y = toPlane x + toPlane d := by rw [← toPlane_add]; simp [d]
    rw [this]; exact norm_add_le _ _
  have hxd : ‖toPlane x‖ ≤ ‖toPlane d‖ / δ := by rw [le_div_iff₀ hδ]; linarith
  have hμd : μ.1 (toPlane y - toPlane x) = μ.1 (toPlane d) := by rw [toPlane_sub]
  rw [hμd] at h3
  have hmain : μ.1 (toPlane d) - α (toPlane d) ≤ 2 * η * (‖toPlane x‖ + ‖toPlane y‖) + K' := by
    rw [abs_le] at h1 h2 h3
    rw [hcal] at hadd
    linarith
  have hmain' : μ.1 (toPlane d) - α (toPlane d) ≤ c / 2 * ‖toPlane d‖ + K' := by
    have : 2 * η * (‖toPlane x‖ + ‖toPlane y‖) ≤ 2 * η * (C * ‖toPlane d‖) := by
      gcongr
      have : 2 * ‖toPlane x‖ ≤ 2 * (‖toPlane d‖ / δ) := by linarith
      calc ‖toPlane x‖ + ‖toPlane y‖ ≤ 2 * ‖toPlane x‖ + ‖toPlane d‖ := by linarith
        _ ≤ 2 * (‖toPlane d‖ / δ) + ‖toPlane d‖ := by linarith
        _ = C * ‖toPlane d‖ := by simp only [C]; ring
    have e : 2 * η * (C * ‖toPlane d‖) = c / 2 * ‖toPlane d‖ := by
      simp only [η]; field_simp; ring
    linarith
  -- the direction of `d`
  have hnorm : ‖unitDir d‖ = 1 := by
    rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdpos.ne']
  by_contra hU'
  have hg := hgap _ hnorm hU'
  have hsc : μ.1 (unitDir d) - α (unitDir d) =
      ‖toPlane d‖⁻¹ * (μ.1 (toPlane d) - α (toPlane d)) := by
    rw [unitDir, map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hdpos)]
    ring
  rw [hsc] at hg
  have hK'd : K' < c / 2 * ‖toPlane d‖ := by
    have hdx : δ * (2 * K' / (c * δ) + 1) ≤ ‖toPlane d‖ := le_trans (by gcongr) hk
    have : δ * (2 * K' / (c * δ) + 1) = 2 * K' / c + δ := by field_simp
    rw [this] at hdx
    have : 2 * K' / c * (c / 2) = K' := by field_simp
    nlinarith
  have : ‖toPlane d‖⁻¹ * (μ.1 (toPlane d) - α (toPlane d)) < c := by
    rw [inv_mul_lt_iff₀ hdpos]
    linarith
  linarith

end AhlbergHoffman.R418.Translated
