/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Kappa
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# Geodesics from a boundary site visit only nearby sites

Almost surely, for a ray `g` linear to `r`, every finite geodesic from `p_j` to `g_k` (`k` large) visits only the
sites `p_i` with `|i - j| ≤ ε |j| + C`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem defl2_bdrySite_sub (n t : ℤ × ℤ) (i j : ℤ) :
    bdrySite n t i - bdrySite n t j = (i - j) • tangent n := by
  ext <;> simp [bdrySite, tangent] <;> ring

theorem defl2_tangent_ne_zero {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) :
    0 < ‖toPlane (tangent n)‖ := by
  refine norm_pos_iff.2 fun h0 => hn.1 ?_
  have a := congrArg (fun v : Plane => v 0) h0
  have b := congrArg (fun v : Plane => v 1) h0
  simp [toPlane, tangent] at a b
  exact Prod.ext b a

theorem defl2_norm_bdrySite_le (n t : ℤ × ℤ) (j : ℤ) :
    ‖toPlane (bdrySite n t j)‖ ≤ ‖toPlane (bdrySite n t 0)‖ + |(j : ℝ)| * ‖toPlane (tangent n)‖ := by
  have h : bdrySite n t j = bdrySite n t 0 + (j - 0) • tangent n := by
    rw [← defl2_bdrySite_sub]; abel
  rw [h, defl2_toPlane_add, defl2_toPlane_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]; simp

theorem defl2_localization_det {ω : Config} {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω (g 0)) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hsh : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    (hrem : ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ η * max ‖toPlane x‖ ‖toPlane z‖)
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop, ∀ w : grid.Walk (bdrySite n t j) (g k), IsGeodesic ω w →
      ∀ i : ℤ, bdrySite n t i ∈ w.support → |(i : ℝ) - j| ≤ ε * |(j : ℝ)| + C := by
  obtain ⟨κ, hκ, hκs⟩ := defl2_kappa hB hlin hsh hn hpos
  set L : ℝ := ‖toPlane (tangent n)‖ with hLdef
  have hL : 0 < L := defl2_tangent_ne_zero hn
  set c0 : ℝ := ‖toPlane (bdrySite n t 0)‖ with hc0
  set θ : ℝ := min (κ / (4 * L)) (ε * κ / (6 * L)) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : 2 * θ * L ≤ κ / 2 := by
    have : θ ≤ κ / (4 * L) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hθ2 : 6 * θ * L ≤ ε * κ := by
    have : θ ≤ ε * κ / (6 * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  obtain ⟨D, hD⟩ := defl2_lower_shape hrem hsh hθ
  obtain ⟨C0, hC0, hC0b⟩ := defl2_cofinite_bound hlin hθ
  set K : ℝ := D + 2 * C0 + 1 with hK
  refine ⟨(6 * θ * c0 + 2 * K) / κ, fun j => ?_⟩
  filter_upwards [defl2_visit_bound hg hB (bdrySite n t j)] with k hk w hw i hi
  have hv := hk w hw _ hi
  set s : ℤ := i - j with hs
  set z : ℤ × ℤ := s • tangent n with hz
  have hpi : bdrySite n t i = bdrySite n t j + z := by
    rw [hz, hs, ← defl2_bdrySite_sub]; abel
  have hlow := hD (bdrySite n t j) z
  rw [← hpi] at hlow
  have h1 := hC0b (bdrySite n t i)
  have h2 := hC0b (bdrySite n t j)
  rw [abs_le] at h1 h2
  have htz : toPlane (bdrySite n t i) = toPlane (bdrySite n t j) + toPlane z := by
    rw [hpi, defl2_toPlane_add]
  have hr : r (toPlane (bdrySite n t i)) - r (toPlane (bdrySite n t j)) = r (toPlane z) := by
    rw [htz, map_add]; ring
  have hκz := hκs s
  have hnz : ‖toPlane z‖ = |(s : ℝ)| * L := by
    rw [hz, defl2_toPlane_smul, norm_smul]; simp [hLdef]
  have hni : ‖toPlane (bdrySite n t i)‖ ≤ ‖toPlane (bdrySite n t j)‖ + ‖toPlane z‖ := by
    rw [htz]; exact norm_add_le _ _
  have hnj := defl2_norm_bdrySite_le n t j
  set a : ℝ := |(s : ℝ)| with ha
  set b : ℝ := |(j : ℝ)| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  set A : ℝ := ‖toPlane (bdrySite n t j)‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have f1 : θ * (2 * a * L) ≤ (κ / 2) * a := by
    have := mul_le_mul_of_nonneg_right hθ1 ha0
    linarith only [this]
  have f2 : 3 * θ * A ≤ 3 * θ * (c0 + b * L) := by
    have := mul_le_mul_of_nonneg_left hnj (by positivity : (0 : ℝ) ≤ 3 * θ)
    linarith
  have f3 : 6 * θ * L * b ≤ ε * κ * b := mul_le_mul_of_nonneg_right hθ2 hb0
  have f4 : θ * ‖toPlane (bdrySite n t i)‖ ≤ θ * (A + a * L) := by
    refine mul_le_mul_of_nonneg_left ?_ hθ.le
    rw [hnz] at hni; exact hni
  have f5 : θ * (A + ‖toPlane z‖) = θ * (A + a * L) := by rw [hnz]
  rw [hnz] at hlow
  have key : κ * a ≤ θ * (3 * A + 2 * a * L) + K := by
    linarith only [hv, h1.1, h1.2, h2.1, h2.2, hr, hκz, hlow, f4]
  have key2 : κ * a ≤ κ * (ε * b + (6 * θ * c0 + 2 * K) / κ) := by
    rw [mul_add, mul_div_cancel₀ _ hκ.ne']
    linarith only [key, f1, f2, f3]
  have := le_of_mul_le_mul_left key2 hκ
  have hcast : |(i : ℝ) - j| = a := by rw [ha, hs]; push_cast; rfl
  rw [hcast]; exact this

/-- **Localization of visits to boundary sites** (second part). -/
theorem ae_geodesic_site_visits_localized_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop, ∀ w : grid.Walk (bdrySite n t j) (g k), IsGeodesic ω w →
        ∀ i : ℤ, bdrySite n t i ∈ w.support → |(i : ℝ) - j| ≤ ε * |(j : ℝ)| + C := by
  filter_upwards [hμ, A2.ae_remote_roots_of_isShapeNorm hP.ergodic hμ] with ω hsh hrem g hray hlinear ε hε
  obtain ⟨B, hB, hlin⟩ := hlinear
  exact defl2_localization_det ⟨rfl, hray⟩ hB hlin hsh hrem hn hpos t hε

end AhlbergHoffman.A2.PartD
