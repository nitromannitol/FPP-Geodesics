/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyGeom
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Dir
public import AhlbergHoffman.A2.PartB.IdealAux.DirConv
public import AhlbergHoffman.A2.PartB.LateAux.ContactCoreAngles

/-! # Direction bounds for rays in the closed reference sector -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open Late B07

/-- A uniform lower bound on a homogeneous cone expression passes to directions. -/
theorem dir_cone_of_margin {g : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) (A : Plane ≃ₗᵢ[ℝ] Plane)
    {c B : ℝ} (hB : ∀ k, B ≤ (A (toPlane (g k))) 0 + c * |(A (toPlane (g k))) 1|)
    {u : Plane} (hu : u ∈ dir g) : 0 ≤ (A u) 0 + c * |(A u) 1| := by
  obtain ⟨φ, hφ, hlim⟩ := hu.2.tendsto_subseq
  have hn := (Shape.tendsto_norm_toPlane_cofinite.comp hg.tendsto_cofinite).inv_tendsto_atTop
  have hl : Tendsto (fun k => ‖toPlane (g (φ k))‖⁻¹ * B) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Pi.inv_apply, zero_mul] using (hn.comp hφ.tendsto_atTop).mul_const B
  have hc : Continuous (fun v : Plane => (A v) 0 + c * |(A v) 1|) := by fun_prop
  have hr := hc.continuousAt.tendsto.comp hlim
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with k
  obtain ⟨e0, e1⟩ := frame_unitDir A (z := g (φ k))
  change _ ≤ (A (unitDir (g (φ k)))) 0 + c * |(A (unitDir (g (φ k)))) 1|
  rw [e0, e1, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have := mul_le_mul_of_nonneg_left (hB (φ k)) (inv_nonneg.mpr (norm_nonneg (toPlane (g (φ k)))))
  nlinarith only [this]

/-- Every strictly negative cone coefficient gives finitely many bad vertices on a ray
whose directions have nonnegative first frame coordinate. -/
theorem finite_bad_translated {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (hd : ∀ u ∈ dir g, 0 ≤ (A u) 0)
    {c : ℝ} (hc : c < 0) :
    {i : ℕ | (A (toPlane (g i - x))) 0 < c * |(A (toPlane (g i - x))) 1|}.Finite := by
  have hi := (Glue.isRay_planar hω.1 hg.2).injective
  have hdir : dir (fun i => g i - x) = dir g := by
    simpa only [sub_eq_add_neg] using dir_add_eq hω hg (-x)
  apply finite_bad_of_dir_subset (g := fun i => g i - x)
    (fun i j h => hi (sub_left_injective h)) A
  intro u hu
  rw [hdir] at hu
  have h0 := hd u hu
  have hn := norm_coords A hu.1
  by_cases h1 : (A u) 1 = 0
  · rw [h1, abs_zero, mul_zero]
    have : (A u) 0 ≠ 0 := by intro he; rw [he, h1] at hn; norm_num at hn
    exact lt_of_le_of_ne h0 (Ne.symm this)
  · exact (mul_neg_of_neg_of_pos hc (abs_pos.mpr h1)).trans_le h0

/-- The confinement theorem for closed end sectors bounds all their accumulation directions. -/
theorem dir_cone_of_sector {ω : Config} {FL FU : ℤ × ℤ → ℕ → ℤ × ℤ}
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hS : Setup ω FL FU A)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (hs : EndsIcc (FL x) (FU x) g) {c : ℝ} (hc : 0 < c ∧ c < 1)
    {u : Plane} (hu : u ∈ dir g) : 0 ≤ (A u) 0 + c * |(A u) 1| := by
  have hfinL := finite_bad_translated hS.metric (hS.rayL x) A
    (fun u hu => (hS.dirL x u hu).1) (neg_lt_zero.mpr hc.1)
  have hfinU := finite_bad_translated hS.metric (hS.rayU x) A
    (fun u hu => (hS.dirU x u hu).1) (neg_lt_zero.mpr hc.1)
  let m := max
    {i : ℕ | (A (toPlane (FL x i - x))) 0 < -c * |(A (toPlane (FL x i - x))) 1|}.ncard
    {i : ℕ | (A (toPlane (FU x i - x))) 0 < -c * |(A (toPlane (FU x i - x))) 1|}.ncard
  have hnear := hS.confine hg hs (c := -c) (by constructor <;> linarith)
    (m := m) (le_max_left _ _) hfinL (le_max_right _ _) hfinU
  apply dir_cone_of_margin (Glue.isRay_planar hS.metric.1 hg.2) A
    (B := (A (toPlane x)) 0 - c * |(A (toPlane x)) 1| - (1 + c) * ((m : ℝ) + 1)) ?_ hu
  intro k
  obtain ⟨p, hp, hd⟩ := hnear k
  exact margin_of_cone_nbhd A hc.1.le hp hd

/-- Every ray in the closed reference sector has all its directions in the closed east
half-plane of the frame; no strict convexity or smoothness is required. -/
theorem dir_east_of_sector {ω : Config} {FL FU : ℤ × ℤ → ℕ → ℤ × ℤ}
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hS : Setup ω FL FU A)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (hs : EndsIcc (FL x) (FU x) g) {u : Plane} (hu : u ∈ dir g) :
    0 ≤ (A u) 0 := by
  have hh : ∀ n : ℕ, 0 ≤ (A u) 0 + ((n : ℝ) + 2)⁻¹ * |(A u) 1| := by
    intro n
    apply dir_cone_of_sector hS hg hs ⟨by positivity, ?_⟩ hu
    rw [inv_lt_one₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hl := (hn.mul_const |(A u) 1|).const_add ((A u) 0)
  have he : (A u) 0 + 0 * |(A u) 1| = (A u) 0 := by ring
  rw [he] at hl
  exact ge_of_tendsto hl (Eventually.of_forall hh)

/-- Sector rays are eventually outside a fixed open west cone. -/
theorem eventually_not_west_of_sector {ω : Config} {FL FU : ℤ × ℤ → ℕ → ℤ × ℤ}
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hS : Setup ω FL FU A)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    (hs : EndsIcc (FL x) (FU x) g) :
    ∀ᶠ k in atTop, ¬ InWestCone A 1 (toPlane (g k)) := by
  have hfin := finite_bad_of_dir_subset (Glue.isRay_planar hS.metric.1 hg.2).injective A
    (κ := -1) (fun u hu => by
      have hx := dir_east_of_sector hS hg hs hu
      have hn := norm_coords A hu.1
      by_cases hy : (A u) 1 = 0
      · rw [hy, abs_zero, mul_zero]
        have : (A u) 0 ≠ 0 := by intro he; rw [he, hy] at hn; norm_num at hn
        exact lt_of_le_of_ne hx (Ne.symm this)
      · simpa only [neg_one_mul] using (neg_neg_of_pos (abs_pos.mpr hy)).trans_le hx)
  have hev : ∀ᶠ k in atTop, ¬ (A (toPlane (g k))) 0 < -1 * |(A (toPlane (g k))) 1| :=
    Nat.cofinite_eq_atTop ▸ hfin.eventually_cofinite_notMem
  filter_upwards [hev] with k hk hc
  unfold InWestCone at hc
  linarith

end AhlbergHoffman.A2.PartB.Ideal
