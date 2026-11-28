/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.R418.Basic.Directed

/-!
# Rays with label in a chart go up inside a cone

If the accumulation directions of an escaping path lie in a set `S` of unit vectors on which
`⟪e₂, d⟫ ≥ c > 0` and `⟪e₂, d⟫ > 2 s |⟪e₁, d⟫|`, then the path is eventually in the open cone
`x₂ - z₂ > 2 s |x₁ - z₁|` and its second coordinate tends to `+∞`. Applied to `contactArc μ ρ` for
`ρ ∈ J` (and to `contactArc μ (-ρ)` with `-e₂`), and combined with the ray event of
`busemann_all_rays`, this gives the almost-sure cone statements for upper and lower rays
(`ae_upperRay_cone`, `ae_lowerRay_cone`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem cone_core (e₁ e₂ : Plane) (s c : ℝ) (hc : 0 < c) (S : Set Plane)
    (hS : ∀ d ∈ S, c ≤ ⟪e₂, d⟫ ∧ 2 * s * |⟪e₁, d⟫| < ⟪e₂, d⟫) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hdir : dirFrom g ⊆ S) :
    (∀ᶠ n in atTop, 2 * s * |⟪e₁, toPlane (g n - g 0)⟫| < ⟪e₂, toPlane (g n - g 0)⟫) ∧
      Tendsto (fun n => ⟪e₂, toPlane (g n - g 0)⟫) atTop atTop := by
  have hg' : Tendsto (fun n => g n - g 0) atTop cofinite :=
    (Equiv.subRight (g 0)).injective.tendsto_cofinite.comp hg
  have hD := R418.Deductions.isDirectedIn_of_dir_subset hg' (by exact hdir)
  let U : Set Plane := {d | 2 * s * |⟪e₁, d⟫| < ⟪e₂, d⟫} ∩ {d | c / 2 < ⟪e₂, d⟫}
  have hUo : IsOpen U := by
    refine IsOpen.inter (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop
  have hSU : S ⊆ U := fun d hd => ⟨(hS d hd).2, show c / 2 < ⟪e₂, d⟫ by linarith [(hS d hd).1]⟩
  have hev : ∀ᶠ n in atTop, unitDir (g n - g 0) ∈ U := hD.2 (hUo.mem_nhdsSet.2 hSU)
  have hnorm : Tendsto (fun n => ‖toPlane (g n - g 0)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg'
  have hlow : ∀ᶠ n in atTop, 0 < ‖toPlane (g n - g 0)‖ := hnorm.eventually_gt_atTop 0
  have key : ∀ n, 0 < ‖toPlane (g n - g 0)‖ → unitDir (g n - g 0) ∈ U →
      2 * s * |⟪e₁, toPlane (g n - g 0)⟫| < ⟪e₂, toPlane (g n - g 0)⟫ ∧
        ‖toPlane (g n - g 0)‖ * (c / 2) < ⟪e₂, toPlane (g n - g 0)⟫ := by
    intro n hr hu
    set v := toPlane (g n - g 0) with hv
    have hvu : v = ‖v‖ • unitDir (g n - g 0) := by
      simp only [unitDir, ← hv]; rw [smul_inv_smul₀ hr.ne']
    obtain ⟨h1, h2⟩ := hu
    have h1' : 2 * s * |⟪e₁, unitDir (g n - g 0)⟫| < ⟪e₂, unitDir (g n - g 0)⟫ := h1
    have h2' : c / 2 < ⟪e₂, unitDir (g n - g 0)⟫ := h2
    have ie1 : ⟪e₁, v⟫ = ‖v‖ * ⟪e₁, unitDir (g n - g 0)⟫ := by
      rw [← inner_smul_right, ← hvu]
    have ie2 : ⟪e₂, v⟫ = ‖v‖ * ⟪e₂, unitDir (g n - g 0)⟫ := by
      rw [← inner_smul_right, ← hvu]
    rw [ie1, ie2, abs_mul, abs_of_pos hr]
    constructor
    · nlinarith
    · nlinarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hev, hlow] with n h1 h2 using (key n h2 h1).1
  · refine tendsto_atTop_mono' atTop ?_ (hnorm.atTop_mul_const (by positivity : 0 < c / 2))
    filter_upwards [hev, hlow] with n h1 h2 using (key n h2 h1).2.le

theorem eventually_cone_of_dirFrom_subset (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (hρ : ρ ∈ J.arc) (hg : Tendsto g atTop cofinite) (hdir : dirFrom g ⊆ contactArc μ ρ) :
    (∀ᶠ n in atTop, 2 * J.s * |((J.x1 (g n) - J.x1 (g 0) : ℤ) : ℝ)| <
        ((J.x2 (g n) - J.x2 (g 0) : ℤ) : ℝ)) ∧
      Tendsto (fun n => J.x2 (g n)) atTop atTop := by
  obtain ⟨h1, h2⟩ := cone_core J.F.e₁ J.F.e₂ J.s J.c J.c_pos (contactArc μ ρ)
    (fun d hd => J.sector_mem hρ hd) hg hdir
  have e1 : ∀ n, ((J.x1 (g n) - J.x1 (g 0) : ℤ) : ℝ) = ⟪J.F.e₁, toPlane (g n - g 0)⟫ := by
    intro n; rw [← J.F.fst_eq, map_sub]; simp [Chart.x1]
  have e2 : ∀ n, ((J.x2 (g n) - J.x2 (g 0) : ℤ) : ℝ) = ⟪J.F.e₂, toPlane (g n - g 0)⟫ := by
    intro n; rw [← J.F.snd_eq, map_sub]; simp [Chart.x2]
  refine ⟨h1.mono fun n hn => by rw [e1 n, e2 n]; exact hn, ?_⟩
  have h3 : Tendsto (fun n => ((J.x2 (g n) - J.x2 (g 0) : ℤ) : ℝ)) atTop atTop :=
    h2.congr fun n => (e2 n).symm
  have h4 : Tendsto (fun n => J.x2 (g n) - J.x2 (g 0)) atTop atTop :=
    tendsto_intCast_atTop_iff.1 h3
  refine tendsto_atTop.2 fun b => (h4.eventually_ge_atTop (b - J.x2 (g 0))).mono fun n hn => ?_
  omega

theorem eventually_cone_of_dirFrom_subset_neg (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (hρ : ρ ∈ J.arc) (hg : Tendsto g atTop cofinite) (hdir : dirFrom g ⊆ contactArc μ (-ρ)) :
    (∀ᶠ n in atTop, 2 * J.s * |((J.x1 (g n) - J.x1 (g 0) : ℤ) : ℝ)| <
        ((J.x2 (g 0) - J.x2 (g n) : ℤ) : ℝ)) ∧
      Tendsto (fun n => J.x2 (g n)) atTop atBot := by
  have hS : ∀ d ∈ contactArc μ (-ρ), J.c ≤ ⟪-J.F.e₂, d⟫ ∧
      2 * J.s * |⟪J.F.e₁, d⟫| < ⟪-J.F.e₂, d⟫ := by
    intro d hd
    have hd' : -d ∈ contactArc μ ρ := by
      refine ⟨by rw [norm_neg]; exact hd.1, ?_⟩
      have := hd.2
      rw [map_neg_eq_map]; simpa using this
    have := J.sector_mem hρ hd'
    simpa [inner_neg_left, inner_neg_right, abs_neg] using this
  obtain ⟨h1, h2⟩ := cone_core J.F.e₁ (-J.F.e₂) J.s J.c J.c_pos (contactArc μ (-ρ)) hS hg hdir
  have e1 : ∀ n, ((J.x1 (g n) - J.x1 (g 0) : ℤ) : ℝ) = ⟪J.F.e₁, toPlane (g n - g 0)⟫ := by
    intro n; rw [← J.F.fst_eq, map_sub]; simp [Chart.x1]
  have e2 : ∀ n, ((J.x2 (g 0) - J.x2 (g n) : ℤ) : ℝ) = ⟪-J.F.e₂, toPlane (g n - g 0)⟫ := by
    intro n; rw [inner_neg_left, ← J.F.snd_eq, map_sub]; simp [Chart.x2]
  refine ⟨h1.mono fun n hn => by rw [e1 n, e2 n]; exact hn, ?_⟩
  have h3 : Tendsto (fun n => ((J.x2 (g 0) - J.x2 (g n) : ℤ) : ℝ)) atTop atTop :=
    h2.congr fun n => (e2 n).symm
  have h4 : Tendsto (fun n => J.x2 (g 0) - J.x2 (g n)) atTop atTop :=
    tendsto_intCast_atTop_iff.1 h3
  refine tendsto_atBot.2 fun b => (h4.eventually_ge_atTop (J.x2 (g 0) - b)).mono fun n hn => ?_
  omega

theorem ae_upperRay_cone (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ), ∀ g ∈ rays ω x, ∀ ρ ∈ J.arc, BusemannLinearTo ω g ρ →
      (∀ᶠ n in atTop, 2 * J.s * |((J.x1 (g n) - J.x1 x : ℤ) : ℝ)| <
          ((J.x2 (g n) - J.x2 x : ℤ) : ℝ)) ∧
        Tendsto (fun n => J.x2 (g n)) atTop atTop := by
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP,
    ((mem_ae_iff_prob_eq_one hR.1).2 hR.2.1 : ∀ᵐ ω ∂P, ω ∈ Ωray)]
    with ω h1 h2
  intro x g hg ρ hρ hlin
  have hdir := (hR.2.2.2 ω h2).2.1 x g hg |>.2.2 ρ (J.isSupporting_of_mem_arc hρ) hlin
  have hesc := R418.Deductions.tendsto_cofinite_of_isRay h1.1 hg.2
  have := eventually_cone_of_dirFrom_subset J hρ hesc hdir
  rwa [hg.1] at this

theorem ae_lowerRay_cone (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ), ∀ g ∈ rays ω x, ∀ ρ ∈ J.negArc, BusemannLinearTo ω g ρ →
      (∀ᶠ n in atTop, 2 * J.s * |((J.x1 (g n) - J.x1 x : ℤ) : ℝ)| <
          ((J.x2 x - J.x2 (g n) : ℤ) : ℝ)) ∧
        Tendsto (fun n => J.x2 (g n)) atTop atBot := by
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP,
    ((mem_ae_iff_prob_eq_one hR.1).2 hR.2.1 : ∀ᵐ ω ∂P, ω ∈ Ωray)]
    with ω h1 h2
  intro x g hg ρ hρ hlin
  have hneg : -ρ ∈ J.arc := hρ
  have hdir := (hR.2.2.2 ω h2).2.1 x g hg |>.2.2 ρ
    (by simpa using isSupporting_neg (J.isSupporting_of_mem_arc hneg)) hlin
  have hesc := R418.Deductions.tendsto_cofinite_of_isRay h1.1 hg.2
  have := eventually_cone_of_dirFrom_subset_neg J hneg hesc (by simpa using hdir)
  rwa [hg.1] at this

end AhlbergHoffman.Bigeo.Part1
