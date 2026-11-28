/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays
public import AhlbergHoffman.R418.Sector
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Statements.Main.DifferentiableAtShapeNorm
public import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Interface steps of the deductions

Pathwise and convex-geometric facts shared by the deductions of the main theorem:

* the smoothness premise is supplied by `R413` through
  `AhlbergHoffman.differentiableAt_shapeNorm` (`Deductions.smooth`);
* a ray of a configuration with positive weights escapes every finite set, and an escaping path
  whose accumulation directions lie in a closed set is directed in it
  (`Deductions.isDirectedIn_of_dir_subset`);
* a ray has at most one asymptotic linear functional (`Deductions.eq_of_busemannLinearTo`),
  and a ray whose Busemann function is asymptotic to `ρ` is directed in `S_ρ`
  (`Deductions.isDirectedIn_of_busemannLinearTo`, from the `rayb` lemma);
* every unit vector lies in the contact arc of some supporting functional
  (`Deductions.exists_isSupporting_mem_contactArc`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Deductions

variable {P : Measure Config} {μ : PlaneNorm}

/-- **The smoothness premise**, supplied by `R413` through
`differentiableAt_shapeNorm`. -/
theorem smooth [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ) :
    ∀ x ≠ (0 : Plane), DifferentiableAt ℝ μ.1 x :=
  fun x hx => AhlbergHoffman.differentiableAt_shapeNorm P hP μ hμ x hx

/-- `‖v / |v|‖ ≤ 1` (with `0 / 0 = 0`). -/
theorem norm_unitDir_le (z : ℤ × ℤ) : ‖unitDir z‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz
    have : toPlane 0 = 0 := by
      ext i
      fin_cases i <;> simp [toPlane]
    simp [unitDir, this]
  · rw [Sector.norm_unitDir hz]

/-- A ray of a configuration with positive weights escapes every finite set. -/
theorem tendsto_cofinite_of_isRay {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hg : IsRay ω g) : Tendsto g atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact (isRay_injective_of_pos hpos hg).tendsto_cofinite

/-- An escaping path whose accumulation directions lie in `S` is directed in `S`. -/
theorem isDirectedIn_of_dir_subset {S : Set Plane} {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hS : dir g ⊆ S) : IsDirectedIn S g := by
  refine ⟨hg, fun U hU => ?_⟩
  by_contra hne
  have hfreq : ∃ᶠ k in atTop, unitDir (g k) ∉ U := Filter.not_eventually.1 hne
  have : (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U}).NeBot := frequently_iff_neBot.1 hfreq
  have hsph : Tendsto (fun k => unitDir (g k)) (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U})
      (𝓟 (Metric.sphere (0 : Plane) 1)) := by
    rw [tendsto_principal]
    have : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
      filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
      rw [mem_sphere_zero_iff_norm]
      exact Sector.norm_unitDir hk
    exact this.filter_mono inf_le_left
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt hsph
  have hud : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu, hc.mono inf_le_left⟩
  have hUu : U ∈ 𝓝 u := mem_nhdsSet_iff_forall.1 hU u (hS hud)
  have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U}, unitDir (g k) ∉ U :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.1 hc U hUu).and_eventually h2).exists
  exact hk2 hk1

/-- **A ray has only one asymptotic linear functional**: two slopes of one ray
are supporting, with contact arcs containing the (nonempty) accumulation directions of the ray, and
distinct contact arcs are disjoint under the smoothness premise. -/
theorem eq_of_busemannLinearTo (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) {ω : Config}
    (hpos : ∀ e : Edge, 0 < ω e)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) {ρ σ : Plane →L[ℝ] ℝ}
    (hρ : BusemannLinearTo ω g ρ) (hσ : BusemannLinearTo ω g σ) : ρ = σ := by
  have hinj := isRay_injective_of_pos hpos hg
  obtain ⟨hρs, hρd⟩ := rayb_supporting_direction ω μ hshape hg hinj hρ
  obtain ⟨hσs, hσd⟩ := rayb_supporting_direction ω μ hshape hg hinj hσ
  obtain ⟨u, hu⟩ := Sector.dir_nonempty (tendsto_cofinite_of_isRay hpos hg)
  by_contra hne
  exact Set.disjoint_left.1 (geometry_disjoint hsmooth hρs hσs hne) (hρd hu) (hσd hu)

/-- **A ray with Busemann slope `ρ` is directed in `S_ρ`** (the `rayb` lemma). -/
theorem isDirectedIn_of_busemannLinearTo {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) {ρ : Plane →L[ℝ] ℝ} (hρ : BusemannLinearTo ω g ρ) :
    IsDirectedIn (contactArc μ ρ) g :=
  isDirectedIn_of_dir_subset (tendsto_cofinite_of_isRay hpos hg)
    (rayb_supporting_direction ω μ hshape hg (isRay_injective_of_pos hpos hg) hρ).2

/-- Every unit vector lies in the contact arc of a supporting functional. -/
theorem exists_isSupporting_mem_contactArc {u : Plane} (hu : ‖u‖ = 1) :
    ∃ ρ, IsSupporting μ ρ ∧ u ∈ contactArc μ ρ := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨ρ, hρ⟩ := Convex.exists_isSupportAt μ.2 hu0
  exact ⟨ρ, Convex.IsSupportAt.isSupporting μ.2 hu0 hρ, Convex.mem_contactArc_of_isSupportAt hu hρ⟩

/-- Under the smoothness premise, a unit vector lies in exactly one contact arc. -/
theorem eq_of_mem_contactArc (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    {ρ σ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ) {u : Plane}
    (huρ : u ∈ contactArc μ ρ) (huσ : u ∈ contactArc μ σ) : ρ = σ := by
  by_contra hne
  exact Set.disjoint_left.1 (geometry_disjoint hsmooth hρ hσ hne) huρ huσ

end AhlbergHoffman.R418.Deductions
