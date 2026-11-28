/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# A strict difference persists to high rows: geometry of the contact and of the rays

Source: Part I, Section 8 ("They both visit every sufficiently high row by
their directions").

* `hasFDerivAt_of_mem_contactArc`, `isCompact_contactArc`: the contact arc of a supporting form is compact and the
  shape norm has that form as its derivative at each of its points (differentiability under the broader law);
* `tendsto_snd_atTop_of_dir_subset`: an escaping path all of whose accumulation directions lie in a compact set of
  the open upper half-plane has second coordinates tending to `+∞`;
* `exists_row_eq`: a nearest-neighbour path starting on or below a row whose second coordinates tend to `+∞`
  visits that row.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.StrictDifferencePersistsAux

/-- Under the broader law the shape norm has derivative `f` at every point of the contact arc of a supporting
form `f` (differentiability away from the origin, and a supporting form at a point of differentiability is the
derivative). -/
theorem hasFDerivAt_of_mem_contactArc (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) {u : Plane}
    (hu : u ∈ contactArc μ f) : HasFDerivAt (⇑μ.1) f u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa [contactArc] using hu.1
  have hd := Main.differentiableAt_of_broaderLaw P hP μ hμ u hu0
  have hsup := Convex.isSupportAt_of_mem_contactArc (μ := μ.1) (ρ := f) (show Convex.IsSupporting μ.1 f from hf) hu
  have heq := hsup.eq_fderiv μ.2 hd
  rw [heq]
  exact hd.hasFDerivAt

/-- The contact arc of a supporting form is compact. -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) :=
  Convex.isCompact_contactArc (μ := μ.1) f

/-- A nonzero lattice site is a nonzero point of the plane. -/
theorem toPlane_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h0
  apply hz
  have h1 : (toPlane z) 0 = 0 := by rw [h0]; rfl
  have h2 : (toPlane z) 1 = 0 := by rw [h0]; rfl
  simp only [toPlane] at h1 h2
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- A nonzero lattice site has a unit direction. -/
theorem norm_unitDir_of_ne {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h : toPlane z ≠ 0 := toPlane_ne_zero hz
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The second coordinate of a site is the norm times the second coordinate of the unit direction. -/
theorem snd_eq_norm_mul_unitDir (z : ℤ × ℤ) (hz : z ≠ 0) :
    (z.2 : ℝ) = ‖toPlane z‖ * unitDir z 1 := by
  have h : toPlane z ≠ 0 := toPlane_ne_zero hz
  have hn := norm_ne_zero_iff.2 h
  simp only [unitDir, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp [toPlane]

/-- An escaping path all of whose accumulation directions lie in a compact set `K` of the open upper half-plane
has second coordinates tending to `+∞`. -/
theorem tendsto_snd_atTop_of_dir_subset {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {K : Set Plane}
    (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u 1) (hdir : dir g ⊆ K) :
    Tendsto (fun i => (g i).2) atTop atTop := by
  have hcont : Continuous fun u : Plane => u 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  -- a uniform lower bound for the second coordinate on `K`
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c ≤ u 1 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
      exact ⟨u₀ 1, hpos u₀ hu₀, fun u hu => hmin hu⟩
  -- eventually the unit direction has second coordinate above `c / 2`
  have hev : ∀ᶠ k in atTop, c / 2 < unitDir (g k) 1 := by
    by_contra hne
    have hfreq : ∃ᶠ k in atTop, ¬ c / 2 < unitDir (g k) 1 := Filter.not_eventually.1 hne
    have hNe : (atTop ⊓ 𝓟 {k | ¬ c / 2 < unitDir (g k) 1}).NeBot := frequently_iff_neBot.1 hfreq
    have hsph : Tendsto (fun k => unitDir (g k)) (atTop ⊓ 𝓟 {k | ¬ c / 2 < unitDir (g k) 1})
        (𝓟 (Metric.sphere (0 : Plane) 1)) := by
      rw [tendsto_principal]
      have : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
        filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
        rw [mem_sphere_zero_iff_norm]
        exact norm_unitDir_of_ne hk
      exact this.filter_mono inf_le_left
    obtain ⟨u, hu, hcl⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt hsph
    have hud : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu, hcl.mono inf_le_left⟩
    have huK : c ≤ u 1 := hcK u (hdir hud)
    have hUu : {v : Plane | c / 2 < v 1} ∈ 𝓝 u :=
      (isOpen_lt continuous_const hcont).mem_nhds (by show c / 2 < u 1; linarith)
    have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k | ¬ c / 2 < unitDir (g k) 1}, ¬ c / 2 < unitDir (g k) 1 :=
      mem_inf_of_right (mem_principal_self _)
    obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.1 hcl _ hUu).and_eventually h2).exists
    exact hk2 hk1
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg
  have hlow : ∀ᶠ k in atTop, c / 2 * ‖toPlane (g k)‖ ≤ ((g k).2 : ℝ) := by
    filter_upwards [hev, hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk hk0
    rw [snd_eq_norm_mul_unitDir _ hk0, mul_comm (c / 2)]
    exact mul_le_mul_of_nonneg_left hk.le (norm_nonneg _)
  have hreal : Tendsto (fun k => ((g k).2 : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ hlow (hnorm.const_mul_atTop (by positivity))
  exact tendsto_intCast_atTop_iff.1 hreal

/-- A grid step raises the row by at most one. -/
theorem snd_le_succ {a b : ℤ × ℤ} (h : grid.Adj a b) : b.2 ≤ a.2 + 1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, Prod.mk_add_mk] at h
  omega

/-- A nearest-neighbour path starting on or below a row whose second coordinates tend to `+∞` visits that row. -/
theorem exists_row_eq {g : ℕ → ℤ × ℤ} (hadj : ∀ k, grid.Adj (g k) (g (k + 1))) {n : ℤ}
    (h0 : (g 0).2 ≤ n) (hup : Tendsto (fun i => (g i).2) atTop atTop) : ∃ i, (g i).2 = n := by
  have key : ∀ j : ℕ, n ≤ (g j).2 → ∃ i, (g i).2 = n := by
    intro j
    induction j with
    | zero => exact fun h => ⟨0, le_antisymm h0 h⟩
    | succ j ih =>
      intro h
      by_cases hj : n ≤ (g j).2
      · exact ih hj
      · have := snd_le_succ (hadj j)
        exact ⟨j + 1, by omega⟩
  obtain ⟨j, hj⟩ := (hup.eventually_ge_atTop n).exists
  exact key j hj

end AhlbergHoffman.Ordinary.StrictDifferencePersistsAux
