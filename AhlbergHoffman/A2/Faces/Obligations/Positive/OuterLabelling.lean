/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Faces.Obligations.Positive.OuterLabellingAux

/-!
# Cutting the order of the three ends at a half-line
Part II, Section 5.3 (prop:positive-area.b#cut-order, #side-test-half-line: cut the order at a half-line opposite the arc and take the first two ends as a, b); Part II, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Cutting the order of the three ends at a half-line** (Part II, Section 5.3). Let three geodesic rays
with pairwise distinct ends have all their limit directions in a compact set `S` of unit vectors contained in an open
half plane `{⟨u, w⟩ > 0}`. Then there are a straight lattice half-line `h` at positive angular distance from `S`,
meeting each ray finitely often, and a labelling `σ` of the three rays such that `g σ0, g σ1, g σ2` and
`g σ0, g σ1, h` are in counterclockwise order. -/
theorem exists_halfLine_and_perm (ω : Config) (hω : IsMetricConfig ω) (g : Fin 3 → ℕ → ℤ × ℤ)
    (hg : ∀ i, g i ∈ rays ω (g i 0)) (hne : ∀ i j, i ≠ j → ¬ Coalesce (g i) (g j))
    (S : Set Plane) (hS : IsCompact S) (w : Plane) (hw : ∀ u ∈ S, 0 < inner ℝ u w)
    (hdir : ∀ i, dir (g i) ⊆ S) :
    ∃ (σ : Equiv.Perm (Fin 3)) (h : ℕ → ℤ × ℤ) (ε₀ : ℝ), 0 < ε₀ ∧
      Planar.IsRay Planar.squareLattice h ∧ (∀ i, (range (g i) ∩ range h).Finite) ∧
      (∀ᶠ k in atTop, ε₀ ≤ Metric.infDist (unitDir (h k)) S) ∧
      EndsCCW (g (σ 0)) (g (σ 1)) (g (σ 2)) ∧ EndsCCW (g (σ 0)) (g (σ 1)) h := by
  classical
  have hp : ∀ i, Planar.IsRay Planar.squareLattice (g i) :=
    fun i => Glue.isRay_planar hω.1 (hg i).2
  obtain ⟨s, hs, hsw⟩ := outerLabelling_exists_axis w
  have hSne : S.Nonempty := by
    obtain ⟨⟨u, hu⟩, -, -⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω (hg 0)
    exact ⟨u, hdir 0 hu⟩
  have heS : unitDir (s, (0 : ℤ)) ∉ S := fun hmem => by
    have := hw _ hmem
    linarith
  have hε : 0 < Metric.infDist (unitDir (s, (0 : ℤ))) S :=
    (hS.isClosed.notMem_iff_infDist_pos hSne).mp heS
  have hh : Planar.IsRay Planar.squareLattice (fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) :=
    outerLabelling_axisRay s hs
  have hhe : ∀ k : ℕ, 1 ≤ k →
      unitDir ((fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) k) = unitDir (s, (0 : ℤ)) :=
    fun k hk => outerLabelling_unitDir_axis s hk
  have hfin : ∀ i, (range (g i) ∩ range (fun k : ℕ => (s * (k : ℤ), (0 : ℤ)))).Finite :=
    fun i => outerLabelling_finite_inter (hp i).injective (hdir i) hε hhe
  have hfin' : ∀ i, (range (fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) ∩ range (g i)).Finite :=
    fun i => by rw [inter_comm]; exact hfin i
  have hnc : ∀ i, ¬ Coalesce (fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) (g i) :=
    fun i => outerLabelling_not_coalesce hh.injective (hfin' i)
  have hgfin : ∀ i j, i ≠ j → (range (g i) ∩ range (g j)).Finite :=
    fun i j hij => PartA.finite_range_inter_of_not_coalesce hω (hg i) (hg j) (hne i j hij)
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h12 := hne 1 2 (by decide)
  have hcyc := PartA.endsCCW_or_endsCCW_of_finite_intersections (hp 0) (hp 1) (hp 2)
    (hgfin 0 1 (by decide)) (hgfin 1 2 (by decide)) (hgfin 0 2 (by decide))
  generalize (fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) = h at hh hhe hfin hfin' hnc
  have hsymm : ∀ {a b : ℕ → ℤ × ℤ}, ¬ Coalesce a b → ¬ Coalesce b a :=
    fun hab ⟨i, j, hij⟩ => hab ⟨j, i, fun k => (hij k).symm⟩
  have hcase : ∃ σ : Equiv.Perm (Fin 3),
      EndsCCW (g (σ 0)) (g (σ 1)) (g (σ 2)) ∧ EndsCCW (g (σ 0)) (g (σ 1)) h := by
    rcases hcyc with hc | hc
    · rcases outerLabelling_insert_cases (hp 0) (hp 1) (hp 2) hh h01 h02 h12
        (hgfin 0 1 (by decide)) (hgfin 0 2 (by decide)) (hgfin 1 2 (by decide))
        (hfin' 0) (hfin' 1) (hfin' 2) (hnc 0) (hnc 1) (hnc 2) hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Equiv.refl _, h1, h2⟩
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h1
        · simpa [Equiv.swap_apply_def] using h2
    · rcases outerLabelling_insert_cases (hp 0) (hp 2) (hp 1) hh h02 h01 (hsymm h12)
        (hgfin 0 2 (by decide)) (hgfin 0 1 (by decide))
        (by rw [inter_comm]; exact hgfin 1 2 (by decide))
        (hfin' 0) (hfin' 2) (hfin' 1) (hnc 0) (hnc 2) (hnc 1) hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h1
        · simpa [Equiv.swap_apply_def] using h2
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h1
        · simpa [Equiv.swap_apply_def] using h2
  obtain ⟨σ, hσ1, hσ2⟩ := hcase
  refine ⟨σ, h, Metric.infDist (unitDir (s, (0 : ℤ))) S, hε, hh, hfin, ?_, hσ1, hσ2⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [hhe k hk]

end AhlbergHoffman.A2.Faces
