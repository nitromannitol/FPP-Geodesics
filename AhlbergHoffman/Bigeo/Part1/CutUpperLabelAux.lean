/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.CouplingLawAux
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.R418.Allrays.Main
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Label of an upper ray in the cut environment

An upper `U`-ray that is a ray of `V_{n_k}` keeps its label there: it is directed in the contact
arc of its label, and `V_{n_k}` has the law of `P`, so the slope identification applies.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

theorem ae_cutV_label (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (nk : ℕ → ℕ)
    (hray : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g →
      ∀ᶠ k in atTop, IsRay (cutV J (nk k) p.1 p.2) g) :
    ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g →
      ∀ᶠ k in atTop, ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo p.1 g ρ →
        BusemannLinearTo (cutV J (nk k) p.1 p.2) g ρ := by
  have hsmooth := R418.Deductions.smooth hP hμ
  let Good (ω : Config) : Prop :=
    (∀ e : Edge, 0 < ω e) ∧
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0) ∧
    ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∃ σ : Plane →L[ℝ] ℝ,
      IsSupporting μ σ ∧ BusemannLinearTo ω g σ ∧ dir g ⊆ contactArc μ σ
  have hgood : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [ae_pos_and_existsUnique_geodesic P hP, hμ,
      R418.Allrays.allrays hP hμ hsmooth] with ω hpos hsh hall
    exact ⟨hpos.1, hsh, fun x => (hall x).1⟩
  have hU : ∀ᵐ p ∂(P.prod (auxLaw P)), Good p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hgood
  have hV : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ n : ℕ, Good (cutV J n p.1 p.2) := by
    apply ae_all_iff.2
    intro n
    have hlaw : (P.prod (auxLaw P)).map (fun p : Config × AuxConfig => cutV J n p.1 p.2) = P := by
      have hh := congrArg (fun m : Measure (Config × Config) => m.map Prod.fst)
        (by
          obtain ⟨F', hF', hiid', -⟩ := hP
          have hPeq : P = Measure.infinitePi fun _ : Edge => F' :=
            eq_infinitePi_of_iIndepFun hiid'.1 hiid'.2
          subst hPeq
          exact map_cut_coupling_infinitePi F' J n :
          (P.prod (auxLaw P)).map (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) =
            P.prod P)
      rw [Measure.map_map measurable_fst ((measurable_cutV J n).prodMk (measurable_cutW J n)),
        Measure.map_fst_prod, measure_univ, one_smul] at hh
      exact hh
    apply ae_of_ae_map (measurable_cutV J n).aemeasurable
    rwa [hlaw]
  filter_upwards [hU, hV, hray] with p hu hv hr
  intro x g hg hup
  filter_upwards [hr x g hg hup] with k hk
  intro τ hτ
  obtain ⟨hinj, hgr, ρ, hρ, hlin⟩ := hup
  have hτeq : τ = ρ := R418.Deductions.eq_of_busemannLinearTo hsmooth hu.1 hu.2.1 hgr hτ hlin
  have hdir : R418.IsDirectedIn (contactArc μ ρ) g := by
    apply R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hu.1 hgr)
    exact (R418.rayb_supporting_direction p.1 μ hu.2.1 hgr hinj hlin).2
  obtain ⟨σ, hσs, hσ, -⟩ := (hv (nk k)).2.2 (g 0) g ⟨by simp, hk⟩
  have hσeq : σ = ρ := R418.Sector.eq_of_isDirectedIn hsmooth (hv (nk k)).1 (hv (nk k)).2.1
    (J.isSupporting_of_mem_arc hρ) hk hdir hσ
  simpa only [hτeq, hσeq] using hσ

end AhlbergHoffman.Bigeo.Part1
