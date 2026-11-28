/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13
public import AhlbergHoffman.A2.PartD.Route.Psi.S12S17.GmaxShift

/-!
# Covariance of `F_ω`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace AhlbergHoffman.A2.PartD

private theorem s15_pathPrefix_add (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) (k : ℕ) :
    pathPrefix (fun i => g i + z) k = (pathPrefix g k).map (· + z) := by
  simp [pathPrefix, List.map_map, Function.comp_def]

private theorem s15_ne_iff {E E' : ℕ → ℤ × ℤ} {z : ℤ × ℤ} (hE : (fun k => E k + z) = E')
    (Q : List (ℤ × ℤ)) :
    Q ≠ pathPrefix E Q.length ↔ Q.map (· + z) ≠ pathPrefix E' (Q.map (· + z)).length := by
  rw [List.length_map, ← hE, s15_pathPrefix_add]
  exact not_congr (List.map_inj_right (fun a b h => add_right_cancel h)).symm

private theorem s15_mem_rays_zero {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v) :
    g ∈ rays ω (g 0) := by
  have := hg
  rw [← hg.1] at this
  exact this

theorem ae_fOmegaVersion_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a)) (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκcov : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z)) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
      fOmegaVersion κ gmax Ga Gb Gm (latticeShift z ω) h = fOmegaVersion κ gmax Ga Gb Gm ω (fun k => h k + z) := by
  have hGm' := hGm
  obtain ⟨⟨-, -, hcovm, -⟩, -⟩ := hGm'
  have hall : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
      (cyl (latticeShift z ω) v Q).Nonempty →
      Q ≠ pathPrefix (Gm (latticeShift z ω) v) Q.length →
      gmax v Q (latticeShift z ω) ∈ cyl (latticeShift z ω) v Q :=
    fun z => ((hP.1.1 z).quasiMeasurePreserving.ae hgmax).mono fun ω h v Q h2 h3 => (h v Q h2 h3).1
  filter_upwards [ae_gmax_latticeShift P hP hGm gmax hgmax, ae_endsLE_latticeShift_iff P hP hGm,
    ae_endsCCW_gap_latticeShift_iff P hP hGa hGb, hκcov, hcovm, ae_all_iff.2 hall] with ω hshift hLE
    hCCW hk hcm hz
  intro z h hh
  have hhz : (fun k => h k + z) ∈ rays ω ((fun k => h k + z) 0) :=
    s15_mem_rays_zero (PartA.theoremC_mem_rays_latticeShift_iff.1 hh)
  have hEz : ∀ w, (fun k => Gm (latticeShift z ω) w k + z) = Gm ω (w + z) := fun w => by
    rw [hcm w z]; funext k; simp
  have hb : ∀ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl (latticeShift z ω) w Q).Nonempty →
      Q ≠ pathPrefix (Gm (latticeShift z ω) w) Q.length →
      gmax w Q (latticeShift z ω) ∈ cyl (latticeShift z ω) w Q ∧
        gmax (w + z) (Q.map (· + z)) ω = fun k => gmax w Q (latticeShift z ω) k + z :=
    fun w Q h2 h3 => ⟨hz z w Q h2 h3, (hshift z w Q h2 h3).symm⟩
  unfold fOmegaVersion
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨w, Q, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨hg, hgz⟩ := hb w Q h2 h3
    refine ⟨w + z, Q.map (· + z), by simpa using h1, ?_, (s15_ne_iff (hEz w) Q).1 h3, ?_, ?_, ?_⟩
    · obtain ⟨g, hg'⟩ := h2
      exact ⟨_, (mem_cyl_latticeShift_iff z ω w Q g).1 hg'⟩
    · rw [hgz]; exact (hCCW z w _ hg.1).1 h4
    · rw [hgz]; exact (hLE z h _ hh (s15_mem_rays_zero hg.1)).1 h5
    · rw [h6, hgz]; exact phiMeanVersion_latticeShift (hk z) w _
  · rintro ⟨w', Q', h1, h2, h3, h4, h5, h6⟩
    obtain ⟨w, rfl⟩ : ∃ w, w' = w + z := ⟨w' - z, by simp⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, Q' = Q.map (· + z) :=
      ⟨Q'.map (· - z), by simp [List.map_map, Function.comp_def]⟩
    have h2' : (cyl (latticeShift z ω) w Q).Nonempty := by
      obtain ⟨g, hg'⟩ := h2
      refine ⟨fun k => g k - z, (mem_cyl_latticeShift_iff z ω w Q _).2 ?_⟩
      simpa using hg'
    have h3' := (s15_ne_iff (hEz w) Q).2 h3
    obtain ⟨hg, hgz⟩ := hb w Q h2' h3'
    rw [hgz] at h4 h5 h6
    refine ⟨w, Q, by simpa using h1, h2', h3', (hCCW z w _ hg.1).2 h4,
      (hLE z h _ hh (s15_mem_rays_zero hg.1)).2 h5, ?_⟩
    rw [h6]; exact (phiMeanVersion_latticeShift (hk z) w _).symm

end AhlbergHoffman.A2.PartD
