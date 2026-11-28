/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B10Wrap
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Reflect
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# The reflected class
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.B10

open GapSetAux

/-- The image of a class of rays under the reflection of the grid. -/
def reflV (V : Config → Set (ℕ → ℤ × ℤ)) (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | (fun k => gridRefl (g k)) ∈ V (AhlbergHoffman.A2.PartA.configMap gridRefl ω)}

theorem gridRefl_symm_apply (x : ℤ × ℤ) : gridRefl.symm x = gridRefl x := by
  simp [gridRefl]

theorem gridRefl_zero : gridRefl (0 : ℤ × ℤ) = 0 := by simp [gridRefl]

theorem gridRefl_add (x y : ℤ × ℤ) : gridRefl (x + y) = gridRefl x + gridRefl y := by
  simp [gridRefl]; abel

theorem refl_refl (g : ℕ → ℤ × ℤ) : (fun k => gridRefl (gridRefl (g k))) = g := by
  funext k; exact gridRefl_gridRefl _

theorem measurable_refl_path : Measurable (fun g : ℕ → ℤ × ℤ => fun k => gridRefl (g k)) :=
  measurable_pi_iff.2 fun k => (measurable_of_countable gridRefl).comp (measurable_pi_apply k)

theorem hmp_refl (P : Measure Config) (hP : AssumptionA2 P) :
    MeasurePreserving (AhlbergHoffman.A2.PartA.configMap gridRefl) P P := by
  convert hP.symmetric.2 using 1
  funext ω
  funext e
  rfl

theorem reflV_reflV (V : Config → Set (ℕ → ℤ × ℤ)) (ω : Config) (g : ℕ → ℤ × ℤ) :
    (fun k => gridRefl (g k)) ∈ reflV V (AhlbergHoffman.A2.PartA.configMap gridRefl ω) ↔
      g ∈ V ω := by
  unfold reflV
  rw [Set.mem_ofPred_eq, configMap_gridRefl_involutive, refl_refl]

theorem reflV_measurable {V : Config → Set (ℕ → ℤ × ℤ)}
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ V p.1}) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ reflV V p.1} :=
  hm.preimage ((AhlbergHoffman.A2.PartA.measurable_configMap gridRefl).comp measurable_fst
    |>.prodMk (measurable_refl_path.comp measurable_snd))

theorem mem_rays_refl {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    (fun k => gridRefl (g k)) ∈ rays (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl x) := by
  have := AhlbergHoffman.A2.PartA.mem_rays_map_configMap gridRefl
    (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (u := x) (g := g)
    (by rw [configMap_gridRefl_involutive]; exact hg)
  exact this

theorem mem_rays_of_refl {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : (fun k => gridRefl (g k)) ∈ rays (AhlbergHoffman.A2.PartA.configMap gridRefl ω) x) :
    g ∈ rays ω (gridRefl x) := by
  have := AhlbergHoffman.A2.PartA.mem_rays_map_configMap gridRefl ω hg
  rwa [refl_refl] at this

theorem coalesce_refl_path {g g' : ℕ → ℤ × ℤ} (h : Coalesce g g') :
    Coalesce (fun k => gridRefl (g k)) (fun k => gridRefl (g' k)) := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, fun k => by simp [h k]⟩

theorem reflectFamily_apply (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) :
    reflectFamily G ω y =
      fun k => gridRefl (G (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl y) k) := by
  unfold reflectFamily
  rw [gridRefl_symm_apply]

theorem interior_of {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {V : Config → Set (ℕ → ℤ × ℤ)}
    {ω : Config} (hgac : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hgbc : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    (hsub : ∀ g ∈ V ω, g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0)))
    {w : ℕ → ℤ × ℤ} (hw : w ∈ V ω) (y : ℤ × ℤ) : EndsCCW (Ga ω y) w (Gb ω y) :=
  (endsCCW_congr_coalesce_all (hgac _ _) (coalesce_refl' w) (hgbc _ _)).1 (hsub w hw).2

theorem reflVHyp (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {V : Config → Set (ℕ → ℤ × ℤ)} (hV : VHyp P Ga Gb V) :
    VHyp P (reflectFamily Gb) (reflectFamily Ga) (reflV V) := by
  have hmp := hmp_refl P hP
  have key := fun {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) => configMap_ae_of_ae P hmp h
  refine ⟨reflV_measurable hV.m, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [key hV.cov] with ω hc z g
    have e := AhlbergHoffman.A2.PartA.configMap_latticeShift gridRefl gridRefl_add z ω
    have h1 := hc (gridRefl z) (fun k => gridRefl (g k))
    show (fun k => gridRefl (g k)) ∈ V (AhlbergHoffman.A2.PartA.configMap gridRefl
        (latticeShift z ω)) ↔
      (fun k => gridRefl (g k + z)) ∈ V (AhlbergHoffman.A2.PartA.configMap gridRefl ω)
    rw [e, gridRefl_symm_apply]
    simpa [gridRefl_add] using h1
  · filter_upwards [key hV.tail] with ω ht g g' hg hg' hco
    exact ht _ _ (mem_rays_refl hg) (mem_rays_refl hg') (coalesce_refl_path hco)
  · filter_upwards [key hV.sub] with ω hs g hg
    have h := hs _ hg
    have hr : g ∈ rays ω (g 0) := by
      have := mem_rays_of_refl h.1
      simpa [gridRefl_gridRefl] using this
    refine ⟨hr, ?_⟩
    rw [reflectFamily_apply, reflectFamily_apply]
    have h1 := h.2.rotate.rotate
    have h2 := (endsCCW_gridRefl_iff _ _ _).2 h1
    simpa only [gridRefl_gridRefl] using h2
  · filter_upwards [key hV.sub, key hV.conv, key hGa.1.2.2.2, key hGb.1.2.2.2] with
      ω hs hcv hgac hgbc g₁ hg₁ g₂ hg₂ g hg h1 h2
    rw [reflectFamily_apply] at h1 h2
    have hu₁ : (fun k => gridRefl (g₁ k)) ∈ V (AhlbergHoffman.A2.PartA.configMap gridRefl ω) := hg₁
    have hu₂ : (fun k => gridRefl (g₂ k)) ∈ V (AhlbergHoffman.A2.PartA.configMap gridRefl ω) := hg₂
    have c1 := (endsCCW_gridRefl_iff _ (fun k => gridRefl (g₁ k)) (fun k => gridRefl (g k))).1
      (by simpa only [gridRefl_gridRefl] using h1)
    have c2 := (endsCCW_gridRefl_iff _ (fun k => gridRefl (g k)) (fun k => gridRefl (g₂ k))).1
      (by simpa only [gridRefl_gridRefl] using h2)
    have i₂ := interior_of (hgac) (hgbc) hs hu₂ (gridRefl (g 0))
    have d1 : EndsCCW (Gb (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl (g 0)))
        (Ga (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl (g 0)))
        (fun k => gridRefl (g₂ k)) := i₂.rotate.rotate
    have d2 := B10.trans d1 c2
    have hmem := hcv _ hu₂ _ hu₁ (fun k => gridRefl (g k)) (mem_rays_refl hg)
      (inner d1 c2) (inner d2 c1)
    exact hmem
  · have hS : NullMeasurableSet {ω : Config | ∃ g ∈ V ω, g 0 = 0} P := by
      have := AhlbergHoffman.nullMeasurableSet_image_fst
        (hV.m.inter (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd)
          (measurable_const : Measurable fun _ : Config × (ℕ → ℤ × ℤ) => (0 : ℤ × ℤ)))) P
      convert this using 1
      ext ω
      simp
    have heq : {ω : Config | ∃ g ∈ reflV V ω, g 0 = 0} =
        AhlbergHoffman.A2.PartA.configMap gridRefl ⁻¹' {ω : Config | ∃ g ∈ V ω, g 0 = 0} := by
      ext ω
      constructor
      · rintro ⟨g, hg, h0⟩
        refine ⟨fun k => gridRefl (g k), hg, ?_⟩
        show gridRefl (g 0) = 0
        rw [h0, gridRefl_zero]
      · rintro ⟨g, hg, h0⟩
        refine ⟨fun k => gridRefl (g k), ?_, ?_⟩
        · show (fun k => gridRefl (gridRefl (g k))) ∈
            V (AhlbergHoffman.A2.PartA.configMap gridRefl ω)
          rw [refl_refl]; exact hg
        · show gridRefl (g 0) = 0
          rw [h0, gridRefl_zero]
    rw [heq, hmp.measure_preimage hS]
    exact hV.pos

end AhlbergHoffman.A2.PartB.B10
