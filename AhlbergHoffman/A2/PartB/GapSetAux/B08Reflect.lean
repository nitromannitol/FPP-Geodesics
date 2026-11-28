/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.Reflection
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Left
public import AhlbergHoffman.A2.Core

/-!
# Reflection reverses the order of ends (inward prefix density at the upper end of a gap)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ComplexConjugate

namespace AhlbergHoffman.A2.PartB.GapSetAux

theorem isLastVisit_gridRefl_iff (g : ℕ → ℤ × ℤ) (n k : ℕ) :
    IsLastVisit (fun j => gridRefl (g j)) n k ↔ IsLastVisit g n k := by
  simp [IsLastVisit, gridRefl]

/-- Reflection of the grid reverses the cyclic order of three ends. -/
theorem endsCCW_gridRefl_iff (g₁ g₂ g₃ : ℕ → ℤ × ℤ) :
    EndsCCW (fun j => gridRefl (g₁ j)) (fun j => gridRefl (g₂ j)) (fun j => gridRefl (g₃ j)) ↔
      EndsCCW g₁ g₃ g₂ := by
  have hpt : ∀ p : ℤ × ℤ, (⟨((gridRefl p).1 : ℝ), ((gridRefl p).2 : ℝ)⟩ : ℂ) =
      conj (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) := by
    intro p
    apply Complex.ext <;> simp [gridRefl]
  unfold EndsCCW
  simp only [isLastVisit_gridRefl_iff, hpt]
  constructor
  · intro h
    filter_upwards [h] with n hn
    obtain ⟨k₁, k₂, k₃, h₁, h₂, h₃, hc⟩ := hn
    exact ⟨k₁, k₃, k₂, h₁, h₃, h₂, argCCW_conj_flip_iff.mp hc⟩
  · intro h
    filter_upwards [h] with n hn
    obtain ⟨k₁, k₃, k₂, h₁, h₃, h₂, hc⟩ := hn
    exact ⟨k₁, k₂, k₃, h₁, h₂, h₃, argCCW_conj_flip_iff.mpr hc⟩

theorem configMap_gridRefl_involutive (ω : Config) :
    AhlbergHoffman.A2.PartA.configMap gridRefl (AhlbergHoffman.A2.PartA.configMap gridRefl ω) = ω := by
  funext e
  change ω (gridRefl.mapEdgeSet (gridRefl.mapEdgeSet e)) = ω e
  congr 1
  apply Subtype.ext
  change Sym2.map gridRefl (Sym2.map gridRefl e.1) = e.1
  rw [Sym2.map_map]
  have : (gridRefl : ℤ × ℤ → ℤ × ℤ) ∘ gridRefl = id := by
    funext x; simp [gridRefl]
  rw [show ((gridRefl : grid ≃g grid) : ℤ × ℤ → ℤ × ℤ) ∘ (gridRefl : grid ≃g grid) = id from this]
  exact congrFun Sym2.map_id e.1

theorem gridRefl_gridRefl (x : ℤ × ℤ) : gridRefl (gridRefl x) = x := by
  simp [gridRefl]

theorem reflectFamily_configMap (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) :
    reflectFamily G (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl x) =
      fun k => gridRefl (G ω x k) := by
  funext k
  unfold reflectFamily
  rw [configMap_gridRefl_involutive]
  have : gridRefl.symm (gridRefl x) = x := by simp
  rw [this]

theorem configMap_ae_of_ae (P : Measure Config) (hmp : MeasurePreserving
    (AhlbergHoffman.A2.PartA.configMap gridRefl) P P) {p : Config → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂P, p (AhlbergHoffman.A2.PartA.configMap gridRefl ω) :=
  hmp.quasiMeasurePreserving.ae h

/-- Inward prefix density at `G_b`, by reflecting the configuration and applying the lower-end case. -/
theorem ae_gap_approach_right (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hB05 : IdealCutStmt P) (hA21 : CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    (hRc : ∀ (ω : Config) (x : ℤ × ℤ), IsCompact (rays ω x))
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ), ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧
        AgreeUpTo g (Gb ω x) m := by
  have haD : a ∈ slopeSet P := hab.1
  have hbD : b ∈ slopeSet P := hab.2.1
  have hab' : IsGap (slopeSet P) (reflectSlope b) (reflectSlope a) := by
    refine ⟨mem_slopeSet_reflect P hP hbD, mem_slopeSet_reflect P hP haD, ?_, ?_⟩
    · intro h
      have := congrArg reflectSlope h
      rw [reflectSlope_reflectSlope, reflectSlope_reflectSlope] at this
      exact hab.2.2.1 this.symm
    · intro r hr hs
      have hr0 : reflectSlope r ∈ slopeSet P := mem_slopeSet_reflect P hP hr
      have hs' : SlopeCCW (reflectSlope b) (reflectSlope (reflectSlope r)) (reflectSlope a) := by
        rwa [reflectSlope_reflectSlope]
      have := slopeCCW_reflect_flip_iff.mp hs'
      exact hab.2.2.2 _ hr0 this.rotate
  have hGa' := isCanonicalFamily_reflect P hP hGb
  have hGb' := isCanonicalFamily_reflect P hP hGa
  have hleft := ae_gap_approach_left P hP hB05 hA21 hrot μ hsupp hRc hab' hGa' hGb'
  have hmp : MeasurePreserving (AhlbergHoffman.A2.PartA.configMap gridRefl) P P := by
    convert hP.symmetric.2 using 1
    funext ω
    funext e
    rfl
  filter_upwards [configMap_ae_of_ae P hmp hleft] with ω hω hex x m
  obtain ⟨x0, g0, hg0r, hg0⟩ := hex
  set ω' := AhlbergHoffman.A2.PartA.configMap gridRefl ω with hω'
  have hback : AhlbergHoffman.A2.PartA.configMap gridRefl ω' = ω := configMap_gridRefl_involutive ω
  have hpremise : ∃ x' : ℤ × ℤ, ∃ g ∈ rays ω' x',
      EndsCCW (reflectFamily Gb ω' x') g (reflectFamily Ga ω' x') := by
    refine ⟨gridRefl x0, fun k => gridRefl (g0 k), ?_, ?_⟩
    · have := AhlbergHoffman.A2.PartA.mem_rays_map_configMap gridRefl ω' (u := x0)
        (g := g0) (by rw [hback]; exact hg0r)
      exact this
    · rw [hω', reflectFamily_configMap, reflectFamily_configMap]
      exact (endsCCW_gridRefl_iff (Gb ω x0) g0 (Ga ω x0)).2 hg0.rotate.rotate
  obtain ⟨g', hg'r, hg'c, hag⟩ := hω hpremise (gridRefl x) m
  rw [hω', reflectFamily_configMap, reflectFamily_configMap] at hg'c
  rw [hω', reflectFamily_configMap] at hag
  have hg'eq : g' = fun k => gridRefl (gridRefl (g' k)) := by
    funext k; exact (gridRefl_gridRefl _).symm
  refine ⟨fun k => gridRefl (g' k), ?_, ?_, ?_⟩
  · have := AhlbergHoffman.A2.PartA.mem_rays_map_configMap gridRefl ω (u := gridRefl x)
      (g := g') hg'r
    rwa [gridRefl_gridRefl] at this
  · have h1 : EndsCCW (fun k => gridRefl (Gb ω x k)) (fun k => gridRefl (gridRefl (g' k)))
        (fun k => gridRefl (Ga ω x k)) := by rw [← hg'eq]; exact hg'c
    exact ((endsCCW_gridRefl_iff (Gb ω x) (fun k => gridRefl (g' k)) (Ga ω x)).1 h1).rotate
  · intro i hi
    have := hag i hi
    simp only at this
    show gridRefl (g' i) = Gb ω x i
    rw [this, gridRefl_gridRefl]

end AhlbergHoffman.A2.PartB.GapSetAux
