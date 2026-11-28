/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Assembly.Means
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.LevelAe
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked
public import AhlbergHoffman.A2.PartB.CornerFlux.Phase
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Final2
public import AhlbergHoffman.A2.PartB.CornerFlux.Velocity

/-!
# The direction set of a gap is a single direction: assembly from its premises

The conclusion of `exists_gap_dir_singleton`, from the merged corner-flux groups, with the
conclusions on the common direction set of interior rays, inward prefix density, cofinality and endpoint
limits of Busemann values (and the facts on tight paths, coalescing families and the circular variation
estimate, in the form of the `GapFacts` fields) and the lattice orbit separation as premises. This module
does not import the modules that prove these premises.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

theorem exists_gap_dir_singleton_of_premises
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    -- common direction set of interior rays
    (hB07 : ∃ K : Set Plane, IsCompact K ∧ IsConnected K ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = K)
    -- inward prefix density
    (hB08 : ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ),
        (∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Ga ω x) m) ∧
        ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Gb ω x) m)
    -- cofinality
    (hB09 : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ),
      (∀ n, gs n ∈ rays ω x ∧ EndsCCW (Ga ω x) (gs n) (Gb ω x)) →
      ∀ g' : ℕ → ℤ × ℤ, g' ∈ rays ω (g' 0) → EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
        (Tendsto gs atTop (𝓝 (Ga ω x)) → ∀ᶠ n in atTop, EndsCCW (Ga ω x) (gs n) g') ∧
        (Tendsto gs atTop (𝓝 (Gb ω x)) → ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω x)))
    -- endpoint limits of Busemann values
    (hB13 : ∀ᵐ ω ∂P, ∀ (x₀ : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ) (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
      (Ba Bb : ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ n, gs n ∈ rays ω x₀ ∧ EndsCCW (Ga ω x₀) (gs n) (Gb ω x₀)) →
      (∀ n, IsBusemann ω (gs n) (Bs n)) → IsBusemann ω (Ga ω x₀) Ba →
        IsBusemann ω (Gb ω x₀) Bb →
      (Tendsto gs atTop (𝓝 (Ga ω x₀)) → ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Ba x y))) ∧
      (Tendsto gs atTop (𝓝 (Gb ω x₀)) → ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Bb x y))))
    -- a path of tight successors is a ray
    (hA05 : ∀ {ω : Config} {B : Cocycle}, IsCocycle B → IsDominated ω B → ∀ {g : Ray},
      (∀ k, IsTightSuccessor ω B (g k) (g (k + 1))) →
        g ∈ rays ω (g 0) ∧ ∀ i j, i ≤ j →
          B (g i) (g j) = (passageTime ω (g i) (g j) : ℝ))
    -- coalescing families of rays
    (hA06 : ∀ {ω : Config}, IsMetricConfig ω →
      ∀ {H : Vertex → Ray}, (∀ x, H x ∈ rays ω x) →
      (∀ x y, Coalesce (H x) (H y)) → ∀ {B : Cocycle},
      IsBusemann ω (H 0) B →
        (∀ x, IsBusemann ω (H x) B) ∧
        (∀ x k j, H (H x k) j = H x (k + j)) ∧
        ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    -- circular variation estimate
    (hA25 : ∀ ω, IsMetricConfig ω → FiniteCyclicVariation ω)
    -- the lattice separation of the orbits
    (hSep : ∀ (L : Config → ℝ) (B : Config → ℝ → Cocycle), OrbitSeparation L B) :
    ∃ u : Plane, ‖u‖ = 1 ∧ b u - a u = 0 ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = {u} := by
  classical
  obtain ⟨K, -, hKconn, hKae⟩ := hB07
  by_cases hne : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}
  · have hfacts : GapFacts P Ga Gb :=
      { metric := ae_isMetricConfig P hP
        inward := hB08
        cofinal := hB09
        endpoint := hB13
        variation := hA25
        tight_path := hA05
        canonical := hA06 }
    obtain ⟨L, B, τ, σ, Ba, Bb, hfam, hpath, -, -⟩ :=
      exists_goodVariationPath P hP hGa hGb hfacts hne
    have htight := ae_exists_interiorTightRay_at_param P hP hGa.1 hGb.1 hfacts.inward
      hfacts.cofinal hpath
    have hshift := measurePreserving_markedShift P hP hfam hpath
    have hmeans := integral_boundary_sub P hP hGa hGb hfam hpath
    have hcur := exists_finite_invariantCurrent P hP hfam hpath hshift hmeans
    have hphase := ae_levelMeasure_phase_of_path P hfam hpath htight
    have hcommon : ∀ᵐ ω ∂P, ∀ x g, Interior Ga Gb ω x g → dir g = K := by
      filter_upwards [hKae] with ω h x g hg using h x g hg.1 hg.2
    obtain ⟨u, hu, hKu, hker⟩ := current_forces_singleton_translated hP (hSep L B)
      hab.2.2.1.symm hKconn (ae_isMetricConfig P hP) hcommon hfam hpath hcur hphase
    refine ⟨u, hu, by simpa using hker, ?_⟩
    filter_upwards [hKae] with ω h x g hg he
    rw [h x g hg he, hKu]
  · obtain ⟨u, hu, hk⟩ := exists_unit_kernel (b - a)
    refine ⟨u, hu, by simpa using hk, ?_⟩
    have h0 : P {ω | ∃ x g, Interior Ga Gb ω x g} = 0 := le_antisymm (not_lt.1 hne) bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω x g hg he
    exact absurd ⟨x, g, hg, he⟩ hω

end AhlbergHoffman.A2.PartB.CornerFlux
