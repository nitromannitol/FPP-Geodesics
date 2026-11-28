/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.AllRoots
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Endpoints

/-! # Busemann fields of the covariant all-root selections -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Translation of an environment translates the coordinates of a ray's
Busemann field. This is an identity of the defining limits. -/
theorem isBusemann_translate {ω : Config} {z : Vertex} {g : Ray} {C : Cocycle}
    (hC : IsBusemann (latticeShift z ω) g C) :
    IsBusemann ω (fun k => g k + z) (fun x y => C (x - z) (y - z)) := by
  intro x y
  have h := hC (x - z) (y - z)
  simpa only [passageTime_latticeShift, sub_add_cancel] using h

/-- Coordinatewise Borel versions can be chosen simultaneously for a
countable set of measurable rays. -/
theorem exists_measurable_selected_busemann (P : Measure Config)
    {σ : Config → ℕ → Ray} (hσm : ∀ n, Measurable (fun ω => σ ω n))
    (hσ : ∀ᵐ ω ∂P, ∀ n, σ ω n ∈ rays ω (σ ω n 0)) :
    ∃ C : Config → ℕ → Cocycle,
      (∀ n x y, Measurable (fun ω => C ω n x y)) ∧
      ∀ᵐ ω ∂P, ∀ n, IsBusemann ω (σ ω n) (C ω n) := by
  have hchoice (n : ℕ) : ∃ C : Config → Cocycle,
      (∀ x y, Measurable (fun ω => C ω x y)) ∧
      ∀ᵐ ω ∂P, IsBusemann ω (σ ω n) (C ω) :=
    exists_measurable_busemann P (hσm n) (hσ.mono fun _ h => h n)
  choose C hCm hC using hchoice
  exact ⟨fun ω n => C n ω, hCm, ae_all_iff.mpr hC⟩

/-- Covariance of the selected ray set entails covariance of the paired
ray and Busemann-field set, on one full event for each lattice shift. -/
theorem ae_range_selected_busemann_translate
    (P : Measure Config) (hP : IsTranslationInvariant P)
    {σ : Config → ℕ → Ray} {C : Config → ℕ → Cocycle}
    (hcov : ∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) =
      Set.range (σ ω))
    (hC : ∀ᵐ ω ∂P, ∀ n, IsBusemann ω (σ ω n) (C ω n)) :
    ∀ z, ∀ᵐ ω ∂P,
      Set.range (fun n => ((fun k => σ (latticeShift z ω) n k + z),
        (fun x y => C (latticeShift z ω) n (x - z) (y - z)))) =
      Set.range (fun n => (σ ω n, C ω n)) := by
  intro z
  filter_upwards [hC, (hP z).quasiMeasurePreserving.ae hC] with ω hc hs
  have heq (n m : ℕ)
      (h : (fun k => σ (latticeShift z ω) n k + z) = σ ω m) :
      (fun x y => C (latticeShift z ω) n (x - z) (y - z)) = C ω m := by
    have ht := isBusemann_translate (hs n)
    rw [h] at ht
    exact R418.isBusemann_unique ht (hc m)
  ext p
  constructor
  · rintro ⟨n, rfl⟩
    have hmem : (fun k => σ (latticeShift z ω) n k + z) ∈ Set.range (σ ω) := by
      rw [← hcov z ω]
      exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, Prod.ext hm (heq n m hm.symm).symm⟩
  · rintro ⟨m, rfl⟩
    have hmem : σ ω m ∈ Set.range (fun n k => σ (latticeShift z ω) n k + z) := by
      rw [hcov z ω]
      exact ⟨m, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, Prod.ext hn (heq n m hn)⟩

end AhlbergHoffman.A2.PartB.CornerFlux
