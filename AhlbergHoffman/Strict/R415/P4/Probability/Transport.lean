/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Collection
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-! # Deterministic lattice permutations preserve the whole iid law -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem iid_reindex_identDistrib {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (Q : Measure Ω) (Y : ι → Ω → β) (hY : ∀ z, Measurable (Y z))
    (hind : iIndepFun Y Q) (hsame : ∀ z w, IdentDistrib (Y z) (Y w) Q Q) (ψ : ι ≃ ι) :
    IdentDistrib (fun ω z => Y (ψ z) ω) (fun ω z => Y z ω) Q Q := by
  refine ⟨(measurable_pi_iff.2 (fun z => hY (ψ z))).aemeasurable,
    (measurable_pi_iff.2 hY).aemeasurable, ?_⟩
  rw [(hind.precomp ψ.injective).map_fun_eq_infinitePi_map (fun z => hY (ψ z)),
    hind.map_fun_eq_infinitePi_map hY]
  congr 1
  funext z
  exact (hsame (ψ z) z).map_eq

theorem collection_reindex_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] (Q : Measure Ω)
    (Y : Λ → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z)) (hind : iIndepFun Y Q)
    (hsame : ∀ z w, IdentDistrib (Y z) (Y w) Q Q) (ψ : Λ ≃ Λ)
    (K : Set Plane) (r₀ L : ℝ) (x : Plane) :
    IdentDistrib (collectionMaximum Λ (fun z => Y (ψ z)) K r₀ L x)
      (collectionMaximum Λ Y K r₀ L x) Q Q := by
  let G : (Λ → ℝ≥0) → ℝ≥0 := collectionMaximum Λ (fun z (f : Λ → ℝ≥0) => f z) K r₀ L x
  have hG : Measurable G := measurable_collectionMaximum Λ (fun z (f : Λ → ℝ≥0) => f z)
    (fun z => measurable_pi_apply z) K r₀ L x
  exact (iid_reindex_identDistrib Q Y hY hind hsame ψ).comp hG

theorem collection_reindex_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] (Q : Measure Ω)
    (Y : Λ → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z)) (hind : iIndepFun Y Q)
    (hsame : ∀ z w, IdentDistrib (Y z) (Y w) Q Q) (ψ : Λ ≃ Λ)
    (K : Set Plane) (r₀ L : ℝ) (x : Plane) :
    (∫⁻ ω, (collectionMaximum Λ (fun z => Y (ψ z)) K r₀ L x ω : ℝ≥0∞) ∂Q) =
      ∫⁻ ω, (collectionMaximum Λ Y K r₀ L x ω : ℝ≥0∞) ∂Q :=
  ((collection_reindex_identDistrib Λ Q Y hY hind hsame ψ K r₀ L x).comp
    measurable_coe_nnreal_ennreal).lintegral_eq

end AhlbergHoffman.Strict.R415.P4
