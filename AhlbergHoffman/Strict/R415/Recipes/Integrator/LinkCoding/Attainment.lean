/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.FiniteCodes
public import AhlbergHoffman.Strict.R415.Integrator.RecipeData

/-! # Attainment and first minimizing codes for the full fractional class

The finite
cost-covering family supplies a minimum. Natural-number tie-breaking then
supplies the first minimum even in the larger countable family, which can
contain infinitely many zero-cost subdivisions or repeated traversals.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem exists_firstMinimum_of_minimum {T : Type*} [Encodable T]
    (E : T → Prop) (v : T → ℝ) (q₀ : T) (he₀ : E q₀) (hmin : ∀ r, E r → v q₀ ≤ v r) :
    ∃ q : {q // E q}, Deterministic.Slots.IsFirstMinimum E v (some q.val) := by
  have hn : ∃ n : ℕ, ∃ q : T, E q ∧ v q = v q₀ ∧ Encodable.encode q = n :=
    ⟨Encodable.encode q₀, q₀, he₀, rfl, rfl⟩
  obtain ⟨q, he, hv, hcode⟩ := Nat.find_spec hn
  refine ⟨⟨q, he⟩, ⟨fun h => (Option.some_ne_none q h).elim,
    fun h => (h ⟨q, he⟩).elim⟩, ?_⟩
  intro i hi
  have hqi := Option.some.inj hi
  subst i
  refine ⟨he, fun r hr => hv.trans_le (hmin r hr), ?_⟩
  intro r hr hvr
  rw [hcode]
  exact Nat.find_min' hn ⟨r, hr, hvr.trans hv, rfl⟩

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

open AhlbergHoffman.Strict.R415.Integrator

theorem exists_bounded_firstMinimum [Encodable Code]
    (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ q : {q // boundedEligible I w j row ω q},
      Deterministic.Slots.IsFirstMinimum (boundedEligible I w j row ω)
        (fun r => value hPF hp hMoment hμ I w j row r ω) (some q.val) ∧
      Links.cost hPF hp hMoment hμ I w j row ω
        (realizeCode hPF hp hMoment hμ I w j row ω ⟨q.val, q.property.1⟩) =
        (Links.infimum hPF hp hMoment hμ I w j row ω).toReal :=
  Links.exists_firstMinimum_of_finite_codes hPF hp hMoment hμ I w j row ω
    (boundedEligible I w j row ω) (fun r => value hPF hp hMoment hμ I w j row r ω)
    (fun q => realizeCode hPF hp hMoment hμ I w j row ω ⟨q.val, q.property.1⟩)
    (fun q => value_eq_cost_realizeCode hPF hp hMoment hμ I w j row ω ⟨q.val, q.property.1⟩)
    (cover_boundedEligible hPF hp hMoment hμ I w j row ω)
    (finite_boundedEligible I w j row ω) hne

/-- A first minimum of the original countable physical coding exists
whenever the actual fractional crossing class is nonempty. -/
theorem exists_firstMinimum_cost [Encodable Code]
    (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ q : {q // eligible I w j row ω q},
      Deterministic.Slots.IsFirstMinimum (eligible I w j row ω)
        (fun r => value hPF hp hMoment hμ I w j row r ω) (some q.val) ∧
      Links.cost hPF hp hMoment hμ I w j row ω (realizeCode hPF hp hMoment hμ I w j row ω q) =
        (Links.infimum hPF hp hMoment hμ I w j row ω).toReal := by
  obtain ⟨q, hq, _⟩ := exists_bounded_firstMinimum hPF hp hMoment hμ I w j row ω hne
  have hmin : ∀ r, eligible I w j row ω r →
      value hPF hp hMoment hμ I w j row q.val ω ≤ value hPF hp hMoment hμ I w j row r ω := by
    intro r hr
    obtain ⟨s, hs⟩ := cover_boundedEligible hPF hp hMoment hμ I w j row ω
      (realizeCode hPF hp hMoment hμ I w j row ω ⟨r, hr⟩)
    exact ((hq.2 q.val rfl).2.1 s.val s.property).trans (hs.trans_eq
      (value_eq_cost_realizeCode hPF hp hMoment hμ I w j row ω ⟨r, hr⟩).symm)
  obtain ⟨r, hr⟩ := exists_firstMinimum_of_minimum (eligible I w j row ω)
    (fun s => value hPF hp hMoment hμ I w j row s ω) q.val q.property.1 hmin
  refine ⟨r, hr, ?_⟩
  have hv := Links.toReal_infimum_eq_codeMinimum hPF hp hMoment hμ I w j row ω
    (eligible I w j row ω) (fun s => value hPF hp hMoment hμ I w j row s ω)
    (realizeCode hPF hp hMoment hμ I w j row ω)
    (value_eq_cost_realizeCode hPF hp hMoment hμ I w j row ω)
    (cover hPF hp hMoment hμ I w j row ω) r.val r.property hr
  exact (value_eq_cost_realizeCode hPF hp hMoment hμ I w j row ω r).symm.trans hv.symm

/-- The full fractional physical infimum is attained whenever its class
is nonempty. The selected crossing is minimal against every competitor. -/
theorem exists_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ c : Links.Crossing I w j row ω,
      Links.cost hPF hp hMoment hμ I w j row ω c = (Links.infimum hPF hp hMoment hμ I w j row ω).toReal ∧
      ∀ d : Links.Crossing I w j row ω,
        Links.cost hPF hp hMoment hμ I w j row ω c ≤ Links.cost hPF hp hMoment hμ I w j row ω d := by
  obtain ⟨q, hq, hc⟩ := exists_firstMinimum_cost hPF hp hMoment hμ I w j row ω hne
  refine ⟨realizeCode hPF hp hMoment hμ I w j row ω q, hc, fun d => ?_⟩
  obtain ⟨r, hr⟩ := cover hPF hp hMoment hμ I w j row ω d
  rw [← value_eq_cost_realizeCode]
  exact ((hq.2 q.val rfl).2.1 r.val r.property).trans hr

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
