/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelCollectionActual
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Core
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Conditioning
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Route
import Mathlib.Tactic

/-! # The template tests of a sparse class and their corridor routes

For a template `a`, a type `t` and a sparse class `v` (spacing `S`), the test at the sparse
index `w` is evaluated in its template world `ω^w = withPhases (π_w) ω`. This file defines
the template quantities (improvement `u_w`, charge `a_w`, attachment envelope
`V_w = (U_{c₋} + U_{c₊})/β`, roads, gauges, centers and nominal levels) and the explicit
**corridor routes** of a finite square: the only geometric input of the
collection proposition. It records, for the explicit roads of the tests: exterior entry and
exit occurrences before and after the cut windows, the attachment bound, forward connectors
between consecutive ports of every directed chain with
corrected cost at most `β` times corridor terms plus switch terms, corridor terms that do not
read any observed input and have mean at most `C_c`, a linear count of corridor terms, and the
endpoint calibration error with mean at most `C_B`. The template fields are the original
weights and spatial private inputs, with only the phase arguments overridden.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

/-! ### Directed chains are closed under taking subsets -/

/-- Removing sites from a directed chain with nonnegative gap leaves a directed chain. -/
theorem isCollectionChain_subset {Λ : Submodule ℤ P4.Plane} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {T T' : Finset Λ} (hT : P4.IsCollectionChain Λ quadrant r₀ T) (hsub : T' ⊆ T) :
    P4.IsCollectionChain Λ quadrant r₀ T' := by
  obtain ⟨l, hnd, hset, hch⟩ := hT
  let R : Λ → Λ → Prop := fun z w =>
    (w : P4.Plane) - z ∈ quadrant ∧ ∀ i, r₀ ≤ (w : P4.Plane) i - (z : P4.Plane) i
  have htrans : IsTrans Λ R := ⟨fun z w y h1 h2 => by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have a1 := h1.1 i
      have a2 := h2.1 i
      simp only [Pi.sub_apply] at a1 a2 ⊢
      linarith
    · linarith [h1.2 i, h2.2 i]⟩
  refine ⟨l.filter (· ∈ T'), hnd.filter _, ?_, ?_⟩
  · ext z
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have : z ∈ l.toFinset := hset ▸ hsub h
      exact List.mem_toFinset.1 this
  · have hp : l.Pairwise R := List.isChain_iff_pairwise.1 hch
    exact List.isChain_iff_pairwise.2 (hp.sublist List.filter_sublist)

theorem mem_collectionFamily_of_subset {r₀ L : ℝ} (hr₀ : 0 ≤ r₀) {x : P4.Plane}
    {T T' : Finset Site} (hT : T ∈ P4.collectionFamily siteLattice quadrant r₀ L x)
    (hsub : T' ⊆ T) : T' ∈ P4.collectionFamily siteLattice quadrant r₀ L x := by
  rw [P4.mem_collectionFamily] at hT ⊢
  exact ⟨hsub.trans hT.1, isCollectionChain_subset hr₀ hT.2 hsub⟩

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-! ### Phase overrides -/

/-- A kernel keeping every phase commutes with a phase override. -/
theorem spatialKernel_withPhases (I : Run P p S) (Q : Measure I.Ω) (M : Set I.Coord)
    (f : I.Ω → ℝ≥0∞) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    spatialKernel Q (M ∪ phaseSet I) f (withPhases I π ω) =
      spatialKernel Q (M ∪ phaseSet I) (fun ω' => f (withPhases I π ω')) ω := by
  unfold spatialKernel
  congr 1
  funext y
  congr 1
  funext i
  rcases i with e | r | k
  · rfl
  · rfl
  · have hk : (Sum.inr (Sum.inr k) : I.Coord) ∈ M ∪ phaseSet I := Or.inr ⟨k.1, k.2, rfl⟩
    simp only [merge, hk, ite_true]
    rfl

/-- The kernel only reads the kept coordinates. -/
theorem spatialKernel_eq_of_agree {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Q : Measure ((i : ι) → X i))
    (A : Set ι) (f : ((i : ι) → X i) → ℝ≥0∞) {x x' : (i : ι) → X i}
    (h : ∀ i ∈ A, x i = x' i) : spatialKernel Q A f x = spatialKernel Q A f x' := by
  unfold spatialKernel
  congr 1
  funext y
  congr 1
  funext i
  by_cases hi : i ∈ A
  · simp only [merge, hi, ite_true, h i hi]
  · simp only [merge, hi, ite_false]

theorem observation_mono (I : Run P p S) {M N : Set I.Coord} (h : M ⊆ N) :
    World.observation M ≤ World.observation N :=
  biSup_mono fun _ hi => h hi

theorem observation_le (I : Run P p S) (M : Set I.Coord) :
    World.observation M ≤ (inferInstance : MeasurableSpace I.Ω) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (D : AccessDesign) (I : Run P p S) {ι : Type} (key : Site → ι → WorldKey × (ℤ × ℤ))
  (a : ι → Fin (I.plan.phaseSize : ℕ)) (t : Fin D.τ) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))

end Gauged

end AhlbergHoffman.Strict.R415.Recipes.Access
