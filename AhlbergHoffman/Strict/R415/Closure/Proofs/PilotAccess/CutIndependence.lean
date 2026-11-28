/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
public import AhlbergHoffman.Strict.R415.Recipes.Access.Cuts
import Mathlib.Tactic

/-! # Separated cut candidates are independent at a phase template

A spatial kernel reads only its kept coordinates (`spatialKernel_dependsOn`), so the cell envelope of
the local `U` reads the cells of its support box and the phases, and the local `V` reads its declared
neighbourhood. The objective at a mark therefore reads only the spatial cells of the two boxes around
the mark and the phases (`objective_dependsOn`). At a phase template the phases are fixed, so it reads
only those spatial cells, and it is measurable for their observation. Marks of a separated tuple are
more than `2 (envelopeRadius + supportRadius + 2)` apart, so the cell sets are disjoint, and the
primitive coordinates of the world are independent (`objective_iIndepFun`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A spatial kernel reads only its kept coordinates. -/
theorem spatialKernel_dependsOn (I : Run P p S) (Q : Measure I.Ω) (A : Set I.Coord)
    (f : I.Ω → ℝ≥0∞) : DependsOn I (spatialKernel Q A f) A := by
  intro x y hxy
  unfold spatialKernel
  congr 1
  funext z
  congr 1
  funext i
  simp only [merge]
  split_ifs with hi
  · exact hxy i hi
  · rfl

/-- The cell envelope reads only the coordinates of its cells and the always-kept set. -/
theorem cellEnvelope_dependsOn (I : Run P p S) (Q : Measure I.Ω) (cellOf : I.Coord → ℤ × ℤ)
    (Φ : Set I.Coord) (N : Finset (ℤ × ℤ)) (f : I.Ω → ℝ≥0∞) :
    DependsOn I (cellEnvelope Q cellOf Φ N f) (cellOf ⁻¹' ↑N ∪ Φ) := by
  intro x y hxy
  unfold cellEnvelope
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [spatialKernel_dependsOn I Q _ f x y (fun i hi => hxy i ?_)]
  rcases hi with hi | hi
  · exact Or.inl (Finset.mem_powerset.mp hB hi)
  · exact Or.inr hi

theorem dependsOn_mono (I : Run P p S) {β : Type*} {f : I.Ω → β} {M M' : Set I.Coord}
    (hf : DependsOn I f M) (h : M ⊆ M') : DependsOn I f M' :=
  fun x y hxy => hf x y fun i hi => hxy i (h hi)

/-- The spatial cells read by the objective at the mark `c`. -/
def objectiveCells (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) : Set I.Coord :=
  (RealizedAccess.cell I o ⁻¹' ↑(cellBox c D.supportRadius) ∪
    RealizedAccess.cell I o ⁻¹' ↑(cellBox c (RealizedAccess.envelopeRadius D I.plan.H)))

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The objective at a mark reads only the spatial cells of its two boxes and the phases. -/
theorem objective_dependsOn (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) :
    DependsOn I (RealizedAccess.objective hPF hp hMoment hμ D I o c)
      (objectiveCells D I o c ∩ spatialSet I ∪ phaseCoord I '' univ) := by
  have hsub : ∀ i, i ∈ phaseSet I → i ∈ phaseCoord I '' univ := by
    rintro i ⟨w, x, rfl⟩
    exact ⟨(w, x), mem_univ _, rfl⟩
  have hspat : ∀ i, i ∉ phaseSet I → i ∈ spatialSet I := by
    intro i hi k hk
    exact hi ⟨k.1, k.2, hk⟩
  have hW := cellEnvelope_dependsOn I (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
    (cellBox c D.supportRadius) (RealizedAccess.localU hPF hp hMoment hμ D I o c)
  have hV := spatialKernel_dependsOn I (I.Q F)
    (RealizedAccess.neighborhood I o (RealizedAccess.envelopeRadius D I.plan.H) c)
    (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c)
  intro x y hxy
  have hW' := hW x y (fun i hi => hxy i (by
    by_cases hp' : i ∈ phaseSet I
    · exact Or.inr (hsub i hp')
    · rcases hi with hi | hi
      · exact Or.inl ⟨Or.inl hi, hspat i hp'⟩
      · exact absurd hi hp'))
  have hV' := hV x y (fun i hi => hxy i (by
    rcases hi with ⟨hi, hs⟩ | ⟨k, -, rfl⟩
    · exact Or.inl ⟨Or.inr hi, hs⟩
    · exact Or.inr ⟨k, mem_univ _, rfl⟩))
  unfold RealizedAccess.objective jointObjective RealizedAccess.localV
  dsimp only
  rw [hW', hV']

/-- The cells of two marks of a separated tuple are disjoint. -/
theorem objectiveCells_disjoint (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (hsep : 2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) ≤
      D.separation)
    {J : Fin (D.candidates : ℕ) → Fin (markOffsets D.markRadius).card}
    (hJ : J ∈ separatedTuples D) {j k : Fin (D.candidates : ℕ)} (hjk : j ≠ k) :
    Disjoint (objectiveCells D I o (c + markOffset D.markRadius (J j)) ∩ spatialSet I)
      (objectiveCells D I o (c + markOffset D.markRadius (J k)) ∩ spatialSet I) := by
  have hsepJ := (Finset.mem_filter.mp hJ).2 j k hjk
  rw [Set.disjoint_left]
  rintro i ⟨hi, -⟩ ⟨hi', -⟩
  have hbox : ∀ (c' : ℤ × ℤ), i ∈ objectiveCells D I o c' →
      |(RealizedAccess.cell I o i).1 - c'.1| ≤
          (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius : ℕ) ∧
        |(RealizedAccess.cell I o i).2 - c'.2| ≤
          (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius : ℕ) := by
    intro c' hc'
    rcases hc' with hc' | hc'
    · obtain ⟨h1, h2⟩ := mem_cellBox.mp hc'
      push_cast
      constructor <;> omega
    · obtain ⟨h1, h2⟩ := mem_cellBox.mp hc'
      push_cast
      constructor <;> omega
  obtain ⟨a1, a2⟩ := hbox _ hi
  obtain ⟨b1, b2⟩ := hbox _ hi'
  have hs : (2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) : ℤ) ≤
      D.separation := by exact_mod_cast hsep
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2 b1 b2
  have : max |(markOffset D.markRadius (J j)).1 - (markOffset D.markRadius (J k)).1|
      |(markOffset D.markRadius (J j)).2 - (markOffset D.markRadius (J k)).2| ≤
        2 * ((RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius : ℕ) : ℤ) := by
    rw [max_le_iff]
    constructor
    · rw [abs_le] at a1 b1 ⊢
      constructor <;> omega
    · rw [abs_le] at a2 b2 ⊢
      constructor <;> omega
  push_cast at this hs
  omega

/-- **Independence of the objectives.** At every phase template the objectives at the marks of a
separated tuple are independent. -/
theorem objective_iIndepFun (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (hmeas : ∀ c, Measurable (RealizedAccess.objective hPF hp hMoment hμ D I o c))
    (hsep : 2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) ≤
      D.separation)
    (c : ℤ × ℤ) {J : Fin (D.candidates : ℕ) → Fin (markOffsets D.markRadius).card}
    (hJ : J ∈ separatedTuples D) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    iIndepFun (fun (j : Fin (D.candidates : ℕ)) (ω : I.Ω) =>
      RealizedAccess.objective hPF hp hMoment hμ D I o (c + markOffset D.markRadius (J j))
        (withPhases I π ω)) (I.Q F) := by
  have y₀ : I.Ω := (nonempty_of_isProbabilityMeasure (I.Q F)).some
  refine P4.iIndepFun_of_disjoint_supports
    (fun i : I.Coord => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance)
    (fun i => (measurable_pi_apply i).comap_le) (world_iIndep F I)
    (fun j => objectiveCells D I o (c + markOffset D.markRadius (J j)) ∩ spatialSet I)
    (fun j k hjk => objectiveCells_disjoint D I o c hsep hJ hjk) _ (fun j => ?_)
  exact measurable_observation_of_dependsOn I
    ((hmeas _).comp (measurable_withPhases I π))
    (dependsOn_withPhases I (objective_dependsOn hPF hp hMoment hμ D I o _) π) y₀

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
