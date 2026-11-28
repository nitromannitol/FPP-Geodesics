/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.Surface.IsLabelSkeleton
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Existence of a label skeleton and canonical families

The countable construction uses a dense subset, both endpoints of every gap, and the
rotation orbit of one slope. The A2 application uses the endpoint slope proposition only to obtain a slope from an
extreme point of a nonempty compact support set; it also uses the quarter-turn symmetry of `D` and the
countability of its gaps.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- A nonempty rotation-invariant set with countably many gaps has a label skeleton. -/
theorem exists_isLabelSkeleton_of_countable_isGap
    {D : Set (Plane →L[ℝ] ℝ)} (hne : D.Nonempty)
    (hgap : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}.Countable)
    (hrot : ∀ r ∈ D, ∃ r' ∈ D, ∀ x : Plane, r' x = r (planeRot x)) :
    ∃ Q : Set (Plane →L[ℝ] ℝ), IsLabelSkeleton D Q := by
  classical
  have : ProperSpace (Plane →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (Plane →L[ℝ] ℝ) := secondCountable_of_proper
  obtain ⟨S, hSc, hSD, hDS⟩ := TopologicalSpace.exists_countable_dense_subset D
  obtain ⟨q, hq⟩ := hne
  have hiter : ∀ k : ℕ, ∃ q' ∈ D, ∀ x : Plane, q' x = q (planeRot^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨q, hq, fun _ => rfl⟩
    | succ k hk =>
      obtain ⟨r, hr, he⟩ := hk
      obtain ⟨r', hr', he'⟩ := hrot r hr
      exact ⟨r', hr', fun x => (he' x).trans (he (planeRot x))⟩
  choose qs hqs hqs_apply using hiter
  let gaps := {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}
  let Q := S ∪ (Prod.fst '' gaps ∪ Prod.snd '' gaps) ∪ Set.range qs
  have hSQ : S ⊆ Q := fun _ hs => Or.inl (Or.inl hs)
  have hqsQ (k : ℕ) : qs k ∈ Q := Or.inr ⟨k, rfl⟩
  have hqQ : q ∈ Q := by
    have hzero : qs 0 = q := by
      ext x
      exact hqs_apply 0 x
    exact hzero ▸ hqsQ 0
  refine ⟨Q, ?_, (hSc.union ((hgap.image _).union (hgap.image _))).union
    (countable_range qs), hDS.trans (closure_mono hSQ), ?_, q, hqQ, ?_⟩
  · intro r hr
    rcases hr with (hS | (hf | hs)) | ⟨k, rfl⟩
    · exact hSD hS
    · obtain ⟨ab, hab, rfl⟩ := hf
      exact hab.1
    · obtain ⟨ab, hab, rfl⟩ := hs
      exact hab.2.1
    · exact hqs k
  · intro a b hab
    exact ⟨Or.inl (Or.inr (Or.inl ⟨(a, b), hab, rfl⟩)),
      Or.inl (Or.inr (Or.inr ⟨(a, b), hab, rfl⟩))⟩
  · intro k
    exact ⟨qs k, hqsQ k, hqs_apply k⟩

/-- A label skeleton and canonical families, using the endpoint slope proposition for nonemptiness, the quarter-turn
symmetry of `D` for rotation invariance, and the countability of the gaps. -/
theorem exists_labelSkeleton_canonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ (Q : Set (Plane →L[ℝ] ℝ))
      (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      IsLabelSkeleton (slopeSet P) Q ∧ ∀ q ∈ slopeSet P, IsCanonicalFamily P (G q) q := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨r, hr, -⟩ := AhlbergHoffman.Convex.exists_isSupporting_normalDir μ.2
    (a := AhlbergHoffman.Convex.e0) (by simp)
  obtain ⟨p, hp, hrp, hrle⟩ := hr
  have hrS : r ∈ supportSet μ p := ⟨⟨p, hp, hrp, hrle⟩, hrp⟩
  obtain ⟨q, hq⟩ := (isCompact_supportSet μ p).extremePoints_nonempty ⟨r, hrS⟩
  have hne : (slopeSet P).Nonempty :=
    ⟨q, extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp hq⟩
  obtain ⟨Q, hQ⟩ := exists_isLabelSkeleton_of_countable_isGap hne (countable_isGap P hP)
    (fun _ hr => exists_mem_slopeSet_planeRot P hP hr)
  let G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ :=
    fun q => if hq : q ∈ slopeSet P then Classical.choose hq else fun _ x _ => x
  refine ⟨Q, G, hQ, ?_⟩
  intro q hq
  simpa only [G, dite_eq_left hq] using Classical.choose_spec hq

end AhlbergHoffman.A2.PartA
