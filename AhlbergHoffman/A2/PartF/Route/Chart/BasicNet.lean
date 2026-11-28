/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# The countable slope net

Start with a countable dense subset and all gap endpoints,
then close under finite words in the two symmetries.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

theorem exists_countable_invariant_superset {α : Type*} {D S : Set α}
    (hS : S.Countable) (hSD : S ⊆ D) (f g : α → α)
    (hf : ∀ x ∈ D, f x ∈ D) (hg : ∀ x ∈ D, g x ∈ D) :
    ∃ Q : Set α, S ⊆ Q ∧ Q ⊆ D ∧ Q.Countable ∧
      (∀ x ∈ Q, f x ∈ Q) ∧ ∀ x ∈ Q, g x ∈ Q := by
  classical
  let act : List Bool → α → α := fun w x =>
    w.foldr (fun b y => if b then f y else g y) x
  let Q : Set α := ⋃ w : List Bool, act w '' S
  have hmem (w : List Bool) {x : α} (hx : x ∈ S) : act w x ∈ Q :=
    mem_iUnion.mpr ⟨w, mem_image_of_mem _ hx⟩
  refine ⟨Q, fun x hx => hmem [] hx, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.mp hy
    clear hy
    induction w with
    | nil => exact hSD hx
    | cons b w ih =>
      cases b
      · exact hg _ ih
      · exact hf _ ih
  · exact countable_iUnion fun w => hS.image (act w)
  · intro y hy
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact hmem (true :: w) hx
  · intro y hy
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact hmem (false :: w) hx

end ChartAux

theorem Route.F201 : Stmt.F201 := by
  classical
  intro P _ hP
  obtain ⟨S, hSc, hSD, hSd⟩ := TopologicalSpace.exists_countable_dense_subset (slopeSet P)
  let E : Set (Slope × Slope) := {ab | IsGap (slopeSet P) ab.1 ab.2}
  have hEc : E.Countable := PartA.countable_isGap P hP
  let T : Set Slope := S ∪ (Prod.fst '' E ∪ Prod.snd '' E)
  have hTc : T.Countable := hSc.union ((hEc.image _).union (hEc.image _))
  have hTD : T ⊆ slopeSet P := by
    rintro r (hr | hr | hr)
    · exact hSD hr
    · obtain ⟨ab, hab, rfl⟩ := hr
      exact hab.1
    · obtain ⟨ab, hab, rfl⟩ := hr
      exact hab.2.1
  have hexrot (r : Slope) : ∃ r', r ∈ slopeSet P →
      r' ∈ slopeSet P ∧ ∀ x, r' x = r (planeRot x) := by
    by_cases hr : r ∈ slopeSet P
    · obtain ⟨r', hmem, heq⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr
      exact ⟨r', fun _ => ⟨hmem, heq⟩⟩
    · exact ⟨r, fun h => False.elim (hr h)⟩
  have hexrefl (r : Slope) : ∃ r', r ∈ slopeSet P →
      r' ∈ slopeSet P ∧ ∀ x, r' x = r (planeRefl x) := by
    by_cases hr : r ∈ slopeSet P
    · obtain ⟨r', hmem, heq⟩ := PartA.exists_mem_slopeSet_planeRefl P hP hr
      exact ⟨r', fun _ => ⟨hmem, heq⟩⟩
    · exact ⟨r, fun h => False.elim (hr h)⟩
  choose f hf using hexrot
  choose g hg using hexrefl
  obtain ⟨Q, hTQ, hQD, hQc, hQf, hQg⟩ :=
    ChartAux.exists_countable_invariant_superset hTc hTD f g
      (fun r hr => (hf r hr).1) (fun r hr => (hg r hr).1)
  refine ⟨Q, hQD, hQc, ?_, ?_, ?_⟩
  · exact hSd.trans (closure_mono fun r hr => hTQ (Or.inl hr))
  · intro a b hab
    exact ⟨hTQ (Or.inr (Or.inl ⟨(a, b), hab, rfl⟩)),
      hTQ (Or.inr (Or.inr ⟨(a, b), hab, rfl⟩))⟩
  · intro r hr
    exact ⟨⟨f r, hQf r hr, (hf r (hQD hr)).2⟩,
      ⟨g r, hQg r hr, (hg r (hQD hr)).2⟩⟩

end AhlbergHoffman.A2.PartF
