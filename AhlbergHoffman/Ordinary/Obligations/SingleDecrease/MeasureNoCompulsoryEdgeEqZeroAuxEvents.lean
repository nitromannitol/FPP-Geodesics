/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasurableEventuallyIsGeodesic
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EncardEventuallyFirstSteps

/-!
# Helpers for the compulsory-edge failure: the event `A` and the sets `D n`

Source: Part I, Section 9.

* `Good`: positive weights and unique geodesic walks between any two sites;
* `noCompulsory K Q X`: the event `A` that no bond outside `Q` is eventually on every geodesic from every root of `X`;
* `firstSteps K A a n ω`: the set `D_n`, empty on `A`, otherwise the bonds eventually among the first `n` steps of every
  geodesic from `a`; measurable edge by edge and of at most `n` elements.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux

/-- A configuration is *good* when all weights are positive and any two sites are joined by exactly one geodesic
walk. -/
def Good (ω : Config) : Prop :=
  (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p

/-- **The event `A`** (Part I, Section 9): there is no bond `e` with both endpoints outside `Q` that, for all late
terminals `z → K`, lies on every geodesic walk from every `b ∈ X` to `z` (geodesic walks existing). -/
def noCompulsory (K : Set Plane) (Q X : Finset (ℤ × ℤ)) : Set Config :=
  {ω | ∀ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) →
    ¬ ∀ᶠ z in toContact K, ∀ b ∈ X, (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
      ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges}

/-- **The sets `D_n`** (Part I, Section 9): empty on `A`; outside `A` the bonds that, for all late terminals `z → K`, are
among the first `n` steps of every geodesic walk from `a` to `z` (geodesic walks existing). -/
def firstSteps (K : Set Plane) (A : Set Config) (a : ℤ × ℤ) (n : ℕ) (ω : Config) : Set Edge :=
  {e | ω ∉ A ∧ ∀ᶠ z in toContact K, (∃ p : grid.Walk a z, IsGeodesic ω p) ∧
    ∀ p : grid.Walk a z, IsGeodesic ω p →
      ∃ m < n, (e : Sym2 (ℤ × ℤ)) = s(p.getVert m, p.getVert (m + 1))}

/-- The event `A` is measurable (a countable intersection of complements of countable geodesic tests). -/
theorem measurableSet_noCompulsory {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (Q X : Finset (ℤ × ℤ)) : MeasurableSet (noCompulsory K Q X) := by
  have hset : noCompulsory K Q X = ⋂ e : Edge, {ω : Config | (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) →
      ¬ ∀ᶠ z in toContact K, ∀ b ∈ X, (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
        ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges} := by
    ext ω
    simp only [noCompulsory, mem_ofPred_eq, mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun e => ?_
  by_cases hQ : ∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))
  · simp only [eq_true hQ, true_imp_iff]
    exact (measurableSet_eventually_toContact_isGeodesic hK hne X
      (fun _ _ p => (e : Sym2 (ℤ × ℤ)) ∈ p.edges)).compl
  · simp only [eq_false hQ, false_imp_iff, ofPred_true]
    exact MeasurableSet.univ

/-- On `A` the set `D_n` is empty. -/
theorem firstSteps_eq_empty {K : Set Plane} {A : Set Config} {a : ℤ × ℤ} {n : ℕ} {ω : Config} (hω : ω ∈ A) :
    firstSteps K A a n ω = ∅ := by
  ext e
  simp [firstSteps, hω]

/-- Membership of a fixed bond in `D_n` is a measurable event, when `A` is measurable. -/
theorem measurableSet_mem_firstSteps {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) {A : Set Config}
    (hA : MeasurableSet A) (a : ℤ × ℤ) (n : ℕ) (e : Edge) :
    MeasurableSet {ω : Config | e ∈ firstSteps K A a n ω} := by
  have h := measurableSet_eventually_toContact_isGeodesic hK hne {a}
    (fun _ _ p => ∃ m < n, (e : Sym2 (ℤ × ℤ)) = s(p.getVert m, p.getVert (m + 1)))
  have hset : {ω : Config | e ∈ firstSteps K A a n ω} = Aᶜ ∩ {ω : Config | ∀ᶠ z in toContact K,
      ∀ b ∈ ({a} : Finset (ℤ × ℤ)), (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
        ∀ p : grid.Walk b z, IsGeodesic ω p →
          ∃ m < n, (e : Sym2 (ℤ × ℤ)) = s(p.getVert m, p.getVert (m + 1))} := by
    ext ω
    simp only [firstSteps, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Finset.mem_singleton, forall_eq]
  rw [hset]
  exact hA.compl.inter h

/-- `D_n` has at most `n` elements. -/
theorem encard_firstSteps_le {K : Set Plane} (hne : K.Nonempty) (hK1 : ∀ u ∈ K, ‖u‖ = 1) (A : Set Config)
    (a : ℤ × ℤ) (n : ℕ) (ω : Config) : (firstSteps K A a n ω).encard ≤ n := by
  refine le_trans (Set.encard_le_encard fun e he => ?_)
    (encard_setOf_eventually_firstSteps_le hne hK1 ω a n)
  exact he.2

end AhlbergHoffman.Ordinary.MeasureNoCompulsoryEdgeEqZeroAux
