/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.DyadicFatouBoundAuxMeasure

/-!
# Helpers: the pathwise lower bound `liminf_t X_t ≥ Mδ` at a mark

Fix a path `ω` that is a mark, whose coefficient `σ ω` is not a dyadic point, whose later marks have coefficients
different from `σ ω`, which returns to every dyadic marked set containing it, and whose values `D ω j` are at least
`Mδ` for large `j`. At depth `t` the unique interval containing `σ ω` has a next mark (by recurrence), and by the
separation of the finitely many early marks from `σ ω` this next mark is late once `t` is large, so
`X_t ω ≥ D ω (next mark) ≥ Mδ` (Part I, Section 13).
-/

@[expose] public section

open MeasureTheory Filter Set Topology ENNReal

namespace AhlbergHoffman.Ordinary.DyadicFatouBoundAux

variable {Ω : Type*}

/-- At a mark with non-dyadic coefficient the depth-`t` sum is eventually at least `Mδ`. -/
theorem eventually_ofReal_le_depthSum {θ : Ω → Ω} {N : Set Ω} {σ : Ω → ℝ} {D : Ω → ℕ → ℝ} {lo hi Mδ : ℝ}
    {ω : Ω} (hωN : ω ∈ N) (hrange : σ ω ∈ Icc lo hi) (hnodiv : ∀ t l : ℕ, σ ω ≠ dyadicPt lo hi t l)
    (hdist : ∀ j : ℕ, 0 < j → θ^[j] ω ∈ N → σ ω ≠ σ (θ^[j] ω))
    (hrec : ∀ t l : ℕ,
      ω ∈ N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)} →
        ∃ j : ℕ, 0 < j ∧
          θ^[j] ω ∈ N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)})
    (hev : ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → Mδ ≤ D ω j) :
    ∀ᶠ t : ℕ in atTop, ENNReal.ofReal Mδ ≤ depthSum θ N σ D lo hi t ω := by
  obtain ⟨j₀, hj₀⟩ := hev
  have hsep : ∀ᶠ t : ℕ in atTop, ∀ n ∈ Finset.Icc 1 j₀, θ^[n] ω ∈ N → ∀ l : ℕ,
      ¬ (dyadicPt lo hi t l < σ ω ∧ σ ω < dyadicPt lo hi t (l + 1) ∧
        dyadicPt lo hi t l < σ (θ^[n] ω) ∧ σ (θ^[n] ω) < dyadicPt lo hi t (l + 1)) := by
    rw [Filter.eventually_all_finset]
    intro n hn
    by_cases hnN : θ^[n] ω ∈ N
    · have hn0 : 0 < n := (Finset.mem_Icc.1 hn).1
      exact (eventually_not_common_interval lo hi (hdist n hn0 hnN)).mono fun t ht _ l => ht l
    · exact Eventually.of_forall fun t h => absurd h hnN
  filter_upwards [hsep] with t ht
  obtain ⟨l, hl, hl1, hl2⟩ := exists_dyadic_interval hrange hnodiv t
  have hωE : ω ∈ N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)} :=
    ⟨hωN, hl1, hl2⟩
  obtain ⟨j, hj0, hjE⟩ := hrec t l hωE
  have hne : {j : ℕ | 0 < j ∧ θ^[j] ω ∈
      N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)}}.Nonempty := ⟨j, hj0, hjE⟩
  have hmem := Nat.sInf_mem hne
  set n := sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈
      N ∩ {ω' | dyadicPt lo hi t l < σ ω' ∧ σ ω' < dyadicPt lo hi t (l + 1)}} with hn
  have hnval : nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω = D ω n := by
    unfold nextVal
    refine Set.indicator_of_mem ?_ _
    exact ⟨hωE, hne⟩
  have hnj : j₀ ≤ n := by
    by_contra hlt
    push Not at hlt
    exact ht n (Finset.mem_Icc.2 ⟨hmem.1, hlt.le⟩) hmem.2.1 l ⟨hl1, hl2, hmem.2.2.1, hmem.2.2.2⟩
  calc ENNReal.ofReal Mδ ≤ ENNReal.ofReal (D ω n) := ENNReal.ofReal_le_ofReal (hj₀ n hnj)
    _ = ENNReal.ofReal (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω) := by rw [hnval]
    _ ≤ depthSum θ N σ D lo hi t ω :=
        Finset.single_le_sum (f := fun l => ENNReal.ofReal
          (nextVal θ N σ D (dyadicPt lo hi t l) (dyadicPt lo hi t (l + 1)) ω))
          (fun _ _ => zero_le) (Finset.mem_range.2 hl)

end AhlbergHoffman.Ordinary.DyadicFatouBoundAux
