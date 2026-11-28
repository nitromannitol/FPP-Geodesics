/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
import AhlbergHoffman.R418.Sector.Bigeodesic
import AhlbergHoffman.Ordinary.Obligations.BothArms.LoweredEdgeInWitnessSetAuxGeometry

/-!
# After lowering, the lowered bond lies among the first steps of every witness

Source: Part I, Section 12 (every line witnessing the assertion at m+1 in the output uses the changed bond: restoring the weight on an avoiding line preserves its segment costs and increases or preserves both leg distances through each tested site, which would give an input witness already at m+1; its position from o is preserved by the minimizing-prefix argument of §9, including if a witness uses it on the other arm).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **After lowering, the lowered bond lies among the first steps of every witness** (Part I, Section 12). Let `q` be a
witness at `m` of `ω`, lower the `ie`-th edge `e` of its forward arm to `s ≤ ω e`, and suppose the lowered configuration has
positive weights and unique finite geodesics, `q` is a witness at `m + 1` there, and there is no witness at `m + 1` in `ω`.
Then for `n > ie` the bond `e` belongs to the set of bonds lying among the first `n` steps of one of the two arms of every
witness at `m + 1` of the lowered configuration (and a witness exists). -/
theorem mem_witnessBonds_of_update (ω : Config) (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ)
    (I : Set ℤ) (δ : ℝ) (m : ℕ) (q : ℤ → ℤ × ℤ) (hq : Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)))
    (ie : ℕ) (s : ℝ≥0) (hs : s ≤ ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))))
    (hpos : ∀ e : Edge, 0 < (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) p)
    (hq' : Function.Injective q ∧ IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q (-(N : ℤ))) (q N)))
    (hA : ¬ ∃ q' : ℤ → ℤ × ℤ, Function.Injective q' ∧ IsBigeodesic ω q' ∧ q' 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q' j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q' (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q' (-(N : ℤ))) (q' N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q' (-(N : ℤ))) (q' N))) (n : ℕ) (hn : ie < n) :
    R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1)) ∈
      {e' : Edge | (∃ q' : ℤ → ℤ × ℤ, Function.Injective q' ∧ IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q' ∧ q' 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q' j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q' (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q' (-(N : ℤ))) (q' N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q' (-(N : ℤ))) (q' N))) ∧
        ∀ q' : ℤ → ℤ × ℤ, Function.Injective q' ∧ IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q' ∧ q' 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q' j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q' (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q' (-(N : ℤ))) (q' N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q' (-(N : ℤ))) (q' N)) → ∃ j < n,
          (e' : Sym2 (ℤ × ℤ)) = s(q' (j : ℤ), q' ((j : ℤ) + 1)) ∨
            (e' : Sym2 (ℤ × ℤ)) = s(q' (-(j : ℤ)), q' (-(j : ℤ) - 1))} := by
  -- Notation: `e` is the lowered bond and `ω' = update ω e s` the lowered configuration.
  set e : Edge := R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))
  obtain ⟨-, hbig, h0, -, -, -⟩ := hq
  have hadj : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)) := fun j => by
    have := (hbig j).1 0
    simpa using this
  have hcoe : (e : Sym2 (ℤ × ℤ)) = s(q (ie : ℤ), q ((ie : ℤ) + 1)) := R413.coe_toEdge (hadj ie)
  have hle : ∀ f : Edge, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst hf
      simpa using hs
    · rw [Function.update_of_ne hf]
  refine ⟨⟨q, hq'⟩, ?_⟩
  rintro q' ⟨hinj', hbig', h0', hJ', hI', hm'⟩
  -- (1) the witness `q'` uses the bond `e`: otherwise restoring the weight of `e` gives a witness of `ω`
  have huse : ∃ k : ℤ, (e : Sym2 (ℤ × ℤ)) = s(q' k, q' (k + 1)) := by
    by_contra hno
    push Not at hno
    have hne : ∀ (k : ℤ) (f : Edge), (f : Sym2 (ℤ × ℤ)) = s(q' k, q' (k + 1)) →
        ω f = Function.update ω e s f := by
      intro k f hf
      have hfe : f ≠ e := fun h => hno k (h ▸ hf)
      rw [Function.update_of_ne hfe]
    have hbigω : IsBigeodesic ω q' := LoweredEdgeInWitnessSetAux.isBigeodesic_raise hle hbig' hne
    refine hA ⟨q', hinj', hbigω, h0', hJ', fun i hi N => ?_, ?_⟩
    · exact (hI' i hi N).trans
        (LoweredEdgeInWitnessSetAux.passExcess_le_of_forall_eq hle hbig' hbigω hne _ N)
    · obtain ⟨i₁, hi₁⟩ := hm'
      exact ⟨i₁, fun i hi N => (hi₁ i hi N).trans
        (LoweredEdgeInWitnessSetAux.passExcess_le_of_forall_eq hle hbig' hbigω hne _ N)⟩
  -- (2) the position of `e` along either arm of `q'` is the position along `q`
  obtain ⟨k, hk⟩ := huse
  have hq00 : q' 0 = q 0 := h0'.trans h0.symm
  by_cases hk0 : 0 ≤ k
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain ⟨h1, h2⟩ := LoweredEdgeInWitnessSetAux.eq_of_uses_edge hbig ie s hs hpos huniq hbig' hq00 hk
    refine ⟨ie, hn, Or.inl ?_⟩
    rw [hcoe, h1, h2]
  · have hneg : IsBigeodesic (Function.update ω e s) (fun j : ℤ => q' (-j)) :=
      R418.Sector.isBigeodesic_neg hbig'
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = -(k' : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have hk2 : (e : Sym2 (ℤ × ℤ)) = s(q' (-(k' : ℤ)), q' (-((k' : ℤ) + 1))) := by
      rw [hk, hk', Sym2.eq_swap]
      congr 2 <;> ring_nf
    obtain ⟨h1, h2⟩ := LoweredEdgeInWitnessSetAux.eq_of_uses_edge hbig ie s hs hpos huniq hneg
      (by simpa using hq00) hk2
    refine ⟨ie, hn, Or.inr ?_⟩
    rw [hcoe]
    rw [h1, show -(ie : ℤ) - 1 = -((ie : ℤ) + 1) by ring, h2]

end AhlbergHoffman.Ordinary
