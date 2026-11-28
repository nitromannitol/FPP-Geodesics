/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import Mathlib.SetTheory.Cardinal.Basic
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSymmetric
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CardFiniteAux

/-!
# A finite `E_*` has `4m` points, `m ≥ 1`
Part III, Section 1 (AH 2.4: the cardinality 4m), Part III, Section 5.5 (polygonal shapes).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A finite `E_*` has `4m` points, `m ≥ 1`** (Part III, Section 1, AH 2.4). -/
theorem card_extremeSlopes_of_finite (μ : PlaneNorm)
    (hsym : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hfin : (extremeSlopes μ).Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ Cardinal.mk (extremeSlopes μ) = ((4 * m : ℕ) : Cardinal) := by
  classical
  choose! R hR using fun (ρ : Plane →L[ℝ] ℝ) (hρ : ρ ∈ extremeSlopes μ) =>
    (extremeSlopes_symmetric μ hsym ρ hρ).1
  have hRR : ∀ ρ ∈ extremeSlopes μ, R (R ρ) ∈ extremeSlopes μ ∧ ∀ x, R (R ρ) x = -ρ x := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hR ρ hρ
    obtain ⟨h3, h4⟩ := hR (R ρ) h1
    refine ⟨h3, fun x => ?_⟩
    rw [h4, h2, cardFinite_planeRot_planeRot, map_neg]
  have h4 : ∀ ρ ∈ extremeSlopes μ, R (R (R (R ρ))) = ρ := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hRR ρ hρ
    obtain ⟨_, h4⟩ := hRR (R (R ρ)) h1
    ext x
    rw [h4, h2, neg_neg]
  have h2 : ∀ ρ ∈ extremeSlopes μ, R (R ρ) ≠ ρ := by
    intro ρ hρ hfix
    obtain ⟨p, -, hp, -⟩ := isSupporting_of_mem_extremeSlopes μ ρ hρ
    have := (hRR ρ hρ).2 p
    rw [hfix, hp] at this
    linarith
  have hdvd : 4 ∣ hfin.toFinset.card :=
    cardFinite_four_dvd_card R hfin.toFinset
      (fun a ha => (hR a (hfin.mem_toFinset.1 ha)).1 |> hfin.mem_toFinset.2)
      (fun a ha => h4 a (hfin.mem_toFinset.1 ha))
      (fun a ha => h2 a (hfin.mem_toFinset.1 ha))
  obtain ⟨m, hm⟩ := hdvd
  have hcard : (extremeSlopes μ).ncard = 4 * m := by
    rw [Set.ncard_eq_toFinset_card _ hfin, hm]
  have hpos : 0 < (extremeSlopes μ).ncard := by
    rw [Set.ncard_pos hfin]
    exact cardFinite_extremeSlopes_nonempty μ
  refine ⟨m, ?_, ?_⟩
  · omega
  · have hmk : Cardinal.mk (extremeSlopes μ) = (hfin.toFinset.card : Cardinal) := by
      rw [← Cardinal.mk_coe_finset]
      exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun x => by simp)
    rw [hmk, hm]

end AhlbergHoffman.A2.Prescribed
