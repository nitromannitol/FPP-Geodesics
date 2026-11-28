/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output
import Mathlib.Tactic

/-! # The local charge from its parts

Both the local charge and the charge recipe are `outputCharge` (Charges.lean). With equal tests
and primary costs equal to `Z`, the two charges agree as soon as the replacement costs agree on
accepted clusters (`outputCharge_congr`). On an accepted cluster the merged replacement splits into
its arrival, its spare window and its departure (`replacementWalk_correctedCost`). With the
interpolated spare gauge the window is corrected at two integer cuts (`P2.interpolatedGauge_cut`), so
it is the sum of the corrected spare periods between them (`sum_correctedPeriod_Ico`). Hence the
replacement cost is the recipe's `C⁻ + Σ spare + C⁺` (`replacementCost_eq_of_parts`) and the charges
agree (`localCharge_eq_slotCharge`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- Output charges with equivalent tests, equal primary costs, and replacement costs that agree on
accepted clusters, are equal. -/
theorem outputCharge_congr {F Um Up Um' Up' : ℤ → Prop} {Z Z' : ℤ → ℝ} {C C' : ℤ → ℤ → ℝ}
    {G L B : ℤ} (hUm : ∀ k, Um k ↔ Um' k) (hUp : ∀ k, Up k ↔ Up' k) (hZ : ∀ i, Z i = Z' i)
    (hC : ∀ a b, AcceptedCluster F Um Up G L B a b → C a b = C' a b) (i : ℤ) :
    outputCharge F Um Up Z C G L B i = outputCharge F Um' Up' Z' C' G L B i := by
  have e₁ : Um = Um' := funext fun k => propext (hUm k)
  have e₂ : Up = Up' := funext fun k => propext (hUp k)
  subst e₁ e₂
  unfold outputCharge rootReplacementCost
  rw [hZ i]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : AcceptedCluster F Um Up G L B i b
  · rw [ite_eq_left hab, ite_eq_left hab, hC i b hab]
  · rw [ite_eq_right hab, ite_eq_right hab]

/-- The corrected periods between two integer cuts telescope. -/
theorem sum_correctedPeriod_Ico (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) {n₀ n₁ : ℤ} (hn : n₀ ≤ n₁) :
    ∑ k ∈ Finset.Ico n₀ n₁, P2.correctedPeriod h ω R g k =
      P2.rawOccurrenceCost h ω R (cutParameter R (n₀ : ℝ)) (cutParameter R (n₁ : ℝ)) -
        g n₁ + g n₀ := by
  induction n₁, hn using Int.leInduction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, P2.rawOccurrenceCost]
    ring
  | succ n hn ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hn,
      Finset.sum_insert Finset.right_notMem_Ico, ih]
    simp only [P2.correctedPeriod, P2.rawOccurrenceCost]
    push_cast
    ring

/-- **The replacement split.** On an accepted cluster whose arrival and departure cost `β C⁻` and
`β C⁺` and whose corrected spare periods cost `β spare`, the normalized replacement cost is
`C⁻ + Σ spare + C⁺`. -/
theorem replacementCost_eq_of_parts {F Um Up : ℤ → Prop} {G L B T : ℤ}
    (S : ReplacementPieces Um Up T) (hT : 1 ≤ T) (hBT : T < B) (h : Plane →L[ℝ] ℝ)
    (ω : Config) (g gs : ℤ → ℝ) (β : ℝ) (hβ : β ≠ 0) (Cm Cp spare : ℤ → ℝ) (a b : ℤ)
    (hab : AcceptedCluster F Um Up G L B a b)
    (hA : arrivalCost (S.incoming (a - B) hab.2.1) h ω (P2.interpolatedGauge h ω S.spare gs)
      (g (a - B)) = β * Cm (a - B))
    (hD : departureCost (S.outgoing (b + B) hab.2.2) h ω (P2.interpolatedGauge h ω S.spare gs)
      (g (b + B + 1)) = β * Cp (b + B))
    (hV : ∀ k, P2.correctedPeriod h ω S.spare gs k = β * spare k) :
    S.replacementCost (F := F) (G := G) (L := L) hT hBT h ω g β a b =
      Cm (a - B) + (∑ k ∈ Finset.Ico (a - B + T) (b + B + 1 - T), spare k) + Cp (b + B) := by
  rw [ReplacementPieces.replacementCost, dite_eq_left hab, ReplacementPieces.replacement,
    Deterministic.Replacement.correctedPathCost_copy,
    replacementWalk_correctedCost _ _ _ h ω (P2.interpolatedGauge h ω S.spare gs), hA, hD,
    P2.interpolatedGauge_cut, P2.interpolatedGauge_cut,
    ← sum_correctedPeriod_Ico h ω S.spare gs (replacement_marked_cut_bounds hab.1.1 hT hBT).2.1]
  simp only [hV, ← Finset.mul_sum]
  rw [← mul_add, ← mul_add, mul_div_cancel_left₀ _ hβ]

/-- **The local charge from its parts, deterministic form.** Pieces whose tests are the recipe's
tests, whose primary pieces cost `Z`, and whose arrivals, departures and corrected spare periods
cost `β` times the recipe's `C⁻`, `C⁺` and `spare`, have the recipe's charge. -/
theorem localCharge_eq_slotCharge {Um Up : ℤ → Prop}
    (S : ReplacementPieces Um Up transitionLength) (R : ℕ) (hR : 64 ≤ R)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g gs : ℤ → ℝ) (β : ℝ) (hβ : β ≠ 0)
    (Z Cm Cp spare : ℤ → ℝ) (K M : ℝ)
    (hUm : ∀ k, Um k ↔ |Cm k| ≤ K) (hUp : ∀ k, Up k ↔ |Cp k| ≤ K)
    (hZ : ∀ j, S.primaryCost h ω g β j = Z j)
    (hA : ∀ k (hk : Um k), arrivalCost (S.incoming k hk) h ω
      (P2.interpolatedGauge h ω S.spare gs) (g k) = β * Cm k)
    (hD : ∀ j (hj : Up j), departureCost (S.outgoing j hj) h ω
      (P2.interpolatedGauge h ω S.spare gs) (g (j + 1)) = β * Cp j)
    (hV : ∀ k, P2.correctedPeriod h ω S.spare gs k = β * spare k) (j : ℤ) :
    S.localCharge (F := fun i => M < Z i) (G := clusterGap R) (L := clusterLength R)
        one_le_transitionLength (transitionLength_lt_clusterMargin hR) h ω g β j =
      slotCharge Z Cm Cp spare K M R j := by
  unfold ReplacementPieces.localCharge slotCharge
  refine outputCharge_congr hUm hUp hZ (fun a b hab => ?_) j
  exact replacementCost_eq_of_parts S _ _ h ω g gs β hβ Cm Cp spare a b hab (hA _ _) (hD _ _) hV

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
