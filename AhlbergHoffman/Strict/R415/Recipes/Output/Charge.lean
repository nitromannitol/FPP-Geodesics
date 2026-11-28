/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Charges
import Mathlib.Tactic

/-! # The stationary output charges (field `charge`)

This is the finite-range replacement lemma, with the transition records and the spare costs.

For one direction, the inputs are the normalized primary minima `Z_j`, the normalized
incoming and outgoing transition costs `C_j^-, C_j^+` and the normalized corrected spare
periods `σ_k` (signed, with the spare compatible gauge `H_s` at both cuts). The flags are
`F_j = {M < Z_j}`, the tests `U_j^± = {|C_j^±| ≤ K_δ}`, and the cluster parameters are
`B = R + 1`, `G = 4B`, `L = 8B` for the independence radius `R`.
The replacement of an accepted cluster `[a, b]` runs through the incoming transition at
`a - B`, the spare baseline from its cut `a - B + T_*` to its cut `b + B + 1 - T_*`, and the
outgoing transition at `b + B`; its normalized corrected cost telescopes to
`C_{a-B}^- + ∑ σ_k + C_{b+B}^+`. The charge of slot `i` is the
retained primary cost plus the replacement cost charged to the leftmost flag
(`Deterministic.Replacement.outputCharge`).

Everything here is pathwise. The replacement cost is read only on accepted clusters,
where both transition tests hold; so the charge never uses an unsuccessful transition.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Replacement

/-- The transition length `T_* = 64`. -/
def transitionLength : ℤ := 64

/-- `B_* = R + 1` for the independence radius `R` (improvement:flags:eq1). -/
def clusterMargin (R : ℕ) : ℤ := R + 1

/-- `G_* = 4 B_*`. -/
def clusterGap (R : ℕ) : ℤ := 4 * clusterMargin R

/-- `L_* = 8 B_*`. -/
def clusterLength (R : ℕ) : ℤ := 8 * clusterMargin R

/-- The normalized corrected cost of the replacement of the accepted cluster `[a, b]`:
incoming transition at `a - B`, spare corrected periods from cut `a - B + T_*` to cut
`b + B + 1 - T_*`, outgoing transition at `b + B`. -/
def replacementCost (Cm Cp spare : ℤ → ℝ) (B a b : ℤ) : ℝ :=
  Cm (a - B) +
    (∑ k ∈ Finset.Ico (a - B + transitionLength) (b + B + 1 - transitionLength), spare k) +
    Cp (b + B)

/-- The stationary charge of slot `i` for one direction. -/
def slotCharge (Z Cm Cp spare : ℤ → ℝ) (K M : ℝ) (R : ℕ) (i : ℤ) : ℝ :=
  outputCharge (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K) Z
    (replacementCost Cm Cp spare (clusterMargin R)) (clusterGap R) (clusterLength R)
    (clusterMargin R) i

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

/-- **Field `charge`.** For cap `M`, direction `o` and slot `i`: the stationary charge with
`Z = Z o`, the transition costs `transition o 0` (incoming) and `transition o 1`
(outgoing), the normalized corrected spare periods `spare o`, the test threshold
`K_δ = I.plan.Kδ`, and cluster parameters from the independence radius `R`. -/
def charge (I : Run P p S) (R : ℕ) (Z : Fin 2 → ℤ → I.Ω → ℝ)
    (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (spare : Fin 2 → ℤ → I.Ω → ℝ) :
    ℝ → Fin 2 → ℤ → I.Ω → ℝ := fun M o i ω =>
  slotCharge (fun j => Z o j ω) (fun j => transition o 0 j ω) (fun j => transition o 1 j ω)
    (fun j => spare o j ω) I.plan.Kδ M R i

/-! ### Pathwise bounds -/

theorem clusterMargin_pos (R : ℕ) : 0 < clusterMargin R := by
  unfold clusterMargin
  omega

theorem clusterLength_nonneg (R : ℕ) : 0 ≤ clusterLength R := by
  unfold clusterLength clusterMargin
  omega

theorem clusterGap_ge (R : ℕ) : 2 * clusterMargin R ≤ clusterGap R := by
  unfold clusterGap clusterMargin
  omega

/-- (flags:eq3) A replacement with two successful transitions costs at most `2K` plus
the absolute spare periods over the replaced slots. -/
theorem abs_replacementCost_le {Cm Cp spare : ℤ → ℝ} {K : ℝ} {B a b : ℤ}
    (hm : |Cm (a - B)| ≤ K) (hp : |Cp (b + B)| ≤ K) :
    |replacementCost Cm Cp spare B a b| ≤ 2 * K + ∑ j ∈ Finset.Icc (a - B) (b + B), |spare j| := by
  have hsub : Finset.Ico (a - B + transitionLength) (b + B + 1 - transitionLength) ⊆
      Finset.Icc (a - B) (b + B) := by
    intro k hk
    have := Finset.mem_Ico.mp hk
    exact Finset.mem_Icc.mpr ⟨by unfold transitionLength at this; omega,
      by unfold transitionLength at this; omega⟩
  have hs : |∑ k ∈ Finset.Ico (a - B + transitionLength) (b + B + 1 - transitionLength), spare k| ≤
      ∑ j ∈ Finset.Icc (a - B) (b + B), |spare j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  unfold replacementCost
  calc
    _ ≤ |Cm (a - B) + ∑ k ∈ Finset.Ico (a - B + transitionLength) (b + B + 1 - transitionLength),
          spare k| + |Cp (b + B)| := abs_add_le _ _
    _ ≤ |Cm (a - B)| + |∑ k ∈ Finset.Ico (a - B + transitionLength)
          (b + B + 1 - transitionLength), spare k| + |Cp (b + B)| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith only [hm, hp, hs]

/-- The replacement bound in the form consumed by the charge lemmas. -/
theorem replacementCost_bound (Z Cm Cp spare : ℤ → ℝ) (K M : ℝ) (R : ℕ) (i b : ℤ)
    (hab : AcceptedCluster (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
      (clusterGap R) (clusterLength R) (clusterMargin R) i b) :
    |replacementCost Cm Cp spare (clusterMargin R) i b| ≤
      2 * K + ∑ j ∈ Finset.Icc (i - clusterMargin R) (b + clusterMargin R), |spare j| :=
  abs_replacementCost_le hab.2.1 hab.2.2

/-- The pathwise decomposition behind (improvement:flags:eq8) for the actual charge. -/
theorem slotCharge_le_decomposition (Z Cm Cp spare : ℤ → ℝ) {K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (R : ℕ) (i : ℤ) :
    slotCharge Z Cm Cp spare K M R i ≤
      max (-M) (min (Z i) M) +
        (if Covered (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
          (clusterGap R) (clusterLength R) (clusterMargin R) i then M else 0) +
        (if M < Z i ∧ ¬Covered (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
          (clusterGap R) (clusterLength R) (clusterMargin R) i then max (Z i) 0 else 0) +
        ((if M < Z i then 2 * K else 0) +
          spareRootCharge (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
            (fun j => |spare j|) (clusterGap R) (clusterLength R) (clusterMargin R) i) :=
  outputCharge_le_decomposition _ _ _ Z _ (fun j => abs_nonneg (spare j))
    (clusterLength_nonneg R) hM hK Iff.rfl
    (fun b hab => replacementCost_bound Z Cm Cp spare K M R i b hab)

/-- The spare charge received by a root is at most the spare costs of the slots it can
cover, all multiplied by its own flag. -/
theorem spareRootCharge_le_flag (F Um Up : ℤ → Prop) {V : ℤ → ℝ} (hV : ∀ j, 0 ≤ V j)
    {G L B : ℤ} (hL : 0 ≤ L) (a : ℤ) :
    spareRootCharge F Um Up V G L B a ≤
      ∑ d ∈ Finset.Icc (-B) (L + B), if F a then V (a + d) else 0 := by
  unfold spareRootCharge
  have hsub : Finset.Icc (-B) (L + B) ⊆ Finset.Icc (-(L + B)) (L + B) := by
    intro d hd
    have := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_le_sum
    intro d _
    unfold spareMass
    by_cases hc : CoversFrom F Um Up G L B a (a + d)
    · rw [ite_eq_left hc, ite_eq_left (coversFrom_flag hc)]
    · rw [ite_eq_right hc]
      split
      · exact hV _
      · exact le_rfl
  · intro d _ hd
    unfold spareMass
    refine ite_eq_right fun hc => ?_
    have hb := coversFrom_bounds hc
    exact hd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- The charge is dominated by the slot's primary cost, `2K`, and the spare costs within
`L + B` slots; this gives integrability from first moments only. -/
theorem abs_slotCharge_le (Z Cm Cp spare : ℤ → ℝ) {K M : ℝ} (hK : 0 ≤ K) (R : ℕ) (i : ℤ) :
    |slotCharge Z Cm Cp spare K M R i| ≤
      |Z i| + (2 * K + ∑ d ∈ Finset.Icc (-(clusterLength R + clusterMargin R))
        (clusterLength R + clusterMargin R), |spare (i + d)|) := by
  have hroot := abs_rootReplacementCost_le (fun j => M < Z j) (fun j => |Cm j| ≤ K)
    (fun j => |Cp j| ≤ K) (replacementCost Cm Cp spare (clusterMargin R))
    (fun j => abs_nonneg (spare j)) (G := clusterGap R) (a := i) (clusterLength_nonneg R) hK
    (fun b hab => replacementCost_bound Z Cm Cp spare K M R i b hab)
  have hflag : (if M < Z i then 2 * K else 0) ≤ 2 * K := by
    split
    · exact le_rfl
    · linarith only [hK]
  have hspare : spareRootCharge (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
      (fun j => |spare j|) (clusterGap R) (clusterLength R) (clusterMargin R) i ≤
      ∑ d ∈ Finset.Icc (-(clusterLength R + clusterMargin R)) (clusterLength R + clusterMargin R),
        |spare (i + d)| := by
    unfold spareRootCharge
    apply Finset.sum_le_sum
    intro d _
    unfold spareMass
    split
    · exact le_rfl
    · exact abs_nonneg _
  have hret : |(if Covered (fun j => M < Z j) (fun j => |Cm j| ≤ K) (fun j => |Cp j| ≤ K)
      (clusterGap R) (clusterLength R) (clusterMargin R) i then 0 else Z i)| ≤ |Z i| := by
    split
    · rw [abs_zero]
      exact abs_nonneg _
    · exact le_rfl
  unfold slotCharge outputCharge
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hret (hroot.trans (add_le_add hflag hspare))

/-- Exact translation covariance of the slot charge. -/
theorem slotCharge_translate (Z Cm Cp spare : ℤ → ℝ) (K M : ℝ) (R : ℕ) (i k : ℤ) :
    slotCharge (fun j => Z (j + k)) (fun j => Cm (j + k)) (fun j => Cp (j + k))
        (fun j => spare (j + k)) K M R i =
      slotCharge Z Cm Cp spare K M R (i + k) := by
  have hC : (fun a b => replacementCost Cm Cp spare (clusterMargin R) (a + k) (b + k)) =
      replacementCost (fun j => Cm (j + k)) (fun j => Cp (j + k)) (fun j => spare (j + k))
        (clusterMargin R) := by
    funext a b
    unfold replacementCost
    have hs : (∑ x ∈ Finset.Ico (a + k - clusterMargin R + transitionLength)
          (b + k + clusterMargin R + 1 - transitionLength), spare x) =
        ∑ x ∈ Finset.Ico (a - clusterMargin R + transitionLength)
          (b + clusterMargin R + 1 - transitionLength), spare (x + k) := by
      apply Finset.sum_nbij' (fun x => x - k) (fun x => x + k)
      · intro x hx
        have := Finset.mem_Ico.mp hx
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro x hx
        have := Finset.mem_Ico.mp hx
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro x _
        simp
      · intro x _
        simp
      · intro x _
        simp
    rw [hs, show a + k - clusterMargin R = a - clusterMargin R + k by ring,
      show b + k + clusterMargin R = b + clusterMargin R + k by ring]
  unfold slotCharge
  rw [← outputCharge_translate, hC]

end AhlbergHoffman.Strict.R415.Recipes.Output
