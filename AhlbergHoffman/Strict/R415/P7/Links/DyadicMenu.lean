/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.Clipping
public import AhlbergHoffman.Strict.R415.P4.Probability.Dyadic

/-! # The accepted matched-cap predicate and deterministic dyadic tail level

The dyadic menu is
fixed before the law-dependent cap is selected. Negative parts and
additional nonnegative variables enter the same first-moment budget.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.P7

def MatchedCap {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {r k : ℕ} (X : Fin r → Ω → ℝ) (U : Fin k → Ω → ℝ)
    (β ζ : ℝ) (menu : Finset ℝ) : Prop :=
  ∃ M ∈ menu,
    (∀ a, (∫ ω, max (-M) (min (X a ω / β) M) ∂Q) ≤ ζ) ∧
    M * ((∑ a, (Q {ω | M < max (-(X a ω / β)) 0}).toReal) +
      ∑ b, (Q {ω | M < U b ω}).toReal) ≤ ζ

def dyadicMenu (M₀ : ℝ) (J : ℕ+) : Finset ℝ :=
  Finset.univ.image (fun j : Fin (J : ℕ) => 2 ^ j.val*M₀)

theorem mem_dyadicMenu {M M₀ : ℝ} {J : ℕ+} :
    M ∈ dyadicMenu M₀ J ↔ ∃ j : Fin (J : ℕ), M = 2 ^ j.val*M₀ := by
  simp only [dyadicMenu,Finset.mem_image,Finset.mem_univ,true_and,eq_comm]

theorem lower_bound_dyadicMenu {M₀ M : ℝ} {J : ℕ+} (hM₀ : 0 ≤ M₀) (hM : M ∈ dyadicMenu M₀ J) :
    M₀ ≤ M := by
  obtain ⟨j,rfl⟩ := mem_dyadicMenu.mp hM
  exact le_mul_of_one_le_left hM₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

def dyadicMenuMax (M₀ : ℝ) (J : ℕ+) : ℝ := 2^((J : ℕ)-1)*M₀

theorem upper_bound_dyadicMenu {M₀ M : ℝ} {J : ℕ+} (hM₀ : 0 ≤ M₀)
    (hM : M ∈ dyadicMenu M₀ J) : M ≤ dyadicMenuMax M₀ J := by
  obtain ⟨j,rfl⟩ := mem_dyadicMenu.1 hM
  have hj : j.val ≤ (J : ℕ)-1 := by have h := j.isLt; omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) hM₀

theorem good_joint_dyadic_tail_level {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {r k : ℕ} (X : Fin r → Ω → ℝ) (U : Fin k → Ω → ℝ) (β M₀ A : ℝ) (J : ℕ+)
    (hM₀ : 0 < M₀)
    (hX : ∀ a, Measurable (fun ω => max (-(X a ω/β)) 0))
    (hiX : ∀ a, Integrable (fun ω => max (-(X a ω/β)) 0) Q)
    (hU : ∀ b, Measurable (U b)) (hiU : ∀ b, Integrable (U b) Q)
    (hU0 : ∀ b ω, 0 ≤ U b ω)
    (hmean : (∑ a, ∫ ω, max (-(X a ω/β)) 0 ∂Q)+(∑ b, ∫ ω, U b ω ∂Q) ≤ A) :
    ∃ M ∈ dyadicMenu M₀ J,
      M*((∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal)+
        ∑ b, (Q {ω | M < U b ω}).toReal) ≤ 2*A/(J : ℝ) := by
  let W : Fin (r+k) → Ω → ℝ := Fin.addCases (fun a ω => max (-(X a ω/β)) 0) U
  have hW : ∀ a, Measurable (W a) := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro i; simpa only [W,Fin.addCases_left] using hX i
    · intro i; simpa only [W,Fin.addCases_right] using hU i
  have hiW : ∀ a, Integrable (W a) Q := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro i; simpa only [W,Fin.addCases_left] using hiX i
    · intro i; simpa only [W,Fin.addCases_right] using hiU i
  have hW0 : ∀ a ω, 0 ≤ W a ω := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro i ω; simp only [W,Fin.addCases_left]; exact le_max_right _ _
    · intro i ω; simpa only [W,Fin.addCases_right] using hU0 i ω
  have hbudget : (∑ a, ∫ ω, W a ω ∂Q) ≤ A := by
    simpa only [W,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right] using hmean
  obtain ⟨j,hj⟩ := P4.good_dyadic_level Q W J hM₀ hW hiW hW0 hbudget
  refine ⟨2 ^ j.val*M₀,mem_dyadicMenu.mpr ⟨j,rfl⟩,?_⟩
  simpa only [W,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right] using hj

end AhlbergHoffman.Strict.R415.P7
