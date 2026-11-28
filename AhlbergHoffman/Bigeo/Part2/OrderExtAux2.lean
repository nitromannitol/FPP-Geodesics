/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.OrderExtAux
public import AhlbergHoffman.Bigeo.Part2.BinSepAux
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Helpers: compactness of the strictly upper labels
-/

@[expose] public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm}

local notation "⟪" a ", " b "⟫" => (inner ℝ a b : ℝ)

/-- A uniform lower bound for the `e₂`-components of all contact directions on a compact order interval. -/
theorem exists_lower_bound (F : R418.Frame) {a b : Plane →L[ℝ] ℝ} (ha : -μ.1 F.e₁ < a F.e₁)
    (hb : b F.e₁ < μ.1 F.e₁) :
    ∃ c > 0, ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ → (∃ d ∈ contactArc μ ρ, 0 < ⟪F.e₂, d⟫) →
      a F.e₁ ≤ ρ F.e₁ → ρ F.e₁ ≤ b F.e₁ → ∀ d ∈ contactArc μ ρ, c ≤ ⟪F.e₂, d⟫ := by
  set K : Set ((Plane →L[ℝ] ℝ) × Plane × Plane) :=
    {x | IsSupporting μ x.1 ∧ ‖x.2.1‖ = 1 ∧ μ.1 x.2.1 = x.1 x.2.1 ∧ ‖x.2.2‖ = 1 ∧
      μ.1 x.2.2 = x.1 x.2.2 ∧ 0 ≤ ⟪F.e₂, x.2.2⟫ ∧ a F.e₁ ≤ x.1 F.e₁ ∧ x.1 F.e₁ ≤ b F.e₁} with hK
  have hSc : IsCompact {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} := Convex.isCompact_setOf_isSupporting μ.2
  have hKc : IsCompact K := by
    refine (hSc.prod ((isCompact_sphere (0 : Plane) 1).prod (isCompact_sphere (0 : Plane) 1))).of_isClosed_subset
      ?_ ?_
    · have c1 : Continuous fun x : (Plane →L[ℝ] ℝ) × Plane × Plane => x.1 := continuous_fst
      have h1 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | IsSupporting μ x.1} :=
        (Convex.isClosed_setOf_isSupporting μ.2).preimage continuous_fst
      have h2 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | ‖x.2.1‖ = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | μ.1 x.2.1 = x.1 x.2.1} :=
        isClosed_eq ((Convex.continuous_seminorm μ.1).comp (by fun_prop)) (continuous_fst.clm_apply (by fun_prop))
      have h4 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | ‖x.2.2‖ = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have h5 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | μ.1 x.2.2 = x.1 x.2.2} :=
        isClosed_eq ((Convex.continuous_seminorm μ.1).comp (by fun_prop)) (continuous_fst.clm_apply (by fun_prop))
      have h6 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | 0 ≤ ⟪F.e₂, x.2.2⟫} :=
        isClosed_le continuous_const (by fun_prop)
      have h7 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | a F.e₁ ≤ x.1 F.e₁} :=
        isClosed_le continuous_const (continuous_fst.clm_apply continuous_const)
      have h8 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane × Plane | x.1 F.e₁ ≤ b F.e₁} :=
        isClosed_le (continuous_fst.clm_apply continuous_const) continuous_const
      simp only [hK, ofPred_and]
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
    · rintro x ⟨h1, h2, -, h4, -⟩
      exact ⟨h1, by simpa using h2, by simpa using h4⟩
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne
      (f := fun x : (Plane →L[ℝ] ℝ) × Plane × Plane => ⟪F.e₂, x.2.1⟫) (by fun_prop)
    obtain ⟨hs, hn1, hc1, hn2, hc2, hnn, hl, hu⟩ := hx₀
    have hint : -μ.1 F.e₁ < x₀.1 F.e₁ ∧ x₀.1 F.e₁ < μ.1 F.e₁ := ⟨by linarith, by linarith⟩
    have hd'pos : 0 < ⟪F.e₂, x₀.2.2⟫ := by
      rcases eq_or_lt_of_le hnn with h | h
      · exfalso
        have hv0 : x₀.2.2 ≠ 0 := by rintro h0; rw [h0] at hn2; simp at hn2
        rcases horiz_of_contact F hc2 hv0 h.symm with h' | h' <;> linarith [hint.1, hint.2]
      · exact h
    have hall := all_up_of_mem (F := F) hs ⟨x₀.2.2, ⟨hn2, hc2⟩, hd'pos⟩ hint.1 hint.2
    have hm0 : 0 < ⟪F.e₂, x₀.2.1⟫ := hall _ ⟨hn1, hc1⟩
    refine ⟨_, hm0, fun ρ hρ hup hl' hu' d hd => ?_⟩
    obtain ⟨d', hd', hpos⟩ := hup
    exact hmin (a := (ρ, d, d')) ⟨hρ, hd.1, hd.2, hd'.1, hd'.2, hpos.le, hl', hu'⟩
  · refine ⟨1, one_pos, fun ρ hρ hup hl' hu' d hd => ?_⟩
    obtain ⟨d', hd', hpos⟩ := hup
    exact absurd ⟨(ρ, d, d'), hρ, hd.1, hd.2, hd'.1, hd'.2, hpos.le, hl', hu'⟩ hne

/-- Supporting functionals near a strictly upper one have an upward contact direction. -/
theorem exists_eps_upper (F : R418.Frame) {ρ₂ : Plane →L[ℝ] ℝ}
    (hall : ∀ d ∈ contactArc μ ρ₂, 0 < ⟪F.e₂, d⟫) :
    ∃ ε > 0, ∀ q : Plane →L[ℝ] ℝ, IsSupporting μ q → ‖q - ρ₂‖ < ε →
      ∃ d ∈ contactArc μ q, 0 < ⟪F.e₂, d⟫ := by
  set K : Set ((Plane →L[ℝ] ℝ) × Plane) :=
    {x | IsSupporting μ x.1 ∧ ‖x.2‖ = 1 ∧ μ.1 x.2 = x.1 x.2 ∧ ⟪F.e₂, x.2⟫ ≤ 0} with hK
  have hSc : IsCompact {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} := Convex.isCompact_setOf_isSupporting μ.2
  have hKc : IsCompact K := by
    refine (hSc.prod (isCompact_sphere (0 : Plane) 1)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane | IsSupporting μ x.1} :=
        (Convex.isClosed_setOf_isSupporting μ.2).preimage continuous_fst
      have h2 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane | ‖x.2‖ = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane | μ.1 x.2 = x.1 x.2} :=
        isClosed_eq ((Convex.continuous_seminorm μ.1).comp continuous_snd) (continuous_fst.clm_apply continuous_snd)
      have h4 : IsClosed {x : (Plane →L[ℝ] ℝ) × Plane | ⟪F.e₂, x.2⟫ ≤ 0} :=
        isClosed_le (by fun_prop) continuous_const
      simp only [hK, ofPred_and]
      exact h1.inter (h2.inter (h3.inter h4))
    · rintro x ⟨h1, h2, -⟩
      exact ⟨h1, by simpa using h2⟩
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne
      (f := fun x : (Plane →L[ℝ] ℝ) × Plane => ‖x.1 - ρ₂‖) (by fun_prop)
    have hm : 0 < ‖x₀.1 - ρ₂‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (x₀.1 - ρ₂)) with h | h
      · exfalso
        have : x₀.1 = ρ₂ := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
        obtain ⟨-, hn, hc, hle⟩ := hx₀
        have := hall x₀.2 ⟨hn, by rw [← this]; exact hc⟩
        linarith
      · exact h
    refine ⟨_, hm, fun q hq hlt => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨d, hd⟩ := (Convex.IsSupporting.contactArc_nonempty hq)
    exact absurd (hmin (a := (q, d)) ⟨hq, hd.1, hd.2, hno d hd⟩) (not_le.2 hlt)
  · refine ⟨1, one_pos, fun q hq _ => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨d, hd⟩ := (Convex.IsSupporting.contactArc_nonempty hq)
    exact hne ⟨(q, d), hq, hd.1, hd.2, hno d hd⟩

end AhlbergHoffman.Bigeo.Part2
