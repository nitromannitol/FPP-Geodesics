/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.MeasurableWitnessSelection
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ClosedWordTestsForLines
public import AhlbergHoffman.Ordinary.Obligations.BothArms.GradientAlongLine
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopes
public import AhlbergHoffman.Bigeo.Part1.KonigProjAux
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Bigeo.Core.Paths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.MarkedMeasureFatouAux

/-- The line conditions before imposing the two confinement events. -/
def Witness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (n₀ : ℕ) (I : Set ℤ)
    (δ : ℝ) (M : ℕ) (ω : Config) (q : ℤ → ℤ × ℤ) : Prop :=
  Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = 0 ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
    (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
      (M : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))

theorem measurableSet_exists_witness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ))
    (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (M : ℕ) :
    MeasurableSet {ω : Config | ∃ q, Witness μ J n₀ I δ M ω q} := by
  classical
  let F := fun (i₁ : ℤ) (ω : Config) => {ξ : ℕ → Fin 4 × Fin 4 |
    Function.Injective (Bigeo.Part2.decode 0 ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode 0 ξ) ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (Bigeo.Part2.decode 0 ξ j - 0)) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane (Bigeo.Part2.decode 0 ξ (-(j : ℤ)) - 0)) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (0 + (i, 0))
      (Bigeo.Part2.decode 0 ξ (-(N : ℤ))) (Bigeo.Part2.decode 0 ξ N)) ∧
    (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ, (M : ℝ) * δ ≤ passExcess ω (0 + (i, 0))
      (Bigeo.Part2.decode 0 ξ (-(N : ℤ))) (Bigeo.Part2.decode 0 ξ N)) ∧
    (∀ e ∈ (∅ : Set Edge), ∀ m : ℕ, m < 0 →
      (e : Sym2 (ℤ × ℤ)) ≠ s(Bigeo.Part2.decode 0 ξ (m : ℤ), Bigeo.Part2.decode 0 ξ ((m : ℤ) + 1)) ∧
      (e : Sym2 (ℤ × ℤ)) ≠ s(Bigeo.Part2.decode 0 ξ (-(m : ℤ)), Bigeo.Part2.decode 0 ξ (-(m : ℤ) - 1)))}
  have hm : ∀ i₁, MeasurableSet {ω | (F i₁ ω).Nonempty} := by
    intro i₁
    obtain ⟨E, hE, he⟩ := isFClosed_setOf_isWitness μ J 0 n₀ I δ ((M : ℝ) * δ) i₁ ∅ 0
    have he' : ∀ ω, F i₁ ω = {ξ | ∀ k, ω ∈ E k (fun i => ξ i)} := he
    simpa only [he'] using Bigeo.Part1.measurableSet_nonempty_aux hE
  have heq : {ω : Config | ∃ q, Witness μ J n₀ I δ M ω q} =
      ⋃ i₁ : ℤ, {ω | (F i₁ ω).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨q, hq, hb, h0, hg, hd, i₁, he⟩
      obtain ⟨ξ, hξ⟩ := Bigeo.Part2.exists_code ((Bigeo.Part2.isBigeodesic_iff ω q).1 hb).1
      rw [h0] at hξ
      subst q
      exact ⟨i₁, ξ, hq, hb, hg, hd, he, by simp⟩
    · rintro ⟨i₁, ξ, hq, hb, hg, hd, he, _⟩
      exact ⟨Bigeo.Part2.decode 0 ξ, hq, hb, Bigeo.Part2.decode_zero _ _, hg, hd, i₁, he⟩
  rw [heq]
  exact MeasurableSet.iUnion hm

/-- The first coordinate of the limiting differential of the forward arm. -/
noncomputable def coefficient (μ : PlaneNorm) (q : ℤ → ℤ × ℤ) : ℝ :=
  limsup (fun j : ℕ => fderiv ℝ (⇑μ.1) (toPlane (q j - q 0)) (!₂[1, 0])) atTop

theorem measurable_coefficient (μ : PlaneNorm) (qs : Config → ℤ → ℤ × ℤ)
    (hqs : ∀ i, Measurable fun ω => qs ω i) : Measurable fun ω => coefficient μ (qs ω) := by
  apply Measurable.limsup
  intro j
  exact (measurable_of_countable (fun x : ℤ × ℤ =>
    fderiv ℝ (⇑μ.1) (toPlane x) (!₂[1, 0]))).comp ((hqs j).sub (hqs 0))

theorem ae_witness_slope (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφ : ContinuousOn φ (Icc lo hi))
    (he₁ : ∀ s ∈ Icc lo hi, φ s (!₂[1, 0]) = s)
    (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (M : ℕ) :
    ∀ᵐ ω ∂P, ∀ q, Witness μ (φ '' Icc lo hi) n₀ I δ M ω q →
      coefficient μ q ∈ Icc lo hi ∧
      BusemannLinearTo ω (fun j : ℕ => q j) (φ (coefficient μ q)) ∧
      BusemannLinearTo ω (fun j : ℕ => q (-(j : ℤ))) (-φ (coefficient μ q)) ∧
      dir (fun j : ℕ => q j) ⊆ contactArc μ (φ (coefficient μ q)) ∧
      dir (fun j : ℕ => q (-(j : ℤ))) ⊆ contactArc μ (-φ (coefficient μ q)) := by
  filter_upwards [ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ] with ω hω q hq
  obtain ⟨hp, hb, h0, hg, _⟩ := hq
  obtain ⟨ρ, hρ, hl, hd⟩ := hω (q 0) _ (Bigeo.upperArm_mem_rays hb) (Bigeo.injective_upperArm hp)
  obtain ⟨ρ', hρ', hl', hd'⟩ := hω (q 0) _ (Bigeo.lowerArm_mem_rays hb) (Bigeo.injective_lowerArm hp)
  have hn : ρ' = -ρ := eq_neg_of_add_eq_zero_right (add_eq_zero_of_isBigeodesic ω q hb ρ ρ' hl hl')
  subst ρ'
  have ht : Tendsto (fun j : ℕ => fderiv ℝ (⇑μ.1) (toPlane (q j - q 0))) atTop (𝓝 ρ) := by
    rw [tendsto_def]
    intro V hV
    obtain ⟨n, hn⟩ := eventually_fderiv_mem_of_directions μ
      (Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ) q hp ρ hρ hd hd' V hV
    exact eventually_atTop.2 ⟨n, fun j hj => (hn j hj).1⟩
  have hm : ρ ∈ φ '' Icc lo hi :=
    ((isCompact_Icc.image_of_continuousOn hφ).isClosed).mem_of_tendsto ht
      (eventually_atTop.2 ⟨n₀, fun j hj => by simpa only [h0] using (hg j hj).1⟩)
  obtain ⟨s, hs, rfl⟩ := hm
  have hc : coefficient μ q = s := by
    exact ((continuous_eval_const (!₂[1, 0])).tendsto (φ s) |>.comp ht).limsup_eq.trans (he₁ s hs)
  rw [hc]
  exact ⟨hs, hl, hl', hd, hd'⟩

end AhlbergHoffman.Ordinary.MarkedMeasureFatouAux
