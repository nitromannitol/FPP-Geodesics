/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# Chord estimates for the marked contour

The profile formula on a gap bounds its scaled
height above the crossing level by twice the crossing edge passage time.
Subtracting two heights gives the chord estimate; additivity gives the bound
at the opposite endpoint.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedDriftAux

theorem nearest_parameters_mem {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    (ξ : MarkedState D)
    (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
    (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) :
    tMinus C J O ξ.ω ξ.ρ ξ.t hl ∈ Icc 0 (D.L ξ.ω ξ.ρ) ∧
    tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ Icc 0 (D.L ξ.ω ξ.ρ) := by
  have h₁ := (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).2
  have h₂ := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).2
  exact ⟨⟨h₁.1, h₁.2.trans ξ.time_window.2.le⟩,
    ⟨ξ.time_window.1.le.trans h₂.1, h₂.2⟩⟩

theorem marked_chord_bound {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    (ξ : MarkedState D) (hg : ξ.t ∈ D.goodTimes ξ.ω ξ.ρ)
    (hb : ∀ u ∈ Icc 0 (D.L ξ.ω ξ.ρ), Additive (D.b ξ.ω ξ.ρ u) ∧
      (∀ x y, |D.b ξ.ω ξ.ρ u x y| ≤ (passageTime ξ.ω x y : ℝ)))
    (hgap : ∀ l r : ℝ, (l = 0 ∨ l ∈ varNodes C J O ξ.ω ξ.ρ) →
      (r = D.L ξ.ω ξ.ρ ∨ r ∈ varNodes C J O ξ.ω ξ.ρ) → l < r →
      Ioo l r ⊆ Ioo 0 (D.L ξ.ω ξ.ρ) \ varNodes C J O ξ.ω ξ.ρ →
      ∀ t ∈ Ioo l r ∩ D.goodTimes ξ.ω ξ.ρ, ∀ x,
        Profile (D.bAt ξ.ρ) ξ.ω t x = (D.b ξ.ω ξ.ρ r 0 x - D.b ξ.ω ξ.ρ l 0 x) / (r - l))
    (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
    (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m n : ℤ) :
    |D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ n) (markedXMinus D ξ m) -
      D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ n) (markedXMinus D ξ m)| ≤
      2 * max (passageTime ξ.ω (markedXMinus D ξ m) (markedXPlus D ξ m) : ℝ)
        (passageTime ξ.ω (markedXMinus D ξ n) (markedXPlus D ξ n) : ℝ) := by
  let l := tMinus C J O ξ.ω ξ.ρ ξ.t hl
  let r := tPlus D C J O ξ.ω ξ.ρ ξ.t hu
  have hlm := tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl
  have hrm := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu
  obtain ⟨hlI, hrI⟩ := nearest_parameters_mem ξ hl hu
  have hmax : 0 ≤ max (passageTime ξ.ω (markedXMinus D ξ m) (markedXPlus D ξ m) : ℝ)
      (passageTime ξ.ω (markedXMinus D ξ n) (markedXPlus D ξ n) : ℝ) :=
    (NNReal.coe_nonneg _).trans (le_max_left _ _)
  by_cases htK : ξ.t ∈ varNodes C J O ξ.ω ξ.ρ
  · have el : l = ξ.t := le_antisymm hlm.2.2
      (le_tMinus C J O ξ.ω ξ.ρ ξ.t hl ⟨htK, ξ.time_window.1.le, le_rfl⟩)
    have er : r = ξ.t := le_antisymm
      (tPlus_le D C J O ξ.ω ξ.ρ ξ.t hu ⟨htK, le_rfl, ξ.time_window.2.le⟩) hrm.2.1
    change |D.b ξ.ω ξ.ρ r _ _ - D.b ξ.ω ξ.ρ l _ _| ≤ _
    rw [el, er, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) hmax
  · have hlt : l < ξ.t := lt_of_le_of_ne hlm.2.2 (fun e => htK (e ▸ hlm.1))
    have htr : ξ.t < r := lt_of_le_of_ne hrm.2.1 (fun e => htK (e.symm ▸ hrm.1))
    have hΔ : 0 < r - l := sub_pos.mpr (hlt.trans htr)
    have hempty : Ioo l r ⊆ Ioo 0 (D.L ξ.ω ξ.ρ) \ varNodes C J O ξ.ω ξ.ρ := by
      intro u hu'
      refine ⟨⟨hlI.1.trans_lt hu'.1, hu'.2.trans_le hrI.2⟩, ?_⟩
      intro huK
      rcases le_total u ξ.t with h | h
      · exact (not_le.mpr hu'.1) (le_tMinus C J O ξ.ω ξ.ρ ξ.t hl ⟨huK, hlI.1.trans hu'.1.le, h⟩)
      · exact (not_le.mpr hu'.2) (tPlus_le D C J O ξ.ω ξ.ρ ξ.t hu ⟨huK, h, hu'.2.le.trans hrI.2⟩)
    have hprof := hgap l r (Or.inr hlm.1) (Or.inr hrm.1) (hlt.trans htr) hempty ξ.t ⟨⟨hlt, htr⟩, hg⟩
    have hchord : ∀ x y, D.b ξ.ω ξ.ρ r x y - D.b ξ.ω ξ.ρ l x y =
        (r - l) * (Profile (D.bAt ξ.ρ) ξ.ω ξ.t y - Profile (D.bAt ξ.ρ) ξ.ω ξ.t x) := by
      intro x y
      rw [hprof x, hprof y, (hb r hrI).1.eq_sub x y, (hb l hlI).1.eq_sub x y]
      field_simp
      ring
    have key : ∀ k : ℤ, 0 < (r - l) * (Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ k) - ξ.s) ∧
        (r - l) * (Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ k) - ξ.s) <
          2 * (passageTime ξ.ω (markedXMinus D ξ k) (markedXPlus D ξ k) : ℝ) := by
      intro k
      obtain ⟨h₁, h₂⟩ := profile_markedXPlus_lt_lt_markedXMinus ξ k
      refine ⟨mul_pos hΔ (sub_pos.mpr h₂), ?_⟩
      have e := hchord (markedXPlus D ξ k) (markedXMinus D ξ k)
      have d₁ := (hb r hrI).2 (markedXPlus D ξ k) (markedXMinus D ξ k)
      have d₂ := (hb l hlI).2 (markedXPlus D ξ k) (markedXMinus D ξ k)
      rw [Shape.passageTime_symm ξ.ω (markedXPlus D ξ k) (markedXMinus D ξ k)] at d₁ d₂
      have h₃ := mul_lt_mul_of_pos_left
        (sub_lt_sub_left h₁ (Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ k))) hΔ
      have h₄ := le_abs_self (D.b ξ.ω ξ.ρ r (markedXPlus D ξ k) (markedXMinus D ξ k))
      have h₅ := neg_abs_le (D.b ξ.ω ξ.ρ l (markedXPlus D ξ k) (markedXMinus D ξ k))
      linarith only [e, d₁, d₂, h₃, h₄, h₅]
    obtain ⟨hm₁, hm₂⟩ := key m
    obtain ⟨hn₁, hn₂⟩ := key n
    have e := hchord (markedXMinus D ξ n) (markedXMinus D ξ m)
    have e' : D.b ξ.ω ξ.ρ r (markedXMinus D ξ n) (markedXMinus D ξ m) -
        D.b ξ.ω ξ.ρ l (markedXMinus D ξ n) (markedXMinus D ξ m) =
        (r - l) * (Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ m) - ξ.s) -
        (r - l) * (Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ n) - ξ.s) := by rw [e]; ring
    change |D.b ξ.ω ξ.ρ r _ _ - D.b ξ.ω ξ.ρ l _ _| ≤ _
    rw [e', abs_le]
    have h₁ := le_max_left (passageTime ξ.ω (markedXMinus D ξ m) (markedXPlus D ξ m) : ℝ)
      (passageTime ξ.ω (markedXMinus D ξ n) (markedXPlus D ξ n) : ℝ)
    have h₂ := le_max_right (passageTime ξ.ω (markedXMinus D ξ m) (markedXPlus D ξ m) : ℝ)
      (passageTime ξ.ω (markedXMinus D ξ n) (markedXPlus D ξ n) : ℝ)
    constructor <;> linarith only [hm₁, hm₂, hn₁, hn₂, h₁, h₂]

end MarkedDriftAux

theorem Route.F844 (hF711 : Stmt.F711) (hF712 : Stmt.F712) (hF716 : Stmt.F716) : Stmt.F844 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD G _
  filter_upwards [hF711 P hP hμ hQ hC hJ hO Ms Xb D hD,
    hF712 P hP hμ hQ hC hJ hO Ms Xb D hD,
    hF716 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hb he hg
  intro ξ hξ hSigma
  subst ω
  have hρ := hSigma.2.1
  have hb' : ∀ u ∈ Icc 0 (D.L ξ.ω ξ.ρ), Additive (D.b ξ.ω ξ.ρ u) ∧
      (∀ x y, |D.b ξ.ω ξ.ρ u x y| ≤ (passageTime ξ.ω x y : ℝ)) :=
    fun u hu => ⟨(hb ξ.ρ hρ u hu).1, (hb ξ.ρ hρ u hu).2.1⟩
  have hchord := MarkedDriftAux.marked_chord_bound ξ hSigma.2.2 hb'
    (fun l r hl hr hlt hs t ht => (hg ξ.ρ hρ l r hl hr hlt hs t ht).1)
  refine ⟨hchord, ?_⟩
  intro ι hl hu Mm N hMm h₀ hN hsmall
  obtain ⟨hlI, huI⟩ := MarkedDriftAux.nearest_parameters_mem ξ hl hu
  have href : Additive (refCocycle O ι ξ.ρ ξ.ω) ∧
      (∀ x y, |refCocycle O ι ξ.ρ ξ.ω x y| ≤ (passageTime ξ.ω x y : ℝ)) := by
    cases ι
    · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hρ).2] using
        hb' (D.L ξ.ω ξ.ρ) ⟨ξ.time_window.1.le.trans ξ.time_window.2.le, le_rfl⟩
    · simpa only [refCocycle, ite_true, ← (he ξ.ρ hρ).1] using
        hb' 0 ⟨le_rfl, ξ.time_window.1.le.trans ξ.time_window.2.le⟩
  have hc' := (hchord hl hu (-(N : ℤ)) 0).trans
    (mul_le_mul_of_nonneg_left (max_le hN h₀) (by norm_num : (0 : ℝ) ≤ 2))
  have ha := href.1 (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))
  have hbadd := (hb' _ hlI).1 (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))
  have hd₁ := (href.2 (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))).trans hN
  have hd₂ := ((hb' _ hlI).2 (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))).trans hN
  constructor
  · linarith only [hsmall, hMm]
  · rw [ha, hbadd]
    have heq : refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) +
        refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ))) -
        (D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) +
        D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))) =
        (refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))) +
        (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))) +
        (refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ))) -
        D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ)))) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by
      have h := abs_add_le
        (refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) - D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))))
        (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) - D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))))
      have hd := (abs_sub _ _).trans (add_le_add hd₁ hd₂)
      linarith only [hsmall, hc', h, hd])

end AhlbergHoffman.A2.PartF
