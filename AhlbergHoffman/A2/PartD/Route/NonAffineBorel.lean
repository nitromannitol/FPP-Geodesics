/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.R418.Rayb.Busemann
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Busemann limits, the affine scale and the affine event are Borel

Proofs `measurable_busemannVersion_proof`, `isBusemann_busemannVersion_proof`, `measurable_affineLambda_proof`,
`measurableSet_affineEvent_proof` of the corresponding statements.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem nab_measurable_T (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (x : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω => (passageTime ω x (H ω 0 k) : ℝ) := by
  have hf : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
  exact hf.comp (measurable_id.prodMk (hHm 0 k))

private theorem nab_measurable_diff (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (x y : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω => (passageTime ω x (H ω 0 k) : ℝ) - (passageTime ω y (H ω 0 k) : ℝ) :=
  (nab_measurable_T H hHm x k).sub (nab_measurable_T H hHm y k)

theorem measurable_busemannVersion_proof (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (x y : ℤ × ℤ) :
    Measurable fun ω => busemannVersion H ω x y :=
  Measurable.limsup fun k => nab_measurable_diff H hHm x y k

private theorem nab_busemannVersion_eq {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} {x y : ℤ × ℤ}
    {c : ℝ} (h : Tendsto (fun k => (passageTime ω x (H ω 0 k) : ℝ) - (passageTime ω y (H ω 0 k) : ℝ))
      atTop (𝓝 c)) : busemannVersion H ω x y = c :=
  h.limsup_eq

theorem isBusemann_busemannVersion_proof (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) {ω : Config}
    (hH : H ω 0 ∈ rays ω 0) : IsBusemann ω (H ω 0) (busemannVersion H ω) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hH.2
  intro x y
  rw [nab_busemannVersion_eq (hB x y)]
  exact hB x y

theorem measurable_affineLambda_proof (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ)
    (hΔ : 0 < (b - a) (toPlane w₀)) :
    Measurable (affineLambda a b H L w₀ hL hΔ) := by
  unfold affineLambda
  refine measurable_ereal_toReal.comp (Measurable.max measurable_const (Measurable.min measurable_const
    (Measurable.limsup fun m => ?_)))
  exact measurable_coe_real_ereal.comp
    (((measurable_busemannVersion_proof H hHm _ _).sub_const _).div_const _)

private theorem nab_toPlane_smul (n : ℕ) (w : ℤ × ℤ) : toPlane (n • w) = (n : ℝ) • toPlane w := by
  ext i
  fin_cases i <;> simp [toPlane]

private theorem nab_smul_mem_box {w : ℤ × ℤ} (hw : w ∈ boxFinset 3) (n : ℕ) :
    n • w ∈ boxFinset (3 * n) := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hw ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  have e1 : (n • w).1 = (n : ℤ) * w.1 := by simp
  have e2 : (n • w).2 = (n : ℤ) * w.2 := by simp
  rw [e1, e2]
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  push_cast at h1 h2 h3 h4 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

private theorem nab_diff_smul (a b : Plane →L[ℝ] ℝ) (n : ℕ) (w : ℤ × ℤ) :
    (b - a) (toPlane (n • w)) = (n : ℝ) * (b - a) (toPlane w) := by
  rw [nab_toPlane_smul, map_smul, smul_eq_mul]

/-- Key identification of `affineLambda` when the scales `L m` are not eventually zero. -/
private theorem nab_affineLambda_eq (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ) (hw₀ : w₀ ∈ boxFinset 3) (hΔ : 0 < (b - a) (toPlane w₀))
    {ω : Config} {Λ : ℝ} (hΛ : Λ ∈ Icc (0 : ℝ) 1) (hfreq : ∃ᶠ m in atTop, L m ≠ 0)
    (ht : Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ))
        atTop (𝓝 0)) :
    affineLambda a b H L w₀ hL hΔ ω = Λ := by
  set Δ := (b - a) (toPlane w₀) with hΔdef
  set s : ℕ → ℝ := fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) with hs
  set t : ℕ → ℝ := fun m => (busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀))) /
    ((L m : ℝ) * Δ) with htdef
  -- the pointwise bound
  have hbd : ∀ m, L m ≠ 0 → |t m - Λ| ≤ s m / (L m : ℝ) / Δ := by
    intro m hm
    have hLpos : (0 : ℝ) < L m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hle : |busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀)) -
        Λ * (b - a) (toPlane (L m • w₀))| ≤ s m :=
      le_ciSup (f := fun z : (boxFinset (3 * L m) : Set (ℤ × ℤ)) =>
        |busemannVersion H ω 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|)
        (Finite.bddAbove_range _) ⟨L m • w₀, by simpa using nab_smul_mem_box hw₀ (L m)⟩
    rw [nab_diff_smul] at hle
    have : t m - Λ = (busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀)) -
        Λ * ((L m : ℝ) * Δ)) / ((L m : ℝ) * Δ) := by
      simp only [htdef]; field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hLpos hΔ), div_le_div_iff₀ (mul_pos hLpos hΔ) hΔ]
    have h0 : 0 ≤ s m := (abs_nonneg _).trans hle
    calc _ ≤ s m * Δ := mul_le_mul_of_nonneg_right hle hΔ.le
      _ = _ := by field_simp
  have hzero : ∀ m, L m = 0 → t m = 0 := by
    intro m hm; simp [htdef, hm]
  have hlim : Tendsto (fun m => s m / (L m : ℝ)) atTop (𝓝 0) := ht
  have hlim' : Tendsto (fun m => s m / (L m : ℝ) / Δ) atTop (𝓝 0) := by
    simpa using hlim.div_const Δ
  have hU : limsup (fun m => ((t m : ℝ) : EReal)) atTop = (Λ : EReal) := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      have hr1' : Λ < r := by exact_mod_cast hr1
      refine le_trans (limsup_le_of_le (by isBoundedDefault) ?_) hr2.le
      filter_upwards [hlim'.eventually (gt_mem_nhds (sub_pos.2 hr1'))] with m hm
      refine EReal.coe_le_coe_iff.2 ?_
      by_cases h0 : L m = 0
      · rw [hzero m h0]; linarith [hΛ.1]
      · have := (abs_le.1 (hbd m h0)).2
        linarith
    · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      have hr2' : r < Λ := by exact_mod_cast hr2
      refine le_trans hr1.le (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
      have hev := hlim'.eventually (gt_mem_nhds (sub_pos.2 hr2'))
      refine (hfreq.and_eventually hev).mono ?_
      rintro m ⟨h0, hm⟩
      refine EReal.coe_le_coe_iff.2 ?_
      have := (abs_le.1 (hbd m h0)).1
      linarith
  unfold affineLambda
  have : (limsup (fun m => (((busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀))) /
      ((L m : ℝ) * (b - a) (toPlane w₀)) : ℝ) : EReal)) atTop) = (Λ : EReal) := hU
  rw [this, min_eq_right (show (Λ : EReal) ≤ 1 by exact_mod_cast hΛ.2),
    max_eq_right (show (0 : EReal) ≤ Λ by exact_mod_cast hΛ.1), EReal.toReal_coe]

/-- Pointwise content of the event: `Busemann` and the affine estimate with `affineLambda`. -/
private theorem nab_event_content (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ) (hw₀ : w₀ ∈ boxFinset 3) (hΔ : 0 < (b - a) (toPlane w₀))
    {ω : Config} (hω : ω ∈ affineEvent a b H L) :
    IsBusemann ω (H ω 0) (busemannVersion H ω) ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |busemannVersion H ω 0 z - a (toPlane z) - affineLambda a b H L w₀ hL hΔ ω * (b - a) (toPlane z)|) /
          (L m : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Λ, hΛ, B, hB, ht⟩ := hω
  have hBe : ∀ x y, busemannVersion H ω x y = B x y := fun x y => nab_busemannVersion_eq (hB x y)
  have hBu : busemannVersion H ω = B := by funext x y; exact hBe x y
  refine ⟨hBu ▸ hB, ?_⟩
  by_cases hfreq : ∃ᶠ m in atTop, L m ≠ 0
  · have ht' : Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ))
        atTop (𝓝 0) := by simpa [hBu] using ht
    rw [nab_affineLambda_eq a b H L hL w₀ hw₀ hΔ hΛ hfreq ht']
    exact ht'
  · have hev : ∀ᶠ m in atTop, L m = 0 := by
      simpa [Filter.not_frequently] using hfreq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    simp [hm]

theorem measurableSet_affineEvent_proof (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ)
    (hw₀ : w₀ ∈ boxFinset 3) (hΔ : 0 < (b - a) (toPlane w₀)) :
    MeasurableSet (affineEvent a b H L) ∧ ∀ ω ∈ affineEvent a b H L,
      IsBusemann ω (H ω 0) (busemannVersion H ω) ∧ affineLambda a b H L w₀ hL hΔ ω ∈ Icc (0 : ℝ) 1 ∧
        Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - affineLambda a b H L w₀ hL hΔ ω * (b - a) (toPlane z)|) /
            (L m : ℝ)) atTop (𝓝 0) := by
  have hmem : ∀ ω, affineLambda a b H L w₀ hL hΔ ω ∈ Icc (0 : ℝ) 1 := fun ω =>
    ⟨EReal.toReal_nonneg (le_max_left _ _), by
      have hb : max (0 : EReal) (min 1 (limsup (fun m =>
        (((busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀))) /
        ((L m : ℝ) * (b - a) (toPlane w₀)) : ℝ) : EReal)) atTop)) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      have ht := EReal.toReal_le_toReal hb
        (ne_of_gt (lt_of_lt_of_le (by simp) (le_max_left _ _))) (EReal.coe_ne_top (1 : ℝ))
      simpa only [affineLambda, EReal.toReal_one] using ht⟩
  refine ⟨?_, fun ω hω => ?_⟩
  · set E1 : Set Config := {ω | ∀ x y, ∃ c, Tendsto (fun k =>
      (passageTime ω x (H ω 0 k) : ℝ) - (passageTime ω y (H ω 0 k) : ℝ)) atTop (𝓝 c)} with hE1
    set E2 : Set Config := {ω | Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |busemannVersion H ω 0 z - a (toPlane z) - affineLambda a b H L w₀ hL hΔ ω * (b - a) (toPlane z)|) /
          (L m : ℝ)) atTop (𝓝 0)} with hE2
    have h1 : MeasurableSet E1 := by
      have : E1 = ⋂ x, ⋂ y, {ω | ∃ c, Tendsto (fun k =>
          (passageTime ω x (H ω 0 k) : ℝ) - (passageTime ω y (H ω 0 k) : ℝ)) atTop (𝓝 c)} := by
        ext ω; simp [hE1]
      rw [this]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
        measurableSet_exists_tendsto fun k => nab_measurable_diff H hHm x y k
    have h2 : MeasurableSet E2 := by
      have := measurableSet_tendsto_fun (l := atTop) (g := fun _ : Config => (0 : ℝ))
        (f := fun m ω => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - affineLambda a b H L w₀ hL hΔ ω * (b - a) (toPlane z)|) /
            (L m : ℝ)) (fun m => ?_) measurable_const
      · exact this
      · refine Measurable.div_const (Measurable.iSup fun z => ?_) _
        exact continuous_abs.measurable.comp (((measurable_busemannVersion_proof H hHm _ _).sub_const _).sub
          ((measurable_affineLambda_proof a b H hHm L hL w₀ hΔ).mul_const _))
    have hEq : affineEvent a b H L = E1 ∩ E2 := by
      ext ω
      constructor
      · intro hω
        obtain ⟨hB, ht⟩ := nab_event_content a b H L hL w₀ hw₀ hΔ hω
        exact ⟨fun x y => ⟨_, hB x y⟩, ht⟩
      · rintro ⟨h1, h2⟩
        have hB : IsBusemann ω (H ω 0) (busemannVersion H ω) := by
          intro x y
          obtain ⟨c, hc⟩ := h1 x y
          rw [nab_busemannVersion_eq hc]; exact hc
        exact ⟨affineLambda a b H L w₀ hL hΔ ω, hmem ω, busemannVersion H ω, hB, h2⟩
    rw [hEq]; exact h1.inter h2
  · obtain ⟨hB, ht⟩ := nab_event_content a b H L hL w₀ hw₀ hΔ hω
    exact ⟨hB, hmem ω, ht⟩

end AhlbergHoffman.A2.PartD
