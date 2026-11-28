/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux4

/-!
# Helpers for `gainBound_of_increase`: the deterministic gain bound

The almost sure inputs `separated_crossing` and `ae_bigeodesic_labels` enter as `CrossingProp` and
`LabelProp` at the configuration `Y`; the deterministic Part 1 statements `abs_passageTime_sub_le_of_finite`
and `isGeodesic_of_le_of_eq_on` (ray clause) enter as explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The conclusion of P1-34 at one configuration. -/
def CrossingProp (J : Chart μ D₀) (ω : Config) : Prop :=
  (∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y →
        ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
          BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J.r ρq < J.r ρp →
          (∀ n, toPlane (p n) ∈ upperCone J x Hx) → (∀ n, toPlane (q n) ∈ upperCone J y Hy) →
          Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
          ∃ i j : ℕ, p i = q j) ∧
      ∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y →
        ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ lp ∈ J.negArc, ∀ lq ∈ J.negArc,
          BusemannLinearTo ω p lp → BusemannLinearTo ω q lq → J.r lq < J.r lp →
          (∀ n, toPlane (p n) ∈ lowerCone J x Hx) → (∀ n, toPlane (q n) ∈ lowerCone J y Hy) →
          Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
          ∃ i j : ℕ, p i = q j

/-- The conclusion of P1-26 at one configuration. -/
def LabelProp (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω (upperArm g) ρ ∧
        BusemannLinearTo ω (lowerArm g) (-ρ)

theorem gainBound_det
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    (J : Chart μ D₀) (α β : Plane →L[ℝ] ℝ) (hα : α ∈ J.arc) (hβ : β ∈ J.arc)
    (X Y : Config) (hcross : CrossingProp J Y) (hlab : LabelProp μ Y)
    (k y : ℤ × ℤ) (R : ℕ) (Hp Hc b : ℝ) (hk : J.x2 k = J.x2 y)
    (hxy : J.x1 k < J.x1 y) (hle : ∀ e, X e ≤ Y e)
    (hYX : ∀ e : Edge, (∃ w ∈ (e : Sym2 (ℤ × ℤ)), (R : ℝ) < ‖w - k‖) → Y e = X e)
    (hp : ∃ p : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic Y p ∧ p 0 = k ∧
        (∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm p) ρ) ∧
        (∀ n : ℕ, toPlane (upperArm p n) ∈ upperCone J k Hp) ∧
        (∀ n : ℕ, toPlane (lowerArm p n) ∈ lowerCone J k Hp) ∧
        ∃ i j : ℕ, (∀ n ≤ i, ‖upperArm p n - k‖ ≤ R) ∧ (∀ n ≤ j, ‖lowerArm p n - k‖ ≤ R) ∧
          b ≤ ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y e : ℝ) - X e))
    (hup : ∀ g ∈ rays X y, BusemannLinearTo X g α → ∀ n, toPlane (g n) ∈ upperCone J y Hc)
    (hlow : ∀ g ∈ rays X y, BusemannLinearTo X g (-β) → ∀ n, toPlane (g n) ∈ lowerCone J y Hc)
    (hd : max ((R : ℝ) + (R + Hc) / J.s) ((Hp + Hc) / J.s) < J.x1 y - J.x1 k) :
    GainBound X α β y k b := by
  intro g hg hgα h hh hhβ Bg Bh hBg hBh
  obtain ⟨p, hinj, hbig, hp0, ⟨ρ, hρbin, hρlin⟩, hpu, hpl, i, j, hi, hj, hgain⟩ := hp
  have hs := J.s_pos
  have hd1 : (R : ℝ) + (R + Hc) / J.s < J.x1 y - J.x1 k := lt_of_le_of_lt (le_max_left _ _) hd
  have hd2 : (Hp + Hc) / J.s < J.x1 y - J.x1 k := lt_of_le_of_lt (le_max_right _ _) hd
  -- the rays g, h avoid the box
  have hgout : ∀ n, (R : ℝ) < ‖g n - k‖ := fun n => notMem_box_of_upperCone J hk hd1 (hup g hg hgα n)
  have hhout : ∀ n, (R : ℝ) < ‖h n - k‖ := fun n => notMem_box_of_lowerCone J hk hd1 (hlow h hh hhβ n)
  have hedge : ∀ (q : ℕ → ℤ × ℤ), (∀ n, (R : ℝ) < ‖q n - k‖) →
      ∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(q n, q (n + 1)) → Y e = X e := by
    intro q hq n e he
    exact hYX e ⟨q n, by rw [he]; exact Sym2.mem_mk_left _ _, hq n⟩
  -- the finite set of modified edges
  have hfin := finite_boxEdges k R
  have hF : ∀ e ∉ hfin.toFinset, Y e = X e := by
    intro e he
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, not_forall, not_le] at he
    obtain ⟨w, hw, hlt⟩ := he
    exact hYX e ⟨w, hw, hlt⟩
  have hgY : IsRay Y g := h07 X Y hle g hg.2 (hedge g hgout)
  have hhY : IsRay Y h := h07 X Y hle h hh.2 (hedge h hhout)
  have hgαY : BusemannLinearTo Y g α := busemannLinearTo_of_finite_modification
    (fun ω ω' F hF x y => h05 ω ω' F hF x y) X Y hfin.toFinset hF hgY hgα
  have hhβY : BusemannLinearTo Y h (-β) := busemannLinearTo_of_finite_modification
    (fun ω ω' F hF x y => h05 ω ω' F hF x y) X Y hfin.toFinset hF hhY hhβ
  -- crossings
  have hsep : Hp + Hc + |((J.x2 k : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 k) := by
    rw [hk, sub_self, abs_zero, add_zero]
    have := (div_lt_iff₀ hs).1 hd2
    linarith
  have hpU : upperArm p ∈ rays Y k := hp0 ▸ upperArm_mem_rays hbig
  have hpL : lowerArm p ∈ rays Y k := hp0 ▸ lowerArm_mem_rays hbig
  obtain ⟨i₁, j₁, hij₁⟩ := hcross.1 k y Hp Hc hxy _ hpU g ⟨hg.1, hgY⟩ ρ hρbin.1 α hα
    hρlin hgαY hρbin.2.1 hpu (hup g hg hgα) hsep
  obtain ⟨ρ', -, hu', hl'⟩ := hlab p hinj hbig
  have hρρ : ρ' = ρ := eq_of_busemannLinearTo_same hu' hρlin
  subst hρρ
  have hnegρ : -ρ' ∈ J.negArc := by simpa [Chart.negArc] using hρbin.1
  have hnegβ : -β ∈ J.negArc := by simpa [Chart.negArc] using hβ
  have hrr : J.r (-β) < J.r (-ρ') := by
    have h1 := hρbin.2.2
    simp only [Chart.r, neg_apply] at h1 ⊢
    linarith
  obtain ⟨i₂, j₂, hij₂⟩ := hcross.2 k y Hp Hc hxy _ hpL h ⟨hh.1, hhY⟩ (-ρ') hnegρ (-β) hnegβ
    hl' hhβY hrr hpl (hlow h hh hhβ) hsep
  -- the meeting points lie outside the box
  have hi₁ : i < i₁ := by
    by_contra hcon
    have := hi i₁ (not_lt.1 hcon)
    rw [hij₁] at this
    exact absurd (hgout j₁) (not_lt.2 this)
  have hj₂ : j < i₂ := by
    by_contra hcon
    have := hj i₂ (not_lt.1 hcon)
    rw [hij₂] at this
    exact absurd (hhout j₂) (not_lt.2 this)
  have hadj := (isBigeodesic_iff Y p).1 hbig |>.1
  have hadjX : ∀ i, grid.Adj (p i) (p (i + 1)) := hadj
  set a : ℤ := -(i₂ : ℤ) with ha
  have hpa : p a = h j₂ := by rw [← hij₂]; rfl
  have hpb : p ((a : ℤ) + ((i₁ + i₂ : ℕ) : ℤ)) = g j₁ := by
    rw [← hij₁]; simp only [upperArm_apply, ha]; congr 1; push_cast; ring
  have hTY := ((isBigeodesic_iff Y p).1 hbig).2 a (i₁ + i₂)
  rw [hpa, hpb] at hTY
  have hdiff := gain_le_segCost_sub hinj hadj X Y hle hj₂.le hi₁.le
  have hsplit : segCost X p a (i₁ + i₂) = segCost X p a i₂ + segCost X p 0 i₁ := by
    rw [Nat.add_comm, segCost_add]
    congr 2
    simp [ha]
  have hX1 := passageTime_le_segCost X hadj a i₂
  have hX2 := passageTime_le_segCost X hadj 0 i₁
  have e0 : a + (i₂ : ℤ) = 0 := by simp [ha]
  rw [e0, hp0] at hX1
  rw [hp0] at hX2
  simp only [zero_add] at hX2
  have hpi₁ : p (i₁ : ℤ) = g j₁ := hij₁
  rw [hpi₁] at hX2
  rw [hpa] at hX1
  -- Busemann bounds
  have hBh1 : Bh k (h j₂) ≤ passageTime X (h j₂) k := by
    have := R418.isBusemann_abs_le hBh k (h j₂)
    rw [Shape.passageTime_symm]
    exact (le_abs_self _).trans this
  have hBg1 : Bg k (g j₁) ≤ passageTime X k (g j₁) :=
    (le_abs_self _).trans (R418.isBusemann_abs_le hBg k (g j₁))
  -- upper bounds along g, h
  have hTg : passageTime Y y (g j₁) ≤ passageTime X y (g j₁) := by
    have := passageTime_ray_le hg.2 (hedge g hgout) j₁
    rwa [hg.1] at this
  have hTh : passageTime Y y (h j₂) ≤ passageTime X y (h j₂) := by
    have := passageTime_ray_le hh.2 (hedge h hhout) j₂
    rwa [hh.1] at this
  have hcg : Bg y (g j₁) = passageTime X y (g j₁) := by
    have := R418.isBusemann_calibration hBg hg.2 (Nat.zero_le j₁)
    rwa [hg.1] at this
  have hch : Bh y (h j₂) = passageTime X y (h j₂) := by
    have := R418.isBusemann_calibration hBh hh.2 (Nat.zero_le j₂)
    rwa [hh.1] at this
  have htri := Shape.passageTime_triangle Y (h j₂) y (g j₁)
  have hsy := Shape.passageTime_symm Y (h j₂) y
  have hcoc1 := R418.isBusemann_add hBg y k (g j₁)
  have hcoc2 := R418.isBusemann_add hBh y k (h j₂)
  have hX1' : (passageTime X (h j₂) k : ℝ) ≤ segCost X p a i₂ := by exact_mod_cast hX1
  have hX2' : (passageTime X k (g j₁) : ℝ) ≤ segCost X p 0 i₁ := by exact_mod_cast hX2
  have hsplit' : (segCost X p a (i₁ + i₂) : ℝ) = segCost X p a i₂ + segCost X p 0 i₁ := by
    exact_mod_cast hsplit
  have hTY' : (segCost Y p a (i₁ + i₂) : ℝ) = passageTime Y (h j₂) (g j₁) := by exact_mod_cast hTY
  have htri' : (passageTime Y (h j₂) (g j₁) : ℝ) ≤ passageTime Y y (h j₂) + passageTime Y y (g j₁) := by
    have := htri
    rw [hsy] at this
    exact_mod_cast this
  have hTg' : (passageTime Y y (g j₁) : ℝ) ≤ passageTime X y (g j₁) := by exact_mod_cast hTg
  have hTh' : (passageTime Y y (h j₂) : ℝ) ≤ passageTime X y (h j₂) := by exact_mod_cast hTh
  linarith

end AhlbergHoffman.Bigeo.Part2
