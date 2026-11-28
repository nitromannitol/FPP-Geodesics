/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BusemannAux

/-!
# Line quotients, segment bounds and real-analysis steps

The signed quotient as a Busemann value over a segment `[x, y]` with `y - x = (n+1) w`, the
bounds of the quotients from the two-point segment estimate, and elementary statements on
`liminf` and `limsup` of real sequences.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_antisymm {ω : Config} {g : ℕ → Z2} {B : Z2 → Z2 → ℝ}
    (hB : IsBusemann ω g B) (x y : Z2) : B y x = -B x y := by
  have hxx := R418.isBusemann_add hB x x x
  have hxy := R418.isBusemann_add hB x y x
  have hself : B x x = 0 := by linarith
  linarith

/-- Left endpoint of the segment of the signed quotient. -/
def theoremCMinPt (positive : Bool) (n : ℕ) (w : Z2) : Z2 :=
  if positive then 0 else -(((n + 1 : ℕ) : ℤ) • w)

/-- Right endpoint of the segment of the signed quotient. -/
def theoremCMaxPt (positive : Bool) (n : ℕ) (w : Z2) : Z2 :=
  if positive then ((n + 1 : ℕ) : ℤ) • w else 0

theorem theoremC_maxPt_sub (positive : Bool) (n : ℕ) (w : Z2) :
    theoremCMaxPt positive n w - theoremCMinPt positive n w = ((n + 1 : ℕ) : ℤ) • w := by
  cases positive <;> simp [theoremCMaxPt, theoremCMinPt]

theorem theoremC_quotient_eq {ω : Config} {g : ℕ → Z2}
    (hB : IsBusemann ω g (theoremCBusemann ω g)) (w : Z2) (positive : Bool) (n : ℕ) :
    theoremCQuotient ω g w positive n =
      theoremCBusemann ω g (theoremCMinPt positive n w) (theoremCMaxPt positive n w) /
        ((n + 1 : ℕ) : ℝ) := by
  cases positive
  · have h := theoremC_antisymm hB 0 (-(((n + 1 : ℕ) : ℤ) • w))
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [theoremCQuotient, theoremCSign, theoremCMinPt, theoremCMaxPt, Bool.false_eq_true,
      ite_false]
    simp only [neg_mul, one_mul, neg_smul]
    rw [h]
    push_cast
    field_simp
  · simp [theoremCQuotient, theoremCSign, theoremCMinPt, theoremCMaxPt]

theorem theoremC_apply_pts (t : Plane →L[ℝ] ℝ) (positive : Bool) (n : ℕ) (w : Z2) :
    t (toPlane (theoremCMaxPt positive n w - theoremCMinPt positive n w)) =
      ((n + 1 : ℕ) : ℝ) * t (toPlane w) := by
  rw [theoremC_maxPt_sub, R418.toPlane_zsmul, map_smul, smul_eq_mul]
  push_cast
  rfl

theorem theoremC_quotient_seg_bounds {ω : Config} {a b : Plane →L[ℝ] ℝ} {w : Z2}
    (hw : 0 < b (toPlane w) - a (toPlane w)) {g : ℕ → Z2} (hg : IsRay ω g)
    (hseg : theoremCSegment ω a b g) (positive : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      a (toPlane w) - ε ≤ theoremCQuotient ω g w positive n ∧
        theoremCQuotient ω g w positive n ≤ b (toPlane w) + ε := by
  have hB := (theoremC_busemann_and_line_data).2.1 ω g hg
  have hev := hseg (2 * (w.1.natAbs + w.2.natAbs)) ε hε
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hbox : ∀ z : Z2, (z = 0 ∨ z = -(((n + 1 : ℕ) : ℤ) • w) ∨ z = ((n + 1 : ℕ) : ℤ) • w) →
      (|(z.1 : ℝ)| ≤ ((2 * (w.1.natAbs + w.2.natAbs) : ℕ) : ℝ) * n ∧
        |(z.2 : ℝ)| ≤ ((2 * (w.1.natAbs + w.2.natAbs) : ℕ) : ℝ) * n) := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : (|(w.1 : ℝ)|) ≤ (w.1.natAbs + w.2.natAbs : ℕ) := by
      rw [Nat.cast_add]
      have : |(w.1 : ℝ)| = (w.1.natAbs : ℝ) := by
        rw [← Int.cast_abs, Nat.cast_natAbs]
      rw [this]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h2 : (|(w.2 : ℝ)|) ≤ (w.1.natAbs + w.2.natAbs : ℕ) := by
      rw [Nat.cast_add]
      have : |(w.2 : ℝ)| = (w.2.natAbs : ℝ) := by
        rw [← Int.cast_abs, Nat.cast_natAbs]
      rw [this]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hN : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
    have key : ∀ c : ℝ, |c| ≤ (w.1.natAbs + w.2.natAbs : ℕ) →
        ((n + 1 : ℕ) : ℝ) * |c| ≤ ((2 * (w.1.natAbs + w.2.natAbs) : ℕ) : ℝ) * n := by
      intro c hc
      calc ((n + 1 : ℕ) : ℝ) * |c| ≤ (2 * n) * (w.1.natAbs + w.2.natAbs : ℕ) :=
            mul_le_mul hN hc (abs_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
    intro z hz
    have h0 : (0 : ℝ) ≤ ((2 * (w.1.natAbs + w.2.natAbs) : ℕ) : ℝ) * n := by positivity
    rcases hz with rfl | rfl | rfl
    · exact ⟨by simpa using h0, by simpa using h0⟩
    · constructor
      · simpa [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] using key _ h1
      · simpa [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] using key _ h2
    · constructor
      · simpa [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] using key _ h1
      · simpa [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] using key _ h2
  have hx : theoremCMinPt positive n w = 0 ∨ theoremCMinPt positive n w = -(((n + 1 : ℕ) : ℤ) • w)
      ∨ theoremCMinPt positive n w = ((n + 1 : ℕ) : ℤ) • w := by
    cases positive <;> simp [theoremCMinPt]
  have hy : theoremCMaxPt positive n w = 0 ∨ theoremCMaxPt positive n w = -(((n + 1 : ℕ) : ℤ) • w)
      ∨ theoremCMaxPt positive n w = ((n + 1 : ℕ) : ℤ) • w := by
    cases positive <;> simp [theoremCMaxPt]
  obtain ⟨hlo, hhi⟩ := hn _ hB (theoremCMinPt positive n w) (theoremCMaxPt positive n w)
    (hbox _ hx) (hbox _ hy)
  rw [theoremC_apply_pts, theoremC_apply_pts] at hlo hhi
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmin : min (((n + 1 : ℕ) : ℝ) * a (toPlane w)) (((n + 1 : ℕ) : ℝ) * b (toPlane w)) =
      ((n + 1 : ℕ) : ℝ) * a (toPlane w) :=
    min_eq_left (mul_le_mul_of_nonneg_left (by linarith) hN.le)
  have hmax : max (((n + 1 : ℕ) : ℝ) * a (toPlane w)) (((n + 1 : ℕ) : ℝ) * b (toPlane w)) =
      ((n + 1 : ℕ) : ℝ) * b (toPlane w) :=
    max_eq_right (mul_le_mul_of_nonneg_left (by linarith) hN.le)
  rw [hmin] at hlo
  rw [hmax] at hhi
  rw [theoremC_quotient_eq hB]
  have hnn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  constructor
  · rw [le_div_iff₀ hN]
    nlinarith [mul_le_mul_of_nonneg_left hnn hε.le]
  · rw [div_le_iff₀ hN]
    nlinarith [mul_le_mul_of_nonneg_left hnn hε.le]

theorem theoremC_abs_scaled (c Bz r nw : ℝ) (hc : c ≠ 0) (hnw : 0 < nw) :
    |Bz - c * r| / (|c| * nw) * nw = |Bz / c - r| := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have : Bz / c - r = (Bz - c * r) / c := by field_simp
  rw [this, abs_div]
  field_simp

theorem theoremC_quotient_tendsto {ω : Config} {A : ℕ → Z2} (hA : IsRay ω A)
    {ρ : Plane →L[ℝ] ℝ} (hlin : BusemannLinearTo ω A ρ) {w : Z2} (hw : toPlane w ≠ 0)
    (positive : Bool) :
    Tendsto (fun n => theoremCQuotient ω A w positive n) atTop (𝓝 (ρ (toPlane w))) := by
  obtain ⟨B, hB, ht⟩ := hlin
  have hBe : B = theoremCBusemann ω A :=
    R418.isBusemann_unique hB ((theoremC_busemann_and_line_data).2.1 ω A hA)
  subst hBe
  have hw0 : w ≠ 0 := fun h => hw (by simp [h, R418.toPlane_zero'])
  have hσ : ∀ n : ℕ, (theoremCSign positive * (n + 1 : ℕ) : ℤ) ≠ 0 ∧
      |((theoremCSign positive * (n + 1 : ℕ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    cases positive
    · simp only [theoremCSign]
      simp only [Bool.false_eq_true, ite_false]
      push_cast
      refine ⟨by omega, ?_⟩
      rw [show (-1 : ℝ) * ((n : ℝ) + 1) = -((n : ℝ) + 1) by ring, abs_neg,
        abs_of_pos (by positivity)]
    · simp only [theoremCSign]
      simp only [ite_true]
      push_cast
      refine ⟨by omega, ?_⟩
      rw [abs_of_pos (by positivity)]; ring
  set z : ℕ → Z2 := fun n => (theoremCSign positive * (n + 1 : ℕ) : ℤ) • w with hz
  have hinj : Function.Injective z := by
    intro m n hmn
    have h1 : (theoremCSign positive * (m + 1 : ℕ) : ℤ) =
        (theoremCSign positive * (n + 1 : ℕ) : ℤ) := by
      have := hmn
      simp only [hz] at this
      rcases Prod.ext_iff.mp this with ⟨e1, e2⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      by_cases h : w.1 = 0
      · have : w.2 ≠ 0 := fun h2 => hw0 (Prod.ext h h2)
        exact mul_right_cancel₀ this e2
      · exact mul_right_cancel₀ h e1
    cases positive <;> simp [theoremCSign] at h1 <;> omega
  have hcof : Tendsto z atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have hf := ht.comp hcof
  have hnorm : 0 < ‖toPlane w‖ := norm_pos_iff.mpr hw
  have habs : Tendsto (fun n => |theoremCQuotient ω A w positive n - ρ (toPlane w)|)
      atTop (𝓝 0) := by
    have := hf.mul_const ‖toPlane w‖
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    obtain ⟨hs, habsN⟩ := hσ n
    have hs' : ((theoremCSign positive * (n + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hs
    simp only [Function.comp_apply, hz]
    rw [R418.toPlane_zsmul, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs]
    exact theoremC_abs_scaled _ _ _ _ hs' hnorm
  exact tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr habs)

theorem theoremC_bdd_of {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, lo - ε ≤ f n ∧ f n ≤ hi + ε) :
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f := by
  have := h 1 one_pos
  exact ⟨⟨hi + 1, this.mono fun n hn => hn.2⟩, ⟨lo - 1, this.mono fun n hn => hn.1⟩⟩

theorem theoremC_liminf_limsup_bounds {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, lo - ε ≤ f n ∧ f n ≤ hi + ε) :
    lo ≤ liminf f atTop ∧ liminf f atTop ≤ hi ∧ lo ≤ limsup f atTop ∧
      limsup f atTop ≤ hi := by
  obtain ⟨hb1, hb2⟩ := theoremC_bdd_of h
  have hl : lo ≤ liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have : lo - ε ≤ liminf f atTop :=
      le_liminf_of_le hb1.isCoboundedUnder_flip ((h ε hε).mono fun n hn => hn.1)
    linarith
  have hu : limsup f atTop ≤ hi := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have : limsup f atTop ≤ hi + ε :=
      limsup_le_of_le hb2.isCoboundedUnder_flip ((h ε hε).mono fun n hn => hn.2)
    linarith
  have hlu : liminf f atTop ≤ limsup f atTop :=
    liminf_le_limsup hb1 hb2
  exact ⟨hl, hlu.trans hu, hl.trans hlu, hu⟩

theorem theoremC_lim_mono {f g : ℕ → ℝ} 
    (hf : IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f)
    (hg : IsBoundedUnder (· ≤ ·) atTop g ∧ IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ g n + ε) :
    liminf f atTop ≤ liminf g atTop ∧ limsup f atTop ≤ limsup g atTop := by
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : ∃ᶠ n in atTop, g n < liminf g atTop + ε / 2 :=
      frequently_lt_of_liminf_lt hg.1.isCoboundedUnder_flip (by linarith)
    have h2 : ∃ᶠ n in atTop, f n ≤ liminf g atTop + ε := by
      refine (h1.and_eventually (h (ε / 2) (by positivity))).mono fun n hn => ?_
      linarith [hn.1, hn.2]
    have := liminf_le_of_frequently_le h2 hf.2
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : ∀ᶠ n in atTop, g n < limsup g atTop + ε / 2 :=
      eventually_lt_of_limsup_lt (by linarith) hg.1
    have h2 : ∀ᶠ n in atTop, f n ≤ limsup g atTop + ε :=
      (h1.and (h (ε / 2) (by positivity))).mono fun n hn => by linarith [hn.1, hn.2]
    have := limsup_le_of_le hf.2.isCoboundedUnder_flip h2
    linarith

end AhlbergHoffman.A2.PartA
