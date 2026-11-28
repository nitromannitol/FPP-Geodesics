/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparationFrameAuxGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two forward staircases separate the rear from the front: assembly

With the staircase of smaller slope first, the V-line of the two staircases has the front points near `u` on its right
and the rear points near `-u` on its left; a walk from the rear point to the front point meets it, hence meets one of
the forward staircases. The case of the other order of the slopes is the same with the words exchanged.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The constants `ε` and `R₀` of the separation. -/
theorem radialFrame_constants {U1 U2 θ₂ θ₃ : ℝ} (hU1 : 0 < U1) (hg₂ : 0 < U2 - θ₂ * U1)
    (hg₃ : 0 < θ₃ * U1 - U2) (Rr Rl : ℤ) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ 0 < R₀ ∧ ε ≤ U1 / 2 ∧ ε * (1 + |θ₂|) ≤ (U2 - θ₂ * U1) / 2 ∧
      ε * (1 + |θ₃|) ≤ (θ₃ * U1 - U2) / 2 ∧ R₀ * (U1 / 2) = |(Rr : ℝ)| + |(Rl : ℝ)| + 1 := by
  have hp₂ : 0 < 2 * (1 + |θ₂|) := by positivity
  have hp₃ : 0 < 2 * (1 + |θ₃|) := by positivity
  refine ⟨min (U1 / 2) (min ((U2 - θ₂ * U1) / (2 * (1 + |θ₂|)))
      ((θ₃ * U1 - U2) / (2 * (1 + |θ₃|)))), 2 * (|(Rr : ℝ)| + |(Rl : ℝ)| + 1) / U1,
    lt_min (by positivity) (lt_min (div_pos hg₂ hp₂) (div_pos hg₃ hp₃)), by positivity,
    min_le_left _ _, ?_, ?_, by field_simp⟩
  · have h : min (U1 / 2) (min ((U2 - θ₂ * U1) / (2 * (1 + |θ₂|)))
        ((θ₃ * U1 - U2) / (2 * (1 + |θ₃|)))) ≤ (U2 - θ₂ * U1) / (2 * (1 + |θ₂|)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hp₂).1 h
    linarith
  · have h : min (U1 / 2) (min ((U2 - θ₂ * U1) / (2 * (1 + |θ₂|)))
        ((θ₃ * U1 - U2) / (2 * (1 + |θ₃|)))) ≤ (θ₃ * U1 - U2) / (2 * (1 + |θ₃|)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hp₃).1 h
    linarith

/-- The crossing, for a V-line `m` with the front points on its right and the rear points on its left. -/
theorem radialFrame_cross {m : ℤ → ℤ × ℤ} {wa wb : List (ℤ × ℤ)} (hm : Planar.IsLine Planar.squareLattice m)
    (hcf : Planar.ColumnFinite m)
    (hrange : ∀ k, m k ∈ staircaseLine 0 wa '' Set.Ici 0 ∨ m k ∈ staircaseLine 0 wb '' Set.Ici 0)
    {u : Plane} {U1 U2 θ₁ θ₂ θ₃ θ₄ ε R₀ : ℝ} {Rr Rl : ℤ} (hu0 : u 0 = U1) (hu1 : u 1 = U2)
    (hR : ∀ z : ℤ × ℤ, Rr ≤ z.1 → θ₂ * z.1 < z.2 → (z.2 : ℝ) < θ₃ * z.1 → Planar.IsRightOf m z)
    (hL : ∀ z : ℤ × ℤ, Rl ≤ |z.1| + |z.2| → z ∉ Planar.slopeCone θ₁ θ₄ → Planar.IsLeftOf m z)
    (hR₀pos : 0 < R₀) (hε1 : ε ≤ U1 / 2) (hε2 : ε * (1 + |θ₂|) ≤ (U2 - θ₂ * U1) / 2)
    (hε3 : ε * (1 + |θ₃|) ≤ (θ₃ * U1 - U2) / 2) (hg₂ : 0 < U2 - θ₂ * U1)
    (hg₃ : 0 < θ₃ * U1 - U2) (hU1 : 0 < U1)
    (hR₀U : R₀ * (U1 / 2) = |(Rr : ℝ)| + |(Rl : ℝ)| + 1)
    (c p z : ℤ × ℤ) (Γ : grid.Walk p z) (hz1 : R₀ ≤ ‖toPlane (z - c)‖)
    (hz2 : ‖unitDir (z - c) - u‖ < ε) (hp1 : R₀ ≤ ‖toPlane (p - c)‖)
    (hp2 : ‖unitDir (p - c) + u‖ < ε) :
    ∃ v ∈ Γ.support, v ∈ staircaseLine c wa '' Set.Ici 0 ∨ v ∈ staircaseLine c wb '' Set.Ici 0 := by
  -- the front point is on the right
  have hRz : Planar.IsRightOf (fun n => m n + c) z := by
    have hr : 0 < ‖toPlane (z - c)‖ := lt_of_lt_of_le hR₀pos hz1
    obtain ⟨hc0, hc1⟩ := radialFrame_unitDir_coords (z - c) u hz2
    rw [hu0] at hc0
    rw [hu1] at hc1
    obtain ⟨k1, k2, k3⟩ := radialFrame_right_arith hr hε1 hε2 hε3 hg₂ hg₃ hc0 hc1
    have hRle : (Rr : ℝ) ≤ ((z - c).1 : ℤ) := by
      have h1 : R₀ * (U1 / 2) ≤ ‖toPlane (z - c)‖ * (U1 / 2) :=
        mul_le_mul_of_nonneg_right hz1 (by positivity)
      have h2 := le_abs_self (Rr : ℝ)
      have h3 := abs_nonneg (Rl : ℝ)
      linarith
    have := hR (z - c) (by exact_mod_cast hRle) k1 k2
    have := radialFrame_isRightOf_add (v := c) this
    rwa [sub_add_cancel] at this
  -- the rear point is on the left
  have hLp : Planar.IsLeftOf (fun n => m n + c) p := by
    have hr : 0 < ‖toPlane (p - c)‖ := lt_of_lt_of_le hR₀pos hp1
    obtain ⟨hc0, -⟩ := radialFrame_unitDir_coords (p - c) (-u) (by rwa [sub_neg_eq_add])
    rw [PiLp.neg_apply, hu0] at hc0
    have hlt : ‖toPlane (p - c)‖⁻¹ * (((p - c).1 : ℤ) : ℝ) < -(U1 / 2) := by
      have := (abs_lt.1 hc0).2
      linarith
    have hx : (((p - c).1 : ℤ) : ℝ) < -(‖toPlane (p - c)‖ * (U1 / 2)) := by
      have := mul_lt_mul_of_pos_left hlt hr
      rw [mul_inv_cancel_left₀ hr.ne'] at this
      linarith
    have h1 : R₀ * (U1 / 2) ≤ ‖toPlane (p - c)‖ * (U1 / 2) :=
      mul_le_mul_of_nonneg_right hp1 (by positivity)
    have hneg : (((p - c).1 : ℤ) : ℝ) < 0 := by
      have : 0 < R₀ * (U1 / 2) := by positivity
      linarith
    have hneg' : (p - c).1 < 0 := by exact_mod_cast hneg
    have hRle : (Rl : ℝ) ≤ |(((p - c).1 : ℤ) : ℝ)| + |(((p - c).2 : ℤ) : ℝ)| := by
      rw [abs_of_neg hneg]
      have h2 := le_abs_self (Rl : ℝ)
      have h3 := abs_nonneg (Rr : ℝ)
      have h4 := abs_nonneg (((p - c).2 : ℤ) : ℝ)
      linarith
    have hnot : p - c ∉ Planar.slopeCone θ₁ θ₄ := fun h => by
      have := h.1
      omega
    have := Planar.isLeftOf_add_of (v := c) (hL (p - c) (by exact_mod_cast hRle) hnot)
    rwa [sub_add_cancel] at this
  -- the walk crosses the line
  have hg : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
  have hLine : Planar.IsLine Planar.squareLattice (fun n => m n + c) :=
    ⟨fun n => Planar.squareLattice_adj_add_iff.2 (hm.adj n),
      fun a b h => hm.injective (add_right_cancel h)⟩
  have hcfc : Planar.ColumnFinite (fun n => m n + c) := fun M =>
    (hcf (M - c.1)).subset fun n hn => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add] at hn ⊢
      omega
  obtain ⟨v, hv, hvr⟩ := Planar.exists_mem_range_of_isLeftOf_of_isRightOf hLine hcfc hLp hRz
    (Γ.mapLe (le_of_eq hg))
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
  obtain ⟨k, rfl⟩ := hvr
  refine ⟨_, hv, ?_⟩
  rcases hrange k with ⟨j, hj, hjk⟩ | ⟨j, hj, hjk⟩
  · left
    exact ⟨j, hj, by rw [radialFrame_staircaseLine_eq, hjk, add_comm]⟩
  · right
    exact ⟨j, hj, by rw [radialFrame_staircaseLine_eq, hjk, add_comm]⟩

/-- The slopes of the cones for the separation. -/
theorem radialFrame_slopes {xa ya xb yb s t : ℝ} (hxa : 0 < xa) (hxb : 0 < xb)
    (hdet : 0 < xa * yb - ya * xb) (hs : 0 < s) (ht : 0 < t) :
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₁ * xa < ya ∧ ya < θ₂ * xa ∧ θ₃ * xb < yb ∧ yb < θ₄ * xb ∧
      θ₁ ≤ θ₂ ∧ θ₂ < θ₃ ∧ θ₃ ≤ θ₄ ∧ 0 < (s * xa + t * xb) ∧
      0 < (s * ya + t * yb) - θ₂ * (s * xa + t * xb) ∧
      0 < θ₃ * (s * xa + t * xb) - (s * ya + t * yb) := by
  obtain ⟨hb1, hb2⟩ := radialFrame_bracket hxa hxb hdet hs ht
  have hU1 : 0 < s * xa + t * xb := by positivity
  have e1 : ya / xa * xa = ya := div_mul_cancel₀ _ hxa.ne'
  have e2 : yb / xb * xb = yb := div_mul_cancel₀ _ hxb.ne'
  have e3 : (s * ya + t * yb) / (s * xa + t * xb) * (s * xa + t * xb) = s * ya + t * yb :=
    div_mul_cancel₀ _ hU1.ne'
  generalize ya / xa = σa at *
  generalize yb / xb = σb at *
  generalize (s * ya + t * yb) / (s * xa + t * xb) = ρ at *
  refine ⟨σa - 1, (σa + ρ) / 2, (ρ + σb) / 2, σb + 1, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by linarith, by linarith, by linarith, hU1, ?_, ?_⟩
  · have : (σa + ρ) / 2 < ρ := by linarith
    nlinarith
  · have : ρ < (ρ + σb) / 2 := by linarith
    nlinarith

/-- **The separation, slopes in order.** -/
theorem radialFrame_ordered {wa wb : List (ℤ × ℤ)} (hwa : IsPeriodWord wa) (hwb : IsPeriodWord wb)
    (ha : 0 < wa.sum.1) (hb : 0 < wb.sum.1)
    (hdet : 0 < wa.sum.1 * wb.sum.2 - wa.sum.2 * wb.sum.1) (u : Plane)
    (hbr : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane wa.sum + t • toPlane wb.sum) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ (c p z : ℤ × ℤ) (Γ : grid.Walk p z), R₀ ≤ ‖toPlane (z - c)‖ →
      ‖unitDir (z - c) - u‖ < ε → R₀ ≤ ‖toPlane (p - c)‖ → ‖unitDir (p - c) + u‖ < ε →
        ∃ v ∈ Γ.support, v ∈ staircaseLine c wa '' Set.Ici 0 ∨
          v ∈ staircaseLine c wb '' Set.Ici 0 := by
  obtain ⟨s, t, hs, ht, hu⟩ := hbr
  have hxa : (0 : ℝ) < (wa.sum.1 : ℝ) := by exact_mod_cast ha
  have hxb : (0 : ℝ) < (wb.sum.1 : ℝ) := by exact_mod_cast hb
  have hdetr : 0 < (wa.sum.1 : ℝ) * wb.sum.2 - wa.sum.2 * wb.sum.1 := by exact_mod_cast hdet
  have hu0 : u 0 = s * (wa.sum.1 : ℝ) + t * (wb.sum.1 : ℝ) := by
    rw [hu, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, radialFrame_toPlane_zero,
      radialFrame_toPlane_zero, smul_eq_mul, smul_eq_mul]
  have hu1 : u 1 = s * (wa.sum.2 : ℝ) + t * (wb.sum.2 : ℝ) := by
    rw [hu, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, radialFrame_toPlane_one,
      radialFrame_toPlane_one, smul_eq_mul, smul_eq_mul]
  obtain ⟨θ₁, θ₂, θ₃, θ₄, c1, c2, c3, c4, h12, h23, h34, hU1, hg₂, hg₃⟩ :=
    radialFrame_slopes hxa hxb hdetr hs ht
  obtain ⟨m, hm, hrange, hlo, hhi⟩ := radialFrame_exists_vline hwa hwb ha hb c1 c2 c3 c4 h23
  obtain ⟨hcf, ⟨Rr, hR⟩, ⟨Rl, hL⟩⟩ := radialFrame_sides hm h12 h23 h34 hlo hhi
  obtain ⟨ε, R₀, hε0, hR₀pos, hε1, hε2, hε3, hR₀U⟩ := radialFrame_constants hU1 hg₂ hg₃ Rr Rl
  exact ⟨ε, R₀, hε0, fun c p z Γ hz1 hz2 hp1 hp2 =>
    radialFrame_cross hm hcf hrange hu0 hu1 hR hL hR₀pos hε1 hε2 hε3 hg₂ hg₃ hU1 hR₀U c p z Γ
      hz1 hz2 hp1 hp2⟩

/-- **The two forward staircases separate the rear from the front, normalized frame.** -/
theorem radialFrame_main (w₁ w₂ : List (ℤ × ℤ)) (hw₁ : IsPeriodWord w₁)
    (hw₂ : IsPeriodWord w₂) (h₁ : 0 < w₁.sum.1) (h₂ : 0 < w₂.sum.1)
    (hdet : w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0) (u : Plane)
    (hbr : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ (c p z : ℤ × ℤ) (Γ : grid.Walk p z), R₀ ≤ ‖toPlane (z - c)‖ →
      ‖unitDir (z - c) - u‖ < ε → R₀ ≤ ‖toPlane (p - c)‖ → ‖unitDir (p - c) + u‖ < ε →
        ∃ v ∈ Γ.support, v ∈ staircaseLine c w₁ '' Set.Ici 0 ∨
          v ∈ staircaseLine c w₂ '' Set.Ici 0 := by
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · obtain ⟨s, t, hs, ht, hu⟩ := hbr
    obtain ⟨ε, R₀, hε, H⟩ := radialFrame_ordered hw₂ hw₁ h₂ h₁ (by linarith) u
      ⟨t, s, ht, hs, by rw [hu, add_comm]⟩
    refine ⟨ε, R₀, hε, fun c p z Γ a b c' d => ?_⟩
    obtain ⟨v, hv, h | h⟩ := H c p z Γ a b c' d
    · exact ⟨v, hv, Or.inr h⟩
    · exact ⟨v, hv, Or.inl h⟩
  · exact radialFrame_ordered hw₁ hw₂ h₁ h₂ hpos u hbr

end AhlbergHoffman.A2.Prescribed
