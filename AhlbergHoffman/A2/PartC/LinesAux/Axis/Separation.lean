/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Axis.Winding
public import AhlbergHoffman.A2.PartC.LinesAux.Axis.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight lattice paths cannot cross an axis without meeting it

The proof uses only adjacency, disjointness, and the four velocity limits. In particular, it does
not require a probabilistic hypothesis or simplicity of either path.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Axis

open AhlbergHoffman.Planar

/-- Positive transverse velocity forces an intersection with a left-to-right lattice path. -/
theorem false_of_disjoint_velocities_of_pos {ℓ₁ ℓ₂ : ℤ → ℤ × ℤ}
    (h₁ : ∀ n, squareLattice.Adj (ℓ₁ n) (ℓ₁ (n + 1)))
    (h₂ : ∀ n, squareLattice.Adj (ℓ₂ n) (ℓ₂ (n + 1)))
    (hdisj : Disjoint (range ℓ₁) (range ℓ₂)) {V₁ V₂ : Plane} (hV₁ : 0 < V₁ 0)
    (htrans : 0 < V₂ 1 - (V₁ 1 / V₁ 0) * V₂ 0)
    (h₁f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ n)) atTop (𝓝 V₁))
    (h₁b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ (-(n : ℤ)))) atTop (𝓝 (-V₁)))
    (h₂f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ n)) atTop (𝓝 V₂))
    (h₂b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ (-(n : ℤ)))) atTop (𝓝 (-V₂))) :
    False := by
  let s := V₁ 1 / V₁ 0
  let d := V₂ 1 - s * V₂ 0
  have hd : 0 < d := htrans
  let ε := d / (2 * (|V₂ 0| + 1))
  have hden : 0 < 2 * (|V₂ 0| + 1) := by positivity
  have hε : 0 < ε := div_pos hd hden
  have hεeq : ε * (2 * (|V₂ 0| + 1)) = d := div_mul_cancel₀ _ hden.ne'
  have hsmall : 0 < d - ε * |V₂ 0| := by
    nlinarith only [hε, hεeq, abs_nonneg (V₂ 0)]
  obtain ⟨C, hC⟩ := exists_band_of_velocity hV₁.ne' h₁f h₁b hε
  have hfx := tendsto_scaled_fst h₂f
  have hfy := tendsto_scaled_snd h₂f
  have hbx := tendsto_scaled_fst h₂b
  have hby := tendsto_scaled_snd h₂b
  have hF : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (((ℓ₂ n).2 : ℝ) - s * (ℓ₂ n).1 - ε * |((ℓ₂ n).1 : ℝ)|))
      atTop (𝓝 (d - ε * |V₂ 0|)) := by
    convert (hfy.sub (hfx.const_mul s)).sub
      ((tendsto_scaled_abs hfx).const_mul ε) using 1
    funext n
    ring
  have hB : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (-(((ℓ₂ (-(n : ℤ))).2 : ℝ) - s * (ℓ₂ (-(n : ℤ))).1) -
        ε * |((ℓ₂ (-(n : ℤ))).1 : ℝ)|)) atTop (𝓝 (d - ε * |V₂ 0|)) := by
    convert (hby.sub (hbx.const_mul s)).neg.sub
      ((tendsto_scaled_abs hbx).const_mul ε) using 1
    · funext n
      ring
    · simp only [PiLp.neg_apply, abs_neg]
      dsimp [d]
      congr 1
      ring
  have hhi : Tendsto (fun n : ℕ => (ℓ₁ n).1) atTop atTop :=
    tendsto_intCast_atTop_iff.1 (tendsto_atTop_of_scaled_pos hV₁ (tendsto_scaled_fst h₁f))
  have hlo : Tendsto (fun n : ℕ => (ℓ₁ (-(n : ℤ))).1) atTop atBot :=
    tendsto_intCast_atBot_iff.1 (tendsto_atBot_of_scaled_neg (neg_neg_of_pos hV₁)
      (tendsto_scaled_fst h₁b))
  have hc := columnFinite_of_opposite_tendsto hlo hhi
  obtain ⟨N, hNf, hNb⟩ := ((tendsto_atTop_of_scaled_pos hsmall hF).eventually_gt_atTop C).and
    ((tendsto_atTop_of_scaled_pos hsmall hB).eventually_gt_atTop C) |>.exists
  have hwf : lineWinding ℓ₁ (ℓ₂ N) = 0 := by
    apply lineWinding_eq_zero_of_col
    intro m hm
    have hb := hC m
    rw [hm] at hb
    have ha := le_abs_self (((ℓ₁ m).2 : ℝ) - s * (ℓ₂ N).1)
    have hlt : ((ℓ₁ m).2 : ℝ) < (ℓ₂ N).2 := by
      linarith only [hb, ha, hNf]
    exact_mod_cast hlt.le
  have hwb : lineWinding ℓ₁ (ℓ₂ (-(N : ℤ))) = -1 := by
    apply lineWinding_eq_neg_one_of_col_below h₁ hlo hhi
    intro m hm
    have hb := hC m
    rw [hm] at hb
    have ha := neg_abs_le (((ℓ₁ m).2 : ℝ) - s * (ℓ₂ (-(N : ℤ))).1)
    have hlt : ((ℓ₂ (-(N : ℤ))).2 : ℝ) < (ℓ₁ m).2 := by
      linarith only [hb, ha, hNb]
    exact_mod_cast hlt
  have hw := (isWindingPair_line h₁ hc).eq_of_walk (truncWalk h₂ N) (by
    intro z hz i
    apply lineNet_eq_zero_of_notMem
    intro hz₁
    exact Set.disjoint_left.1 hdisj hz₁ (mem_range_of_mem_support_truncWalk h₂ N hz))
  rw [hwf, hwb] at hw
  omega

/-- Reversing an integer-indexed lattice path preserves adjacency. -/
theorem adj_reverse {ℓ : ℤ → ℤ × ℤ}
    (h : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (n : ℤ) :
    squareLattice.Adj (ℓ (-n)) (ℓ (-(n + 1))) := by
  convert adj_pred_of_adj h (-n) using 1
  congr 1
  omega

/-- Disjoint paths with straight opposite velocities have the same slope when the first runs right. -/
theorem slope_eq_of_disjoint_velocities_of_pos {ℓ₁ ℓ₂ : ℤ → ℤ × ℤ}
    (h₁ : ∀ n, squareLattice.Adj (ℓ₁ n) (ℓ₁ (n + 1)))
    (h₂ : ∀ n, squareLattice.Adj (ℓ₂ n) (ℓ₂ (n + 1)))
    (hdisj : Disjoint (range ℓ₁) (range ℓ₂)) {V₁ V₂ : Plane} (hV₁ : 0 < V₁ 0)
    (h₁f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ n)) atTop (𝓝 V₁))
    (h₁b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ (-(n : ℤ)))) atTop (𝓝 (-V₁)))
    (h₂f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ n)) atTop (𝓝 V₂))
    (h₂b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ (-(n : ℤ)))) atTop (𝓝 (-V₂))) :
    V₂ 1 = (V₁ 1 / V₁ 0) * V₂ 0 := by
  rcases lt_trichotomy 0 (V₂ 1 - (V₁ 1 / V₁ 0) * V₂ 0) with h | h | h
  · exact (false_of_disjoint_velocities_of_pos h₁ h₂ hdisj hV₁ h h₁f h₁b h₂f h₂b).elim
  · linarith only [h]
  · have htrans : 0 < (-V₂) 1 - (V₁ 1 / V₁ 0) * (-V₂) 0 := by
      simp only [PiLp.neg_apply]
      linarith only [h]
    have hd : Disjoint (range ℓ₁) (range (fun n => ℓ₂ (-n))) := by
      rw [range_comp_neg]
      exact hdisj
    have hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ (-(-(n : ℤ)))))
        atTop (𝓝 (-(-V₂))) := by
      simpa only [neg_neg] using h₂f
    exact (false_of_disjoint_velocities_of_pos h₁ (adj_reverse h₂) hd hV₁ htrans
      h₁f h₁b h₂b hb).elim

/-- The slope identity also holds when the first path runs left. -/
theorem slope_eq_of_disjoint_velocities {ℓ₁ ℓ₂ : ℤ → ℤ × ℤ}
    (h₁ : ∀ n, squareLattice.Adj (ℓ₁ n) (ℓ₁ (n + 1)))
    (h₂ : ∀ n, squareLattice.Adj (ℓ₂ n) (ℓ₂ (n + 1)))
    (hdisj : Disjoint (range ℓ₁) (range ℓ₂)) {V₁ V₂ : Plane} (hV₁ : V₁ 0 ≠ 0)
    (h₁f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ n)) atTop (𝓝 V₁))
    (h₁b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ (-(n : ℤ)))) atTop (𝓝 (-V₁)))
    (h₂f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ n)) atTop (𝓝 V₂))
    (h₂b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ (-(n : ℤ)))) atTop (𝓝 (-V₂))) :
    V₂ 1 = (V₁ 1 / V₁ 0) * V₂ 0 := by
  rcases hV₁.lt_or_gt with hneg | hpos
  · have hd : Disjoint (range (fun n => ℓ₁ (-n))) (range ℓ₂) := by
      rw [range_comp_neg]
      exact hdisj
    have hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ (-(-(n : ℤ)))))
        atTop (𝓝 (-(-V₁))) := by
      simpa only [neg_neg] using h₁f
    have h := slope_eq_of_disjoint_velocities_of_pos (adj_reverse h₁) h₂ hd
      (show 0 < (-V₁) 0 from neg_pos.2 hneg) h₁b hb h₂f h₂b
    simpa only [PiLp.neg_apply, neg_div_neg_eq] using h
  · exact slope_eq_of_disjoint_velocities_of_pos h₁ h₂ hdisj hpos h₁f h₁b h₂f h₂b

end AhlbergHoffman.A2.PartC.Axis
