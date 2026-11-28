/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Transitions
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Fractional

/-! # Spare-baseline meetings

The spare baseline runs at transverse
height `h₀ = 10s`; its meeting with wall `i` lies at wall height `i s + h₀ - offset i`.
This is the primary meeting structure with the wall offsets shifted by `h₀`, so all
results about `PrimaryMeetings` apply.

The proof of `sloped_windowMeeting_origin` follows that of `sloped_windowMeeting`.
All statements are measure-free.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-- A baseline of slope `s` with transverse origin `h₀` meets a vertical wall at column
`col` inside explicit windows. -/
theorem sloped_windowMeeting_origin (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (R W : ParametrizedWalk) (n : ℝ) (hn : 0 < n) (s col offset r ρ h₀ : ℝ)
    (hR : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint R u -
      (h₀ • frame.symm (Pi.single 1 1) +
        R.1.2 u • (frame.symm (Pi.single 0 1) + s • frame.symm (Pi.single 1 1))))‖ ≤ r)
    (hW : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint W u -
      (col • frame.symm (Pi.single 0 1) + offset • frame.symm (Pi.single 1 1) +
        W.1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ) :
    ∃ i j, P1.windowMeeting (col - (r + ρ)) (col + (r + ρ))
      (col * s - (offset - h₀) - (1 + |s|) * (r + ρ))
      (col * s - (offset - h₀) + (1 + |s|) * (r + ρ)) (R, W) i j := by
  let a := frame.symm (Pi.single 0 1)
  let b := frame.symm (Pi.single 1 1)
  have hdet : (a + s • b) 0 * b 1 - (a + s • b) 1 * b 0 ≠ 0 := by
    have hh := P1.frame_axes_determinant_ne_zero frame
    change a 0 * b 1 - a 1 * b 0 ≠ 0 at hh
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      show (a 0 + s * b 0) * b 1 - (a 1 + s * b 1) * b 0 =
        a 0 * b 1 - a 1 * b 0 by ring] using hh
  obtain ⟨i, j, hij⟩ := P1.roads_meet_of_frame_tracking R W frame n hn
    (h₀ • b) (col • a + offset • b) (a + s • b) b r ρ hdet hR hW
  have he : walkPoint R (i : ℝ) = walkPoint W (j : ℝ) := by
    rw [P1.walkPoint_int, P1.walkPoint_int, hij]
  have hx : |frame ((1 / n) • walkPoint R i) 0 - R.1.2 i| ≤ r := by
    simpa [a, b, Real.norm_eq_abs] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint R i - (h₀ • b + R.1.2 i • (a + s • b)))) 0).trans (hR i)
  have hy : |frame ((1 / n) • walkPoint R i) 1 - (h₀ + s * R.1.2 i)| ≤ r := by
    simpa [a, b, Real.norm_eq_abs, mul_comm, add_comm] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint R i - (h₀ • b + R.1.2 i • (a + s • b)))) 1).trans (hR i)
  have hX : |frame ((1 / n) • walkPoint W j) 0 - col| ≤ ρ := by
    simpa [a, b, Real.norm_eq_abs] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint W j - (col • a + offset • b + W.1.2 j • b))) 0).trans (hW j)
  have hY : |frame ((1 / n) • walkPoint W j) 1 - (offset + W.1.2 j)| ≤ ρ := by
    simpa [a, b, Real.norm_eq_abs] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint W j - (col • a + offset • b + W.1.2 j • b))) 1).trans (hW j)
  rw [← he] at hX hY
  have hi : |R.1.2 i - col| ≤ r + ρ :=
    (abs_sub_le _ (frame ((1 / n) • walkPoint R i) 0) _).trans
      (add_le_add (by simpa only [abs_sub_comm] using hx) hX)
  have hj : |W.1.2 j - (col * s - (offset - h₀))| ≤ (1 + |s|) * (r + ρ) := by
    calc
      _ = |((offset + W.1.2 j) - frame ((1 / n) • walkPoint R i) 1) +
          (frame ((1 / n) • walkPoint R i) 1 - (h₀ + s * R.1.2 i)) + s * (R.1.2 i - col)| := by
            congr 1
            ring
      _ ≤ |(offset + W.1.2 j) - frame ((1 / n) • walkPoint R i) 1| +
          |frame ((1 / n) • walkPoint R i) 1 - (h₀ + s * R.1.2 i)| + |s * (R.1.2 i - col)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ρ + r + |s| * (r + ρ) := by
        rw [abs_mul]
        exact add_le_add (add_le_add (by simpa only [abs_sub_comm] using hY) hy)
          (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      _ = _ := by ring
  exact ⟨i, j, by linarith only [(abs_le.mp hi).1], by linarith only [(abs_le.mp hi).2],
    by linarith only [(abs_le.mp hj).1], by linarith only [(abs_le.mp hj).2], hij⟩

/-- A baseline with transverse origin `h₀` meets every wall: the meetings form the
primary meeting structure with wall offsets shifted by `h₀`. -/
theorem PrimaryMeetings.ofTracking_origin (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (n : ℝ) (hn : 0 < n)
    (s r ρ h₀ : ℝ) (offset : ℤ → ℝ)
    (hR : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint R u -
      (h₀ • frame.symm (Pi.single 1 1) +
        R.1.2 u • (frame.symm (Pi.single 0 1) + s • frame.symm (Pi.single 1 1))))‖ ≤ r)
    (hW : ∀ i u, ‖frame ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • frame.symm (Pi.single 0 1) + offset i • frame.symm (Pi.single 1 1) +
        (W i).1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ) :
    PrimaryMeetings R W s (r + ρ) ((1 + |s|) * (r + ρ)) (fun i => offset i - h₀) :=
  ⟨fun i => sloped_windowMeeting_origin frame R (W i) n hn s i (offset i) r ρ h₀ hR (hW i)⟩

/-- Source tracking of the spare baseline at transverse offset `h₀` and of the walls
supplies all spare meetings, with windows `ε = 8r` and `δ = (1 + s) 8r`. -/
theorem spareMeetings_of_sourceTracking {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (S : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (n r h₀ : ℝ) (hn : 0 < n)
    (offset : ℤ → ℝ)
    (hS : ∀ u, ‖g.frame ((1 / n) • walkPoint S u -
      (S.1.2 u • Roads.directionA g + h₀ • Roads.directionB g))‖ ≤ r)
    (hW : ∀ i u, ‖g.frame ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • (slopedFrame g).symm (Pi.single 0 1) + offset i • Roads.directionB g +
        (W i).1.2 u • Roads.directionB g))‖ ≤ r) :
    PrimaryMeetings S W (g.s : ℝ) (8 * r) ((1 + |(g.s : ℝ)|) * (8 * r))
      (fun i => offset i - h₀) := by
  have hr u : ‖slopedFrame g ((1 / n) • walkPoint S u -
      (h₀ • (slopedFrame g).symm (Pi.single 1 1) +
        S.1.2 u • ((slopedFrame g).symm (Pi.single 0 1) +
          (g.s : ℝ) • (slopedFrame g).symm (Pi.single 1 1))))‖ ≤ 4 * r := by
    rw [slopedFrame_symm_baseline, slopedFrame_symm_vertical, add_comm (h₀ • _)]
    exact (norm_slopedFrame_le_four g _).trans (mul_le_mul_of_nonneg_left (hS u) (by norm_num))
  have hw i u : ‖slopedFrame g ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • (slopedFrame g).symm (Pi.single 0 1) +
        offset i • (slopedFrame g).symm (Pi.single 1 1) +
        (W i).1.2 u • (slopedFrame g).symm (Pi.single 1 1)))‖ ≤ 4 * r := by
    rw [slopedFrame_symm_vertical]
    exact (norm_slopedFrame_le_four g _).trans (mul_le_mul_of_nonneg_left (hW i u) (by norm_num))
  simpa only [show 4 * r + 4 * r = 8 * r by ring] using
    PrimaryMeetings.ofTracking_origin (slopedFrame g) S W n hn (g.s : ℝ) (4 * r) (4 * r) h₀
      offset hr hw

end AhlbergHoffman.Strict.R415.Deterministic.Slots
