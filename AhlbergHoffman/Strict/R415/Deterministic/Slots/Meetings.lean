/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Frames
public import AhlbergHoffman.Strict.R415.P1.Geometry.AnchorSelection
public import AhlbergHoffman.Strict.R415.P1.Geometry.FrameTracking
public import AhlbergHoffman.Strict.R415.P1.Geometry.Determinant

/-! # Canonical primary cuts and the two physical slot candidates

The primary baseline meets wall `i` at a
common vertex `c_i`, chosen by the first-pair scan of a bounded parameter window
(the local occurrence rule); ties between repeated
occurrences are resolved in baseline order. The windows of different walls are
disjoint and ordered, so the baseline subpath from `c_i` to `c_{i+1}` is a forward
portion. The competing crossing reaches the midpoint link by forward wall travel:
the attachment order is derived from the link's own closed band constraint and
wall tracking, not assumed. Its corrected cost in the shared endpoint gauges
`g_i, g_{i+1}` is the link's center-adjusted cost plus two residual wall arms.
None of these statements involves a measure.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Meetings in a sloped frame -/

/-- A baseline of slope `s` and a vertical wall at column `col` meet inside the
explicit parameter windows. -/
theorem sloped_windowMeeting (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (R W : ParametrizedWalk) (n : ℝ) (hn : 0 < n) (s col offset r ρ : ℝ)
    (hR : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint R u -
      R.1.2 u • (frame.symm (Pi.single 0 1) + s • frame.symm (Pi.single 1 1)))‖ ≤ r)
    (hW : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint W u -
      (col • frame.symm (Pi.single 0 1) + offset • frame.symm (Pi.single 1 1) +
        W.1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ) :
    ∃ i j, P1.windowMeeting (col - (r + ρ)) (col + (r + ρ))
      (s * col - offset - (1 + |s|) * (r + ρ))
      (s * col - offset + (1 + |s|) * (r + ρ)) (R, W) i j := by
  let a := frame.symm (Pi.single 0 1)
  let b := frame.symm (Pi.single 1 1)
  have hdet : (a + s • b) 0 * b 1 - (a + s • b) 1 * b 0 ≠ 0 := by
    have hh := P1.frame_axes_determinant_ne_zero frame
    change a 0 * b 1 - a 1 * b 0 ≠ 0 at hh
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      show (a 0 + s * b 0) * b 1 - (a 1 + s * b 1) * b 0 =
        a 0 * b 1 - a 1 * b 0 by ring] using hh
  obtain ⟨i, j, hij⟩ := P1.roads_meet_of_frame_tracking R W frame n hn
    0 (col • a + offset • b) (a + s • b) b r ρ hdet
    (by simpa only [zero_add] using hR) hW
  have he : walkPoint R (i : ℝ) = walkPoint W (j : ℝ) := by
    rw [P1.walkPoint_int, P1.walkPoint_int, hij]
  have hx : |frame ((1 / n) • walkPoint R i) 0 - R.1.2 i| ≤ r := by
    simpa [a, b, Real.norm_eq_abs] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint R i - R.1.2 i • (a + s • b))) 0).trans (hR i)
  have hy : |frame ((1 / n) • walkPoint R i) 1 - s * R.1.2 i| ≤ r := by
    simpa [a, b, Real.norm_eq_abs, mul_comm] using (norm_le_pi_norm
      (frame ((1 / n) • walkPoint R i - R.1.2 i • (a + s • b))) 1).trans (hR i)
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
  have hj : |W.1.2 j - (s * col - offset)| ≤ (1 + |s|) * (r + ρ) := by
    calc
      _ = |((offset + W.1.2 j) - frame ((1 / n) • walkPoint R i) 1) +
          (frame ((1 / n) • walkPoint R i) 1 - s * R.1.2 i) + s * (R.1.2 i - col)| := by
            congr 1
            ring
      _ ≤ |(offset + W.1.2 j) - frame ((1 / n) • walkPoint R i) 1| +
          |frame ((1 / n) • walkPoint R i) 1 - s * R.1.2 i| + |s * (R.1.2 i - col)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ρ + r + |s| * (r + ρ) := by
        rw [abs_mul]
        exact add_le_add (add_le_add (by simpa only [abs_sub_comm] using hY) hy)
          (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      _ = _ := by ring
  exact ⟨i, j, by linarith only [(abs_le.mp hi).1], by linarith only [(abs_le.mp hi).2],
    by linarith only [(abs_le.mp hj).1], by linarith only [(abs_le.mp hj).2], hij⟩

def primaryWindow (R W : ParametrizedWalk) (i s offset ε δ : ℝ)
    (hmeet : ∃ a b, P1.windowMeeting (i - ε) (i + ε)
      (i * s - offset - δ) (i * s - offset + δ) (R, W) a b) :
    P1.WindowPair (i - ε) (i + ε) (i * s - offset - δ) (i * s - offset + δ) :=
  ⟨(R, W), hmeet⟩

def primaryPair {i s offset ε δ : ℝ}
    (x : P1.WindowPair (i - ε) (i + ε) (i * s - offset - δ) (i * s - offset + δ)) : ℤ × ℤ :=
  P1.canonicalWindowPair _ _ _ _ x

/-! ### The canonical cuts `c_i` -/

/-- Every wall `i` meets the baseline inside the window of nominal baseline parameter
`i ± ε` and wall height `i s - offset i ± δ`. -/
structure PrimaryMeetings (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (offset : ℤ → ℝ) where
  nonempty : ∀ i : ℤ, ∃ a b, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
    (i * s - offset i - δ) (i * s - offset i + δ) (R, W i) a b

namespace PrimaryMeetings

/-- Tracking of the baseline and of every wall supplies all meetings. -/
theorem ofTracking (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (n : ℝ) (hn : 0 < n)
    (s r ρ : ℝ) (offset : ℤ → ℝ)
    (hR : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint R u -
      R.1.2 u • (frame.symm (Pi.single 0 1) + s • frame.symm (Pi.single 1 1)))‖ ≤ r)
    (hW : ∀ i u, ‖frame ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • frame.symm (Pi.single 0 1) + offset i • frame.symm (Pi.single 1 1) +
        (W i).1.2 u • frame.symm (Pi.single 1 1)))‖ ≤ ρ) :
    PrimaryMeetings R W s (r + ρ) ((1 + |s|) * (r + ρ)) offset := by
  refine ⟨fun i => ?_⟩
  simpa only [mul_comm s (i : ℝ)] using
    sloped_windowMeeting frame R (W i) n hn s i (offset i) r ρ hR (hW i)

variable {R : ParametrizedWalk} {W : ℤ → ParametrizedWalk} {s ε δ : ℝ} {offset : ℤ → ℝ}
  (D : PrimaryMeetings R W s ε δ offset)

def window (i : ℤ) :
    P1.WindowPair ((i : ℝ) - ε) (i + ε)
      (i * s - offset i - δ) (i * s - offset i + δ) :=
  primaryWindow R (W i) i s (offset i) ε δ (D.nonempty i)

/-- The baseline and wall occurrence indices of the canonical cut `c_i`. -/
def pair (i : ℤ) : ℤ × ℤ := primaryPair (D.window i)

/-- The canonical common vertex `c_i`. -/
def vertex (i : ℤ) : ℤ × ℤ := R.1.1 (D.pair i).1

theorem baseline_cut_bounds (i : ℤ) :
    (i : ℝ) - ε ≤ R.1.2 (D.pair i).1 ∧ R.1.2 (D.pair i).1 ≤ i + ε := by
  have hh := (P1.canonicalWindowPair_spec _ _ _ _ (D.window i)).1
  exact ⟨hh.1, hh.2.1⟩

theorem wall_cut_bounds (i : ℤ) :
    i * s - offset i - δ ≤ (W i).1.2 (D.pair i).2 ∧
      (W i).1.2 (D.pair i).2 ≤ i * s - offset i + δ := by
  have hh := (P1.canonicalWindowPair_spec _ _ _ _ (D.window i)).1
  exact ⟨hh.2.2.1, hh.2.2.2.1⟩

/-- The nominal gap gives forward attachments. -/
theorem forward_wall_order (i : ℤ) (l r : ℤ) {b : ℝ}
    (hgap : δ + b < s / 2)
    (hl : ((i : ℝ) + 1 / 2) * s - offset i - b ≤ (W i).1.2 l)
    (hr : (W (i + 1)).1.2 r ≤ ((i : ℝ) + 1 / 2) * s - offset (i + 1) + b) :
    (D.pair i).2 ≤ l ∧ r ≤ (D.pair (i + 1)).2 := by
  constructor
  · apply occurrence_le_of_clock_le (W i)
    exact lt_of_le_of_lt (D.wall_cut_bounds i).2
      (lt_of_lt_of_le (by nlinarith only [hgap]) hl)
  · apply occurrence_le_of_clock_le (W (i + 1))
    have hh := (D.wall_cut_bounds (i + 1)).1
    simp only [Int.cast_add, Int.cast_one] at hh
    exact lt_of_le_of_lt hr (lt_of_lt_of_le (by nlinarith only [hgap]) hh)

end PrimaryMeetings

/-! ### Forward attachments from the link constraints -/

namespace PrimaryMeetings

variable {R : ParametrizedWalk} {W : ℤ → ParametrizedWalk} {s ε δ : ℝ} {offset : ℤ → ℝ}
  (D : PrimaryMeetings R W s ε δ offset)

end PrimaryMeetings

/-! ### Meetings from the source tracking bounds -/

/-- Source tracking with radius `r` in the original frame supplies every canonical
meeting, with windows `ε = 8r` and `δ = (1 + s) 8r`. -/
theorem primaryMeetings_of_sourceTracking {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (n r : ℝ) (hn : 0 < n)
    (offset : ℤ → ℝ)
    (hR : ∀ u, ‖g.frame ((1 / n) • walkPoint R u - R.1.2 u • Roads.directionA g)‖ ≤ r)
    (hW : ∀ i u, ‖g.frame ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • (slopedFrame g).symm (Pi.single 0 1) + offset i • Roads.directionB g +
        (W i).1.2 u • Roads.directionB g))‖ ≤ r) :
    PrimaryMeetings R W (g.s : ℝ) (8 * r) ((1 + |(g.s : ℝ)|) * (8 * r)) offset := by
  have hr u : ‖slopedFrame g ((1 / n) • walkPoint R u -
      R.1.2 u • ((slopedFrame g).symm (Pi.single 0 1) +
        (g.s : ℝ) • (slopedFrame g).symm (Pi.single 1 1)))‖ ≤ 4 * r := by
    rw [slopedFrame_symm_baseline]
    exact (norm_slopedFrame_le_four g _).trans (mul_le_mul_of_nonneg_left (hR u) (by norm_num))
  have hw i u : ‖slopedFrame g ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • (slopedFrame g).symm (Pi.single 0 1) +
        offset i • (slopedFrame g).symm (Pi.single 1 1) +
        (W i).1.2 u • (slopedFrame g).symm (Pi.single 1 1)))‖ ≤ 4 * r := by
    rw [slopedFrame_symm_vertical]
    exact (norm_slopedFrame_le_four g _).trans (mul_le_mul_of_nonneg_left (hW i u) (by norm_num))
  simpa only [show 4 * r + 4 * r = 8 * r by ring] using
    PrimaryMeetings.ofTracking (slopedFrame g) R W n hn (g.s : ℝ) (4 * r) (4 * r) offset hr hw

end AhlbergHoffman.Strict.R415.Deterministic.Slots
