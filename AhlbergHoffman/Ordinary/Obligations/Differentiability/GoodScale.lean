/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.R413.Glue.Scales
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.RareLength
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.Joining
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingTrim

/-!
# A good scale

Source: Part I, Section 6 (choice of the scale; the block event bounds and scale inequalities), Part I, Section 5.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A good scale** (Part I, Sections 5 and 6). Under the broader law, at a direction `u = (1, b)` with a corner
`a₋ < a₊`, for every `0 < η ≤ min(1, (a₊ - a₋)/8)` and every `q₀ > 0` there are scales `s ≥ 2`, `L ≥ 1` satisfying the
scale conditions (`R413.ChunkHyp`), at which the type (i) and type (ii) block events at every index have probability
at most `q₀`. -/
theorem exists_scales_of_corner (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1)
    (_hcorner : R413.aLeft μ.1 b < R413.aRight μ.1 b) (η : ℝ) (hη : 0 < η)
    (hη8 : η ≤ (R413.aRight μ.1 b - R413.aLeft μ.1 b) / 8) (hη1 : η ≤ 1) (q₀ : ℝ≥0∞) (hq₀ : 0 < q₀) :
    ∃ L s : ℕ, R413.ChunkHyp (μ.1 (R413.dirVec b)) (R413.aLeft μ.1 b) (R413.aRight μ.1 b) b L s η
        (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) ∧
      ∀ p : ℤ × ℤ,
        P (R413.pathEvent (R413.famI (μ.1 (R413.dirVec b)) (R413.aLeft μ.1 b) (R413.aRight μ.1 b) b L s η p)) ≤ q₀ ∧
        P (R413.pathEvent (R413.famII (μ.1 (R413.dirVec b)) b L s
          (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) p)) ≤ q₀ := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = min q₀ (1 / 4) := ⟨_, rfl⟩
  have hqpos : 0 < q := hq ▸ lt_min hq₀ (by simp)
  have hqq₀ : q ≤ q₀ := hq ▸ min_le_left _ _
  have hq4 : q ≤ 1 / 4 := hq ▸ min_le_right _ _
  have hq1 : q ≤ 1 := hq4.trans (by norm_num)
  -- the rare length `L(s)` and the base `B` of the joining estimate
  obtain ⟨Lf, s₁, hLf, hlim, hinf⟩ := exists_rareLength P hP μ hμ b hb q hqpos hq4
  obtain ⟨B, hB2, hdef⟩ := exists_base_forall_measure_defEvent_le P hP μ hμ b hb q hqpos hq1 Lf s₁
    (fun s hs => (hLf s hs).1) (fun s n hs h1 hn => (hLf s hs).2.2.2 n h1 hn) hlim 4 4 η
    (by norm_num) (by norm_num) hη
  obtain ⟨j₀, hj₀⟩ := hdef q hqpos
  -- constants of the scale conditions
  have hm₀pos : 0 < μ.1 (R413.dirVec b) := by
    have hne : μ.1 (R413.dirVec b) ≠ 0 := fun h => R413.dirVec_ne_zero b (μ.2 _ h)
    exact lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
  set m₀ := μ.1 (R413.dirVec b) with hm₀
  set aL := R413.aLeft μ.1 b with haL
  set aR := R413.aRight μ.1 b with haR
  set K := R413.constK aL aR with hK
  set a := (aL + aR) / 2 with ha
  set X := max |m₀ - a * b| |a| with hX
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    (hlim.eventually (eventually_ge_atTop ((η + 2 * |a|) / (2 * m₀) + 1)))
  -- an index `j` of the scale sequence which is large enough
  obtain ⟨j, hjN, hjL⟩ := frequently_atTop.1 (hinf B hB2)
    (max (max (max j₀ s₁) (max ⌈X / η⌉₊ S₀)) 2)
  have hjs : j ≤ B ^ j := (Nat.lt_pow_self hB2).le
  have hj₀j : j₀ ≤ j := by omega
  have hs₁j : s₁ ≤ B ^ j := by omega
  have hNj : ⌈X / η⌉₊ ≤ B ^ j := by omega
  have hS₀j : S₀ ≤ B ^ j := by omega
  have hs2 : 2 ≤ B ^ j := by omega
  obtain ⟨hL1, -, hcross, -⟩ := hLf (B ^ j) hs₁j
  have hdefj := hj₀ j hj₀j hjL
  have hLC := hS₀ (B ^ j) hS₀j
  generalize B ^ j = s at hs2 hs₁j hNj hS₀j hdefj hLC hL1 hcross
  generalize Lf s = L at hdefj hLC hL1 hcross
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hspos : (0 : ℝ) < s := by linarith
  refine ⟨L, s, ⟨hb, hL1, hs2, apply_nonneg _ _, R413.aLeft_le_aRight _ _, hη, hη8, ?_, ?_,
    R413.constK_ineq _ hs1 hη1 rfl⟩, fun p => ⟨?_, ?_⟩⟩
  · have h1 : X / η ≤ ⌈X / η⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (⌈X / η⌉₊ : ℝ) ≤ s := by exact_mod_cast hNj
    calc X ≤ ⌈X / η⌉₊ * η := h1
      _ ≤ s * η := by gcongr
      _ = η * s := mul_comm _ _
  · have h1 : ((η + 2 * |a|) / (2 * m₀) + 1) * s ≤ L := by
      rwa [le_div_iff₀ hspos] at hLC
    have h2 : (η + 2 * |a|) * s < 2 * m₀ * L := by
      have h3 : 2 * m₀ * (((η + 2 * |a|) / (2 * m₀) + 1) * s) ≤ 2 * m₀ * L := by gcongr
      have h4 : 2 * m₀ * (((η + 2 * |a|) / (2 * m₀) + 1) * s) = (η + 2 * |a|) * s + 2 * m₀ * s := by
        field_simp
      have h5 : 0 < 2 * m₀ * s := by positivity
      linarith
    have h3 : |a| * ((s : ℝ) + 1) ≤ 2 * |a| * s := by nlinarith [abs_nonneg a]
    nlinarith
  · exact (R413.measure_famI_le hiid _ _ _ _ _ _ _ p).trans (hdefj.trans hqq₀)
  · exact ((R413.measure_famII_le hiid _ _ _ _ _ p).trans
      (measure_mono (crossEvent_subset_crossingEvent _ _ _ _ _))).trans (hcross.trans hqq₀)

end AhlbergHoffman.Ordinary
