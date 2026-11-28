/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.OutputEventBound
public import AhlbergHoffman.Strict.Roads.OriginalEventBound
public import AhlbergHoffman.Strict.Roads.LowerScale
import AhlbergHoffman.Strict.SI.Saving

/-! # The uniform positive bound for the means of actual admissible road pairs

All hypotheses of the saving interface are proved. The two routes, finite region, total selected
crossing and complete-output event are the actual constructions above.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

local instance lowerCountablePath : Countable SIPath := countable_siPath
local instance lowerMeasurablePath : MeasurableSpace SIPath := ⊤
local instance lowerMeasurableOptionPath : MeasurableSpace (Option SIPath) := ⊤

theorem exists_uniform_rectangle_mean_lower
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η → (g.s : ℝ) < η →
        ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ U : PrivateField,
          ∀ RA : AdmissibleRoad P n g.frame (directionA g) ((g.s : ℝ)/1000) U,
          ∀ RB : AdmissibleRoad P n g.frame (directionB g) ((g.s : ℝ)/1000) U,
            c ≤ rectangleMean g RA RB := by
  obtain ⟨B, hB⟩ := Calibration.exists_flatFace_calibration hPF p hp hMoment hμ f
  obtain ⟨η, hη, hη1, hnear⟩ := exists_lower_neighborhood f
  obtain ⟨V, hV, hregion⟩ := exists_uniform_region_card_bound f
  obtain ⟨bHi, hb, _, θ, cPer, C, hθ, hcPer, hC, hSaving⟩ := SI.si_saving_holds F hAtom
  obtain ⟨aLo, haLo⟩ := exists_si_low_level F hb
  obtain ⟨hmass, hgap, hSI⟩ := hSaving aLo haLo
  obtain ⟨hLikelihood, hSaving⟩ := hSI P hPF
  have hab := SI.low_level_lt hb haLo
  have hL : F (Iic aLo) ≠ 0 := by
    intro hz
    simp only [siLowMass, hz, ENNReal.toReal_zero, lt_self_iff_false] at hmass
  obtain ⟨H, hH, hcoin⟩ := exists_saving_coin_scale f.h hθ
  let saving := siGap bHi aLo/2
  have hsaving : 0 < saving := div_pos hgap (by norm_num)
  let K := Real.exp (siChiSquare F bHi aLo*2*V*H^2)
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (siChiSquare_nonneg F bHi aLo) (by norm_num)) hV.le) (sq_nonneg H))
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨η, saving/(8*404*K), hη, div_pos hsaving (by positivity), ?_⟩
  intro g ha hb' hs
  obtain ⟨hdir, herror⟩ := hnear g ha hb' hs
  obtain ⟨N, hN⟩ := exists_lower_scale g H C V cPer hC.le hV.le hcPer
  refine ⟨N, ?_⟩
  intro n hnN U RA RB
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  let ν := Measure.infinitePi U.law
  let M := P.prod ν
  obtain ⟨hnH, hscale, hfailSmall⟩ := hN n hnN
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let ε : unitInterval := ⟨H/(n : ℝ), (div_pos hH hn).le,
    (div_le_one hn).mpr (by linarith only [hnH, hH])⟩
  have hε0 : 0 < (ε : ℝ) := div_pos hH hn
  have hε1 : (ε : ℝ) < 1 := (div_lt_one hn).mpr (by linarith only [hnH, hH])
  obtain ⟨za, hza⟩ := RA.period_lattice
  obtain ⟨zb, hzb⟩ := RB.period_lattice
  let S := rectangleRegion g n za
  let E := siRegionEdges S
  let m := crossingThreshold f.h n
  have hcard : (S.card : ℝ) ≤ V*(n : ℝ)^2 :=
    hregion g (ha.trans_le hη1) (hb'.trans_le hη1) n ((100 : ℤ) • za)
  obtain ⟨ρ, hρ, hretained⟩ := exists_rectangle_selected_crossing g RA RB za zb hza hdir herror hscale
  have hρm : Measurable ρ := measurable_to_countable' hρ.1
  let σ := rectangleSecond g RA RB za zb
  have hσ : Measurable σ := measurable_rectangleSecond g hPF RA RB za zb
  let failure : Set (Config × (U.Index → U.Sample)) := {o | o.1 ∈ siFewHighEvent bHi θ S m}
  obtain ⟨hfailure, hfailureProb, hcond, _⟩ := hSaving (U.Index → U.Sample) ν S V
    (n : ℕ) m H ε (one_le_crossingThreshold f.h n) hH hnH rfl hcard
  have hfailureReal : M.real failure ≤ 1/8 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfailureProb
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh.trans hfailSmall
  let bad : Set (Config × (U.Index → U.Sample)) :=
    {q | saving < firstDefectBound g RA RB B za q + secondDefectBound g RA RB B zb q}
  have hi := (integrable_firstDefectBound g RA RB hPF hB za).add
    (integrable_secondDefectBound g RA RB hPF hB zb)
  have hbad : NullMeasurableSet bad M := hi.aemeasurable.nullMeasurable measurableSet_Ioi
  have hbadReal : M.real bad ≤ 808*rectangleMean g RA RB/saving :=
    measureReal_large_totalDefect_le g RA RB hPF hB za zb hsaving
  have houtput := measureReal_output_event_ge P ν F bHi aLo hL ε E ρ hρm σ hσ
    (siGap bHi aLo) saving failure bad hfailure hbad (by
      intro o ho
      have hexp := hcoin n
      have h7 : (7/8 : ℝ) ≤ 1-Real.exp (-θ*(m : ℝ)*H/(n : ℝ)) := by linarith only [hexp]
      exact (ENNReal.ofReal_le_ofReal h7).trans (hcond ρ hρ o ho).2)
    (ae_saving_implies_rectangle_event hPF g RA RB za zb hza hzb hB hscale ρ hretained hab hL ε)
  let Q := siOutputLaw P ν F bHi aLo ε E
  let := SI.auxiliary_probability F hL ε E
  let : IsProbabilityMeasure (siInputLaw P ν F aLo ε E) := by unfold siInputLaw; infer_instance
  let : IsProbabilityMeasure Q := by dsimp only [Q, siOutputLaw]; infer_instance
  let A := routeSavingEvent σ saving
  have hA : MeasurableSet A := measurableSet_routeSavingEvent hσ saving
  obtain ⟨_, _, _, _, _, _, _, _, htransfer⟩ := hLikelihood E ε hε0 hε1 (U.Index → U.Sample) ν
  have hecard : (E.card : ℝ) ≤ 2*V*(n : ℝ)^2 := by
    have hh : (E.card : ℝ) ≤ 2*(S.card : ℝ) := by exact_mod_cast siRegionEdges_card_le S
    exact hh.trans (by nlinarith only [hcard])
  have heK : Real.exp (siChiSquare F bHi aLo*(E.card)*(ε : ℝ)^2) ≤ K :=
    Real.exp_le_exp.mpr (likelihood_exponent_le (siChiSquare_nonneg F bHi aLo) E hecard rfl)
  have htrans : Q.real A ^ 2 ≤ K*M.real A := by
    apply real_likelihood_transfer M Q A hK0.le
    exact (htransfer A hA).trans (mul_le_mul (ENNReal.ofReal_le_ofReal heK) le_rfl bot_le bot_le)
  have hβ : 0 ≤ rectangleMean g RA RB := by
    exact (integral_signedPeriod_nonneg hPF hB RA 0).trans (le_max_left _ _)
  apply saving_transfer_lower_bound hβ hsaving (by norm_num : (0 : ℝ) < 404) hK (le_refl (1/8 : ℝ))
    (measureReal_rectangleSavingEvent_le g RA RB hPF hB za zb hscale hsaving) ?_ htrans
  rw [show 2*404*rectangleMean g RA RB/saving = 808*rectangleMean g RA RB/saving by ring]
  linarith only [houtput, hfailureReal, hbadReal]

end AhlbergHoffman.Strict.Roads
