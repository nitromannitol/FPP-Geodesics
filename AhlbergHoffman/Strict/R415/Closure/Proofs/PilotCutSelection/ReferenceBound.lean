/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.AnnularSource
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Defs.CutEvent
import Mathlib.Tactic

/-! # The gauge at a selected cut is controlled by the mark error

* The gauge envelope at a cell is finite. Each window is a compact parameter interval
  (`PilotAccess.inWindow_iff`), and the gauge and the raw occurrence cost are continuous
  (`gaugeEnvelope_lt_top`).
* A contact gauge, of a label near the cell at an occurrence in the window, is one of the
  envelope's suprema. On `localV = gaugeEnvelope` it is therefore at most `a_n` times the cell's
  objective (`abs_gauge_sub_le_objective`).
* The walk from `0` has length at most `Klen · ℓ¹(target) ≤ n^(L+2)` and speed at most one, so
  every mark cell lies in `cellBox (0,0) (n^(L+5))` (`cell_mem_cutBox`).
* With `objective(cut cell) ≤ markError(mark cell) ≤ λ n / a_n` (from the choice of the selected cut and the cut event),
  every contact gauge at the cut is within `λ n` of the centering (`contact_gauge_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The gauge envelope is finite.** -/
theorem gaugeEnvelope_lt_top (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ω : I.Ω) : RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω < ⊤ := by
  unfold RealizedAccess.gaugeEnvelope
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun ℓ _ => ?_,
    ENNReal.sum_lt_top.mpr fun ℓ _ => ?_⟩
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω)) := isCompact_Icc
    have hf : Continuous fun u => |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| :=
      ((PilotAccess.continuous_gauge hPF hp hMoment hμ I o ℓ ω).sub continuous_const).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup₂_le fun u hu => ?_) (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨u, (PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp hu,
      rfl⟩)
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω) ×ˢ Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω)) := isCompact_Icc.prod isCompact_Icc
    have hf : Continuous fun x : ℝ × ℝ => |P2.rawOccurrenceCost I.f.h
        (RealizedAccess.environment I o ω) (RealizedAccess.road I o ℓ ω) x.1 x.2| :=
      (PilotAccess.continuous_rawOccurrenceCost₂ _ _ _).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun t => iSup_le fun hut => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨(u, t),
      ⟨(PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp hut.1,
        (PilotAccess.inWindow_iff I o D.window ℓ c ω t).mp hut.2⟩, rfl⟩)

/-- **A contact gauge is at most `a_n` times the cell's objective.** -/
theorem abs_gauge_sub_le_objective (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ω : I.Ω)
    (hV : RealizedAccess.localV hPF hp hMoment hμ D I o c ω =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω)
    {l : RoadLabel} (hl : l ∈ nearLabels D.labelRadius c) {u : ℝ}
    (hu : RealizedAccess.InWindow I o D.window l c ω u) :
    |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      gaugeNorm D I * (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) := by
  have hterm : ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
      RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω := by
    unfold RealizedAccess.gaugeEnvelope
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c ω u),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
          RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) (fun _ _ => bot_le) hl)
    exact le_iSup₂ (f := fun (u : ℝ) (_ : RealizedAccess.InWindow I o D.window l c ω u) =>
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) u hu
  have hfin := gaugeEnvelope_lt_top hPF hp hMoment hμ D I o c ω
  have h1 : |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
      RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
      (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
    have := ENNReal.toReal_mono hfin.ne hterm
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at this
  have hpos : 0 < gaugeNorm D I := by
    unfold gaugeNorm
    exact Real.rpow_pos_of_pos (by exact_mod_cast I.n.pos) _
  have h2 := le_mul_jointObjective_right (β := I.β) hpos (cellEnvelope (I.Q F) (RealizedAccess.cell I o)
    (phaseSet I) (cellBox c D.supportRadius)
    (RealizedAccess.localU hPF hp hMoment hμ D I o c))
    (fun ω => (RealizedAccess.localV hPF hp hMoment hμ D I o c ω).toNNReal) ω
  have h3 : ((fun ω => (RealizedAccess.localV hPF hp hMoment hμ D I o c ω).toNNReal) ω : ℝ) =
      (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
    simp only [hV, ENNReal.coe_toNNReal_eq_toReal]
  rw [h3] at h2
  exact h1.trans h2

/-- **Every mark cell lies in the cut-event box.** -/
theorem cell_mem_cutBox (I : Run P p S) (o : Fin 2)
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {L : ℕ}
    (hlen : (γ.length : ℝ) ≤ ((I.n : ℕ) : ℝ) ^ ((L : ℝ) + 2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) γ.length) :
    (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ t 0⌋,
      ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ t 1⌋) ∈
      cellBox (0, 0) ((I.n : ℕ) ^ (L + 5)) := by
  have hn100 : (100 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by
    have := norm_nonneg (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))
    linarith
  have hspeed := walk_speed_le_one I o hfine γ t 0
  have h0 : Geometry.walkCoordinates (sourceFrame I o) I.n γ 0 = 0 := by
    have h := Geometry.walkCoordinates_natCast (sourceFrame I o) (I.n : ℝ) γ 0
    simp only [Nat.cast_zero, SimpleGraph.Walk.getVert_zero] at h
    rw [h]
    have hz : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hz, smul_zero, map_zero]
  rw [h0, dist_zero_right, sub_zero, abs_of_nonneg ht.1] at hspeed
  have hnorm : ‖Geometry.walkCoordinates (sourceFrame I o) I.n γ t‖ ≤
      ((I.n : ℕ) : ℝ) ^ ((L : ℝ) + 2) := (hspeed.trans ht.2).trans hlen
  have hpow : ((I.n : ℕ) : ℝ) ^ ((L : ℝ) + 2) + 1 ≤ (((I.n : ℕ) ^ (L + 5) : ℕ) : ℝ) := by
    have e1 : ((I.n : ℕ) : ℝ) ^ ((L : ℝ) + 2) = ((I.n : ℕ) : ℝ) ^ (L + 2) := by
      rw [show (L : ℝ) + 2 = ((L + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [e1]
    push_cast
    have h1 : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) ^ (L + 2) := one_le_pow₀ (by linarith)
    have h2 : ((I.n : ℕ) : ℝ) ^ (L + 5) = ((I.n : ℕ) : ℝ) ^ (L + 2) * ((I.n : ℕ) : ℝ) ^ 3 := by
      rw [← pow_add]
    have h3 : (2 : ℝ) ≤ ((I.n : ℕ) : ℝ) ^ 3 := by
      have h4 : (100 : ℝ) ^ 3 ≤ ((I.n : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn100 3
      linarith
    rw [h2]
    nlinarith
  have hc (i : Fin 2) : |⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ t i⌋| ≤
      (((I.n : ℕ) ^ (L + 5) : ℕ) : ℤ) := by
    have hi := (norm_le_pi_norm (Geometry.walkCoordinates (sourceFrame I o) I.n γ t) i).trans
      hnorm
    rw [Real.norm_eq_abs] at hi
    have h1 := Int.floor_le (Geometry.walkCoordinates (sourceFrame I o) I.n γ t i)
    have h2 := Int.lt_floor_add_one (Geometry.walkCoordinates (sourceFrame I o) I.n γ t i)
    have ha := abs_le.mp hi
    have u1 : ((⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ t i⌋ : ℤ) : ℝ) ≤
        (((I.n : ℕ) ^ (L + 5) : ℕ) : ℝ) := by linarith
    have u2 : -(((I.n : ℕ) ^ (L + 5) : ℕ) : ℝ) ≤
        ((⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ t i⌋ : ℤ) : ℝ) := by linarith
    rw [abs_le]
    constructor
    · exact_mod_cast u2
    · exact_mod_cast u1
  rw [mem_cellBox]
  exact ⟨by simpa using hc 0, by simpa using hc 1⟩

/-- **A contact gauge at the selected cut is within `λ n` of the centering.** -/
theorem contact_gauge_le (D : AccessDesign) (hlabel : D.labelRadius = 4) (hwin : 2 ≤ D.window)
    (I : Run P p S) (o : Fin 2) (ω : I.Ω) (c c₀ : ℤ × ℤ) {lam : ℝ}
    (hV : RealizedAccess.localV hPF hp hMoment hμ D I o c ω =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c ω)
    (hobj : RealizedAccess.objective hPF hp hMoment hμ D I o c ω ≤
      RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω)
    (hmark : (RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω : ℝ) ≤
      lam * (I.n : ℝ) / gaugeNorm D I)
    {l : RoadLabel} (hl : l ∈ nearLabels 4 c) {u : ℤ}
    (hu : |(RealizedAccess.road I o l ω).1.2 u - RealizedAccess.centerLevel I o l c ω| ≤ 2) :
    |RealizedAccess.gauge hPF hp hMoment hμ I o l ω u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤ lam * (I.n : ℝ) := by
  have hpos : 0 < gaugeNorm D I := by
    unfold gaugeNorm
    exact Real.rpow_pos_of_pos (by exact_mod_cast I.n.pos) _
  have hinw : RealizedAccess.InWindow I o D.window l c ω u := by
    have h2 : (2 : ℝ) ≤ (D.window : ℝ) := by exact_mod_cast hwin
    have h' := abs_le.mp hu
    exact ⟨by linarith, by linarith⟩
  have h1 := abs_gauge_sub_le_objective hPF hp hMoment hμ D I o c ω hV (hlabel ▸ hl) hinw
  have hobj' : (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) ≤
      (RealizedAccess.markError hPF hp hMoment hμ D I o c₀ ω : ℝ) := by exact_mod_cast hobj
  calc _ ≤ gaugeNorm D I * (RealizedAccess.objective hPF hp hMoment hμ D I o c ω : ℝ) := h1
    _ ≤ gaugeNorm D I * (lam * (I.n : ℝ) / gaugeNorm D I) :=
        mul_le_mul_of_nonneg_left (hobj'.trans hmark) hpos.le
    _ = lam * (I.n : ℝ) := by field_simp

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
