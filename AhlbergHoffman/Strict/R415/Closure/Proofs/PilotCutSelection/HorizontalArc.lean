/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.AnnularSource
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.SelectedVisit
import Mathlib.Tactic

/-! # A good terminal arc moves forward

* `InCone v` says `‖v‖ ≤ 2 v₀`. The cone is closed under sums. If every fine interval meeting
  `[t, b]` has its increment in the cone, then `‖x(b) − x(t)‖ ≤ 2 (x₀(b) − x₀(t)) + 9ϱ`
  (`forward_of_cone`). The proof sums the increments of the fine intervals covering `[t, b]`;
  the two end pieces lie in fine traces of radius `ϱ`.
* Under the predicate of the chosen frame, `frame.symm eₒ` is within `precision` of
  `orientEnd`. Hence the source coordinates of `orientEnd` are `(1, −s)/(1 − s²)` up to
  `1/10⁴`, and the source frame has norm at most `fb` (`endpoint_source`). Every normalized
  increment in `Uf` (angle `≤ 1/(100(fb+1))`) is therefore in the cone (`inCone_of_mem_Uf`),
  and a good terminal arc moves forward (`forward_of_terminalGood`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

/-! ### The forward cone -/

/-- Directions within slope one of the first axis. -/
def InCone (v : Fin 2 → ℝ) : Prop := ‖v‖ ≤ 2 * v 0

theorem inCone_zero : InCone 0 := by
  simp [InCone]

theorem InCone.add {v w : Fin 2 → ℝ} (hv : InCone v) (hw : InCone w) : InCone (v + w) := by
  unfold InCone at *
  calc ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le v w
    _ ≤ 2 * v 0 + 2 * w 0 := add_le_add hv hw
    _ = 2 * (v + w) 0 := by simp only [Pi.add_apply]; ring

theorem InCone.smul {v : Fin 2 → ℝ} (hv : InCone v) {c : ℝ} (hc : 0 ≤ c) : InCone (c • v) := by
  unfold InCone at *
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, Pi.smul_apply, smul_eq_mul]
  nlinarith

/-- **Forward motion along a fine partition.** -/
theorem forward_of_cone {X : ℝ → Fin 2 → ℝ} {ϱ L : ℝ} {M : ℕ}
    (fp : Geometry.FinePartition X ϱ 0 L M) {ts b : ℝ} (hts0 : 0 ≤ ts) (htsb : ts < b)
    (hbL : b ≤ L)
    (hcone : ∀ j : Fin M, fp.time j.castSucc ≤ b → ts ≤ fp.time j.succ →
      InCone (X (fp.time j.succ) - X (fp.time j.castSucc))) :
    ‖X b - X ts‖ ≤ 2 * (X b 0 - X ts 0) + 9 * ϱ := by
  classical
  let T : ℕ → ℝ := fun k => fp.time ⟨min k M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hTmono : Monotone T := fun k k' h =>
    fp.increasing.monotone (Fin.mk_le_mk.mpr (min_le_min h le_rfl))
  have hT0 : T 0 = 0 := by
    have h0 : (⟨min 0 M, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (M + 1)) = 0 :=
      Fin.ext (by simp)
    change fp.time _ = 0
    rw [h0]
    exact fp.first
  have hTM : ∀ k, M ≤ k → T k = L := by
    intro k hk
    have hk' : (⟨min k M, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (M + 1)) = Fin.last M :=
      Fin.ext (by simp [min_eq_right hk])
    change fp.time _ = L
    rw [hk']
    exact fp.last
  have hM : 1 ≤ M := by
    by_contra h
    push Not at h
    have hL : L = 0 := by
      have h' := hTM 0 (by omega)
      rw [hT0] at h'
      linarith
    linarith
  have hT_eq : ∀ k (hk : k < M), T k = fp.time (⟨k, hk⟩ : Fin M).castSucc ∧
      T (k + 1) = fp.time (⟨k, hk⟩ : Fin M).succ := by
    intro k hk
    constructor
    · change fp.time _ = _
      congr 1
      exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
    · change fp.time _ = _
      congr 1
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
  have hϱ : 0 ≤ ϱ := by
    have h := fp.trace_ball ⟨0, hM⟩ (fp.time (⟨0, hM⟩ : Fin M).castSucc)
      ⟨le_rfl, (fp.increasing (Fin.castSucc_lt_succ (i := ⟨0, hM⟩))).le⟩
    rwa [dist_self] at h
  have hP0 : T 0 ≤ ts := by rw [hT0]; exact hts0
  have hTj0 : T (Nat.findGreatest (fun k => T k ≤ ts) M) ≤ ts :=
    Nat.findGreatest_spec (P := fun k => T k ≤ ts) (Nat.zero_le M) hP0
  have hj0M : Nat.findGreatest (fun k => T k ≤ ts) M ≤ M := Nat.findGreatest_le M
  have hj0g : ∀ k, Nat.findGreatest (fun k => T k ≤ ts) M < k → k ≤ M → ts < T k :=
    fun k h1 h2 => not_le.mp (Nat.findGreatest_is_greatest h1 h2)
  set j0 := Nat.findGreatest (fun k => T k ≤ ts) M with hj0
  have hex : ∃ k, b ≤ T (k + 1) := ⟨M, by rw [hTM (M + 1) (by omega)]; exact hbL⟩
  have hTj1 : b ≤ T (Nat.find hex + 1) := Nat.find_spec hex
  have hj1min : ∀ k < Nat.find hex, T (k + 1) < b := fun k hk => not_le.mp (Nat.find_min hex hk)
  have hj1M : Nat.find hex < M := by
    have h' := Nat.find_min' hex (show b ≤ T ((M - 1) + 1) by
      rw [show M - 1 + 1 = M by omega, hTM M le_rfl]; exact hbL)
    omega
  set j1 := Nat.find hex with hj1
  have hTj1b : T j1 ≤ b := by
    rcases Nat.eq_zero_or_pos j1 with h | h
    · rw [h, hT0]; linarith
    · have h' := hj1min (j1 - 1) (by omega)
      rw [show j1 - 1 + 1 = j1 by omega] at h'
      exact h'.le
  have hj0j1 : j0 ≤ j1 := by
    by_contra h
    push Not at h
    have h' := hTmono (show j1 + 1 ≤ j0 by omega)
    linarith
  have hj0M' : j0 < M := lt_of_le_of_lt hj0j1 hj1M
  have hacc : ∀ k, j0 ≤ k → k ≤ j1 + 1 → InCone (X (T k) - X (T j0)) := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => simp only [sub_self]; exact inCone_zero
    | succ k hk ih =>
      have hkM : k < M := by omega
      obtain ⟨e1, e2⟩ := hT_eq k hkM
      have hstep := hcone ⟨k, hkM⟩ (by rw [← e1]; exact (hTmono (by omega : k ≤ j1)).trans hTj1b)
        (by rw [← e2]; exact (hj0g (k + 1) (by omega) (by omega)).le)
      have heq : X (T (k + 1)) - X (T j0) =
          (X (T k) - X (T j0)) + (X (fp.time (⟨k, hkM⟩ : Fin M).succ) -
            X (fp.time (⟨k, hkM⟩ : Fin M).castSucc)) := by
        rw [← e1, ← e2]
        abel
      rw [heq]
      exact (ih (by omega)).add hstep
  have hV' : InCone (X (T (j1 + 1)) - X (T j0)) := hacc (j1 + 1) (by omega) le_rfl
  obtain ⟨f1, f2⟩ := hT_eq j0 hj0M'
  obtain ⟨g1, g2⟩ := hT_eq j1 hj1M
  have hend1 : dist (X ts) (X (T j0)) ≤ ϱ := by
    rw [f1]
    exact fp.trace_ball ⟨j0, hj0M'⟩ ts ⟨by rw [← f1]; exact hTj0,
      by rw [← f2]; exact (hj0g (j0 + 1) (by omega) (by omega)).le⟩
  have hend2 : dist (X b) (X (T (j1 + 1))) ≤ 2 * ϱ := by
    rw [g2]
    exact fp.trace_diameter ⟨j1, hj1M⟩ ⟨by rw [← g1]; exact hTj1b, by rw [← g2]; exact hTj1⟩
      ⟨(fp.increasing (Fin.castSucc_lt_succ (i := ⟨j1, hj1M⟩))).le, le_rfl⟩
  have htri : ‖X b - X ts‖ ≤ ‖X (T (j1 + 1)) - X (T j0)‖ + dist (X b) (X (T (j1 + 1))) +
      dist (X ts) (X (T j0)) := by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖X b - X ts‖ = ‖((X (T (j1 + 1)) - X (T j0)) + (X b - X (T (j1 + 1)))) -
          (X ts - X (T j0))‖ := by congr 1; abel
      _ ≤ ‖(X (T (j1 + 1)) - X (T j0)) + (X b - X (T (j1 + 1)))‖ + ‖X ts - X (T j0)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have c1 : |X b 0 - X (T (j1 + 1)) 0| ≤ dist (X b) (X (T (j1 + 1))) := by
    have h := norm_le_pi_norm (X b - X (T (j1 + 1))) 0
    rw [← dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] at h
    exact h
  have c2 : |X ts 0 - X (T j0) 0| ≤ dist (X ts) (X (T j0)) := by
    have h := norm_le_pi_norm (X ts - X (T j0)) 0
    rw [← dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] at h
    exact h
  unfold InCone at hV'
  rw [Pi.sub_apply] at hV'
  have a1 := abs_le.mp c1
  have a2 := abs_le.mp c2
  linarith

/-! ### The chosen frame -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The predicate of the chosen frame. -/
abbrev FramePred (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Prop :=
  sourceFramePredicate I.f I.request.s (sourceFramePrecision hPF hp hMoment hμ I.f I.request)
    I.plan.g

theorem sourceFrameBudget_pos (f : FlatFace μ) : 0 < sourceFrameBudget f := by
  unfold sourceFrameBudget
  positivity

theorem sourceFramePrecision_le (f : FlatFace μ)
    (r : Request (sourceConstants hPF hp hMoment hμ f)) :
    sourceFramePrecision hPF hp hMoment hμ f r ≤ 1 / (10000 * (sourceFrameBudget f + 1) ^ 6) := by
  have hb := sourceFrameBudget_pos f
  show min _ (min r.η 1) / (10000 * (sourceFrameBudget f + 1) ^ 6) ≤ _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem sourceFrame_eq_oriented (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : Plane) : sourceFrame I o x = orientedFrame I.plan.g o x := by
  funext i
  rw [sourceFrame, Recipes.Integrator.PieceLinks.primaryFrame_apply]
  fin_cases i
  · simp [orientedFrame_zero]
  · simp [orientedFrame_one]

theorem norm_sourceFrame_le (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) (x : Plane) :
    ‖sourceFrame I o x‖ ≤ sourceFrameBudget I.f * ‖x‖ := by
  rw [sourceFrame_eq_oriented]
  exact ((orientedFrame I.plan.g o : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hpred.2.2.2.2 o).1) (norm_nonneg _))

/-- The source coordinates of the frame's own basis vector for orientation `o`. -/
theorem sourceFrame_basis (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1)) 0 = 1 / (1 - (I.plan.g.s : ℝ) ^ 2) ∧
    sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1)) 1 =
      -(I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) := by
  rw [sourceFrame, Recipes.Integrator.PieceLinks.primaryFrame_apply]
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · simp only [↓reduceIte, one_ne_zero]
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.networkFrame_zero,
      show Gauges.transverse 0 = 1 by decide,
      Recipes.Integrator.LinkCoding.MomentEstimates.networkFrame_one,
      ContinuousLinearEquiv.apply_symm_apply]
    simp
  · simp only [↓reduceIte, one_ne_zero]
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.networkFrame_one,
      show Gauges.transverse 1 = 0 by decide,
      Recipes.Integrator.LinkCoding.MomentEstimates.networkFrame_zero,
      ContinuousLinearEquiv.apply_symm_apply]
    simp

/-- **The endpoint direction in source coordinates.** -/
theorem endpoint_source (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    1 / 2 ≤ sourceFrame I o (orientEnd I.f o) 0 ∧
      |sourceFrame I o (orientEnd I.f o) 1| ≤ sourceFrame I o (orientEnd I.f o) 0 := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hb := sourceFrameBudget_pos I.f
  have hprec := sourceFramePrecision_le hPF hp hMoment hμ I.f I.request
  set fb := sourceFrameBudget I.f with hfb
  set prec := sourceFramePrecision hPF hp hMoment hμ I.f I.request with hprecdef
  have hδ : ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ < prec := by
    obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
    · simpa [orientEnd] using hpred.2.1
    · simpa [orientEnd] using hpred.2.2.1
  have hsmall : ‖sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)‖ ≤
      1 / 10000 := by
    refine (norm_sourceFrame_le hPF hp hMoment hμ I hpred o _).trans ?_
    have h1 : fb * ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ ≤ fb * prec :=
      mul_le_mul_of_nonneg_left hδ.le hb.le
    have h2 : fb * prec ≤ fb * (1 / (10000 * (fb + 1) ^ 6)) :=
      mul_le_mul_of_nonneg_left hprec hb.le
    have h3 : fb * (1 / (10000 * (fb + 1) ^ 6)) ≤ 1 / 10000 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : fb ≤ (fb + 1) ^ 6 := by
        have h5 : fb + 1 ≤ (fb + 1) ^ 6 :=
          le_self_pow₀ (by linarith) (by norm_num)
        linarith
      nlinarith
    linarith
  have hsplit : orientEnd I.f o = I.plan.g.frame.symm (Pi.single o 1) -
      (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o) := by abel
  obtain ⟨hb0, hb1⟩ := sourceFrame_basis hPF hp hMoment hμ I o
  have hc0 := (abs_le.mp ((norm_le_pi_norm (sourceFrame I o
    (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)) 0).trans hsmall))
  have hc1 := (abs_le.mp ((norm_le_pi_norm (sourceFrame I o
    (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)) 1).trans hsmall))
  rw [hsplit, map_sub, Pi.sub_apply, Pi.sub_apply, hb0, hb1]
  set d := sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)
  have hD : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hD1 : 1 - (I.plan.g.s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hinv : 1 ≤ 1 / (1 - (I.plan.g.s : ℝ) ^ 2) := by
    rw [le_div_iff₀ hD]; linarith
  have hgap : 3 / 4 ≤ 1 / (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) /
      (1 - (I.plan.g.s : ℝ) ^ 2) := by
    rw [← sub_div, le_div_iff₀ hD]
    nlinarith
  have hsd : 0 ≤ (I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) := div_nonneg hs0 hD.le
  constructor
  · linarith
  · rw [abs_le]
    constructor
    · have : -(I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) =
          -((I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2)) := neg_div _ _
      rw [this]
      linarith
    · have : -(I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) =
          -((I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2)) := neg_div _ _
      rw [this]
      linarith

/-- **Every good normalized increment is in the forward cone.** -/
theorem inCone_of_mem_Uf (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) (x : Plane)
    (hx : (μ.1 x)⁻¹ • x ∈ (fineAt hPF hp hMoment hμ I o).Uf) :
    InCone (sourceFrame I o x) := by
  have hb := sourceFrameBudget_pos I.f
  obtain ⟨hA, hB⟩ := endpoint_source hPF hp hMoment hμ I hpred o
  have hx' : 0 < μ.1 ((μ.1 x)⁻¹ • x) ∧ ‖(μ.1 ((μ.1 x)⁻¹ • x))⁻¹ • ((μ.1 x)⁻¹ • x) -
      orientEnd I.f o‖ < 1 / (100 * (sourceFrameBudget I.f + 1)) := by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
  obtain ⟨hpos, hclose⟩ := hx'
  have hμx : 0 < μ.1 x := by
    rcases (apply_nonneg μ.1 x).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, inv_zero, zero_smul, map_zero] at hpos
      exact lt_irrefl _ hpos
  have hμy : μ.1 ((μ.1 x)⁻¹ • x) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμx),
      inv_mul_cancel₀ hμx.ne']
  rw [hμy, inv_one, one_smul] at hclose
  set y := (μ.1 x)⁻¹ • x with hy
  have hxy : x = μ.1 x • y := by rw [hy, smul_inv_smul₀ hμx.ne']
  rw [hxy, map_smul]
  refine InCone.smul ?_ hμx.le
  have hd : ‖sourceFrame I o (y - orientEnd I.f o)‖ ≤ 1 / 100 := by
    refine (norm_sourceFrame_le hPF hp hMoment hμ I hpred o _).trans ?_
    have h1 : sourceFrameBudget I.f * ‖y - orientEnd I.f o‖ ≤
        sourceFrameBudget I.f * (1 / (100 * (sourceFrameBudget I.f + 1))) :=
      mul_le_mul_of_nonneg_left hclose.le hb.le
    have h2 : sourceFrameBudget I.f * (1 / (100 * (sourceFrameBudget I.f + 1))) ≤ 1 / 100 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hsplit : y = orientEnd I.f o + (y - orientEnd I.f o) := by abel
  have hd0 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o (y - orientEnd I.f o)) 0).trans hd)
  have hnorm_e : ‖sourceFrame I o (orientEnd I.f o)‖ = sourceFrame I o (orientEnd I.f o) 0 := by
    rw [Geometry.fin_two_norm]
    have h0 : |sourceFrame I o (orientEnd I.f o) 0| = sourceFrame I o (orientEnd I.f o) 0 :=
      abs_of_nonneg (by linarith)
    rw [h0]
    exact max_eq_left hB
  unfold InCone
  rw [hsplit, map_add, Pi.add_apply]
  have htri := norm_add_le (sourceFrame I o (orientEnd I.f o)) (sourceFrame I o (y - orientEnd I.f o))
  rw [hnorm_e] at htri
  linarith

/-- **A good terminal arc moves forward.** -/
theorem forward_of_terminalGood (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {M : ℕ} (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length M) {a b : ℝ}
    (hgood : terminalGood I o γ (fineAt hPF hp hMoment hμ I o) fp a b)
    (hts0 : 0 ≤ terminalStart I o γ (fineAt hPF hp hMoment hμ I o).H a b)
    (htsb : terminalStart I o γ (fineAt hPF hp hMoment hμ I o).H a b < b) (hbL : b ≤ γ.length) :
    ‖Geometry.walkCoordinates (sourceFrame I o) I.n γ b -
        Geometry.walkCoordinates (sourceFrame I o) I.n γ
          (terminalStart I o γ (fineAt hPF hp hMoment hμ I o).H a b)‖ ≤
      2 * (Geometry.walkCoordinates (sourceFrame I o) I.n γ b 0 -
        Geometry.walkCoordinates (sourceFrame I o) I.n γ
          (terminalStart I o γ (fineAt hPF hp hMoment hμ I o).H a b) 0) +
      9 * (fineAt hPF hp hMoment hμ I o).ϱ := by
  refine forward_of_cone fp hts0 htsb hbL (fun j h1 h2 => ?_)
  have h := inCone_of_mem_Uf hPF hp hMoment hμ I hpred o _ (hgood j h1 h2)
  simpa only [fineIncrement, ContinuousLinearEquiv.apply_symm_apply] using h

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
