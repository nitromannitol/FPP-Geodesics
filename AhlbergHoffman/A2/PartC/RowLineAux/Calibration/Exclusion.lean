/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Calibration.Orbits
public import AhlbergHoffman.A2.Core.Stationary
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Averages
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Asymptotics
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Ancestry

/-! # Calibration exclusion for a finite successor-invariant rooted-line measure -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.RowCalibration

theorem ae_no_calibrated_velocity {X : Type*} [MeasurableSpace X]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Q : Measure X} (S : X ≃ᵐ X) (hS : MeasurePreserving S Q Q)
    (π : X → Config) (hπ : Measurable π) (hac : Q.map π ≪ P)
    (ℓ : X → ℤ → ℤ × ℤ) (hℓm : Measurable ℓ) (h0 : ∀ w, ℓ w 0 = 0)
    (hgeo : ∀ᵐ w ∂Q, IsBigeodesic (π w) (ℓ w))
    (hpath : ∀ w, ℓ (S w) = RowVelocity.rootedShift (ℓ w) 1)
    (henv : ∀ w, π (S w) = R418.envAct (ℓ w 1) (π w))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r)
    (hfin : ∀ᵐ ω ∂P, ∀ y, (ancestors (G ω) y).Finite)
    (hA06 : ∀ ω : Config, IsMetricConfig ω →
      ∀ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) →
        IsBusemann ω (H 0) B → ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hzero : ∀ d : X → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
      (∀ᵐ a ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, d (S^[j] a)) atTop (𝓝 0)) → ∀ᵐ a ∂Q, d a = 0) :
    ∀ᵐ w ∂Q, ∀ V : Plane, μ.1 V = r V →
      ¬ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w n)) atTop (𝓝 V) := by
  obtain ⟨b, hbm, hbc, hbus⟩ := Calibration.exists_busemann_on_extension
    (isStationaryExtension_self_of_translationInvariant hP.ergodic.1) hG
  let d : X → ℝ := fun w => min (max
    ((passageTime (π w) 0 (ℓ w 1) : ℝ) - b (π w) 0 (ℓ w 1)) 0) 1
  have hdm : Measurable d := by
    have hT : Measurable (fun p : X × (ℤ × ℤ) => (passageTime (π p.1) 0 p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z =>
        (Shape.measurable_passageTime_real 0 z).comp hπ
    have hB : Measurable (fun p : X × (ℤ × ℤ) => b (π p.1) 0 p.2) :=
      measurable_from_prod_countable_left fun z => (hbm 0 z).comp hπ
    exact (((hT.sub hB).comp (measurable_id.prodMk
      ((measurable_pi_apply 1).comp hℓm))).max measurable_const).min measurable_const
  have hd : ∀ w, 0 ≤ d w ∧ d w ≤ 1 :=
    fun w => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hz := Calibration.ae_eq_zero_of_tendsto_average S hS.measurable hzero hdm hd
  have hzall : ∀ᵐ w ∂Q, ∀ n : ℕ,
      (Tendsto (fun k => birkhoffAverage ℝ S d k (S^[n] w)) atTop (𝓝 0) →
        d (S^[n] w) = 0) ∧
      (Tendsto (fun k => birkhoffAverage ℝ S d k (S.symm^[n] w)) atTop (𝓝 0) →
        d (S.symm^[n] w) = 0) :=
    ae_all_iff.2 fun n => ((hS.iterate n).quasiMeasurePreserving.ae hz).and
      (((hS.symm S).iterate n).quasiMeasurePreserving.ae hz)
  have hpull {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ w ∂Q, p (π w) :=
    ae_of_ae_map hπ.aemeasurable (hac.ae_le hp)
  filter_upwards [hzall, hpull (ae_isMetricConfig P hP), hpull hG.1.2.1,
    hpull hG.1.2.2.2, hpull hfin, hpull hμ, hpull hbus, hgeo]
    with w hzw hω hr hc hf hshape hb hℓ V hmatch hV
  have hnonneg : ∀ x y, 0 ≤ (passageTime (π w) x y : ℝ) - b (π w) x y := by
    intro x y
    exact sub_nonneg.2 ((le_abs_self _).trans (R418.isBusemann_abs_le (hb.1 0) x y))
  have hdshift (t : X) (i : ℤ)
      (ht : π t = R418.envAct (ℓ w i) (π w))
      (hp : ℓ t 1 = ℓ w (i + 1) - ℓ w i) :
      d t = min ((passageTime (π w) (ℓ w i) (ℓ w (i + 1)) : ℝ) -
        b (π w) (ℓ w i) (ℓ w (i + 1))) 1 := by
    dsimp only [d]
    rw [ht, hp, R418.passageTime_envAct, hbc, zero_add, sub_add_cancel,
      max_eq_left (hnonneg _ _)]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      ((passageTime (π w) (ℓ w j) (ℓ w ((j : ℤ) + 1)) : ℝ) -
        b (π w) (ℓ w j) (ℓ w ((j : ℤ) + 1))) =
      (passageTime (π w) 0 (ℓ w n) : ℝ) - b (π w) 0 (ℓ w n) := by
    intro n
    rw [Finset.sum_sub_distrib, Velocity.passageTime_eq_sum hℓ (h0 w)]
    congr 1
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, h0]
      have hh := R418.isBusemann_add (hb.1 0) 0 0 0
      linarith only [hh]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← R418.isBusemann_add (hb.1 0)]
      simp only [Nat.cast_add, Nat.cast_one]
  have hℓinj := (Glue.isLine_planar hω.1 hℓ).injective
  have hXinj : Function.Injective (fun n : ℕ => ℓ w n) := by
    intro n m h
    exact_mod_cast hℓinj h
  have hlim := Calibration.tendsto_defect_div hshape hb.2 hXinj hV hmatch
  have havg : Tendsto (fun n => birkhoffAverage ℝ S d n w) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ => (hd _).1)) _ hlim
    intro n
    change (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] w) ≤ _
    rw [← hsum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
    apply Finset.sum_le_sum
    intro j _
    rw [hdshift _ (j : ℤ) (iterate_env S π ℓ h0 hpath henv w j).1
      ((RowVelocity.iterate_path S ℓ h0 hpath w j).1 1)]
    exact min_le_left _ _
  have havgf : ∀ n : ℕ, Tendsto
      (fun k => birkhoffAverage ℝ S d k (S^[n] w)) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero => exact havg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Calibration.tendsto_average_zero_iff S hd _).2 ih
  have havgb : ∀ n : ℕ, Tendsto
      (fun k => birkhoffAverage ℝ S d k (S.symm^[n] w)) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero => exact havg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply (Calibration.tendsto_average_zero_iff S hd _).1
      simpa only [S.apply_symm_apply] using ih
  have hedge (t : X) (i : ℤ) (hz : d t = 0)
      (ht : π t = R418.envAct (ℓ w i) (π w))
      (hp : ℓ t 1 = ℓ w (i + 1) - ℓ w i) :
      ℓ w (i + 1) = G (π w) (ℓ w i) 1 := by
    rw [hdshift t i ht hp] at hz
    have hB : b (π w) (ℓ w i) (ℓ w (i + 1)) =
        passageTime (π w) (ℓ w i) (ℓ w (i + 1)) := by
      rcases min_choice ((passageTime (π w) (ℓ w i) (ℓ w (i + 1)) : ℝ) -
        b (π w) (ℓ w i) (ℓ w (i + 1))) 1 with h | h
      · rw [h] at hz
        linarith only [hz]
      · rw [h] at hz
        norm_num at hz
    apply (hA06 (π w) hω (G (π w)) (b (π w)) hr hc (hb.1 0) _ _).1
    have htight := Calibration.tight_of_passageTime_eq (hℓ i) 0 (by
      simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using hB)
    simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using htight
  have hstep : ∀ i : ℤ, ℓ w (i + 1) = G (π w) (ℓ w i) 1 := by
    intro i
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact hedge _ _ ((hzw n).1 (havgf n))
        (iterate_env S π ℓ h0 hpath henv w n).1
        ((RowVelocity.iterate_path S ℓ h0 hpath w n).1 1)
    · exact hedge _ _ ((hzw n).2 (havgb n))
        (iterate_env S π ℓ h0 hpath henv w n).2
        ((RowVelocity.iterate_path S ℓ h0 hpath w n).2 1)
  exact (Calibration.infinite_ancestors_of_line hω hr hc hℓinj hstep)
    (by simpa only [h0] using hf 0)

end AhlbergHoffman.A2.PartC.RowCalibration
