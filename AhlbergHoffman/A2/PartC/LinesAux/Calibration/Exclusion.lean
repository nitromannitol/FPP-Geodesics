/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Averages
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Asymptotics
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Ancestry
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Orbits

/-! # Exclusion of line velocities calibrated by a canonical family -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Calibration

/-- Finite ancestry excludes any velocity on which the shape norm and the canonical slope
agree. All measure-theoretic assertions here concern one fixed canonical family. -/
theorem ae_no_calibrated_velocity {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {occ : Ω → Set (ℤ × ℤ)}
    {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧
      s (τ z w) x = s w (x + z))
    (hline : ∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧
      (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧
        ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r)
    (hfin : ∀ᵐ ω ∂P, ∀ y, (ancestors (G ω) y).Finite)
    (hA06 : ∀ ω : Config, IsMetricConfig ω →
      ∀ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) →
        IsBusemann ω (H 0) B → ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hA07 : ∀ (Q' : Measure Ω) [IsProbabilityMeasure Q'] (S : Ω → Ω),
      MeasurePreserving S Q' Q' → ∀ d : Ω → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
        (∀ᵐ a ∂Q', Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          ∑ j ∈ Finset.range n, d (S^[j] a)) atTop (𝓝 0)) → ∀ᵐ a ∂Q', d a = 0) :
    ∀ᵐ w ∂Q, 0 ∈ occ w → ∀ V : Plane, μ.1 V = r V →
      ¬ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) 0 n)) atTop (𝓝 V) := by
  classical
  obtain ⟨b, hbm, hbc, hbus⟩ := exists_busemann_on_extension hE hG
  obtain ⟨K, hKm, hKfull, hKgood, hKinv⟩ :=
    Velocity.exists_invariant_conull hE (hcov.and hline)
  have hKc := fun w hw => (hKgood w hw).1
  have hKl := fun w hw => (hKgood w hw).2
  let E : Set Ω := K ∩ {w | 0 ∈ occ w}
  let a : Ω → ℤ × ℤ := Velocity.successorTranslation K occ s
  have ha : Measurable a := Velocity.measurable_successorTranslation hKm (hocc 0) (hs 0)
  have hab : Function.Bijective (fun w => τ (a w) w) :=
    Velocity.bijective_recenter_successor hE hKinv hKc
      (fun w hw x hx => ⟨(hKl w hw x hx).1, (hKl w hw x hx).2.1⟩)
  let S : Ω ≃ᵐ Ω := Velocity.recenterEquiv hE a ha hab
  have hS : MeasurePreserving S Q Q := Velocity.measurePreserving_recenter hE ha hab
  have hSon : ∀ w ∈ E, S w = τ (s w 0) w := by
    intro w hw
    change τ (Velocity.successorTranslation K occ s w) w = _
    rw [Velocity.successorTranslation_eq hw]
  let d : Ω → ℝ := fun w => min (max
    ((passageTime (π w) 0 (s w 0) : ℝ) - b w 0 (s w 0)) 0) 1
  have hdm : Measurable d := by
    have hT : Measurable (fun p : Ω × (ℤ × ℤ) => (passageTime (π p.1) 0 p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z =>
        (Shape.measurable_passageTime_real 0 z).comp hE.measurable_factor
    have hB : Measurable (fun p : Ω × (ℤ × ℤ) => b p.1 0 p.2) :=
      measurable_from_prod_countable_left fun z => hbm 0 z
    exact (((hT.sub hB).comp (measurable_id.prodMk (hs 0))).max measurable_const).min
      measurable_const
  have hd : ∀ w, 0 ≤ d w ∧ d w ≤ 1 :=
    fun w => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hzero := ae_eq_zero_of_tendsto_average S hS.measurable (hA07 Q S hS) hdm hd
  filter_upwards [hKfull, hE.ae_forall_act hzero, hE.ae_factor (ae_isMetricConfig P hP),
    hE.ae_factor hG.1.2.1, hE.ae_factor hG.1.2.2.2, hE.ae_factor hfin,
    hE.ae_factor hμ, hbus] with w hw hz hω hr hc hf hshape hb hw0 V hmatch hV
  obtain ⟨ℓ, hℓ, h0, hfollow⟩ := (hKl w hw 0 hw0).2.2
  have hrecE : ∀ i : ℤ, τ (ℓ i) w ∈ E := by
    intro i
    refine ⟨(hKinv _ _).2 hw, ?_⟩
    exact (hKc w hw (ℓ i) 0).1.2 (by simpa only [zero_add] using (hfollow i).1)
  have hdisp : ∀ i : ℤ, s (τ (ℓ i) w) 0 = s w (ℓ i) := by
    intro i
    simpa only [zero_add] using (hKc w hw (ℓ i) 0).2
  have hrec : ∀ i : ℤ, S (τ (ℓ i) w) = τ (ℓ (i + 1)) w := by
    intro i
    rw [hSon _ (hrecE i), hdisp, ← hE.act_add, add_comm (s w (ℓ i)) (ℓ i),
      ← (hfollow i).2]
  have harrow : ∀ n : ℕ, arrowPath (s w) 0 n = ℓ n := by
    intro n
    induction n with
    | zero => exact h0.symm
    | succ n ih =>
      rw [arrowPath_succ, ih]
      simpa only [Nat.cast_add, Nat.cast_one] using (hfollow (n : ℤ)).2.symm
  have hVℓ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V) :=
    hV.congr fun n => by rw [harrow]
  have hℓinj := (Glue.isLine_planar hω.1 hℓ).injective
  have hXinj : Function.Injective (fun n : ℕ => ℓ n) := by
    intro n m h
    exact_mod_cast hℓinj h
  have hlim := tendsto_defect_div hshape hb.2 hXinj hVℓ hmatch
  have hnonneg : ∀ x y, 0 ≤ (passageTime (π w) x y : ℝ) - b w x y := by
    intro x y
    exact sub_nonneg.2 ((le_abs_self _).trans (R418.isBusemann_abs_le (hb.1 0) x y))
  have hdshift : ∀ i : ℤ, d (τ (ℓ i) w) = min
      ((passageTime (π w) (ℓ i) (ℓ (i + 1)) : ℝ) - b w (ℓ i) (ℓ (i + 1))) 1 := by
    intro i
    dsimp only [d]
    rw [hdisp, hE.passageTime_factor_act, hbc, zero_add,
      add_comm (s w (ℓ i)) (ℓ i), ← (hfollow i).2, max_eq_left (hnonneg _ _)]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      ((passageTime (π w) (ℓ j) (ℓ ((j : ℤ) + 1)) : ℝ) -
        b w (ℓ j) (ℓ ((j : ℤ) + 1))) =
      (passageTime (π w) 0 (ℓ n) : ℝ) - b w 0 (ℓ n) := by
    intro n
    rw [Finset.sum_sub_distrib, Velocity.passageTime_eq_sum hℓ h0]
    congr 1
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, h0]
      have hh := R418.isBusemann_add (hb.1 0) 0 0 0
      linarith only [hh]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← R418.isBusemann_add (hb.1 0)]
      simp only [Nat.cast_add, Nat.cast_one]
  have havg : Tendsto (fun n => birkhoffAverage ℝ S d n w) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ => (hd _).1)) _ hlim
    intro n
    change (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] w) ≤ _
    rw [← hsum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
    apply Finset.sum_le_sum
    intro j _
    rw [(Velocity.iterates_eq_recenter hE S w h0 hrec j).1, hdshift]
    exact min_le_left _ _
  have havgi : ∀ i : ℤ, Tendsto
      (fun n => birkhoffAverage ℝ S d n (τ (ℓ i) w)) atTop (𝓝 0) := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa only [h0, hE.act_zero] using havg
    | succ i ih =>
      have hh := (tendsto_average_zero_iff S hd (τ (ℓ i) w)).2 ih
      rwa [hrec] at hh
    | pred i ih =>
      apply (tendsto_average_zero_iff S hd (τ (ℓ (-(i : ℤ) - 1)) w)).1
      simpa only [hrec, sub_add_cancel] using ih
  have hstep : ∀ i : ℤ, ℓ (i + 1) = G (π w) (ℓ i) 1 := by
    intro i
    have hz0 := hz (ℓ i) (havgi i)
    rw [hdshift] at hz0
    have hB : b w (ℓ i) (ℓ (i + 1)) = passageTime (π w) (ℓ i) (ℓ (i + 1)) := by
      rcases min_choice ((passageTime (π w) (ℓ i) (ℓ (i + 1)) : ℝ) -
        b w (ℓ i) (ℓ (i + 1))) 1 with h | h
      · rw [h] at hz0
        linarith only [hz0]
      · rw [h] at hz0
        norm_num at hz0
    apply (hA06 (π w) hω (G (π w)) (b w) hr hc (hb.1 0) _ _).1
    have ht := tight_of_passageTime_eq (hℓ i) 0 (by
      simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using hB)
    simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using ht
  exact (infinite_ancestors_of_line hω hr hc hℓinj hstep) (by
    simpa only [h0] using hf 0)

end AhlbergHoffman.A2.PartC.Calibration
