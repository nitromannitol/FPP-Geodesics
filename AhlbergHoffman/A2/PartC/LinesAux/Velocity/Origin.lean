/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Orbits
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Geometry

/-! # Nonzero two-sided velocity at an occupied origin -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Velocity

theorem ae_velocity_at_origin {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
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
        ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) :
    ∀ᵐ w ∂Q, 0 ∈ occ w → ∃ V : Plane, V ≠ 0 ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = 0 ∧
        (∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-V)) := by
  classical
  obtain ⟨G, hGm, hGfull, hGgood, hGinv⟩ := exists_invariant_conull hE (hcov.and hline)
  have hGc := fun w hw => (hGgood w hw).1
  have hGl := fun w hw => (hGgood w hw).2
  let E : Set Ω := G ∩ {w | 0 ∈ occ w}
  have hEm : MeasurableSet E := hGm.inter (hocc 0)
  let a : Ω → ℤ × ℤ := successorTranslation G occ s
  have ha : Measurable a := measurable_successorTranslation hGm (hocc 0) (hs 0)
  have hab : Function.Bijective (fun w => τ (a w) w) :=
    bijective_recenter_successor hE hGinv hGc
      (fun w hw x hx => ⟨(hGl w hw x hx).1, (hGl w hw x hx).2.1⟩)
  let S : Ω ≃ᵐ Ω := recenterEquiv hE a ha hab
  have hSfun : ∀ w, S w = τ (a w) w := fun _ => rfl
  have hSon : ∀ w ∈ E, S w = τ (s w 0) w := by
    intro w hw
    rw [hSfun]
    change τ (successorTranslation G occ s w) w = _
    rw [successorTranslation_eq hw]
  have hSmem : ∀ w, S w ∈ E ↔ w ∈ E := by
    intro w
    rw [hSfun]
    exact recenter_successor_mem hE hGinv hGc (fun w hw x hx => (hGl w hw x hx).1) w
  have hS : MeasurePreserving S Q Q := measurePreserving_recenter hE ha hab
  have hSres : MeasurePreserving S (Q.restrict E) (Q.restrict E) := by
    have he : S ⁻¹' E = E := Set.ext hSmem
    simpa only [he] using hS.restrict_preimage hEm
  have hadj : ∀ w ∈ E, grid.Adj 0 (s w 0) := by
    intro w hw
    obtain ⟨ℓ, hℓ, h0, hf⟩ := (hGl w hw.1 0 hw.2).2.2
    simpa only [zero_add] using successor_adj hℓ h0 (fun i => (hf i).2)
  let f : Ω → Plane := fun w => toPlane (s w 0)
  have hf : ∀ i : Fin 2, Integrable (fun w => f w i) (Q.restrict E) := by
    intro i
    apply Integrable.of_bound
      (((measurable_of_countable (fun z : ℤ × ℤ => toPlane z i)).comp (hs 0)).aestronglyMeasurable) 1
    filter_upwards [ae_restrict_mem hEm] with w hw
    exact (abs_coord_le_one (hadj w hw) i).trans_eq (by rfl)
  let g : Ω → ℝ := fun w => min (passageTime (π w) 0 (s w 0) : ℝ) 1
  have hgm : Measurable g := by
    have hm : Measurable (fun p : Ω × (ℤ × ℤ) => (passageTime (π p.1) 0 p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z =>
        (Shape.measurable_passageTime_real 0 z).comp hE.measurable_factor
    exact (hm.comp (measurable_id.prodMk (hs 0))).min measurable_const
  have hgn : ∀ w, 0 ≤ g w := fun w => le_min (NNReal.coe_nonneg _) zero_le_one
  have hgi : Integrable g (Q.restrict E) := by
    apply Integrable.of_bound hgm.aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn w)]
      exact min_le_right _ _
  have hgp : ∀ᵐ w ∂Q.restrict E, 0 < g w := by
    filter_upwards [ae_restrict_mem hEm,
      ae_restrict_of_ae (hE.ae_factor (ae_isMetricConfig P hP))] with w hw hω
    exact lt_min (passageTime_pos hω (grid.ne_of_adj (hadj w hw))) zero_lt_one
  have hH := ae_pos_condExp (MeasurableSpace.invariants_le S) hgi hgp
  have hB := ae_tendsto_birkhoffAverage_condExp hSres hgi
  have hV := ae_two_orbit_averages hSres hf
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hroot : ∀ᵐ w ∂Q.restrict E, ∃ V : Plane, V ≠ 0 ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = 0 ∧
        (∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-V)) := by
    filter_upwards [ae_restrict_mem hEm, hV, hH, hB,
      ae_restrict_of_ae (hE.ae_factor hμ)] with w hw hv hHpos hBlim hshape
    obtain ⟨V, hvf, hvb⟩ := hv
    obtain ⟨ℓ, hℓ, h0, hfollow⟩ := (hGl w hw.1 0 hw.2).2.2
    have hrecE : ∀ i : ℤ, τ (ℓ i) w ∈ E := by
      intro i
      refine ⟨(hGinv _ _).2 hw.1, ?_⟩
      exact (hGc w hw.1 (ℓ i) 0).1.2 (by simpa only [zero_add] using (hfollow i).1)
    have hdisp : ∀ i : ℤ, s (τ (ℓ i) w) 0 = s w (ℓ i) := by
      intro i
      simpa only [zero_add] using (hGc w hw.1 (ℓ i) 0).2
    have hrec : ∀ i : ℤ, S (τ (ℓ i) w) = τ (ℓ (i + 1)) w := by
      intro i
      rw [hSon _ (hrecE i), hdisp, ← hE.act_add, add_comm (s w (ℓ i)) (ℓ i),
        ← (hfollow i).2]
    have hsums := displacement_sums hE S s w h0 (fun i => (hfollow i).2) hrec hdisp
    have hforward : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V) := by
      exact hvf.congr fun n => by rw [birkhoffAverage, (hsums n).1]
    have hback : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ))))
        atTop (𝓝 (-V)) := by
      have hh : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • -toPlane (ℓ (-(n : ℤ))))
          atTop (𝓝 V) := hvb.congr fun n => by rw [birkhoffAverage, (hsums n).2]
      simpa only [smul_neg, neg_neg] using hh.neg
    refine ⟨V, ?_, ℓ, hℓ, h0, hfollow, hforward, hback⟩
    intro hVzero
    have htime := tendsto_passageTime_div_zero hshape (hVzero ▸ hforward)
    have hle : ∀ n : ℕ, birkhoffAverage ℝ S g n w ≤
        (n : ℝ)⁻¹ * (passageTime (π w) 0 (ℓ n) : ℝ) := by
      intro n
      rw [birkhoffAverage, smul_eq_mul, passageTime_eq_sum hℓ h0]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
      apply Finset.sum_le_sum
      intro j _
      change g (S^[j] w) ≤ (passageTime (π w) (ℓ j) (ℓ ((j : ℤ) + 1)) : ℝ)
      rw [(iterates_eq_recenter hE S w h0 hrec j).1]
      change min (passageTime (π (τ (ℓ j) w)) 0 (s (τ (ℓ j) w) 0) : ℝ) 1 ≤ _
      rw [hdisp, hE.passageTime_factor_act, zero_add,
        add_comm (s w (ℓ j)) (ℓ j), ← (hfollow j).2]
      exact min_le_left _ _
    have hcontr := le_of_tendsto_of_tendsto hBlim htime (Filter.Eventually.of_forall hle)
    exact (not_le_of_gt hHpos) hcontr
  have hrootQ := (ae_restrict_iff' hEm).1 hroot
  filter_upwards [hGfull, hrootQ] with w hw hr hw0
  exact hr ⟨hw, hw0⟩

end AhlbergHoffman.A2.PartC.Velocity
