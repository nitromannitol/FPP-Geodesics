/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.CompareAuxAxial

/-!
# Transverse comparison for distinct deterministic slopes

A reversed order in a common forward half-plane forces positive Busemann
increments between sufficiently separated good roots. Recurrence contradicts a
strictly negative transverse drift. No directional ergodicity is used.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 R418.Equal R418.Trap

theorem tendsto_div_of_asympLinearTo {f : ℤ × ℤ → ℝ} {r : Plane →L[ℝ] ℝ}
    (hr : AsympLinearTo f r) (v : ℤ × ℤ) :
    Tendsto (fun k : ℕ => f (k • v) / k) atTop (𝓝 (r (toPlane v))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let c := ‖toPlane v‖ + 1
  have hc : 0 < c := by positivity
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_tendsto hr (show 0 < η / (2 * c) by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * K / η)
  refine ⟨k₀ + 1, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnorm : ‖toPlane (k • v)‖ = k * ‖toPlane v‖ := by
    rw [← natCast_zsmul, toPlane_zsmul, norm_smul]
    simp
  have hmap : r (toPlane (k • v)) = k * r (toPlane v) := by
    rw [← natCast_zsmul, toPlane_zsmul, map_smul, smul_eq_mul, Int.cast_natCast]
  have he : f (k • v) / k - r (toPlane v) =
      (f (k • v) - r (toPlane (k • v))) / k := by
    rw [hmap, sub_div, mul_div_cancel_left₀ _ hkpos.ne']
  rw [Real.dist_eq, he, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos]
  have hb := hK (k • v)
  rw [hnorm] at hb
  have hk' : 2 * K < (k : ℝ) * η := by
    have hnk : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have := (div_lt_iff₀ hη).mp hk₀
    nlinarith
  have hsmall : η / (2 * c) * ((k : ℝ) * ‖toPlane v‖) ≤ η / 2 * k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * c)]
    have hnn := hkpos.le
    dsimp only [c]
    nlinarith [norm_nonneg (toPlane v)]
  linarith

theorem ae_below_of_transverse_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π)
    (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω)) (F : Frame)
    {A H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : IsCoalescingRayFamily Q τ π A) (hH : IsCoalescingRayFamily Q τ π H)
    {r s : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (A ω 0) r)
    (hs : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (H ω 0) s)
    (hlt : r (toPlane (F.R.symm (0, 1))) < s (toPlane (F.R.symm (0, 1))))
    (hf : ∀ᵐ ω ∂Q, ∀ x,
      Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop ∧
      Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂Q, ∀ x y, Below F (A ω x) (H ω y) := by
  classical
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨bA, hbA, hBA⟩ := exists_common_busemann_cocycle hE hA hr
  obtain ⟨bH, hbH, hBH⟩ := exists_common_busemann_cocycle hE hH hs
  let e : ℤ × ℤ := F.R.symm (0, 1)
  have hRe : F.R e = (0, 1) := by simp only [e, F.R.apply_symm_apply]
  have hexclude : ∀ R : ℕ, ∀ᵐ ω ∂Q,
      Good F R 0 (A ω 0) (H ω 0) → ¬ Below F (H ω 0) (A ω 0) := by
    intro R
    let L : ℕ := 2 * R + 1
    let w : ℤ × ℤ := (L : ℤ) • e
    let E : Set Ω := {ω | Good F R 0 (A ω 0) (H ω 0)}
    have hEm : MeasurableSet E := measurableSet_compareGood hA.measurable hH.measurable F R
    have hrec := (hE.measurePreserving_act w).conservative.ae_mem_imp_frequently_image_mem
      hEm.nullMeasurableSet
    have hRw : ∀ k : ℕ, F.R (k • w) = (0, (k : ℤ) * L) := by
      intro k
      rw [map_nsmul, map_zsmul, hRe]
      ext <;> simp
    have hgood : ∀ (k : ℕ) ω, (τ w)^[k] ω ∈ E ↔
        Good F R (k • w) (A ω (k • w)) (H ω (k • w)) := by
      intro k ω
      rw [hE.iterate_act, mem_ofPred_eq, good_sub_iff R (k • w) (k • w), sub_self]
      have hA' : A (τ (k • w) ω) 0 = fun n => A ω (k • w) n - k • w := funext fun n => by
        rw [hA.covariant, zero_add]
      have hH' : H (τ (k • w) ω) 0 = fun n => H ω (k • w) n - k • w := funext fun n => by
        rw [hH.covariant, zero_add]
      rw [hA', hH']
    have hdrift : r (toPlane w) - s (toPlane w) < 0 := by
      have hL : (0 : ℝ) < L := by dsimp only [L]; positivity
      have hweq (t : Plane →L[ℝ] ℝ) : t (toPlane w) = L * t (toPlane e) := by
        simp only [w, toPlane_zsmul, map_smul, smul_eq_mul, Int.cast_natCast]
      rw [hweq r, hweq s, ← mul_sub]
      exact mul_neg_of_pos_of_neg hL (sub_neg.mpr hlt)
    filter_upwards [hrec, hmetric, hA.ae_mem_rays, hH.ae_mem_rays,
      hA.ae_coalesce, hH.ae_coalesce, hf, hBA, hBH] with ω hrec hω hAr hHr hAc hHc hfω
      hBAω hBHω hgood0 hrev
    have ht := (tendsto_div_of_asympLinearTo hBAω.2 w).sub
      (tendsto_div_of_asympLinearTo hBHω.2 w)
    have hneg : ∀ᶠ k : ℕ in atTop,
        (bA ω 0 (k • w) - bH ω 0 (k • w)) / k < 0 := by
      simpa only [← sub_div] using ht.eventually (Iio_mem_nhds hdrift)
    obtain ⟨k, hkE, hkpos, hkneg⟩ :=
      ((hrec hgood0).and_eventually ((eventually_gt_atTop 0).and hneg)).exists
    have hgoodk := (hgood k ω).mp hkE
    have hbelow : Below F (H ω (k • w)) (A ω 0) :=
      (below_congr (hHr _).2.1 (hAr 0).2.1 (hfω _).2 (hfω 0).1
        (hHc _ 0) (coalesce_of_eq rfl)).mpr hrev
    have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hkpos
    have hfar : (F.R (0 : ℤ × ℤ)).2 + 2 * R < (F.R (k • w)).2 := by
      rw [map_zero, hRw]
      simp only [Prod.snd_zero, zero_add]
      dsimp only [L]
      push_cast
      nlinarith
    obtain ⟨i, j, hmeet⟩ := exists_meet (hAr 0).1 (hHr _).1 (hAr 0).2.1 (hHr _).2.1
      (hfω 0).1 (hfω _).2 hbelow (fun n => (hgood0.2 n).1)
      (fun n => (hgoodk.2 n).2) (by rw [map_zero, hRw]; rfl) hfar
    have hpositive := sub_pos_of_meet (F := F) hω.2.2 (hAr 0) (hHr 0)
      (hAr (k • w)) (hHr (k • w)) (hBAω.1 0) (hBAω.1 _) (hBHω.1 0) (hBHω.1 _)
      (hAc _ _) (hHc _ _) hmeet hgood0.1 hgoodk.1 (by
        rw [map_zero, hRw]
        have hfar' : 2 * (R : ℤ) < (k : ℤ) * L := by
          simpa only [map_zero, hRw, Prod.snd_zero, zero_add] using hfar
        simpa only [Prod.snd_zero, zero_sub, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ k * L)] using hfar')
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hnegative : bA ω 0 (k • w) - bH ω 0 (k • w) < 0 := by
      have := (div_lt_iff₀ hkR).mp hkneg
      simpa only [zero_mul] using this
    exact (not_lt_of_gt hpositive) hnegative
  filter_upwards [ae_all_iff.mpr hexclude, hmetric, hA.ae_mem_rays, hH.ae_mem_rays,
    hA.ae_coalesce, hH.ae_coalesce, hf, hr, hs] with ω hex hω hAr hHr hAc hHc hfω hrω hsω x y
  have hne : A ω 0 ≠ H ω 0 := by
    intro he
    have hrs := slope_eq_of_busemannLinearTo_coalesce hrω hsω (coalesce_of_eq he)
    exact (ne_of_lt hlt) (congrArg (fun t : Plane →L[ℝ] ℝ => t (toPlane e)) hrs)
  obtain ⟨R, hgood⟩ := exists_good (hAr 0).2.1 (hHr 0).2.1 (hAr 0).1 (hHr 0).1
    (hfω 0).1 (hfω 0).2 hne
  have hbelow : Below F (A ω 0) (H ω 0) :=
    (Planar.eventuallyBelow_total_of_treeLike
      (F.isRay_comp (Glue.isRay_planar hω.1 (hAr 0).2))
      (F.isRay_comp (Glue.isRay_planar hω.1 (hHr 0).2))
      (by simp [(hAr 0).1, (hHr 0).1])
      (F.treeLike_comp (Glue.treeLike_of_mem_rays hω.2.2 (hAr 0) (hHr 0)))
      (fun he => hne (funext fun n => F.injective (congrFun he n)))
      (hfω 0).1 (hfω 0).2).resolve_right (hex R hgood)
  exact (below_congr (hAr x).2.1 (hHr y).2.1 (hfω x).1 (hfω y).2
    (hAc x 0) (hHc y 0)).mpr hbelow

end AhlbergHoffman.A2.PartA
