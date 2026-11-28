/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.R418.Equal.Main

/-!
# Transverse comparison on stationary extensions in an axial frame

The planar input and the counting argument are pathwise or measure independent.
Only the common deterministic Busemann asymptote is needed from the stochastic model.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 R418.Equal R418.Trap

theorem measurableSet_compareGood {Ω : Type*} [MeasurableSpace Ω]
    {A H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : ∀ x k, Measurable fun ω => A ω x k)
    (hH : ∀ x k, Measurable fun ω => H ω x k) (F : Frame) (R : ℕ) :
    MeasurableSet {ω | Good F R 0 (A ω 0) (H ω 0)} := by
  have hm {f : Ω → ℤ × ℤ} (hf : Measurable f) (p : ℤ × ℤ → Prop) :
      Measurable fun ω => p (f ω) :=
    measurableSet_setOfPred.1 (hf (Set.to_countable {z | p z}).measurableSet)
  have hm₂ {f g : Ω → ℤ × ℤ} (hf : Measurable f) (hg : Measurable g)
      (p : ℤ × ℤ → ℤ × ℤ → Prop) : Measurable fun ω => p (f ω) (g ω) :=
    measurableSet_setOfPred.1 ((hf.prodMk hg) (Set.to_countable
      {z : (ℤ × ℤ) × (ℤ × ℤ) | p z.1 z.2}).measurableSet)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.exists fun k => Measurable.and measurable_const
      (hm₂ (hA 0 k) (hH 0 k) fun a b => a ≠ b)
  · exact Measurable.forall fun k => Measurable.and (hm (hA 0 k) (Bnd F R 0))
      (hm (hH 0 k) (Bnd F R 0))

theorem ae_eq_of_common_slope_of_forward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : IsStationaryExtension P Q τ π)
    (hmetric : ∀ᵐ ω ∂Q, IsMetricConfig (π ω)) (F : Frame)
    {A H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : IsCoalescingRayFamily Q τ π A) (hH : IsCoalescingRayFamily Q τ π H)
    {ρ : Plane →L[ℝ] ℝ}
    (hAρ : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (A ω 0) ρ)
    (hHρ : ∀ᵐ ω ∂Q, BusemannLinearTo (π ω) (H ω 0) ρ)
    (hs : ∀ᵐ ω ∂Q, ∀ x,
      Tendsto (fun k => (F.R (A ω x k)).1) atTop atTop ∧
      Tendsto (fun k => (F.R (H ω x k)).1) atTop atTop) :
    ∀ᵐ ω ∂Q, ∀ x, A ω x = H ω x := by
  classical
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨bA, hbA, hbAae⟩ := exists_common_busemann_cocycle hE hA hAρ
  obtain ⟨bH, hbH, hbHae⟩ := exists_common_busemann_cocycle hE hH hHρ
  have hbAρ : ∀ᵐ ω ∂Q, AsympLinearTo (bA ω 0) ρ := hbAae.mono fun _ h => h.2
  have hbHρ : ∀ᵐ ω ∂Q, AsympLinearTo (bH ω 0) ρ := hbHae.mono fun _ h => h.2
  -- the transverse unit vector of the frame
  set e : ℤ × ℤ := F.R.symm (0, 1) with he
  have hRe : F.R e = (0, 1) := by simp [he]
  -- Step 1: for each radius the good event is null
  have hnull : ∀ R : ℕ, Q {ω | Good F R 0 (A ω 0) (H ω 0)} = 0 := by
    intro R
    set L : ℕ := 2 * R + 1
    set w : ℤ × ℤ := (L : ℤ) • e with hw
    have hRw : ∀ k : ℕ, F.R (k • w) = (0, (k : ℤ) * L) := by
      intro k
      rw [map_nsmul, hw, map_zsmul, hRe]
      ext <;> simp
    set G := {ω | Good F R 0 (A ω 0) (H ω 0)}
    have hGm : MeasurableSet G := measurableSet_compareGood hA.measurable hH.measurable F R
    have hT : MeasurePreserving (τ w) Q Q := hE.measurePreserving_act w
    have hiter : ∀ (k : ℕ) ω, (τ w)^[k] ω = τ (k • w) ω := fun k ω =>
      hE.iterate_act w k ω
    have hgood : ∀ (k : ℕ) ω, (τ w)^[k] ω ∈ G ↔
        Good F R (k • w) (A ω (k • w)) (H ω (k • w)) := by
      intro k ω
      rw [hiter, mem_ofPred_eq, good_sub_iff R (k • w) (k • w), sub_self]
      have hA' : A (τ (k • w) ω) 0 = fun n => A ω (k • w) n - k • w := funext fun n => by
        rw [hA.covariant, zero_add]
      have hH' : H (τ (k • w) ω) 0 = fun n => H ω (k • w) n - k • w := funext fun n => by
        rw [hH.covariant, zero_add]
      rw [hA', hH']
    set Δ : Ω → ℕ → ℝ := fun ω r => bA ω 0 (r • w) - bH ω 0 (r • w)
    have hΔm : ∀ r, Measurable fun ω => Δ ω r := fun r =>
      (hbA.measurable 0 _).sub (hbH.measurable 0 _)
    have hcoc : ∀ᵐ ω ∂Q, ∀ k r, Δ ((τ w)^[k] ω) r = Δ ω (k + r) - Δ ω k := by
      filter_upwards [hbA.ae_additive, hbH.ae_additive] with ω h1 h2 k r
      simp only [Δ, hiter, hbA.covariant, hbH.covariant, zero_add]
      have e1 := h1 0 (k • w) (r • w + k • w)
      have e2 := h2 0 (k • w) (r • w + k • w)
      rw [show r • w + k • w = (k + r) • w by rw [add_nsmul, add_comm]] at e1 e2 ⊢
      linarith
    have hsub : ∀ᵐ ω ∂Q, Tendsto (fun k : ℕ => Δ ω k / k) atTop (𝓝 0) := by
      filter_upwards [hbAρ, hbHρ] with ω h1 h2
      rw [Metric.tendsto_atTop]
      intro η hη
      set c := ‖toPlane w‖ + 1
      have hc : 0 < c := by positivity
      obtain ⟨K₁, -, hK₁⟩ := exists_bound_of_tendsto h1 (show 0 < η / (4 * c) by positivity)
      obtain ⟨K₂, -, hK₂⟩ := exists_bound_of_tendsto h2 (show 0 < η / (4 * c) by positivity)
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 * (|K₁| + |K₂|) / η)
      refine ⟨k₀ + 1, fun k hk => ?_⟩
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hnorm : ‖toPlane (k • w)‖ = k * ‖toPlane w‖ := by
        rw [← natCast_zsmul, toPlane_zsmul, norm_smul]
        simp
      have a1 := hK₁ (k • w)
      have a2 := hK₂ (k • w)
      rw [hnorm] at a1 a2
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos]
      have hle : |Δ ω k| ≤ |bA ω 0 (k • w) - ρ (toPlane (k • w))| +
          |bH ω 0 (k • w) - ρ (toPlane (k • w))| := by
        simp only [Δ]
        calc |bA ω 0 (k • w) - bH ω 0 (k • w)| = |(bA ω 0 (k • w) - ρ (toPlane (k • w))) -
              (bH ω 0 (k • w) - ρ (toPlane (k • w)))| := by ring_nf
          _ ≤ _ := abs_sub _ _
      have hk' : 4 * (|K₁| + |K₂|) / η < k := by
        have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hk
        linarith
      rw [div_lt_iff₀ hη] at hk'
      have hwc : ‖toPlane w‖ ≤ c := by simp [c]
      have : η / (4 * c) * (k * ‖toPlane w‖) ≤ η / 4 * k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 0 ≤ (k : ℝ) := hkpos.le
        nlinarith
      have h3 := le_abs_self K₁
      have h4 := le_abs_self K₂
      nlinarith
    have hmono : ∀ᵐ ω ∂Q, ∃ σ : ℝ, |σ| = 1 ∧ ∀ j j', j < j' → (τ w)^[j] ω ∈ G →
        (τ w)^[j'] ω ∈ G → 0 < σ * (Δ ω j' - Δ ω j) := by
      filter_upwards [hmetric, hA.ae_mem_rays, hH.ae_mem_rays, hA.ae_coalesce,
        hH.ae_coalesce, hs, hbAae, hbHae, hbA.ae_additive, hbH.ae_additive] with ω hω hAr hHr
        hAc hHc hωs hBA hBH haddA haddH
      have hpos := hω.1
      have hu := hω.2.2
      have hAr' : ∀ x, A ω x ∈ rays (π ω) x := hAr
      have hHr' : ∀ x, H ω x ∈ rays (π ω) x := hHr
      have hdiff : ∀ j j' : ℕ, Δ ω j' - Δ ω j = bA ω (j • w) (j' • w) - bH ω (j • w) (j' • w) := by
        intro j j'
        simp only [Δ]
        have := haddA 0 (j • w) (j' • w)
        have := haddH 0 (j • w) (j' • w)
        linarith
      have hgeom : ∀ j j' : ℕ, j < j' → (F.R (j • w)).1 = (F.R (j' • w)).1 ∧
          (F.R (j • w)).2 + 2 * R < (F.R (j' • w)).2 := by
        intro j j' hjj
        rw [hRw, hRw]
        refine ⟨rfl, ?_⟩
        simp only [L]
        have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hjj
        push_cast
        nlinarith
      by_cases h0 : A ω 0 = H ω 0
      · -- the families agree everywhere: no site is good
        refine ⟨1, abs_one, fun j j' _ hj _ => ?_⟩
        rw [hgood] at hj
        exfalso
        obtain ⟨⟨k, -, hk⟩, -⟩ := hj
        have hc : Coalesce (A ω (j • w)) (H ω (j • w)) :=
          ((hAc _ 0).trans (coalesce_of_eq h0)).trans (hHc 0 _)
        exact hk (congrFun (eq_of_coalesce hu (hAr' _) (hHr' _) hc) k)
      · have hrA : Planar.IsRay Planar.squareLattice (F.R ∘ A ω 0) :=
          F.isRay_comp (Glue.isRay_planar hpos (hAr' 0).2)
        have hrH : Planar.IsRay Planar.squareLattice (F.R ∘ H ω 0) :=
          F.isRay_comp (Glue.isRay_planar hpos (hHr' 0).2)
        have htot := Planar.eventuallyBelow_total_of_treeLike hrA hrH
          (by simp [(hAr' 0).1, (hHr' 0).1])
          (F.treeLike_comp (Glue.treeLike_of_mem_rays hu (hAr' 0) (hHr' 0)))
          (fun e => h0 (funext fun n => F.injective (congrFun e n))) (hωs 0).1 (hωs 0).2
        have hBx : ∀ x y, Below F (A ω x) (H ω y) ↔ Below F (A ω 0) (H ω 0) := fun x y =>
          below_congr (hAr' x).2.1 (hHr' y).2.1 (hωs x).1 (hωs y).2 (hAc x 0) (hHc y 0)
        have hBx' : ∀ x y, Below F (H ω x) (A ω y) ↔ Below F (H ω 0) (A ω 0) := fun x y =>
          below_congr (hHr' x).2.1 (hAr' y).2.1 (hωs x).2 (hωs y).1 (hHc x 0) (hAc y 0)
        rcases htot with hbel | hbel
        · -- `H` is above `A`
          refine ⟨-1, by simp, fun j j' hjj hj hj' => ?_⟩
          rw [hgood] at hj hj'
          obtain ⟨g1, g2⟩ := hgeom j j' hjj
          obtain ⟨i, i', hii⟩ := exists_meet (hHr' _).1 (hAr' _).1 (hHr' _).2.1 (hAr' _).2.1
            (hωs _).2 (hωs _).1 ((hBx _ _).2 hbel) (fun n => (hj.2 n).2) (fun n => (hj'.2 n).1)
            g1 g2
          have hpos' := sub_pos_of_meet (F := F) hu (hHr' (j • w)) (hAr' (j • w))
            (hHr' (j' • w)) (hAr' (j' • w)) (hBH.1 _) (hBH.1 _) (hBA.1 _) (hBA.1 _)
            (hHc _ _) (hAc _ _) hii
            (by obtain ⟨⟨k, hk, hk'⟩, -⟩ := hj; exact ⟨k, hk, fun h => hk' h.symm⟩)
            (by obtain ⟨⟨k, hk, hk'⟩, -⟩ := hj'; exact ⟨k, hk, fun h => hk' h.symm⟩)
            (by rw [abs_sub_comm, abs_of_pos (by omega)]; omega)
          rw [hdiff]
          linarith
        · -- `A` is above `H`
          refine ⟨1, abs_one, fun j j' hjj hj hj' => ?_⟩
          rw [hgood] at hj hj'
          obtain ⟨g1, g2⟩ := hgeom j j' hjj
          obtain ⟨i, i', hii⟩ := exists_meet (hAr' _).1 (hHr' _).1 (hAr' _).2.1 (hHr' _).2.1
            (hωs _).1 (hωs _).2 ((hBx' _ _).2 hbel) (fun n => (hj.2 n).1) (fun n => (hj'.2 n).2)
            g1 g2
          have hpos' := sub_pos_of_meet (F := F) hu (hAr' (j • w)) (hHr' (j • w))
            (hAr' (j' • w)) (hHr' (j' • w)) (hBA.1 _) (hBA.1 _) (hBH.1 _) (hBH.1 _)
            (hAc _ _) (hHc _ _) hii hj.1 hj'.1
            (by rw [abs_sub_comm, abs_of_pos (by omega)]; omega)
          rw [hdiff]
          linarith
    exact measure_eq_zero_of_sublinear hT hGm hΔm hcoc hmono hsub
  -- Step 2: the families agree at the origin, then everywhere by covariance
  have h0 : ∀ᵐ ω ∂Q, A ω 0 = H ω 0 := by
    have hnot : ∀ᵐ ω ∂Q, ∀ R : ℕ, ω ∉ {ω | Good F R 0 (A ω 0) (H ω 0)} :=
      ae_all_iff.2 fun R => measure_eq_zero_iff_ae_notMem.1 (hnull R)
    filter_upwards [hnot, hA.ae_mem_rays, hH.ae_mem_rays, hs] with ω hn hAr hHr hωs
    by_contra hne
    obtain ⟨R, hR⟩ := exists_good (hAr 0).2.1 (hHr 0).2.1 (hAr 0).1 (hHr 0).1 (hωs 0).1
      (hωs 0).2 hne
    exact hn R hR
  filter_upwards [hE.ae_forall_act h0] with ω hω x
  have := hω x
  rw [funext fun n => hA.covariant ω x 0 n, funext fun n => hH.covariant ω x 0 n] at this
  funext n
  have := congrFun this n
  simpa using this

end AhlbergHoffman.A2.PartA
