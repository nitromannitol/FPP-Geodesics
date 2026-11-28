/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Equal.Meet
public import AhlbergHoffman.R418.Equal.Count
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# The `equal` lemma: equal-slope comparison

`Equal.equal`: two environment-measurable covariant coalescing families of rays `A, H` whose
common Busemann cocycles are both uniformly asymptotic to the same deterministic `ρ`, and whose rays
all go to `s = +∞` in the coordinates of a frame `F`, agree almost surely at every root.

Only the consequence `s → +∞` along every ray of a "strict forward cone" hypothesis is used (it
holds for rays directed in a contact arc lying in the open half-plane of `F`). Proof: if the
families differ at the origin, the event that the origin is good at radius `R` (`Equal.Good`) has
positive probability for some `R`. Along the transverse progression `x_k = k L e₂` with `L = 2R + 1`,
the difference `Δ(k) = B_A(0, x_k) - B_H(0, x_k)` of the two cocycles increases strictly, in the
direction fixed by the end order of the two families, between any two good sites
(`Equal.exists_meet`, `Equal.sub_pos_of_meet`), and is sublinear since both cocycles are asymptotic
to `ρ`. The counting argument (`Equal.measure_eq_zero_of_sublinear`) makes the good event null, a
contradiction.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Equal

open Trap

variable {P : Measure Config} {μ : PlaneNorm}

theorem measurable_pred {f : Config → ℤ × ℤ} (hf : Measurable f) (p : ℤ × ℤ → Prop) :
    Measurable fun ω => p (f ω) :=
  measurableSet_setOfPred.1 (hf (Set.to_countable {z | p z}).measurableSet)

theorem measurable_pred₂ {f g : Config → ℤ × ℤ} (hf : Measurable f) (hg : Measurable g)
    (p : ℤ × ℤ → ℤ × ℤ → Prop) : Measurable fun ω => p (f ω) (g ω) :=
  measurableSet_setOfPred.1 ((hf.prodMk hg) (Set.to_countable {z : (ℤ × ℤ) × (ℤ × ℤ) |
    p z.1 z.2}).measurableSet)

/-- The good event at the origin is measurable. -/
theorem measurableSet_good {A H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : ∀ x n, Measurable fun ω => A ω x n) (hH : ∀ x n, Measurable fun ω => H ω x n)
    (F : Frame) (R : ℕ) : MeasurableSet {ω | Good F R 0 (A ω 0) (H ω 0)} := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · refine Measurable.exists fun k => Measurable.and measurable_const ?_
    exact measurable_pred₂ (hA 0 k) (hH 0 k) fun a b => a ≠ b
  · exact Measurable.forall fun n => Measurable.and (measurable_pred (hA 0 n) (Bnd F R 0))
      (measurable_pred (hH 0 n) (Bnd F R 0))

/-- On the event where the families differ at the origin, the origin is good for some radius. -/
theorem exists_good {F : Frame} {a b : ℕ → ℤ × ℤ}
    (ha : ∀ n, grid.Adj (a n) (a (n + 1))) (hb : ∀ n, grid.Adj (b n) (b (n + 1)))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (has : Tendsto (fun n => (F.R (a n)).1) atTop atTop)
    (hbs : Tendsto (fun n => (F.R (b n)).1) atTop atTop) (hne : a ≠ b) :
    ∃ R, Good F R 0 a b := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hne
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((has.eventually (eventually_ge_atTop 0)).and
    (hbs.eventually (eventually_ge_atTop 0)))
  obtain ⟨R, hkR, hNR⟩ : ∃ R, k₀ ≤ R ∧ N₁ ≤ R := ⟨max k₀ N₁, le_max_left _ _, le_max_right _ _⟩
  have hbnd : ∀ (g : ℕ → ℤ × ℤ), (∀ n, grid.Adj (g n) (g (n + 1))) → g 0 = 0 →
      (∀ n, N₁ ≤ n → 0 ≤ (F.R (g n)).1) → ∀ n, Bnd F R 0 (g n) := by
    intro g hg hg0 hgs n
    have h1 := abs_frame_fst_sub_le F hg n
    have h2 := abs_frame_snd_sub_le F hg n
    rw [hg0, map_zero] at h1 h2
    unfold Bnd
    rw [map_zero]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h1 h2 ⊢
    rw [abs_le] at h1 h2
    refine ⟨?_, fun hn => ?_⟩
    · by_cases hn : N₁ ≤ n
      · have := hgs n hn; omega
      · omega
    · have : n < N₁ := by
        by_contra h
        have := hgs n (by omega)
        omega
      rw [abs_le]; omega
  exact ⟨R, ⟨k₀, hkR, hk₀⟩, fun n =>
    ⟨hbnd a ha ha0 (fun n hn => (hN₁ n hn).1) n, hbnd b hb hb0 (fun n hn => (hN₁ n hn).2) n⟩⟩

/-- **The `equal` lemma.** -/
theorem equal [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ) (F : Frame)
    {A H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hA : IsCoalescingRayFamily P envAct id A)
    (hH : IsCoalescingRayFamily P envAct id H) {ρ : Plane →L[ℝ] ℝ}
    (hAρ : ∀ᵐ ω ∂P, BusemannLinearTo ω (A ω 0) ρ) (hHρ : ∀ᵐ ω ∂P, BusemannLinearTo ω (H ω 0) ρ)
    (hs : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun n => (F.R (A ω x n)).1) atTop atTop ∧
      Tendsto (fun n => (F.R (H ω x n)).1) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ x, A ω x = H ω x := by
  classical
  have hE := isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨_σA, _, bA, hbA, hbAae⟩ := rayb_common_cocycle hP hμ hA
  obtain ⟨_σH, _, bH, hbH, hbHae⟩ := rayb_common_cocycle hP hμ hH
  have hbAρ : ∀ᵐ ω ∂P, AsympLinearTo (bA ω 0) ρ := by
    filter_upwards [hbAae, hAρ] with ω h1 h2
    obtain ⟨B, hB, hlin⟩ := h2
    rwa [isBusemann_unique hB (h1.1 0)] at hlin
  have hbHρ : ∀ᵐ ω ∂P, AsympLinearTo (bH ω 0) ρ := by
    filter_upwards [hbHae, hHρ] with ω h1 h2
    obtain ⟨B, hB, hlin⟩ := h2
    rwa [isBusemann_unique hB (h1.1 0)] at hlin
  -- the transverse unit vector of the frame
  set e : ℤ × ℤ := F.R.symm (0, 1) with he
  have hRe : F.R e = (0, 1) := by simp [he]
  -- Step 1: for each radius the good event is null
  have hnull : ∀ R : ℕ, P {ω | Good F R 0 (A ω 0) (H ω 0)} = 0 := by
    intro R
    set L : ℕ := 2 * R + 1
    set w : ℤ × ℤ := (L : ℤ) • e with hw
    have hRw : ∀ k : ℕ, F.R (k • w) = (0, (k : ℤ) * L) := by
      intro k
      rw [map_nsmul, hw, map_zsmul, hRe]
      ext <;> simp
    set G := {ω | Good F R 0 (A ω 0) (H ω 0)}
    have hGm : MeasurableSet G := measurableSet_good hA.measurable hH.measurable F R
    have hT : MeasurePreserving (envAct w) P P := hE.measurePreserving_act w
    have hiter : ∀ (k : ℕ) ω, (envAct w)^[k] ω = envAct (k • w) ω := fun k ω =>
      hE.iterate_act w k ω
    have hgood : ∀ (k : ℕ) ω, (envAct w)^[k] ω ∈ G ↔
        Good F R (k • w) (A ω (k • w)) (H ω (k • w)) := by
      intro k ω
      rw [hiter, mem_ofPred_eq, good_sub_iff R (k • w) (k • w), sub_self]
      have hA' : A (envAct (k • w) ω) 0 = fun n => A ω (k • w) n - k • w := funext fun n => by
        rw [hA.covariant, zero_add]
      have hH' : H (envAct (k • w) ω) 0 = fun n => H ω (k • w) n - k • w := funext fun n => by
        rw [hH.covariant, zero_add]
      rw [hA', hH']
    set Δ : Config → ℕ → ℝ := fun ω r => bA ω 0 (r • w) - bH ω 0 (r • w)
    have hΔm : ∀ r, Measurable fun ω => Δ ω r := fun r =>
      (hbA.measurable 0 _).sub (hbH.measurable 0 _)
    have hcoc : ∀ᵐ ω ∂P, ∀ k r, Δ ((envAct w)^[k] ω) r = Δ ω (k + r) - Δ ω k := by
      filter_upwards [hbA.ae_additive, hbH.ae_additive] with ω h1 h2 k r
      simp only [Δ, hiter, hbA.covariant, hbH.covariant, zero_add]
      have e1 := h1 0 (k • w) (r • w + k • w)
      have e2 := h2 0 (k • w) (r • w + k • w)
      rw [show r • w + k • w = (k + r) • w by rw [add_nsmul, add_comm]] at e1 e2 ⊢
      linarith
    have hsub : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Δ ω k / k) atTop (𝓝 0) := by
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
    have hmono : ∀ᵐ ω ∂P, ∃ σ : ℝ, |σ| = 1 ∧ ∀ j j', j < j' → (envAct w)^[j] ω ∈ G →
        (envAct w)^[j'] ω ∈ G → 0 < σ * (Δ ω j' - Δ ω j) := by
      filter_upwards [ae_unique hP, hA.ae_mem_rays, hH.ae_mem_rays, hA.ae_coalesce,
        hH.ae_coalesce, hs, hbAae, hbHae, hbA.ae_additive, hbH.ae_additive] with ω hω hAr hHr
        hAc hHc hωs hBA hBH haddA haddH
      obtain ⟨hpos, hu⟩ := hω
      have hAr' : ∀ x, A ω x ∈ rays ω x := hAr
      have hHr' : ∀ x, H ω x ∈ rays ω x := hHr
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
  have h0 : ∀ᵐ ω ∂P, A ω 0 = H ω 0 := by
    have hnot : ∀ᵐ ω ∂P, ∀ R : ℕ, ω ∉ {ω | Good F R 0 (A ω 0) (H ω 0)} :=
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

end AhlbergHoffman.R418.Equal
