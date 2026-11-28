/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.OuterSystem
public import AhlbergHoffman.A2.PartC.Expectation.ExteriorRay
public import AhlbergHoffman.A2.PartC.Expectation.InnerPrefixes
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.SystemOrder
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Prefixes
public import AhlbergHoffman.A2.PartC.Expectation.Probability

/-! # Six ordered endpoint rays and their finite canonical list -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_exists_ray_system (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA29 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
        ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p)
    (hA31 : ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
      Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDc : IsClosed (slopeSet P)) (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    (hA26 : ∀ {q : Plane}, μ.1 q = 1 → (supportSet μ q).extremePoints ℝ ⊆ slopeSet P)
    {w : Plane} (hw : ‖w‖ = 1) (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w)) :
    ∃ (R : ℕ → Fin 6 → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
      (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (D : ℕ → Set Config) (B : ℕ → ℕ → Set Config),
      (∀ n j k, Measurable fun ω => R n j ω k) ∧ (∀ k, Measurable fun ω => E ω k) ∧
      (∀ s, ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P (G s) r) ∧
      (∀ᵐ ω ∂P, ∀ n, (∀ j, R n j ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
        (∀ i j : Fin 6, i < j → EndsCCW (R n j ω) (E ω) (R n i ω)) ∧
        dir (R n 2 ω) = {w} ∧ dir (R n 3 ω) = {w} ∧ dir (E ω) = {-w} ∧
        w ∉ dir (R n 0 ω) ∧ w ∉ dir (R n 5 ω)) ∧
      (∀ n (α : Fin 5), ∃ A : Set Plane, w ∈ A ∧ A ⊆ Metric.sphere (0 : Plane) 1 ∧
        IsCompact A ∧ IsConnected A ∧ ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
          (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
          ∀ᵐ ω ∂P, dir (R n α.castSucc ω) ⊆ A ∧ dir (R n α.succ ω) ⊆ A) ∧
      (∀ m, MeasurableSet (D m)) ∧ Tendsto (fun m => P (D m)) atTop (𝓝 0) ∧
      (∀ m n, MeasurableSet (B m n)) ∧ (∀ m, Tendsto (fun n => P (B m n)) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ m n, ω ∉ D m → ω ∉ B m n → ∀ α : Fin 5, α ≠ 2 →
        (∃ s : Fin 6, AgreeUpTo (R n α.castSucc ω) (G s ω 0) m ∧
          AgreeUpTo (R n α.succ ω) (G s ω 0) m ∧ ¬ AgreeUpTo (E ω) (G s ω 0) m) ∨
        ∃ s t : Fin 6, R n α.castSucc ω = G s ω 0 ∧ R n α.succ ω = G t ω 0 ∧
          ∀ g ∈ rays ω 0, ¬ EndsCCW (R n α.castSucc ω) g (R n α.succ ω) := by
  obtain ⟨rm, rp, hrm, hrp, hparam, hbounds⟩ := exists_corner_support_extreme_endpoints hact.1
  have hp := hact.1.1
  have hne : rm ≠ rp := fun h => (ne_of_lt hparam) (congrArg (cornerSupportParam _) h)
  have horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp :=
    fun _ hr => slopeCCW_corner_supportInterior hp (extremePoints_subset hrm)
      (extremePoints_subset hrp) (fun r hr => (hbounds r hr).1)
      (fun r hr => (hbounds r hr).2) hrm hrp hr
  obtain ⟨Gm, hGm⟩ := hA26 hp hrm
  obtain ⟨Gp, hGp⟩ := hA26 hp hrp
  have hnm : -rm ∈ slopeSet P := by
    have hh := expectationExt_neg_mem_slopeSet P hA33 (r := -rm)
    apply hh
    simpa only [neg_neg] using (show rm ∈ slopeSet P from ⟨Gm, hGm⟩)
  have hnp : -rp ∈ slopeSet P := by
    apply expectationExt_neg_mem_slopeSet P hA33 (r := -rp)
    simpa only [neg_neg] using (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
  obtain ⟨Gn, hGn⟩ := hnm
  obtain ⟨Gnr, hGnr⟩ := hnp
  obtain ⟨Km, Kp, hKm, hKp, hi, hKmcase, hKpcase⟩ :=
    expectation_exists_inner_barrier_system P hP μ hμ hA15 hA20 hA21 hA31 hB06 hDc hDs
      hact hrm hrp hparam horient ⟨Gnr, hGnr⟩ hGm hGp hGn
  obtain ⟨Lm, Lp, hLm, hLp, ho, hLmcase, hLpcase, hLarc, hRarc, hLorder⟩ :=
    expectation_exists_outer_barrier_system_ordered P hP μ hμ hA15 hA20 hA21 hA29 hA31 hA33
      hB06 hDc hDs hw hact hrm hrp hne horient hGm hGp hGn hGnr
  obtain ⟨E, hE, he⟩ := expectation_exists_exterior_ray P hP μ hμ hA15 hA20 hA21 hA31 hA33
    hB06 hDc hDs hact hrm hrp hparam horient hGm hGn hGnr
  have hμw : 0 < μ.1 w := Convex.pos_of_ne_zero μ.2 (fun h => by simp [h] at hw)
  have hpdir : ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμw.le), hw, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hμw.ne', one_smul]
  have hwm : w ∈ contactArc μ rm := by
    simpa only [hpdir] using expectationOuter_mem_contactArc hp (extremePoints_subset hrm).2
  have hwp : w ∈ contactArc μ rp := by
    simpa only [hpdir] using expectationOuter_mem_contactArc hp (extremePoints_subset hrp).2
  have hbase : SlopeCCW rm rp (-rm) :=
    (Barrier.slopeCCW_neg_of_supportInterior_orientation hp (extremePoints_subset hrm)
      (extremePoints_subset hrp) hne horient : ArgCCW _ _ _).rotate.rotate
  have hnbase : SlopeCCW (-rm) (-rp) rm := by
    simpa only [neg_neg] using (expectationExt_slopeCCW_neg rm rp (-rm)).mpr hbase
  let R : ℕ → Fin 6 → Config → ℕ → ℤ × ℤ := fun n =>
    ![Lm n, (fun ω => Gm ω 0), Km n, Kp n, (fun ω => Gp ω 0), Lp n]
  have hRm (n : ℕ) (j : Fin 6) (k : ℕ) : Measurable fun ω => R n j ω k := by
    fin_cases j
    · exact hLm n k
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1)
    · exact hKm n k
    · exact hKp n k
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)
    · exact hLp n k
  have hgood : ∀ᵐ ω ∂P, ∀ n, (∀ j, R n j ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      (∀ i j : Fin 6, i < j → EndsCCW (R n j ω) (E ω) (R n i ω)) ∧
      dir (R n 2 ω) = {w} ∧ dir (R n 3 ω) = {w} ∧ dir (E ω) = {-w} ∧
      w ∉ dir (R n 0 ω) ∧ w ∉ dir (R n 5 ω) := by
    apply expectationEnd_six_rays_good P (ae_isMetricConfig P hP)
      (fun ω => Gm ω 0) (fun ω => Gp ω 0) (fun ω => Gn ω 0) (fun ω => Gnr ω 0)
      Km Kp Lm Lp E
    · filter_upwards [hGm.1.2.1, hGp.1.2.1, hGn.1.2.1, hGnr.1.2.1] with ω h1 h2 h3 h4
      exact ⟨h1 0, h2 0, h3 0, h4 0⟩
    · filter_upwards [hA21 hGm hGp hGn, hA21 hGn hGnr hGm] with ω h1 h2
      exact ⟨(h1 0).mpr hbase, (h2 0).mpr hnbase⟩
    · exact hpdir
    · exact hi
    · exact ho
    · exact he
    · exact hLorder
  have harc (n : ℕ) (α : Fin 5) : ∃ A : Set Plane, w ∈ A ∧
      A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧ IsConnected A ∧
      ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
        ∀ᵐ ω ∂P, dir (R n α.castSucc ω) ⊆ A ∧ dir (R n α.succ ω) ⊆ A := by
    have hh := expectation_five_wedge_arcs P
      (fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1)
      (hDs _ ⟨Gm, hGm⟩) (hDs _ ⟨Gp, hGp⟩) hwm hwp
      (Lm n) (fun ω => Gm ω 0) (Km n) (Kp n) (fun ω => Gp ω 0) (Lp n)
      ((hA15 hGm).mono fun _ h => h 0) ((hA15 hGp).mono fun _ h => h 0)
      (hgood.mono fun _ h => (h n).2.2.2.1)
      (hgood.mono fun _ h => (h n).2.2.2.2.1) (hLarc n) (hRarc n) α
    convert hh using 1
    all_goals fin_cases α <;> rfl
  obtain ⟨fL, FL, BL, hFL, hBLm, hBLlim, hBL⟩ := expectation_upper_inner_prefix_cases P hA20
    hGm Lm hLm (hLmcase.imp id fun ⟨a, F, _, _, hF, he, hc⟩ => ⟨a, F, hF, he, hc⟩)
  obtain ⟨fIL, FIL, BIL, hFIL, hBILm, hBILlim, hBIL⟩ := expectation_lower_inner_prefix_cases P hA20
    hGm Km hKm (hKmcase.imp id fun ⟨b, F, _, _, hF, he, hc⟩ => ⟨b, F, hF, he, hc⟩)
  obtain ⟨fIR, FIR, BIR, hFIR, hBIRm, hBIRlim, hBIR⟩ := expectation_upper_inner_prefix_cases P hA20
    hGp Kp hKp (hKpcase.imp id fun ⟨a, F, _, _, hF, he, hc⟩ => ⟨a, F, hF, he, hc⟩)
  obtain ⟨fR, FR, BR, hFR, hBRm, hBRlim, hBR⟩ := expectation_lower_inner_prefix_cases P hA20
    hGp Lp hLp (hLpcase.imp id fun ⟨b, F, _, _, hF, he, hc⟩ => ⟨b, F, hF, he, hc⟩)
  let G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ := ![Gm, Gp, FL, FIL, FIR, FR]
  let D : ℕ → Set Config := fun m => {ω | AgreeUpTo (E ω) (Gm ω 0) m} ∪
    {ω | AgreeUpTo (E ω) (Gp ω 0) m}
  let BB : Fin 4 → ℕ → ℕ → Set Config := ![BL, BIL, BIR, BR]
  let B : ℕ → ℕ → Set Config := fun m n => ⋃ j : Fin 4, BB j m n
  have hgm (k : ℕ) : Measurable fun ω => Gm ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1)
  have hgp (k : ℕ) : Measurable fun ω => Gp ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)
  have hDm (m : ℕ) : MeasurableSet (D m) :=
    (Barrier.measurableSet_agreeUpTo E (fun ω => Gm ω 0) hE hgm m).union
      (Barrier.measurableSet_agreeUpTo E (fun ω => Gp ω 0) hE hgp m)
  have hDlim : Tendsto (fun m => P (D m)) atTop (𝓝 0) := by
    have hm := Barrier.tendsto_measure_agreeUpTo P E (fun ω => Gm ω 0) hE hgm
      (hgood.mono fun _ h => ((h 0).2.2.1 1 2 (by decide)).distinct.2.1)
    have hp := Barrier.tendsto_measure_agreeUpTo P E (fun ω => Gp ω 0) hE hgp
      (hgood.mono fun _ h => ((h 0).2.2.1 3 4 (by decide)).distinct.1.symm)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hm.add hp) (fun _ => zero_le)
      (fun _ => measure_union_le _ _)
  have hBBm (j : Fin 4) (m n : ℕ) : MeasurableSet (BB j m n) := by
    fin_cases j
    · exact hBLm m n
    · exact hBILm m n
    · exact hBIRm m n
    · exact hBRm m n
  have hBBlim (j : Fin 4) (m : ℕ) : Tendsto (fun n => P (BB j m n)) atTop (𝓝 0) := by
    fin_cases j
    · exact hBLlim m
    · exact hBILlim m
    · exact hBIRlim m
    · exact hBRlim m
  refine ⟨R, E, G, D, B, hRm, hE, ?_, hgood, harc, hDm, hDlim,
    (fun m n => MeasurableSet.iUnion fun j => hBBm j m n),
    (fun m => expectation_tendsto_measure_iUnion_zero P (fun j n => BB j m n) (fun j => hBBlim j m)), ?_⟩
  · intro s
    fin_cases s
    · exact ⟨rm, hGm⟩
    · exact ⟨rp, hGp⟩
    · exact ⟨fL, hFL⟩
    · exact ⟨fIL, hFIL⟩
    · exact ⟨fIR, hFIR⟩
    · exact ⟨fR, hFR⟩
  · filter_upwards [hBL, hBIL, hBIR, hBR] with ω hl hil hir hr m n hD hB α hminor
    have hsep : ¬ AgreeUpTo (E ω) (Gm ω 0) m ∧ ¬ AgreeUpTo (E ω) (Gp ω 0) m :=
      not_or.mp hD
    have hnot (j : Fin 4) : ω ∉ BB j m n := fun hj => hB (mem_iUnion.mpr ⟨j, hj⟩)
    fin_cases α
    · rcases hl m n (hnot 0) with h | ⟨hc, he⟩
      · exact Or.inl ⟨0, h, fun _ _ => rfl, hsep.1⟩
      · refine Or.inr ⟨2, 0, hc, rfl, ?_⟩
        change ∀ g ∈ rays ω 0, ¬ EndsCCW (Lm n ω) g (Gm ω 0)
        rw [hc]
        exact he
    · rcases hil m n (hnot 1) with h | ⟨hc, he⟩
      · exact Or.inl ⟨0, (fun _ _ => rfl), h, hsep.1⟩
      · refine Or.inr ⟨0, 3, rfl, hc, ?_⟩
        change ∀ g ∈ rays ω 0, ¬ EndsCCW (Gm ω 0) g (Km n ω)
        rw [hc]
        exact he
    · exact (hminor rfl).elim
    · rcases hir m n (hnot 2) with h | ⟨hc, he⟩
      · exact Or.inl ⟨1, h, fun _ _ => rfl, hsep.2⟩
      · refine Or.inr ⟨4, 1, hc, rfl, ?_⟩
        change ∀ g ∈ rays ω 0, ¬ EndsCCW (Kp n ω) g (Gp ω 0)
        rw [hc]
        exact he
    · rcases hr m n (hnot 3) with h | ⟨hc, he⟩
      · exact Or.inl ⟨1, (fun _ _ => rfl), h, hsep.2⟩
      · refine Or.inr ⟨1, 5, rfl, hc, ?_⟩
        change ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (Lp n ω)
        rw [hc]
        exact he

end AhlbergHoffman.A2.PartC
