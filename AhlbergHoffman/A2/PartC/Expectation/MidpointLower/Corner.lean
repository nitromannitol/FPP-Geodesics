/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerSystem
public import AhlbergHoffman.A2.PartC.Expectation.ExteriorRay
public import AhlbergHoffman.A2.PartC.Expectation.SixRays
public import AhlbergHoffman.A2.PartC.Expectation.CentralEstimate
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder

/-! # The central wedge at one active corner

For an active corner with unit direction `w` the inner barrier system, the exterior ray
and the central probability estimate give two measurable boundary rays `a`, `b` and an
exterior ray `e`, all with direction `w` (resp. `-w`), such that the event that `0` lies on
the geodesic and the far endpoint lies outside the wedge has small probability.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectationLower_unit_smul {μ : PlaneNorm} {w : Plane} (hw : ‖w‖ = 1)
    (hμw : μ.1 w ≠ 0) : ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
  have hpos : 0 < μ.1 w := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hμw)
  rw [norm_smul, hw, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ hμw, one_smul]

theorem expectationLower_slopeCCW_rotate {a b c : Plane →L[ℝ] ℝ} (h : SlopeCCW a b c) :
    SlopeCCW b c a := ArgCCW.rotate h

theorem expectationLower_corner_data (P : Measure Config) [IsProbabilityMeasure P]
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
    (hC27 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {w : Plane}, ‖w‖ = 1 → Tendsto (fun k => unitDir (v k)) atTop (𝓝 w) →
    IsActiveCorner P μ ((μ.1 w)⁻¹ • w) → ∀ {rm rp : Plane →L[ℝ] ℝ},
    rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ →
    rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ → rm ≠ rp →
    (∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp) →
    ∀ {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, IsCanonicalFamily P Gm rm →
    IsCanonicalFamily P Gp rp → IsCanonicalFamily P Gn (-rm) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
        (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)}) atTop (𝓝 0))
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w))
    (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b e : Config → ℕ → ℤ × ℤ,
      (∀ i, Measurable fun ω => a ω i) ∧ (∀ i, Measurable fun ω => b ω i) ∧
      (∀ i, Measurable fun ω => e ω i) ∧
      (∀ᵐ ω ∂P, IsMetricConfig ω ∧ a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧ e ω ∈ rays ω 0 ∧
        (a ω = b ω ∨ EndsCCW (b ω) (e ω) (a ω)) ∧
        dir (a ω) ⊆ {w} ∧ dir (b ω) ⊆ {w} ∧ Disjoint (dir (e ω)) {w}) ∧
      ∃ d : ℕ → ℝ≥0∞, Tendsto d atTop (𝓝 0) ∧
        ∀ k, P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
          ω ∉ Barrier.wedgeByWalkEvent a b (v k)} ≤ ENNReal.ofReal ε + d k := by
  set p : Plane := (μ.1 w)⁻¹ • w with hpdef
  have hcorner : IsCorner μ p := hact.1
  have hp1 : μ.1 p = 1 := hcorner.1
  have hμw : μ.1 w ≠ 0 := by
    intro h
    have : p = 0 := by rw [hpdef, h, inv_zero, zero_smul]
    rw [this, map_zero] at hp1
    exact zero_ne_one hp1
  have hwp : ‖p‖⁻¹ • p = w := expectationLower_unit_smul hw hμw
  obtain ⟨rm, rp, hrm, hrp, hlt, hb⟩ := exists_corner_support_extreme_endpoints hcorner
  have hmS : rm ∈ supportSet μ p := extremePoints_subset hrm
  have hpS : rp ∈ supportSet μ p := extremePoints_subset hrp
  have hne : rm ≠ rp := fun h => by subst h; exact lt_irrefl _ hlt
  have horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp := fun r hr =>
    slopeCCW_corner_supportInterior hp1 hmS hpS (fun s hs => (hb s hs).1)
      (fun s hs => (hb s hs).2) hrm hrp hr
  obtain ⟨Gm, hGm⟩ := hA26 hp1 hrm
  obtain ⟨Gp, hGp⟩ := hA26 hp1 hrp
  have hnm : -rm ∈ slopeSet P :=
    expectationExt_neg_mem_slopeSet P hA33 (by rw [neg_neg]; exact ⟨Gm, hGm⟩)
  have hnp : -rp ∈ slopeSet P :=
    expectationExt_neg_mem_slopeSet P hA33 (by rw [neg_neg]; exact ⟨Gp, hGp⟩)
  obtain ⟨Gn, hGn⟩ := hnm
  obtain ⟨Gnr, hGnr⟩ := hnp
  obtain ⟨Km, Kp, hKm, hKp, hord, hleft, hright⟩ := expectation_exists_inner_barrier_system
    P hP μ hμ hA15 hA20 hA21 hA31 hB06 hDc hDs hact hrm hrp hlt horient ⟨Gnr, hGnr⟩
    hGm hGp hGn
  obtain ⟨E, hEm, hE⟩ := expectation_exists_exterior_ray P hP μ hμ hA15 hA20 hA21 hA31 hA33
    hB06 hDc hDs hact hrm hrp hlt horient hGm hGn hGnr
  -- the three base orders
  have s1 : SlopeCCW rp (-rm) rm :=
    Barrier.slopeCCW_neg_of_supportInterior_orientation hp1 hmS hpS hne horient
  have s2 : SlopeCCW rp (-rp) rm :=
    Barrier.slopeCCW_neg_right_of_supportInterior_orientation hp1 hmS hpS hne horient
  have b1 : SlopeCCW rm rp (-rm) := expectationLower_slopeCCW_rotate
    (expectationLower_slopeCCW_rotate s1)
  have b2 : SlopeCCW rp (-rm) (-rp) := by
    have := (expectationExt_slopeCCW_neg (-rp) rm rp).mpr (expectationLower_slopeCCW_rotate s2)
    rwa [neg_neg] at this
  have b3 : SlopeCCW (-rm) (-rp) rm := by
    have := (expectationExt_slopeCCW_neg rm rp (-rm)).mpr b1
    rwa [neg_neg] at this
  have hgeom : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Gm ω 0 ∈ rays ω 0 ∧ Gp ω 0 ∈ rays ω 0 ∧
      Gn ω 0 ∈ rays ω 0 ∧ EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0) := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hGn.1.2.1,
      hA21 hGp hGn hGm] with ω hω h1 h2 h3 h4
    exact ⟨hω, h1 0, h2 0, h3 0, (h4 0).mpr s1⟩
  have hfull : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ E ω ∈ rays ω 0 ∧ dir (E ω) = {-w} ∧
      EndsCCW (Gp ω 0) (E ω) (Gm ω 0) ∧
      ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧ dir (Km n ω) = {w} ∧
        dir (Kp n ω) = {w} ∧ EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧
        EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0) ∧ EndsCCW (Kp n ω) (E ω) (Km n ω) := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hGn.1.2.1, hGnr.1.2.1,
      hA21 hGm hGp hGn, hA21 hGp hGn hGnr, hA21 hGn hGnr hGm, hE, hord] with
      ω hω h1 h2 h3 h4 o1 o2 o3 hE hK
    obtain ⟨hEr, hEd, hEo⟩ := hE
    have hsix := fun n => expectation_six_ray_order hω (Lm := Gnr ω 0) (Gm := Gm ω 0)
      (Km := Km n ω) (Kp := Kp n ω) (Gp := Gp ω 0) (Lp := Gn ω 0) (Gn := Gn ω 0)
      (Gnr := Gnr ω 0) (E := E ω) (h4 0) (h1 0) (hK n).1 (hK n).2.1 (h2 0) (h3 0) (h3 0)
      (h4 0) hEr ((o1 0).mpr b1) ((o2 0).mpr b2) ((o3 0).mpr b3) (hK n).2.2.2.2.1
      (hK n).2.2.2.2.2 (Or.inr rfl) (Or.inr rfl) hEo
    have hsix0 := hsix 0
    refine ⟨hω, hEr, by rw [hEd, hwp], hsix0 1 4 (by decide), fun n => ?_⟩
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hK n
    exact ⟨k1, k2, by rw [k3, hwp], by rw [k4, hwp], k5, k6, hsix n 2 3 (by decide)⟩
  have hgood : ∀ᵐ ω ∂P, E ω ∈ rays ω 0 ∧ EndsCCW (Gp ω 0) (E ω) (Gm ω 0) ∧
      ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
        EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧ EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0) := by
    filter_upwards [hfull] with ω h
    exact ⟨h.2.1, h.2.2.2.1, fun n => ⟨(h.2.2.2.2 n).1, (h.2.2.2.2 n).2.1,
      (h.2.2.2.2 n).2.2.2.2.1, (h.2.2.2.2 n).2.2.2.2.2.1⟩⟩
  have hleft' : (∀ᵐ ω ∂P, Tendsto (fun n => Km n ω) atTop (𝓝 (Gm ω 0))) ∨
      ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧ ∀ n ω, Km n ω = F ω 0 :=
    hleft.imp id fun ⟨b, F, _, _, hF, he, hc⟩ => ⟨b, F, hF, he, hc⟩
  have hright' : (∀ᵐ ω ∂P, Tendsto (fun n => Kp n ω) atTop (𝓝 (Gp ω 0))) ∨
      ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F a ∧ GapEmpty P a rp ∧ ∀ n ω, Kp n ω = F ω 0 :=
    hright.imp id fun ⟨a, F, _, _, hF, he, hc⟩ => ⟨a, F, hF, he, hc⟩
  have hcorner' := (hC27 P hP μ hμ u v huv hw hv hact hrm hrp hne horient hGm hGp hGn).congr
    (fun k => Barrier.measure_corner_exclusion_eq P hgeom (u k) (v k))
  obtain ⟨n, d, hd, hbound⟩ := expectation_exists_central_probability_bound P hP hA20 hGm hGp
    Km Kp E hKm hKp hEm hgood hleft' hright' u v huv hcorner' hε
  have hwne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  refine ⟨Km n, Kp n, E, hKm n, hKp n, hEm, ?_, d, hd, hbound⟩
  filter_upwards [hfull] with ω h
  obtain ⟨hω, hEr, hEd, -, hK⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK n
  refine ⟨hω, k1, k2, hEr, Or.inr k7, by rw [k3], by rw [k4], ?_⟩
  rw [hEd, Set.disjoint_singleton]
  intro h
  have h2 : (2 : ℝ) • w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel w
  exact hwne ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end AhlbergHoffman.A2.PartC
