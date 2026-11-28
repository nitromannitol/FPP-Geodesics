/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartC.Obligations.Sector
public import AhlbergHoffman.A2.PartC.Obligations.Strip
public import AhlbergHoffman.A2.PartC.Barrier.InnerActive
public import AhlbergHoffman.A2.PartC.Barrier.InnerSymmetry
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceBracket
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFacePrimitive
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.MidpointAux.WedgeCompare
public import AhlbergHoffman.A2.PartC.MidpointAux.Walks
public import AhlbergHoffman.A2.PartC.DisplacementAux
public import AhlbergHoffman.A2.PartC.Barrier.GapProbability
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.Barrier.SupportDirection
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder
public import AhlbergHoffman.A2.PartC.Barrier.Back
public import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes
public import AhlbergHoffman.A2.PartC.Barrier.BackActive
public import AhlbergHoffman.A2.PartC.Barrier.Exclusion
public import AhlbergHoffman.A2.PartC.Barrier.FiniteUnion
public import AhlbergHoffman.A2.PartC.Barrier.CornerEvent
public import AhlbergHoffman.A2.PartC.Barrier.SingletonSlopes
public import AhlbergHoffman.A2.PartC.Barrier.RegularAssembly
public import AhlbergHoffman.A2.PartC.Barrier.RegularCutoffs
public import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.A2.PartC.Obligations.RootedGap
public import AhlbergHoffman.A2.PartC.Obligations.Compactness

/-!
# Proof of the midpoint estimate for disjoint contact arcs (`tendsto_midpoint_case_disjoint`)

The earlier results that the proof uses, from other files and from `Obligations/Midpoint.lean`,
enter as hypotheses `h<ID>` whose types are their statements. The theorem in
`Obligations/Midpoint.lean` applies this one to them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- The proof of `tendsto_midpoint_case_disjoint`, with the results it uses as hypotheses. -/
theorem tendsto_midpoint_case_disjoint_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hdisj : ∀ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∉ supportSet μ ((μ.1 vs)⁻¹ • vs))
    (hA20 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
    IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
    IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ →
    IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA26 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (p : Plane), μ.1 p = 1 →
      (supportSet μ p).extremePoints ℝ ⊆ slopeSet P)
    (hA33 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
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
    : Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  classical
  let pu : Plane := (μ.1 us)⁻¹ • us
  let pv : Plane := (μ.1 vs)⁻¹ • vs
  have hcornerU : IsCorner μ pu := by simpa [pu] using hau.1
  have hcornerV : IsCorner μ pv := by simpa [pv] using hav.1
  have hpu : μ.1 pu = 1 := hcornerU.1
  have hpv : μ.1 pv = 1 := hcornerV.1
  have hdisj' : ∀ r ∈ supportSet μ pu, -r ∉ supportSet μ pv := by
    simpa [pu, pv] using hdisj
  obtain ⟨r1m, r1p, r2m, r2p, rlo, rhi,
      hr1m, hr1p, hr2m, hr2p, hparam1, hbounds1, hparam2, hbounds2,
      hrloExtreme, hrhiExtreme, hratio1, hratio2, hratioStrict⟩ :=
    exists_disjoint_corner_outer_bracket hcornerU hcornerV hdisj'
  have hpositive := corner_support_pairing_pos hpu hpv hdisj'
  let q : Plane := pu + pv
  have hq : q ≠ 0 := by
    intro hzero
    have hpos := hpositive.1 r1m hr1m.1
    change 0 < r1m (pu + pv) at hpos
    rw [show pu + pv = 0 by simpa [q] using hzero] at hpos
    simp at hpos
  have h1mq : 0 < r1m q := hpositive.1 r1m hr1m.1
  have h1pq : 0 < r1p q := hpositive.1 r1p hr1p.1
  have h2mq : 0 < r2m q := hpositive.2 r2m hr2m.1
  have h2pq : 0 < r2p q := hpositive.2 r2p hr2p.1
  have h1mLo : supportFrameSlope q rlo ≤ supportFrameSlope q r1m :=
    (hratio1 r1m hr1m.1).1
  have h1pHi : supportFrameSlope q r1p ≤ supportFrameSlope q rhi :=
    (hratio1 r1p hr1p.1).2
  have h2mLo : supportFrameSlope q rlo ≤ supportFrameSlope q r2m :=
    (hratio2 r2m hr2m.1).1
  have h2pHi : supportFrameSlope q r2p ≤ supportFrameSlope q rhi :=
    (hratio2 r2p hr2p.1).2
  have h12ratio : supportFrameSlope q r1m < supportFrameSlope q r1p :=
    corner_supportFrameSlope_order hpu hq hr1m.1 hr1p.1 hparam1 h1mq h1pq
  have h34ratio : supportFrameSlope q r2m < supportFrameSlope q r2p :=
    corner_supportFrameSlope_order hpv hq hr2m.1 hr2p.1 hparam2 h2mq h2pq
  have h1pLo : supportFrameSlope q rlo ≤ supportFrameSlope q r1p :=
    h1mLo.trans h12ratio.le
  have h2pLo : supportFrameSlope q rlo ≤ supportFrameSlope q r2p :=
    h2mLo.trans h34ratio.le
  have h1mHi : supportFrameSlope q r1m ≤ supportFrameSlope q rhi :=
    h12ratio.le.trans h1pHi
  have h2mHi : supportFrameSlope q r2m ≤ supportFrameSlope q rhi :=
    h34ratio.le.trans h2pHi
  have hratio01U : supportFrameSlope q rlo ≤ supportFrameSlope q r1m := h1mLo
  have hratio12U : supportFrameSlope q r1m ≤ supportFrameSlope q r1p := h12ratio.le
  have hratio23U : supportFrameSlope q r1p ≤ supportFrameSlope q rhi := h1pHi
  have hratio13U : supportFrameSlope q r1m ≤ supportFrameSlope q rhi := h1mHi
  have hratio03 : supportFrameSlope q rlo < supportFrameSlope q rhi := hratioStrict
  have hratio01V : supportFrameSlope q rlo ≤ supportFrameSlope q r2m := h2mLo
  have hratio12V : supportFrameSlope q r2m ≤ supportFrameSlope q r2p := h34ratio.le
  have hratio23V : supportFrameSlope q r2p ≤ supportFrameSlope q rhi := h2pHi
  have hratio13V : supportFrameSlope q r2m ≤ supportFrameSlope q rhi := h2mHi
  have houterSupports : IsSupporting μ rlo ∧ IsSupporting μ rhi := by
    constructor
    · rcases hrloExtreme with h | h
      · exact h.1.1
      · exact h.1.1
    · rcases hrhiExtreme with h | h
      · exact h.1.1
      · exact h.1.1
  have houterPos : 0 < rlo q ∧ 0 < rhi q := by
    constructor
    · rcases hrloExtreme with h | h
      · exact hpositive.1 rlo h.1
      · exact hpositive.2 rlo h.1
    · rcases hrhiExtreme with h | h
      · exact hpositive.1 rhi h.1
      · exact hpositive.2 rhi h.1
  have hD1m : r1m ∈ slopeSet P :=
    hA26 P hP μ hμ pu hpu hr1m
  have hD1p : r1p ∈ slopeSet P :=
    hA26 P hP μ hμ pu hpu hr1p
  have hD2m : r2m ∈ slopeSet P :=
    hA26 P hP μ hμ pv hpv hr2m
  have hD2p : r2p ∈ slopeSet P :=
    hA26 P hP μ hμ pv hpv hr2p
  have hDlo : rlo ∈ slopeSet P := by
    rcases hrloExtreme with h | h
    · exact hA26 P hP μ hμ pu hpu h
    · exact hA26 P hP μ hμ pv hpv h
  have hDhi : rhi ∈ slopeSet P := by
    rcases hrhiExtreme with h | h
    · exact hA26 P hP μ hμ pu hpu h
    · exact hA26 P hP μ hμ pv hpv h
  have hD1m' : r1m ∈ slopeSet P := hD1m
  have hD2m' : r2m ∈ slopeSet P := hD2m
  have hDlo' : rlo ∈ slopeSet P := hDlo
  obtain ⟨G1m, hG1m⟩ := hD1m
  obtain ⟨G1p, hG1p⟩ := hD1p
  obtain ⟨G2m, hG2m⟩ := hD2m
  obtain ⟨G2p, hG2p⟩ := hD2p
  obtain ⟨Glo, hGlo⟩ := hDlo
  obtain ⟨Ghi, hGhi⟩ := hDhi
  have hplaneRot2 (x : Plane) : planeRot (planeRot x) = -x := by
    ext i
    fin_cases i <;> simp [planeRot]
  have negCanonical {r : Plane →L[ℝ] ℝ} (hr : r ∈ slopeSet P) :
      ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G (-r) := by
    obtain ⟨r1, hr1, hrot1⟩ := hA33 P hP hr
    obtain ⟨r2, hr2, hrot2⟩ := hA33 P hP hr1
    have hEq : r2 = -r := by
      ext x
      rw [hrot2 x, hrot1 (planeRot x), hplaneRot2 x]
      simp
    obtain ⟨G, hG⟩ := hr2
    refine ⟨G, ?_⟩
    rw [hEq] at hG
    exact hG
  obtain ⟨G1n, hG1n⟩ := negCanonical hD1m'
  obtain ⟨G2n, hG2n⟩ := negCanonical hD2m'
  obtain ⟨Gout, hGout⟩ := negCanonical hDlo'
  have hWeakOrder {r s : Plane →L[ℝ] ℝ} {Gr Gs : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      (hr : IsSupporting μ r) (hs : IsSupporting μ s)
      (hGr : IsCanonicalFamily P Gr r) (hGs : IsCanonicalFamily P Gs s)
      (hrq : 0 < r q) (hsq : 0 < s q)
      (hlo : supportFrameSlope q rlo ≤ supportFrameSlope q r)
      (hrs : supportFrameSlope q r ≤ supportFrameSlope q s) :
      ∀ᵐ ω ∂P, Gr ω 0 = Gs ω 0 ∨ EndsCCW (Gs ω 0) (Gout ω 0) (Gr ω 0) := by
    by_cases heq : r = s
    · have hGs' : IsCanonicalFamily P Gs r := by simpa [heq] using hGs
      filter_upwards [hA20 P hP hGr hGs'] with ω hEq
      exact Or.inl (hEq 0)
    · have hratioNe : supportFrameSlope q r ≠ supportFrameSlope q s := by
        intro hratio
        exact heq (support_ratio_injective hq hr hs hrq hsq hratio)
      have hstrict : supportFrameSlope q r < supportFrameSlope q s :=
        lt_of_le_of_ne hrs hratioNe
      have hSlope : SlopeCCW s (-rlo) r :=
        slopeCCW_positive_nested_antipode hq houterPos.1 hrq hsq hlo hstrict
      have hA21 := hA21 P hP hGs hGout hGr
      filter_upwards [hA21] with ω hOrder
      exact Or.inr ((hOrder 0).2 hSlope)
  have hStrictOrder {r s : Plane →L[ℝ] ℝ} {Gr Gs : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      (hr : IsSupporting μ r) (hs : IsSupporting μ s)
      (hGr : IsCanonicalFamily P Gr r) (hGs : IsCanonicalFamily P Gs s)
      (hrq : 0 < r q) (hsq : 0 < s q) (hne : r ≠ s)
      (hlo : supportFrameSlope q rlo ≤ supportFrameSlope q r)
      (hrs : supportFrameSlope q r ≤ supportFrameSlope q s) :
      ∀ᵐ ω ∂P, EndsCCW (Gs ω 0) (Gout ω 0) (Gr ω 0) := by
    have hratioNe : supportFrameSlope q r ≠ supportFrameSlope q s := by
      intro hratio
      exact hne (support_ratio_injective hq hr hs hrq hsq hratio)
    have hstrict : supportFrameSlope q r < supportFrameSlope q s :=
      lt_of_le_of_ne hrs hratioNe
    have hSlope : SlopeCCW s (-rlo) r :=
      slopeCCW_positive_nested_antipode hq houterPos.1 hrq hsq hlo hstrict
    have hA21 := hA21 P hP hGs hGout hGr
    filter_upwards [hA21] with ω hOrder
    exact (hOrder 0).2 hSlope
  have h01U := hWeakOrder houterSupports.1 hr1m.1.1 hGlo hG1m houterPos.1 h1mq
    le_rfl hratio01U
  have h12U := hWeakOrder hr1m.1.1 hr1p.1.1 hG1m hG1p h1mq h1pq
    hratio01U hratio12U
  have h23U := hWeakOrder hr1p.1.1 houterSupports.2 hG1p hGhi h1pq houterPos.2
    h1pLo hratio23U
  have h13U := hWeakOrder hr1m.1.1 houterSupports.2 hG1m hGhi h1mq houterPos.2
    h1mLo hratio13U
  have h01V := hWeakOrder houterSupports.1 hr2m.1.1 hGlo hG2m houterPos.1 h2mq
    le_rfl hratio01V
  have h12V := hWeakOrder hr2m.1.1 hr2p.1.1 hG2m hG2p h2mq h2pq
    hratio01V hratio12V
  have h23V := hWeakOrder hr2p.1.1 houterSupports.2 hG2p hGhi h2pq houterPos.2
    h2pLo hratio23V
  have h13V := hWeakOrder hr2m.1.1 houterSupports.2 hG2m hGhi h2mq houterPos.2
    h2mLo hratio13V
  have h12UEnds := hStrictOrder hr1m.1.1 hr1p.1.1 hG1m hG1p h1mq h1pq
    (by
      intro heq
      apply (ne_of_lt hparam1)
      exact congrArg (cornerSupportParam pu) heq) hratio01U hratio12U
  have h12VEnds := hStrictOrder hr2m.1.1 hr2p.1.1 hG2m hG2p h2mq h2pq
    (by
      intro heq
      apply (ne_of_lt hparam2)
      exact congrArg (cornerSupportParam pv) heq) hratio01V hratio12V
  have hOuterEnds := hStrictOrder houterSupports.1 houterSupports.2 hGlo hGhi
    houterPos.1 houterPos.2 (by
      intro heq
      exact (ne_of_lt hratioStrict) (congrArg (supportFrameSlope q) heq)) le_rfl hratioStrict.le
  have hRays : ∀ᵐ ω ∂P,
      Glo ω 0 ∈ rays ω 0 ∧ Ghi ω 0 ∈ rays ω 0 ∧ Gout ω 0 ∈ rays ω 0 ∧
      G1m ω 0 ∈ rays ω 0 ∧ G1p ω 0 ∈ rays ω 0 ∧
      G2m ω 0 ∈ rays ω 0 ∧ G2p ω 0 ∈ rays ω 0 := by
    filter_upwards [hGlo.1.2.1, hGhi.1.2.1, hGout.1.2.1, hG1m.1.2.1,
      hG1p.1.2.1, hG2m.1.2.1, hG2p.1.2.1] with ω hlo hhi hout h1m h1p h2m h2p
    exact ⟨hlo 0, hhi 0, hout 0, h1m 0, h1p 0, h2m 0, h2p 0⟩
  have hGood : ∀ᵐ ω ∂P,
      IsMetricConfig ω ∧ EndsCCW (Ghi ω 0) (Gout ω 0) (Glo ω 0) ∧
      Glo ω 0 ∈ rays ω 0 ∧ Ghi ω 0 ∈ rays ω 0 ∧ Gout ω 0 ∈ rays ω 0 ∧
      G1m ω 0 ∈ rays ω 0 ∧ G1p ω 0 ∈ rays ω 0 ∧
      G2m ω 0 ∈ rays ω 0 ∧ G2p ω 0 ∈ rays ω 0 ∧
      (Glo ω 0 = G1m ω 0 ∨ EndsCCW (G1m ω 0) (Gout ω 0) (Glo ω 0)) ∧
      (G1m ω 0 = G1p ω 0 ∨ EndsCCW (G1p ω 0) (Gout ω 0) (G1m ω 0)) ∧
      (G1p ω 0 = Ghi ω 0 ∨ EndsCCW (Ghi ω 0) (Gout ω 0) (G1p ω 0)) ∧
      (G1m ω 0 = Ghi ω 0 ∨ EndsCCW (Ghi ω 0) (Gout ω 0) (G1m ω 0)) ∧
      EndsCCW (G1p ω 0) (Gout ω 0) (G1m ω 0) ∧
      (Glo ω 0 = G2m ω 0 ∨ EndsCCW (G2m ω 0) (Gout ω 0) (Glo ω 0)) ∧
      (G2m ω 0 = G2p ω 0 ∨ EndsCCW (G2p ω 0) (Gout ω 0) (G2m ω 0)) ∧
      (G2p ω 0 = Ghi ω 0 ∨ EndsCCW (Ghi ω 0) (Gout ω 0) (G2p ω 0)) ∧
      (G2m ω 0 = Ghi ω 0 ∨ EndsCCW (Ghi ω 0) (Gout ω 0) (G2m ω 0)) ∧
      EndsCCW (G2p ω 0) (Gout ω 0) (G2m ω 0) := by
    filter_upwards [ae_isMetricConfig P hP, hOuterEnds, hRays,
      h01U, h12U, h23U, h13U, h12UEnds, h01V, h12V, h23V, h13V, h12VEnds] with
      ω hω houter hRays h01U h12U h23U h13U h12UEnds h01V h12V h23V h13V h12VEnds
    rcases hRays with ⟨hlo, hhi, hout, h1m, h1p, h2m, h2p⟩
    exact ⟨hω, houter, hlo, hhi, hout, h1m, h1p, h2m, h2p,
      h01U, h12U, h23U, h13U, h12UEnds, h01V, h12V, h23V, h13V, h12VEnds⟩
  let badV : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (u k) (v k) ∧
    ¬ ∃ (hω : IsMetricConfig ω) (hm : G2m ω 0 ∈ rays ω 0)
      (hp : G2p ω 0 ∈ rays ω 0) (hn : G2n ω 0 ∈ rays ω 0)
      (hext : EndsCCW (G2p ω 0) (G2n ω 0) (G2m ω 0)),
        v k ∈ wedge (G2m ω 0) (G2p ω 0) (G2n ω 0) hω hm hp hn (Or.inr hext)}
  let badU : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (v k) (u k) ∧
    ¬ ∃ (hω : IsMetricConfig ω) (hm : G1m ω 0 ∈ rays ω 0)
      (hp : G1p ω 0 ∈ rays ω 0) (hn : G1n ω 0 ∈ rays ω 0)
      (hext : EndsCCW (G1p ω 0) (G1n ω 0) (G1m ω 0)),
        u k ∈ wedge (G1m ω 0) (G1p ω 0) (G1n ω 0) hω hm hp hn (Or.inr hext)}
  have huvRev : Tendsto (fun k => min (max |(v k).1| |(v k).2|)
      (max |(u k).1| |(u k).2|)) atTop atTop := by
    simpa [min_comm] using huv
  have hbadV : Tendsto (fun k => P (badV k)) atTop (𝓝 0) := by
    exact hC27 P hP μ hμ u v huv
      hvs hv hav hr2m hr2p (by
        intro heq
        apply (ne_of_lt hparam2)
        exact congrArg (cornerSupportParam pv) heq)
      (by
        intro r hr
        exact slopeCCW_corner_supportInterior hpv hr2m.1 hr2p.1
          (fun s hs => (hbounds2 s hs).1) (fun s hs => (hbounds2 s hs).2)
          hr2m hr2p hr)
      hG2m hG2p hG2n
  have hbadU : Tendsto (fun k => P (badU k)) atTop (𝓝 0) := by
    exact hC27 P hP μ hμ v u huvRev
      hus hu hau hr1m hr1p (by
        intro heq
        apply (ne_of_lt hparam1)
        exact congrArg (cornerSupportParam pu) heq)
      (by
        intro r hr
        exact slopeCCW_corner_supportInterior hpu hr1m.1 hr1p.1
          (fun s hs => (hbounds1 s hs).1) (fun s hs => (hbounds1 s hs).2)
          hr1m hr1p hr)
      hG1m hG1p hG1n
  let sectorSup : ℕ → ℝ≥0∞ := fun N => ⨆ a : ℤ × ℤ, ⨆ b : ℤ × ℤ,
    ⨆ (_ : (N : ℝ) ≤ ‖toPlane a‖ ∧ (N : ℝ) ≤ ‖toPlane b‖),
      P {ω | (∃ z ∈ ({0} : Finset (ℤ × ℤ)), z ∈ geoSet ω a b) ∧
        ∃ (hω : IsMetricConfig ω) (hlo : Glo ω 0 ∈ rays ω 0)
          (hhi : Ghi ω 0 ∈ rays ω 0) (hout : Gout ω 0 ∈ rays ω 0)
          (hext : EndsCCW (Ghi ω 0) (Gout ω 0) (Glo ω 0)),
          a ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext) ∧
          b ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext)}
  have hsectorSup : Tendsto sectorSup atTop (𝓝 0) := by
    exact tendsto_sector_probability P hP
      (normal_det_pos_of_positive_frame_ratio hq houterPos.1 houterPos.2 hratioStrict)
      hGlo hGhi hGout ({0} : Finset (ℤ × ℤ))
  have hcoord : Tendsto (fun k =>
      ((min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) : ℤ) : ℝ))
      atTop atTop := tendsto_intCast_atTop_atTop.comp huv
  have hminNorm : Tendsto (fun k => min ‖toPlane (u k)‖ ‖toPlane (v k)‖) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      have huNorm := toPlane_max_abs_le_norm (u k)
      have hvNorm := toPlane_max_abs_le_norm (v k)
      simpa only [Int.cast_min, Int.cast_max, Int.cast_abs] using min_le_min huNorm hvNorm) hcoord
  let radius : ℕ → ℕ := fun k => Nat.floor (min ‖toPlane (u k)‖ ‖toPlane (v k)‖)
  have hradius : Tendsto radius atTop atTop := by
    change Tendsto (fun k => Nat.floor (min ‖toPlane (u k)‖ ‖toPlane (v k)‖)) atTop atTop
    exact tendsto_nat_floor_atTop.comp hminNorm
  let sectorEvent : ℕ → Set Config := fun k => {ω |
    (∃ z ∈ ({0} : Finset (ℤ × ℤ)), z ∈ geoSet ω (u k) (v k)) ∧
      ∃ (hω : IsMetricConfig ω) (hlo : Glo ω 0 ∈ rays ω 0)
        (hhi : Ghi ω 0 ∈ rays ω 0) (hout : Gout ω 0 ∈ rays ω 0)
        (hext : EndsCCW (Ghi ω 0) (Gout ω 0) (Glo ω 0)),
        u k ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext) ∧
        v k ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext)}
  have hsector : Tendsto (fun k => P (sectorEvent k)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsectorSup.comp hradius) (fun k => zero_le)
    intro k
    have hfloor : (radius k : ℝ) ≤ min ‖toPlane (u k)‖ ‖toPlane (v k)‖ :=
      Nat.floor_le (by positivity : 0 ≤ min ‖toPlane (u k)‖ ‖toPlane (v k)‖)
    have hN : (radius k : ℝ) ≤ ‖toPlane (u k)‖ ∧ (radius k : ℝ) ≤ ‖toPlane (v k)‖ :=
      ⟨hfloor.trans (min_le_left _ _), hfloor.trans (min_le_right _ _)⟩
    have hsup : P (sectorEvent k) ≤ sectorSup (radius k) := by
      change P (sectorEvent k) ≤ ⨆ a : ℤ × ℤ, ⨆ b : ℤ × ℤ,
        ⨆ (_ : (radius k : ℝ) ≤ ‖toPlane a‖ ∧ (radius k : ℝ) ≤ ‖toPlane b‖),
          P {ω | (∃ z ∈ ({0} : Finset (ℤ × ℤ)), z ∈ geoSet ω a b) ∧
            ∃ (hω : IsMetricConfig ω) (hlo : Glo ω 0 ∈ rays ω 0)
              (hhi : Ghi ω 0 ∈ rays ω 0) (hout : Gout ω 0 ∈ rays ω 0)
              (hext : EndsCCW (Ghi ω 0) (Gout ω 0) (Glo ω 0)),
              a ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext) ∧
                b ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0) hω hlo hhi hout (Or.inr hext)}
      refine le_iSup_of_le (u k) ?_
      refine le_iSup_of_le (v k) ?_
      exact le_iSup_of_le hN le_rfl
    exact hsup
  have hsubset : ∀ k, {ω | 0 ∈ geoSet ω (u k) (v k)} ≤ᵐ[P]
      badV k ∪ badU k ∪ sectorEvent k := by
    intro k
    filter_upwards [hGood] with ω hgood
    intro hhit
    rcases hgood with ⟨hω, houter, hloR, hhiR, houtR, h1mR, h1pR, h2mR, h2pR,
      h01U, h12U, h23U, h13U, h12UEnds, h01V, h12V, h23V, h13V, h12VEnds⟩
    by_cases hbad : ω ∈ badV k
    · exact Or.inl (Or.inl hbad)
    by_cases hbad' : ω ∈ badU k
    · exact Or.inl (Or.inr hbad')
    have hWv : ∃ (hω' : IsMetricConfig ω) (hm : G2m ω 0 ∈ rays ω 0)
        (hp : G2p ω 0 ∈ rays ω 0) (hn : G2n ω 0 ∈ rays ω 0)
        (hext : EndsCCW (G2p ω 0) (G2n ω 0) (G2m ω 0)),
        v k ∈ wedge (G2m ω 0) (G2p ω 0) (G2n ω 0) hω' hm hp hn (Or.inr hext) := by
      by_contra hnone
      exact hbad ⟨hhit, hnone⟩
    have hWu : ∃ (hω' : IsMetricConfig ω) (hm : G1m ω 0 ∈ rays ω 0)
        (hp : G1p ω 0 ∈ rays ω 0) (hn : G1n ω 0 ∈ rays ω 0)
        (hext : EndsCCW (G1p ω 0) (G1n ω 0) (G1m ω 0)),
        u k ∈ wedge (G1m ω 0) (G1p ω 0) (G1n ω 0) hω' hm hp hn (Or.inr hext) := by
      by_contra hnone
      have hrev : 0 ∈ geoSet ω (v k) (u k) := by
        rw [geoSet_comm (v k) (u k)]
        exact hhit
      exact hbad' ⟨hrev, hnone⟩
    rcases hWv with ⟨hωv, h2mR', h2pR', h2nR', hext2, hvW⟩
    rcases hWu with ⟨hωu, h1mR', h1pR', h1nR', hext1, huW⟩
    have hvChange : v k ∈ wedge (G2m ω 0) (G2p ω 0) (Gout ω 0)
        hωv h2mR' h2pR' houtR (Or.inr h12VEnds) := by
      exact (mem_wedge_iff_of_exterior_change hωv h2mR' h2pR' h2nR' houtR
        hext2 h12VEnds (v k)).mp hvW
    have huChange : u k ∈ wedge (G1m ω 0) (G1p ω 0) (Gout ω 0)
        hωu h1mR' h1pR' houtR (Or.inr h12UEnds) := by
      exact (mem_wedge_iff_of_exterior_change hωu h1mR' h1pR' h1nR' houtR
        hext1 h12UEnds (u k)).mp huW
    have hvOuter : v k ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0)
        hωv hloR hhiR houtR (Or.inr houter) := by
      exact (wedge_subset_of_two_intermediate_rays hωv hloR h2mR' h2pR' hhiR houtR
        h01V h12V h23V h13V (Or.inr houter)) hvChange
    have huOuter : u k ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0)
        hωv hloR hhiR houtR (Or.inr houter) := by
      have huOuter' : u k ∈ wedge (Glo ω 0) (Ghi ω 0) (Gout ω 0)
          hωu hloR hhiR houtR (Or.inr houter) :=
        (wedge_subset_of_two_intermediate_rays hωu hloR h1mR' h1pR' hhiR houtR
          h01U h12U h23U h13U (Or.inr houter)) huChange
      exact huOuter'
    exact Or.inr ⟨⟨0, by simp, hhit⟩,
      ⟨hωv, hloR, hhiR, houtR, houter, huOuter, hvOuter⟩⟩
  have hprob : ∀ k,
      P {ω | 0 ∈ geoSet ω (u k) (v k)} ≤ P (badV k) + P (badU k) + P (sectorEvent k) := by
    intro k
    calc
      P {ω | 0 ∈ geoSet ω (u k) (v k)} ≤ P (badV k ∪ badU k ∪ sectorEvent k) :=
        measure_mono_ae (hsubset k)
      _ ≤ P (badV k) + P (badU k) + P (sectorEvent k) := by
        calc
          P (badV k ∪ badU k ∪ sectorEvent k) ≤ P (badV k ∪ badU k) + P (sectorEvent k) :=
            measure_union_le _ _
          _ ≤ (P (badV k) + P (badU k)) + P (sectorEvent k) := by
            gcongr
            exact measure_union_le _ _
  have hsum : Tendsto (fun k => P (badV k) + P (badU k) + P (sectorEvent k))
      atTop (𝓝 0) := by
    simpa [add_assoc] using (hbadV.add hbadU).add hsector
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => zero_le) hprob

end AhlbergHoffman.A2.PartC
