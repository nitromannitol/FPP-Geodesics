/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.UpperSelection
public import AhlbergHoffman.A2.PartC.Expectation.InnerIndex

/-! # Jointly ordered inner barriers at an active corner

The two source constructions are coordinated by a measurable common
subsequence. Both prefix limits are retained; either fixed empty-gap
endpoint is retained exactly. Every index satisfies the strict inner
order on one probability-one event.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_exists_inner_barrier_system (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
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
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDc : IsClosed (slopeSet P)) (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {p : Plane} (hact : IsActiveCorner P μ p) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hp : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hnD : -rp ∈ slopeSet P)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp)
    (hGn : IsCanonicalFamily P Gn (-rm)) :
    ∃ Km Kp : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n k, Measurable fun ω => Km n ω k) ∧
      (∀ n k, Measurable fun ω => Kp n ω k) ∧
      (∀ᵐ ω ∂P, ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
        dir (Km n ω) = {‖p‖⁻¹ • p} ∧ dir (Kp n ω) = {‖p‖⁻¹ • p} ∧
        EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧
        EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0)) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Km n ω) atTop (𝓝 (Gm ω 0))) ∨
        ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) rm b ∧ b ∈ supportInterior μ p ∧
          IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧ ∀ n ω, Km n ω = F ω 0) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Kp n ω) atTop (𝓝 (Gp ω 0))) ∨
        ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) a rp ∧ a ∈ supportInterior μ p ∧
          IsCanonicalFamily P F a ∧ GapEmpty P a rp ∧ ∀ n ω, Kp n ω = F ω 0) := by
  obtain ⟨km, hkmm, hkm, hkl⟩ := expectation_exists_lower_inner_barriers P hP μ hμ
    hA15 hA20 hA21 hA31 hB06 hDc hDs hact hm hp hparam horient ⟨Gn, hGn⟩ hGm hGp
  obtain ⟨kp, hkpm, hkp, hkr⟩ := expectation_exists_upper_inner_barriers P hP μ hμ
    hA15 hA20 hA21 hA31 hB06 hDc hDs hact hm hp hparam horient hnD hGm hGp
  obtain ⟨Hm, Hp, hHmm, hHpm, hpair⟩ := expectation_exists_ordered_inner_pair P hP μ hμ
    hA15 hA20 hA21 hB06 hDs hact hm hp hparam horient hGm hGp hGn
  have hlcase : ∀ᵐ ω ∂P, Tendsto (fun n => km n ω) atTop (𝓝 (Gm ω 0)) ∨
      ∀ n g, g ∈ rays ω 0 → ¬ EndsCCW (Gm ω 0) g (km n ω) := by
    rcases hkl with hl | ⟨b, F, _, _, hF, he, hconst⟩
    · exact hl.mono fun _ h => Or.inl h
    · filter_upwards [expectation_ae_empty_interval_of_gapEmpty P hA20 hGm hF he] with ω he
      exact Or.inr fun n g hg => by simpa only [hconst n ω] using he 0 g hg
  have hrcase : ∀ᵐ ω ∂P, Tendsto (fun n => kp n ω) atTop (𝓝 (Gp ω 0)) ∨
      ∀ n g, g ∈ rays ω 0 → ¬ EndsCCW (kp n ω) g (Gp ω 0) := by
    rcases hkr with hr | ⟨a, F, _, _, hF, he, hconst⟩
    · exact hr.mono fun _ h => Or.inl h
    · filter_upwards [expectation_ae_empty_interval_of_gapEmpty P hA20 hF hGp he] with ω he
      exact Or.inr fun n g hg => by simpa only [hconst n ω] using he 0 g hg
  let N := expectationInnerIndex (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp
  let Km : ℕ → Config → ℕ → ℤ × ℤ := fun n ω => km (N n ω) ω
  let Kp : ℕ → Config → ℕ → ℤ × ℤ := fun n ω => kp (N n ω) ω
  have hNm (n : ℕ) : Measurable (N n) := expectation_measurable_innerIndex _ _ km kp
    (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1))
    (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)) hkmm hkpm n
  have hN : ∀ᵐ ω ∂P, ∀ n, n ≤ N n ω ∧
      EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧ EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0) := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hkm, hkp,
      hpair, hlcase, hrcase] with ω hω hgm hgp hk hq hh hl hr
    have hev := expectation_eventually_ordered_inner_rays hω (hgm 0) (hgp 0) hh.1 hh.2.1
      (fun n => (hk n).1) (fun n => (hq n).1) hh.2.2.2.2.1 hh.2.2.2.2.2
      (fun n => (hk n).2.2) (fun n => (hq n).2.2) hl hr
    intro n
    change n ≤ expectationInnerIndex (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp n ω ∧
      EndsCCW (Gm ω 0)
        (km (expectationInnerIndex (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp n ω) ω)
        (kp (expectationInnerIndex (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp n ω) ω) ∧
      EndsCCW (Gm ω 0)
        (kp (expectationInnerIndex (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp n ω) ω) (Gp ω 0)
    exact expectation_innerIndex_spec hω (fun ω => Gm ω 0) (fun ω => Gp ω 0) km kp (hgm 0) (hgp 0)
      (fun n => (hk n).1) (fun n => (hq n).1) hev n
  refine ⟨Km, Kp, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n k => RootedGapAux.measurable_evalNat (fun m ω => km m ω k)
      (fun m => hkmm m k) (N n) (hNm n)
  · exact fun n k => RootedGapAux.measurable_evalNat (fun m ω => kp m ω k)
      (fun m => hkpm m k) (N n) (hNm n)
  · filter_upwards [hkm, hkp, hN] with ω hk hq hi n
    exact ⟨(hk (N n ω)).1, (hq (N n ω)).1, (hk (N n ω)).2.1,
      (hq (N n ω)).2.1, (hi n).2.1, (hi n).2.2⟩
  · rcases hkl with hl | ⟨b, F, hab, hbi, hF, he, hconst⟩
    · refine Or.inl ?_
      filter_upwards [hl, hN] with ω hl hi
      exact hl.comp (expectation_innerIndex_tendsto (fun ω => Gm ω 0) (fun ω => Gp ω 0)
        km kp (fun n => (hi n).1))
    · exact Or.inr ⟨b, F, hab, hbi, hF, he, fun n ω => hconst (N n ω) ω⟩
  · rcases hkr with hr | ⟨a, F, hab, hai, hF, he, hconst⟩
    · refine Or.inl ?_
      filter_upwards [hr, hN] with ω hr hi
      exact hr.comp (expectation_innerIndex_tendsto (fun ω => Gm ω 0) (fun ω => Gp ω 0)
        km kp (fun n => (hi n).1))
    · exact Or.inr ⟨a, F, hab, hai, hF, he, fun n ω => hconst (N n ω) ω⟩

end AhlbergHoffman.A2.PartC
