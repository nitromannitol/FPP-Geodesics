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
# Proof of the corner-wedge estimate (`tendsto_midpoint_outside_corner_wedge`)

The earlier results that the proof uses, from other files and from `Obligations/Midpoint.lean`,
enter as hypotheses `h<ID>` whose types are their statements. The theorem in
`Obligations/Midpoint.lean` applies this one to them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- The proof of `tendsto_midpoint_outside_corner_wedge`, with the results it uses as hypotheses. -/
theorem tendsto_midpoint_outside_corner_wedge_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w))
    (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w)) {rm rp : Plane →L[ℝ] ℝ}
    (hrm : rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ)
    (hrp : rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm rm)
    (hGp : IsCanonicalFamily P Gp rp) (hGn : IsCanonicalFamily P Gn (-rm))
    (hA15 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA16 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      IsSupporting μ r)
    (hA20 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
    IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
    IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ →
    IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA29 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p)
    (hA31 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
    ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
    Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
        ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
          (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
          ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hA32 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
      IsCompact (slopeSet P))
    (hA33 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hB06 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b → ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
    IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    : Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
        (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)}) atTop (𝓝 0) := by
  classical
  have hp : μ.1 ((μ.1 w)⁻¹ • w) = 1 := hact.1.1
  have hmS : rm ∈ supportSet μ ((μ.1 w)⁻¹ • w) := extremePoints_subset hrm
  have hpS : rp ∈ supportSet μ ((μ.1 w)⁻¹ • w) := extremePoints_subset hrp
  have hexSlope := Barrier.slopeCCW_neg_of_supportInterior_orientation hp hmS hpS hne horient
  have hdomain : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Gm ω 0 ∈ rays ω 0 ∧
      Gp ω 0 ∈ rays ω 0 ∧ Gn ω 0 ∈ rays ω 0 ∧ EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0) := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hGn.1.2.1,
      hA21 P hP hGp hGn hGm] with ω hω hm hp' hn ho
    exact ⟨hω, hm 0, hp' 0, hn 0, (ho 0).mpr hexSlope⟩
  have hcompare (r : Plane →L[ℝ] ℝ) (hr : r ∈ supportSet μ ((μ.1 w)⁻¹ • w))
      (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCanonicalFamily P G r) :
      ∀ᵐ ω ∂P, G ω 0 = Gm ω 0 ∨ G ω 0 = Gp ω 0 ∨ EndsCCW (Gm ω 0) (G ω 0) (Gp ω 0) := by
    by_cases hram : r = rm
    · subst r
      filter_upwards [hA20 P hP hG hGm] with ω hω
      exact Or.inl (hω 0)
    by_cases hrap : r = rp
    · subst r
      filter_upwards [hA20 P hP hG hGp] with ω hω
      exact Or.inr (Or.inl (hω 0))
    have hri := Barrier.supportInterior_of_ne_extreme_endpoints hp hrm hrp hne hr hram hrap
    filter_upwards [hA21 P hP hGm hG hGp] with ω hω
    exact Or.inr (Or.inr ((hω 0).mpr (horient r hri)))
  have hinteriorRay : ∀ᵐ ω ∂P, ∃ E ∈ rays ω 0,
      w ∈ dir E ∧ EndsCCW (Gm ω 0) E (Gp ω 0) := by
    by_cases hmid : ∃ r ∈ slopeSet P, r ∈ supportInterior μ ((μ.1 w)⁻¹ • w)
    · obtain ⟨r, ⟨G, hG⟩, hr⟩ := hmid
      have hcontact := Barrier.contactArc_eq_singleton_of_supportInterior hw hr
      filter_upwards [ae_isMetricConfig P hP, hG.1.2.1,
        hA15 P hP μ hμ hG,
        hA21 P hP hGm hG hGp] with ω hω hgeo hdir horder
      obtain ⟨d, hd⟩ := R418.Sector.dir_nonempty
        (Glue.isRay_planar hω.1 (hgeo 0).2).tendsto_cofinite
      have hdw : d = w := mem_singleton_iff.mp (hcontact ▸ hdir 0 hd)
      subst d
      exact ⟨G ω 0, hgeo 0, hd, (horder 0).mpr (horient r hr)⟩
    have hgap : ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
          r ∈ supportSet μ ((μ.1 w)⁻¹ • w)) ∧ ¬ GapEmpty P a b := by
      by_contra hno
      apply hact.2
      refine ⟨hact.1, ?_, ?_⟩
      · have heq : slopeSet P ∩ supportInterior μ ((μ.1 w)⁻¹ • w) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro r hr
          exact hmid ⟨r, hr.1, hr.2⟩
        rw [heq]
        exact finite_empty
      · intro a b hab hJ
        by_contra hempty
        exact hno ⟨a, b, hab, hJ, hempty⟩
    obtain ⟨a, b, hab, hscope, hnotempty⟩ := hgap
    obtain ⟨Ga, hGa⟩ := hab.1
    obtain ⟨Gb, hGb⟩ := hab.2.1
    have haS := hA16 P hP μ hμ hGa
    have hbS := hA16 P hP μ hμ hGb
    have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW a r b) :
        r ((μ.1 w)⁻¹ • w) = 1 := (hscope r hr ho).2
    obtain ⟨haIp, hbIp⟩ := Barrier.mem_supportSet_endpoints_of_arc haS hbS hab.2.2.1 hJ
    obtain ⟨Hm, Hp, hHmMeas, -, hchoices⟩ :=
      exists_rooted_gap_rays P hP μ hμ hab hGa hGb hp hJ
    have hw0 : w ≠ 0 := by
      intro he
      rw [he, norm_zero] at hw
      exact zero_ne_one hw
    have hμw := Convex.pos_of_ne_zero μ.2 hw0
    have hpdir : ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμw.le), hw, mul_one,
        inv_inv, smul_smul, mul_inv_cancel₀ hμw.ne', one_smul]
    have hselected : ∀ᵐ ω ∂P,
        (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
          Hm 0 ω ∈ rays ω 0 ∧ dir (Hm 0 ω) = {w} ∧ EndsCCW (Ga ω 0) (Hm 0 ω) (Gb ω 0) := by
      filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hchoices]
        with ω hω hga hgb hs
      intro hnonempty
      have hflags := (hs hnonempty).1
      obtain ⟨hm0, hp0, hdir0, -, -, horder0, horder1, horder2⟩ := hflags 0
      have hp1 := (hflags 1).2.1
      have hbetween1 := Barrier.endsCCW_trans_left hω (hga 0) hm0 hp0 hp1 horder0 horder1
      have hbetween := Barrier.endsCCW_trans_left hω (hga 0) hm0 hp1 (hgb 0) hbetween1 horder2
      exact ⟨hm0, by rwa [hpdir] at hdir0, hbetween⟩
    have hrooted := Barrier.ae_rooted_gap_nonempty P hP hGa hGb (Hm 0) (hHmMeas 0)
      (hselected.mono fun ω hω h => ⟨(hω h).1, (hω h).2.2⟩)
      (hB06 P hP hab hGa hGb) hnotempty
    have hext : SlopeCCW b (-rm) a := Barrier.slopeCCW_exterior_of_not_norming
      haS hbS (Barrier.isSupporting_neg hmS.1) hab.2.2.1 hJ (by
        rw [neg_apply, hmS.2]
        norm_num)
    filter_upwards [hdomain, hGa.1.2.1, hGb.1.2.1, hcompare a haIp Ga hGa,
      hcompare b hbIp Gb hGb, hselected, hrooted,
      hA21 P hP hGb hGn hGa]
      with ω hω hga hgb hca hcb hs hn ho
    obtain ⟨hm0, hdir0, hbetween⟩ := hs hn
    refine ⟨Hm 0 ω, hm0, ?_, ?_⟩
    · rw [hdir0]
      exact mem_singleton w
    · exact Barrier.endsCCW_of_nested_interval hω.1 hω.2.1 hω.2.2.1 (hga 0) (hgb 0)
        hm0 hω.2.2.2.1 hω.2.2.2.2 hca hcb ((ho 0).mpr hext) hbetween
  have hDclosed := (hA32 P hP).isClosed
  have hDs (r : Plane →L[ℝ] ℝ) (hr : r ∈ slopeSet P) : IsSupporting μ r := by
    obtain ⟨G, hG⟩ := hr
    exact hA16 P hP μ hμ hG
  have hmeas (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : Measurable G) (i : ℕ) :
      Measurable fun ω => G ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  have hleft : ∃ (L : ℕ → Config → ℕ → ℤ × ℤ) (A : Set Config)
      (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n i, Measurable fun ω => L n ω i) ∧ MeasurableSet A ∧ IsCanonicalFamily P F f ∧
      (∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => L n ω) atTop (𝓝 (Gm ω 0))) ∧
      ∀ᵐ ω ∂P, ∀ n, L n ω ∈ rays ω 0 ∧ w ∉ dir (L n ω) ∧
        EndsCCW (Gm ω 0) (Gn ω 0) (L n ω) ∧
        (ω ∉ A → L n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (F ω 0) g (Gm ω 0)) := by
    rcases Barrier.exists_clockwise_outer_slopes_or_gap hp hDclosed hDs hrm hrp hne horient
        (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
        (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) with
      ⟨s, hs, hmono, hlim⟩ | ⟨a, hab, hanot, -⟩
    · have hfamilies : ∀ n, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P G (s n) := fun n => (hs n).1
      choose Gs hGs using hfamilies
      refine ⟨fun n ω => Gs n ω 0, univ, rm, Gm,
        fun n i => hmeas (Gs n) (hGs n).1.1 i, MeasurableSet.univ, hGm, ?_, ?_⟩
      · have hc := hA31 P hP s rm (fun n => (hs n).1)
          (Or.inl fun n => Or.inr (Or.inr (hmono n))) hlim Gs Gm hGs hGm
        exact hc.mono fun ω hω _ => hω.1 0
      · apply ae_all_iff.mpr
        intro n
        filter_upwards [(hGs n).1.2.1, hA15 P hP μ hμ (hGs n),
          hA21 P hP hGm hGn (hGs n)] with ω hgeo hdir horder
        refine ⟨hgeo 0, ?_, (horder 0).mpr (hs n).2.2.1, ?_⟩
        · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
            (hDs _ (hs n).1) hw (hs n).2.1 (hdir 0 hwdir)
        · intro hnot
          exact False.elim (hnot (mem_univ ω))
    · obtain ⟨Ga, hGa⟩ := hab.1
      have haS := hDs a hab.1
      obtain ⟨q, hq, -, hscope⟩ := hA29 P hP μ hμ hab
      have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW a r rm) :
          r q = 1 := (hscope r hr ho).1.2
      obtain ⟨haq, -⟩ := Barrier.mem_supportSet_endpoints_of_arc haS hmS.1 hab.2.2.1 hJ
      have hqne : q ≠ (μ.1 w)⁻¹ • w := fun he => hanot (he ▸ haq)
      have hqdir := Barrier.unit_direction_ne_of_ne_normalized hq hqne
      obtain ⟨Hm, Hp, -, hHpMeas, hchoices⟩ :=
        exists_rooted_gap_rays P hP μ hμ hab hGa hGm hq hJ
      have hselected : ∀ᵐ ω ∂P,
          (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gm ω 0)) →
            (∀ n, Hp n ω ∈ rays ω 0 ∧ dir (Hp n ω) = {‖q‖⁻¹ • q} ∧
              EndsCCW (Ga ω 0) (Hp n ω) (Gm ω 0)) ∧
            Tendsto (fun n => Hp n ω) atTop (𝓝 (Gm ω 0)) := by
        filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hchoices]
          with ω hω hga hgm hs'
        intro hnonempty
        have hc := hs' hnonempty
        refine ⟨fun n => ?_, hc.2.2⟩
        obtain ⟨-, hpn, -, hdn, -, -, hn, hn'⟩ := hc.1 n
        exact ⟨hpn, hdn, Barrier.endsCCW_trans_left hω (hga 0) hpn
          (hc.1 (n + 1)).2.1 (hgm 0) hn hn'⟩
      let A := Barrier.gapInteriorEvent (fun ω => Ga ω 0) (fun ω => Gm ω 0) (Hp 0)
      have hAeq : ∀ᵐ ω ∂P, ω ∈ A ↔ ∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gm ω 0) := by
        filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hselected]
          with ω hω hga hgm hs'
        rw [Barrier.mem_gapInteriorEvent_iff hω (hga 0) (hgm 0)]
        exact ⟨fun h => ⟨Hp 0 ω, h.1, h.2⟩, fun h => ⟨((hs' h).1 0).1, ((hs' h).1 0).2.2⟩⟩
      let L := Barrier.gapBarrier (fun ω => Ga ω 0) (fun ω => Gm ω 0) (fun ω => Ga ω 0) Hp
      have hAm : MeasurableSet A := Barrier.measurableSet_gapInteriorEvent _ _ _
        (hmeas Ga hGa.1.1) (hmeas Gm hGm.1.1) (hHpMeas 0)
      have hext : SlopeCCW rm (-rm) a :=
        (Barrier.slopeCCW_neg_of_norming_arc haS hmS.1 hab.2.2.1 hJ).1
      refine ⟨L, A, a, Ga, Barrier.measurable_gapBarrier _ _ _ _
        (hmeas Ga hGa.1.1) (hmeas Gm hGm.1.1) (hmeas Ga hGa.1.1) hHpMeas, hAm, hGa, ?_, ?_⟩
      · filter_upwards [hAeq, hselected] with ω he hs'
        intro hωA
        change Tendsto (fun n => if ω ∈ A then Hp n ω else Ga ω 0) atTop (𝓝 (Gm ω 0))
        simpa only [ite_eq_left hωA] using (hs' (he.mp hωA)).2
      · filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hGn.1.2.1,
          hA15 P hP μ hμ hGa, hAeq, hselected,
          hA21 P hP hGm hGn hGa]
          with ω hω hga hgm hgn hdir he hs' ho
        intro n
        have houter := (ho 0).mpr hext
        by_cases hωA : ω ∈ A
        · have hn := (hs' (he.mp hωA)).1 n
          have hLn : L n ω = Hp n ω := by
            change (if ω ∈ A then Hp n ω else Ga ω 0) = Hp n ω
            exact ite_eq_left hωA
          rw [hLn]
          refine ⟨hn.1, ?_, (Barrier.endsCCW_exterior_of_between hω (hga 0) hn.1
            (hgm 0) (hgn 0) hn.2.2 houter).1, fun hnot => False.elim (hnot hωA)⟩
          intro hwdir
          exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
        · have hLn : L n ω = Ga ω 0 := by
            change (if ω ∈ A then Hp n ω else Ga ω 0) = Ga ω 0
            exact ite_eq_right hωA
          rw [hLn]
          refine ⟨hga 0, ?_, houter, fun _ => ⟨rfl, ?_⟩⟩
          · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet haS hw hanot
              (hdir 0 hwdir)
          · intro g hg hgorder
            exact hωA (he.mpr ⟨g, hg, hgorder⟩)
  have hnrD : -rp ∈ slopeSet P := by
    obtain ⟨r1, hr1, h1⟩ := hA33 P hP
      (r := rp) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
    obtain ⟨r2, hr2, h2⟩ := hA33 P hP hr1
    have heq : r2 = -rp := by
      ext x
      rw [h2, h1]
      have hrot : planeRot (planeRot x) = -x := by
        ext i
        fin_cases i <;> simp [planeRot]
      rw [hrot, map_neg, neg_apply]
    exact heq ▸ hr2
  obtain ⟨Gnr, hGnr⟩ := hnrD
  have hright : ∃ (L : ℕ → Config → ℕ → ℤ × ℤ) (A : Set Config)
      (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n i, Measurable fun ω => L n ω i) ∧ MeasurableSet A ∧ IsCanonicalFamily P F f ∧
      (∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => L n ω) atTop (𝓝 (Gp ω 0))) ∧
      ∀ᵐ ω ∂P, ∀ n, L n ω ∈ rays ω 0 ∧ w ∉ dir (L n ω) ∧
        EndsCCW (L n ω) (Gnr ω 0) (Gp ω 0) ∧
        (EndsCCW (Gp ω 0) (L n ω) (Gn ω 0) ∨ L n ω = Gn ω 0) ∧
        (ω ∉ A → L n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (F ω 0)) := by
    rcases Barrier.exists_counterclockwise_outer_slopes_or_gap hp hDclosed hDs hrm hrp hne horient
        (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
        (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) (show -rp ∈ slopeSet P from ⟨Gnr, hGnr⟩) with
      ⟨s, hs, hmono, hlim⟩ | ⟨b, hab, hbnot, -, hrel⟩
    · have hfamilies : ∀ n, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P G (s n) := fun n => (hs n).1
      choose Gs hGs using hfamilies
      refine ⟨fun n ω => Gs n ω 0, univ, rp, Gp,
        fun n i => hmeas (Gs n) (hGs n).1.1 i, MeasurableSet.univ, hGp, ?_, ?_⟩
      · have hc := hA31 P hP s rp (fun n => (hs n).1)
          (Or.inr fun n => Or.inr (Or.inr (hmono n))) hlim Gs Gp hGs hGp
        exact hc.mono fun ω hω _ => hω.1 0
      · apply ae_all_iff.mpr
        intro n
        filter_upwards [(hGs n).1.2.1, hA15 P hP μ hμ (hGs n),
          hA21 P hP (hGs n) hGnr hGp,
          hA21 P hP hGp (hGs n) hGn]
          with ω hgeo hdir hext horder
        refine ⟨hgeo 0, ?_, (hext 0).mpr (hs n).2.2.1,
          Or.inl ((horder 0).mpr (hs n).2.2.2.2), ?_⟩
        · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
            (hDs _ (hs n).1) hw (hs n).2.1 (hdir 0 hwdir)
        · intro hnot
          exact False.elim (hnot (mem_univ ω))
    · obtain ⟨Gb, hGb⟩ := hab.2.1
      have hbS := hDs b hab.2.1
      obtain ⟨q, hq, -, hscope⟩ := hA29 P hP μ hμ hab
      have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW rp r b) :
          r q = 1 := (hscope r hr ho).1.2
      obtain ⟨-, hbq⟩ := Barrier.mem_supportSet_endpoints_of_arc hpS.1 hbS hab.2.2.1 hJ
      have hqne : q ≠ (μ.1 w)⁻¹ • w := fun he => hbnot (he ▸ hbq)
      have hqdir := Barrier.unit_direction_ne_of_ne_normalized hq hqne
      have hrelative : ∀ᵐ ω ∂P, EndsCCW (Gp ω 0) (Gb ω 0) (Gn ω 0) ∨ Gb ω 0 = Gn ω 0 := by
        rcases hrel with he | ho
        · subst b
          filter_upwards [hA20 P hP hGb hGn] with ω hω
          exact Or.inr (hω 0)
        · filter_upwards [hA21 P hP hGp hGb hGn] with ω hω
          exact Or.inl ((hω 0).mpr ho)
      obtain ⟨Hm, Hp, hHmMeas, -, hchoices⟩ :=
        exists_rooted_gap_rays P hP μ hμ hab hGp hGb hq hJ
      have hselected : ∀ᵐ ω ∂P,
          (∃ g ∈ rays ω 0, EndsCCW (Gp ω 0) g (Gb ω 0)) →
            (∀ n, Hm n ω ∈ rays ω 0 ∧ dir (Hm n ω) = {‖q‖⁻¹ • q} ∧
              EndsCCW (Gp ω 0) (Hm n ω) (Gb ω 0)) ∧
            Tendsto (fun n => Hm n ω) atTop (𝓝 (Gp ω 0)) := by
        filter_upwards [ae_isMetricConfig P hP, hGp.1.2.1, hGb.1.2.1, hchoices]
          with ω hω hgp hgb hs'
        intro hnonempty
        have hc := hs' hnonempty
        refine ⟨fun n => ?_, hc.2.1⟩
        obtain ⟨hmn, hpn, hdn, -, -, hn, hn', hn''⟩ := hc.1 n
        have hpnext := (hc.1 (n + 1)).2.1
        exact ⟨hmn, hdn, Barrier.endsCCW_trans_left hω (hgp 0) hmn hpnext (hgb 0)
          (Barrier.endsCCW_trans_left hω (hgp 0) hmn hpn hpnext hn hn') hn''⟩
      let A := Barrier.gapInteriorEvent (fun ω => Gp ω 0) (fun ω => Gb ω 0) (Hm 0)
      have hAeq : ∀ᵐ ω ∂P, ω ∈ A ↔ ∃ g ∈ rays ω 0, EndsCCW (Gp ω 0) g (Gb ω 0) := by
        filter_upwards [ae_isMetricConfig P hP, hGp.1.2.1, hGb.1.2.1, hselected]
          with ω hω hgp hgb hs'
        rw [Barrier.mem_gapInteriorEvent_iff hω (hgp 0) (hgb 0)]
        exact ⟨fun h => ⟨Hm 0 ω, h.1, h.2⟩, fun h => ⟨((hs' h).1 0).1, ((hs' h).1 0).2.2⟩⟩
      let L := Barrier.gapBarrier (fun ω => Gp ω 0) (fun ω => Gb ω 0) (fun ω => Gb ω 0) Hm
      have hAm : MeasurableSet A := Barrier.measurableSet_gapInteriorEvent _ _ _
        (hmeas Gp hGp.1.1) (hmeas Gb hGb.1.1) (hHmMeas 0)
      have hext : SlopeCCW b (-rp) rp :=
        (Barrier.slopeCCW_neg_of_norming_arc hpS.1 hbS hab.2.2.1 hJ).2
      refine ⟨L, A, b, Gb, Barrier.measurable_gapBarrier _ _ _ _
        (hmeas Gp hGp.1.1) (hmeas Gb hGb.1.1) (hmeas Gb hGb.1.1) hHmMeas, hAm, hGb, ?_, ?_⟩
      · filter_upwards [hAeq, hselected] with ω he hs'
        intro hωA
        change Tendsto (fun n => if ω ∈ A then Hm n ω else Gb ω 0) atTop (𝓝 (Gp ω 0))
        simpa only [ite_eq_left hωA] using (hs' (he.mp hωA)).2
      · filter_upwards [ae_isMetricConfig P hP, hGp.1.2.1, hGb.1.2.1, hGnr.1.2.1,
          hGn.1.2.1, hA15 P hP μ hμ hGb, hAeq, hselected, hrelative,
          hA21 P hP hGb hGnr hGp]
          with ω hω hgp hgb hgnr hgn hdir he hs' hr' ho
        intro n
        have houter := (ho 0).mpr hext
        by_cases hωA : ω ∈ A
        · have hn := (hs' (he.mp hωA)).1 n
          have hLn : L n ω = Hm n ω := by
            change (if ω ∈ A then Hm n ω else Gb ω 0) = Hm n ω
            exact ite_eq_left hωA
          rw [hLn]
          refine ⟨hn.1, ?_, (Barrier.endsCCW_exterior_of_between hω (hgp 0) hn.1
            (hgb 0) (hgnr 0) hn.2.2 houter).2, ?_, fun hnot => False.elim (hnot hωA)⟩
          · intro hwdir
            exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
          · rcases hr' with hr' | hr'
            · exact Or.inl (Barrier.endsCCW_trans_left hω (hgp 0) hn.1 (hgb 0) (hgn 0) hn.2.2 hr')
            · exact Or.inl (hr' ▸ hn.2.2)
        · have hLn : L n ω = Gb ω 0 := by
            change (if ω ∈ A then Hm n ω else Gb ω 0) = Gb ω 0
            exact ite_eq_right hωA
          rw [hLn]
          refine ⟨hgb 0, ?_, houter, hr', fun _ => ⟨rfl, ?_⟩⟩
          · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet hbS hw hbnot
              (hdir 0 hwdir)
          · intro g hg hgorder
            exact hωA (he.mpr ⟨g, hg, hgorder⟩)
  obtain ⟨Lm, Am, fm, Fm, hLmMeas, hAm, hFm, hLmLim, hLmGeom⟩ := hleft
  obtain ⟨Lp, Ap, fp, Fp, hLpMeas, hAp, hFp, hLpLim, hLpGeom⟩ := hright
  let C : Fin 4 → Config → ℤ × ℤ → ℕ → ℤ × ℤ := ![Gm, Gp, Fm, Fp]
  let r : Fin 4 → Plane →L[ℝ] ℝ := ![rm, rp, fm, fp]
  have hC (i : Fin 4) : IsCanonicalFamily P (C i) (r i) := by
    fin_cases i
    · exact hGm
    · exact hGp
    · exact hFm
    · exact hFp
  have hsepM := Barrier.tendsto_measure_agreeUpTo P (fun ω => Gn ω 0) (fun ω => Gm ω 0)
    (hmeas Gn hGn.1.1) (hmeas Gm hGm.1.1)
    (hdomain.mono fun ω hω => hω.2.2.2.2.distinct.2.1)
  have hsepP := Barrier.tendsto_measure_agreeUpTo P (fun ω => Gnr ω 0) (fun ω => Gp ω 0)
    (hmeas Gnr hGnr.1.1) (hmeas Gp hGp.1.1) (by
      filter_upwards [hA21 P hP hGp hGnr hGm] with ω hω
      exact ((hω 0).mpr
        (Barrier.slopeCCW_neg_right_of_supportInterior_orientation hp hmS hpS hne horient)).distinct.1.symm)
  let Q : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (u k) (v k)} \
    Barrier.wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) (v k)
  have hQmeas (k : ℕ) : MeasurableSet (Q k) :=
    Barrier.measurableSet_corner_exclusion hGm.1.1 hGp.1.1 (u k) (v k)
  have hQlim : Tendsto (fun k => P (Q k)) atTop (𝓝 0) := by
    apply Barrier.tendsto_measure_zero_of_small_eventual_cover P Q hQmeas
    intro ε hε
    obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hηpos : 0 < η := ENNReal.ofReal_pos.mp hη
    let δ := η / 8
    have hδ : 0 < δ := div_pos hηpos (by norm_num)
    have hδe : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    have hcut (i : Fin 4) : ∃ m R : ℕ, 1 ≤ m ∧
        P (canonicalPrefixBadEvent (C i) m R) ≤ ENNReal.ofReal δ :=
      exists_canonical_prefix_exclusion P hP (hC i) hδ
    choose mi Ri hmi hPi using hcut
    obtain ⟨sm, hsm⟩ := (ENNReal.tendsto_nhds_zero.mp hsepM _ hδe).exists
    obtain ⟨sp, hsp⟩ := (ENNReal.tendsto_nhds_zero.mp hsepP _ hδe).exists
    let m := max (Finset.univ.sup mi) (max sm sp)
    let R := Finset.univ.sup Ri
    have hmi_le (i : Fin 4) : mi i ≤ m :=
      (Finset.le_sup (f := mi) (Finset.mem_univ i)).trans (le_max_left _ _)
    have hRi_le (i : Fin 4) : Ri i ≤ R := Finset.le_sup (Finset.mem_univ i)
    have hm : 1 ≤ m := (hmi 0).trans (hmi_le 0)
    have hsm_le : sm ≤ m := (le_max_left sm sp).trans (le_max_right _ _)
    have hsp_le : sp ≤ m := (le_max_right sm sp).trans (le_max_right _ _)
    have hbad (i : Fin 4) : P (canonicalPrefixBadEvent (C i) m R) ≤ ENNReal.ofReal δ :=
      (measure_mono (canonicalPrefixBadEvent_mono (C i) (hmi_le i) (hRi_le i))).trans (hPi i)
    have hsm' : P {ω | AgreeUpTo (Gn ω 0) (Gm ω 0) m} ≤ ENNReal.ofReal δ := by
      have hsub : {ω | AgreeUpTo (Gn ω 0) (Gm ω 0) m} ⊆
          {ω | AgreeUpTo (Gn ω 0) (Gm ω 0) sm} := fun ω h i hi => h i (hi.trans hsm_le)
      exact (measure_mono hsub).trans hsm
    have hsp' : P {ω | AgreeUpTo (Gnr ω 0) (Gp ω 0) m} ≤ ENNReal.ofReal δ := by
      have hsub : {ω | AgreeUpTo (Gnr ω 0) (Gp ω 0) m} ⊆
          {ω | AgreeUpTo (Gnr ω 0) (Gp ω 0) sp} := fun ω h i hi => h i (hi.trans hsp_le)
      exact (measure_mono hsub).trans hsp
    have hmisM := Barrier.tendsto_measure_not_agreeUpTo_on P Am hAm Lm (fun ω => Gm ω 0)
      hLmMeas (hmeas Gm hGm.1.1) hLmLim m
    have hmisP := Barrier.tendsto_measure_not_agreeUpTo_on P Ap hAp Lp (fun ω => Gp ω 0)
      hLpMeas (hmeas Gp hGp.1.1) hLpLim m
    obtain ⟨n, hnM, hnP⟩ := ((ENNReal.tendsto_nhds_zero.mp hmisM _ hδe).and
      (ENNReal.tendsto_nhds_zero.mp hmisP _ hδe)).exists
    let Bad : Fin 8 → Set Config := ![
      canonicalPrefixBadEvent (C 0) m R, canonicalPrefixBadEvent (C 1) m R,
      canonicalPrefixBadEvent (C 2) m R, canonicalPrefixBadEvent (C 3) m R,
      {ω | AgreeUpTo (Gn ω 0) (Gm ω 0) m}, {ω | AgreeUpTo (Gnr ω 0) (Gp ω 0) m},
      Am ∩ {ω | ¬ AgreeUpTo (Lm n ω) (Gm ω 0) m},
      Ap ∩ {ω | ¬ AgreeUpTo (Lp n ω) (Gp ω 0) m}]
    have hBadMeas (i : Fin 8) : MeasurableSet (Bad i) := by
      fin_cases i
      · exact measurableSet_canonicalPrefixBadEvent (C 0) m R (hC 0).1.1
      · exact measurableSet_canonicalPrefixBadEvent (C 1) m R (hC 1).1.1
      · exact measurableSet_canonicalPrefixBadEvent (C 2) m R (hC 2).1.1
      · exact measurableSet_canonicalPrefixBadEvent (C 3) m R (hC 3).1.1
      · exact Barrier.measurableSet_agreeUpTo _ _ (hmeas Gn hGn.1.1) (hmeas Gm hGm.1.1) m
      · exact Barrier.measurableSet_agreeUpTo _ _ (hmeas Gnr hGnr.1.1) (hmeas Gp hGp.1.1) m
      · exact hAm.inter (Barrier.measurableSet_agreeUpTo _ _ (hLmMeas n) (hmeas Gm hGm.1.1) m).compl
      · exact hAp.inter (Barrier.measurableSet_agreeUpTo _ _ (hLpMeas n) (hmeas Gp hGp.1.1) m).compl
    have hBadBound (i : Fin 8) : P (Bad i) ≤ ENNReal.ofReal δ := by
      fin_cases i
      · exact hbad 0
      · exact hbad 1
      · exact hbad 2
      · exact hbad 3
      · exact hsm'
      · exact hsp'
      · exact hnM
      · exact hnP
    let B := ⋃ i, Bad i
    have hPB : P B ≤ ε := calc
      P B ≤ ENNReal.ofReal ((8 : ℝ) * δ) := Barrier.measure_iUnion_fin_le_ofReal P Bad hBadBound
      _ = ENNReal.ofReal η := by congr 1; dsimp only [δ]; ring
      _ ≤ ε := hηε.le
    refine ⟨B, MeasurableSet.iUnion hBadMeas, hPB, ?_⟩
    filter_upwards [hdomain, hLmGeom, hLpGeom, hFm.1.2.1, hFp.1.2.1, hGnr.1.2.1,
      hinteriorRay] with ω hω hml hpl hfm hfp hnr hinner
    by_cases hωB : ω ∈ B
    · exact Eventually.of_forall fun _ _ => hωB
    have hnot (i : Fin 8) : ω ∉ Bad i := fun hi => hωB (mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨hl, hwm, hextL, hemptyL⟩ := hml n
    obtain ⟨hr, hwp, hextR, hrel, hemptyR⟩ := hpl n
    obtain ⟨E, hE, hwE, hEbetween⟩ := hinner
    have hcaseL : AgreeUpTo (Lm n ω) (Gm ω 0) m ∨
        (Lm n ω = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fm ω 0) g (Gm ω 0)) := by
      by_cases hωA : ω ∈ Am
      · exact Or.inl (by by_contra hno; exact hnot 6 ⟨hωA, hno⟩)
      · exact Or.inr (hemptyL hωA)
    have hcaseR : AgreeUpTo (Lp n ω) (Gp ω 0) m ∨
        (Lp n ω = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (Fp ω 0)) := by
      by_cases hωA : ω ∈ Ap
      · exact Or.inl (by by_contra hno; exact hnot 7 ⟨hωA, hno⟩)
      · exact Or.inr (hemptyR hωA)
    have havoid := Barrier.eventually_mem_corner_of_prefix_exclusion (Gm := Gm) (Gp := Gp)
      (Fm := Fm) (Fp := Fp) hω.1 hω.2.1 hω.2.2.1 (hfm 0) (hfp 0) hω.2.2.2.1 (hnr 0)
      hl hr hE hω.2.2.2.2 hextL hextR hrel hEbetween hw hwm hwp hwE hm
      (hnot 0) (hnot 1) (hnot 2) (hnot 3) (hnot 4) (hnot 5) hcaseL hcaseR huv hv
    filter_upwards [havoid] with k hk hQ
    exact False.elim (hQ.2 ((Barrier.mem_wedgeByWalkEvent_iff
      (a := fun ω => Gm ω 0) (b := fun ω => Gp ω 0) hω.1 hω.2.1 hω.2.2.1
      hω.2.2.2.1 hω.2.2.2.2 (v k)).mpr (hk hQ.1)))
  convert hQlim using 1
  funext k
  exact Barrier.measure_corner_exclusion_eq P hdomain (u k) (v k)

end AhlbergHoffman.A2.PartC
