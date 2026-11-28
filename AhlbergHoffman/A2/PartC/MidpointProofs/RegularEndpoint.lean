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
# Proof of the midpoint estimate for a regular endpoint (`tendsto_midpoint_of_regular_endpoint`)

The earlier results that the proof uses, from other files and from `Obligations/Midpoint.lean`,
enter as hypotheses `h<ID>` whose types are their statements. The theorem in
`Obligations/Midpoint.lean` applies this one to them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- The proof of `tendsto_midpoint_of_regular_endpoint`, with the results it uses as hypotheses. -/
theorem tendsto_midpoint_of_regular_endpoint_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w))
    (hreg : IsDiffPoint μ ((μ.1 w)⁻¹ • w) ∨ IsSparseCorner P μ ((μ.1 w)⁻¹ • w))
    (hA06 : ∀ {ω : Config}, IsMetricConfig ω → ∀ {H : ℤ × ℤ → ℕ → ℤ × ℤ},
    (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) → ∀ {B : ℤ × ℤ → ℤ × ℤ → ℝ},
    IsBusemann ω (H 0) B →
      (∀ x, IsBusemann ω (H x) B) ∧ (∀ x k j, H (H x k) j = H x (k + j)) ∧
      ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hA10 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
    ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, IsCoalescingFamily P G →
      ∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, (ancestors (G ω) y).Finite)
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
    (hA26 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (p : Plane), μ.1 p = 1 →
      (supportSet μ p).extremePoints ℝ ⊆ slopeSet P)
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
    : Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  classical
  let p : Plane := (μ.1 w)⁻¹ • w
  have hp : μ.1 p = 1 := hreg.elim And.left (fun h => h.1.1)
  obtain ⟨rm, rp, hrm, hrp, hbounds, hcases⟩ :
      ∃ rm rp : Plane →L[ℝ] ℝ,
        rm ∈ (supportSet μ p).extremePoints ℝ ∧ rp ∈ (supportSet μ p).extremePoints ℝ ∧
        (∀ r ∈ supportSet μ p, cornerSupportParam p rm ≤ cornerSupportParam p r ∧
          cornerSupportParam p r ≤ cornerSupportParam p rp) ∧
        ((rm = rp ∧ supportSet μ p = {rm}) ∨
          (rm ≠ rp ∧ ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)) := by
    rcases hreg with ⟨_, r, hI⟩ | hsp
    · change supportSet μ p = {r} at hI
      have hr : r ∈ (supportSet μ p).extremePoints ℝ := by
        rw [hI]
        simp
      refine ⟨r, r, hr, hr, ?_, Or.inl ⟨rfl, hI⟩⟩
      intro s hs
      have he : s = r := by simpa only [hI, mem_singleton_iff] using hs
      rw [he]
      exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨rm, rp, hm, hp', hparam, hb⟩ := exists_corner_support_extreme_endpoints hsp.1
      have hne : rm ≠ rp := fun he => (ne_of_lt hparam) (congrArg (cornerSupportParam p) he)
      refine ⟨rm, rp, hm, hp', hb, Or.inr ⟨hne, ?_⟩⟩
      exact fun r hr => slopeCCW_corner_supportInterior hp hm.1 hp'.1
        (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2) hm hp' hr
  have hmS : rm ∈ supportSet μ p := extremePoints_subset hrm
  have hpS : rp ∈ supportSet μ p := extremePoints_subset hrp
  have hwmContact : w ∈ contactArc μ rm :=
    (Barrier.mem_contactArc_iff_mem_supportSet hmS.1 hw).mpr hmS
  have hwpContact : w ∈ contactArc μ rp :=
    (Barrier.mem_contactArc_iff_mem_supportSet hpS.1 hw).mpr hpS
  have hmD := hA26 P hP μ hμ p hp hrm
  have hpD := hA26 P hP μ hμ p hp hrp
  obtain ⟨Gm, hGm⟩ := hmD
  obtain ⟨Gp, hGp⟩ := hpD
  have hnegD (r : Plane →L[ℝ] ℝ) (hr : r ∈ slopeSet P) : -r ∈ slopeSet P := by
    obtain ⟨r1, hr1, h1⟩ := hA33 P hP hr
    obtain ⟨r2, hr2, h2⟩ := hA33 P hP hr1
    have heq : r2 = -r := by
      ext x
      rw [h2, h1]
      have hrot : planeRot (planeRot x) = -x := by
        ext i
        fin_cases i <;> simp [planeRot]
      rw [hrot, map_neg, neg_apply]
    exact heq ▸ hr2
  obtain ⟨Gn, hGn⟩ := hnegD rm ⟨Gm, hGm⟩
  obtain ⟨Gnr, hGnr⟩ := hnegD rp ⟨Gp, hGp⟩
  have hDclosed := (hA32 P hP).isClosed
  have hDs (r : Plane →L[ℝ] ℝ) (hr : r ∈ slopeSet P) : IsSupporting μ r := by
    obtain ⟨G, hG⟩ := hr
    exact hA16 P hP μ hμ hG
  have hmeas (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : Measurable G) (i : ℕ) :
      Measurable fun ω => G ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  have hnotArms {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
      (hG : IsCanonicalFamily P G r) : ∀ᵐ ω ∂P, G ω 0 ∉ bigeodesicArms ω 0 := by
    filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hG.1.2.2.2, hG.2,
      hA10 P hP hG.1] with ω hω hRay hCoal hLinear hFinite
    obtain ⟨B, hB, -⟩ := hLinear
    obtain ⟨-, -, huniq⟩ := hA06 hω hRay hCoal hB
    have hiff := mem_bigeodesicArms_iff hω hRay hCoal hB
      (fun y z hz => (huniq y z).mp hz) (0 : ℤ × ℤ)
    exact fun h => (hFinite 0).not_infinite (hiff.mp h)
  have hleft : ∃ (L : ℕ → Config → ℕ → ℤ × ℤ) (A : Set Config)
      (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n i, Measurable fun ω => L n ω i) ∧ MeasurableSet A ∧ IsCanonicalFamily P F f ∧
      (∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => L n ω) atTop (𝓝 (Gm ω 0))) ∧
      ∀ᵐ ω ∂P, ∀ n, L n ω ∈ rays ω 0 ∧ w ∉ dir (L n ω) ∧
        EndsCCW (Gm ω 0) (Gn ω 0) (L n ω) ∧
        (∀ d ∈ dir (L n ω), 0 ≤ PartA.complexDet (PartA.planeToComplex d)
          (PartA.planeToComplex w)) ∧
        (ω ∉ A → L n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (F ω 0) g (Gm ω 0)) := by
    rcases Barrier.regular_clockwise_outer_slopes_or_gap hp hDclosed hDs hrm hrp hcases
        (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
        (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) with
      ⟨s, hs, hmono, hlim⟩ | ⟨a, hab, hanot⟩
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
        refine ⟨hgeo 0, ?_, (horder 0).mpr (hs n).2.2, ?_, ?_⟩
        · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
            (hDs _ (hs n).1) hw (hs n).2.1 (hdir 0 hwdir)
        · intro d hd
          exact nonneg_of_mul_nonneg_right
            (PartA.contact_det_product_nonneg (hDs _ (hs n).1) hmS.1 (hdir 0 hd) hwmContact)
            (Barrier.regular_normal_det_pos_left (hs n).2.2)
        · intro hnot
          exact False.elim (hnot (mem_univ ω))
    · obtain ⟨Ga, hGa⟩ := hab.1
      have haS := hDs a hab.1
      obtain ⟨q, hq, -, hscope⟩ := hA29 P hP μ hμ hab
      have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW a r rm) :
          r q = 1 := (hscope r hr ho).1.2
      obtain ⟨haq, -⟩ := Barrier.mem_supportSet_endpoints_of_arc haS hmS.1 hab.2.2.1 hJ
      have hqne : q ≠ p := fun he => hanot (he ▸ haq)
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
            (hgm 0) (hgn 0) hn.2.2 houter).1, ?_, fun hnot => False.elim (hnot hωA)⟩
          · intro hwdir
            exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
          · intro d hd
            have he : d = ‖q‖⁻¹ • q := mem_singleton_iff.mp (hn.2.1 ▸ hd)
            rw [he]
            exact nonneg_of_mul_nonneg_right
              (PartA.contact_det_product_nonneg haS hmS.1
                (Barrier.regular_normalized_contact hq haq) hwmContact)
              (Barrier.regular_normal_det_pos_left hext)
        · have hLn : L n ω = Ga ω 0 := by
            change (if ω ∈ A then Hp n ω else Ga ω 0) = Ga ω 0
            exact ite_eq_right hωA
          rw [hLn]
          refine ⟨hga 0, ?_, houter, ?_, fun _ => ⟨rfl, ?_⟩⟩
          · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet haS hw hanot
              (hdir 0 hwdir)
          · intro d hd
            exact nonneg_of_mul_nonneg_right
              (PartA.contact_det_product_nonneg haS hmS.1 (hdir 0 hd) hwmContact)
              (Barrier.regular_normal_det_pos_left hext)
          · intro g hg hgorder
            exact hωA (he.mpr ⟨g, hg, hgorder⟩)
  have hright : ∃ (L : ℕ → Config → ℕ → ℤ × ℤ) (A : Set Config)
      (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n i, Measurable fun ω => L n ω i) ∧ MeasurableSet A ∧ IsCanonicalFamily P F f ∧
      (∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => L n ω) atTop (𝓝 (Gp ω 0))) ∧
      ∀ᵐ ω ∂P, ∀ n, L n ω ∈ rays ω 0 ∧ w ∉ dir (L n ω) ∧
        EndsCCW (L n ω) (Gnr ω 0) (Gp ω 0) ∧
        (EndsCCW (Gp ω 0) (L n ω) (Gn ω 0) ∨ L n ω = Gn ω 0) ∧
        (∀ d ∈ dir (L n ω), 0 ≤ PartA.complexDet (PartA.planeToComplex w)
          (PartA.planeToComplex d)) ∧
        (ω ∉ A → L n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (F ω 0)) := by
    rcases Barrier.regular_counterclockwise_outer_slopes_or_gap hp hDclosed hDs hrm hrp hcases
        (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
        (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) (show -rp ∈ slopeSet P from ⟨Gnr, hGnr⟩) with
      ⟨s, hs, hmono, hlim⟩ | ⟨b, hab, hbnot, hrel⟩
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
          Or.inl ((horder 0).mpr (hs n).2.2.2), ?_, ?_⟩
        · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
            (hDs _ (hs n).1) hw (hs n).2.1 (hdir 0 hwdir)
        · intro d hd
          exact nonneg_of_mul_nonneg_right
            (PartA.contact_det_product_nonneg hpS.1 (hDs _ (hs n).1) hwpContact (hdir 0 hd))
            (Barrier.regular_normal_det_pos (hs n).2.2.1)
        · intro hnot
          exact False.elim (hnot (mem_univ ω))
    · obtain ⟨Gb, hGb⟩ := hab.2.1
      have hbS := hDs b hab.2.1
      obtain ⟨q, hq, -, hscope⟩ := hA29 P hP μ hμ hab
      have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW rp r b) :
          r q = 1 := (hscope r hr ho).1.2
      obtain ⟨-, hbq⟩ := Barrier.mem_supportSet_endpoints_of_arc hpS.1 hbS hab.2.2.1 hJ
      have hqne : q ≠ p := fun he => hbnot (he ▸ hbq)
      have hqdir := Barrier.unit_direction_ne_of_ne_normalized hq hqne
      have hrelative : ∀ᵐ ω ∂P, EndsCCW (Gp ω 0) (Gb ω 0) (Gn ω 0) ∨ Gb ω 0 = Gn ω 0 := by
        rcases hrel with heq | he | ho
        · have hext : SlopeCCW b (-rp) rp :=
            (Barrier.slopeCCW_neg_of_norming_arc hpS.1 hbS hab.2.2.1 hJ).2
          have hEq : ∀ᵐ ω ∂P, Gnr ω 0 = Gn ω 0 := by
            have hh : IsCanonicalFamily P Gn (-rp) := heq ▸ hGn
            exact (hA20 P hP hGnr hh).mono fun ω h => h 0
          filter_upwards [hA21 P hP hGb hGnr hGp, hEq] with ω ho he
          exact Or.inl (he ▸ ((ho 0).mpr hext).rotate.rotate)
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
            (hgb 0) (hgnr 0) hn.2.2 houter).2, ?_, ?_, fun hnot => False.elim (hnot hωA)⟩
          · intro hwdir
            exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
          · rcases hr' with hr' | hr'
            · exact Or.inl (Barrier.endsCCW_trans_left hω (hgp 0) hn.1 (hgb 0) (hgn 0) hn.2.2 hr')
            · exact Or.inl (hr' ▸ hn.2.2)
          · intro d hd
            have he : d = ‖q‖⁻¹ • q := mem_singleton_iff.mp (hn.2.1 ▸ hd)
            rw [he]
            exact nonneg_of_mul_nonneg_right
              (PartA.contact_det_product_nonneg hpS.1 hbS hwpContact
                (Barrier.regular_normalized_contact hq hbq))
              (Barrier.regular_normal_det_pos hext)
        · have hLn : L n ω = Gb ω 0 := by
            change (if ω ∈ A then Hm n ω else Gb ω 0) = Gb ω 0
            exact ite_eq_right hωA
          rw [hLn]
          refine ⟨hgb 0, ?_, houter, hr', ?_, fun _ => ⟨rfl, ?_⟩⟩
          · exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet hbS hw hbnot
              (hdir 0 hwdir)
          · intro d hd
            exact nonneg_of_mul_nonneg_right
              (PartA.contact_det_product_nonneg hpS.1 hbS hwpContact (hdir 0 hd))
              (Barrier.regular_normal_det_pos hext)
          · intro g hg hgorder
            exact hωA (he.mpr ⟨g, hg, hgorder⟩)
  obtain ⟨Lm, Am, fm, Fm, _hLmMeas, _hAm, hFm, hLmLim, hLmGeom⟩ := hleft
  obtain ⟨Lp, Ap, fp, Fp, _hLpMeas, _hAp, hFp, hLpLim, hLpGeom⟩ := hright
  have hcornerAvoid : ∀ᵐ ω ∂P, rm ≠ rp → ∀ (hω : IsMetricConfig ω)
      (hm : Gm ω 0 ∈ rays ω 0) (hp' : Gp ω 0 ∈ rays ω 0)
      (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
      ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
        v k ∉ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp' hn (Or.inr hext) := by
    by_cases hne : rm = rp
    · exact Eventually.of_forall fun _ h => False.elim (h hne)
    have hsp : IsSparseCorner P μ p := by
      rcases hreg with ⟨_, r, hI⟩ | hsp
      · change supportSet μ p = {r} at hI
        have hm : rm = r := by simpa only [hI, mem_singleton_iff] using hmS
        have hp' : rp = r := by simpa only [hI, mem_singleton_iff] using hpS
        exact False.elim (hne (hm.trans hp'.symm))
      · exact hsp
    obtain ⟨n, hn, s, hs, hs0, hsLast, hmono, hcover⟩ :=
      Barrier.exists_sparse_support_enumeration hsp hrm hrp hne ⟨Gm, hGm⟩ ⟨Gp, hGp⟩
        (fun r hr => (hbounds r hr).1) (fun r hr => (hbounds r hr).2)
    have hchoose (i : Fin (n + 1)) : ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCanonicalFamily P G (s i) := (hs i).1
    choose H hH using hchoose
    have hH0 : IsCanonicalFamily P (H 0) rm := hs0 ▸ hH 0
    have hHLast : IsCanonicalFamily P (H (Fin.last n)) rp := hsLast ▸ hH _
    have hHrays : ∀ᵐ ω ∂P, ∀ i, H i ω 0 ∈ rays ω 0 :=
      ae_all_iff.mpr fun i => (hH i).1.2.1.mono fun ω hω => hω 0
    have hHnot : ∀ᵐ ω ∂P, ∀ i, H i ω 0 ∉ bigeodesicArms ω 0 :=
      ae_all_iff.mpr fun i => hnotArms (hH i)
    have hHempty : ∀ᵐ ω ∂P, ∀ j : Fin n, ∀ g ∈ rays ω 0,
        ¬ EndsCCW (H j.castSucc ω 0) g (H j.succ ω 0) := by
      apply ae_all_iff.mpr
      intro j
      obtain ⟨_, Ga, Gb, hGa, hGb, hempty⟩ :=
        Barrier.gapEmpty_of_consecutive_sparse_supports hsp hDs hs hmono hcover j
      filter_upwards [hempty, hA20 P hP hGa (hH j.castSucc),
        hA20 P hP hGb (hH j.succ)] with ω he hma hpb
      simpa only [hma 0, hpb 0] using he 0
    have hHorder : ∀ᵐ ω ∂P, ∀ i j : Fin (n + 1), i < j →
        EndsCCW (H j ω 0) (Gn ω 0) (H i ω 0) := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      filter_upwards [hA21 P hP (hH j) hGn (hH i)] with ω ho hij
      have hsi : s i ≠ s j := fun he => (ne_of_lt (hmono hij))
        (congrArg (cornerSupportParam p) he)
      have hscope (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
          (hccw : SlopeCCW (s i) r (s j)) : r p = 1 :=
        (Barrier.mem_supportSet_of_slopeCCW hp (hs i).2 (hs j).2 (hmono hij) hr hccw).1.2
      apply (ho 0).mpr
      apply Barrier.slopeCCW_exterior_of_not_norming (hs i).2.1 (hs j).2.1
        (Barrier.isSupporting_neg hmS.1) hsi hscope
      rw [neg_apply, hmS.2]
      norm_num
    filter_upwards [hHrays, hHnot, hHempty, hHorder,
      hA20 P hP hH0 hGm,
      hA20 P hP hHLast hGp] with ω hhr hhn hhe hho hhm hhp
    intro _ hω hm hp' hgn hext
    have hav := Barrier.eventually_not_midpoint_in_finite_empty_wedges hω hn hhr hhn hgn hho hhe huv
    have hav' : ∀ᶠ k in atTop, ¬ (0 ∈ geoSet ω (u k) (v k) ∧
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp' hgn (Or.inr hext)) := by
      have hlastOrder := hho 0 (Fin.last n) (by
        simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]
        omega)
      have hW := wedge_eq_of_boundary_eq hω (hhr 0) hm (hhr (Fin.last n)) hp' hgn
        (hhm 0) (hhp 0) hlastOrder hext
      simpa only [hW] using hav
    exact hav'.mono fun k hk hthrough hmem => hk ⟨hthrough, hmem⟩
  have hsame : ∀ᵐ ω ∂P, rm = rp → Gp ω 0 = Gm ω 0 ∧ Gnr ω 0 = Gn ω 0 := by
    by_cases he : rm = rp
    · have hGp' : IsCanonicalFamily P Gp rm := he ▸ hGp
      have hGn' : IsCanonicalFamily P Gnr (-rm) := he ▸ hGnr
      filter_upwards [hA20 P hP hGp' hGm,
        hA20 P hP hGn' hGn] with ω h1 h2 _
      exact ⟨h1 0, h2 0⟩
    · exact Eventually.of_forall fun _ h => False.elim (he h)
  apply Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P _
    (fun k => Barrier.measurableSet_mem_geoSet 0 (u k) (v k))
  filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hGn.1.2.1, hGnr.1.2.1,
    hFm.1.2.1, hFp.1.2.1, hLmLim, hLpLim, hLmGeom, hLpGeom, hnotArms hGm,
    hnotArms hGp, hnotArms hFm, hnotArms hFp, hcornerAvoid, hsame,
    hA15 P hP μ hμ hGm,
    hA15 P hP μ hμ hGp,
    hA21 P hP hGp hGn hGm]
    with ω hω hgm hgp hgn hgnr hfm hfp hlLim hrLim hml hpl hgmNot hgpNot hfmNot hfpNot
      hcornerNot hsameω hdirm hdirp horder
  obtain ⟨sm, hsm⟩ := Barrier.regular_exists_distinct_prefix (hml 0).2.2.1.distinct.1.symm
  obtain ⟨sp, hsp⟩ := Barrier.regular_exists_distinct_prefix (hpl 0).2.2.1.distinct.2.1
  let C : Fin 4 → Config → ℤ × ℤ → ℕ → ℤ × ℤ := ![Gm, Gp, Fm, Fp]
  have hCray (i : Fin 4) : C i ω 0 ∈ rays ω 0 := by
    fin_cases i
    · exact hgm 0
    · exact hgp 0
    · exact hfm 0
    · exact hfp 0
  have hCnot (i : Fin 4) : C i ω 0 ∉ bigeodesicArms ω 0 := by
    fin_cases i
    · exact hgmNot
    · exact hgpNot
    · exact hfmNot
    · exact hfpNot
  obtain ⟨m, R, hm, hmin, hbad⟩ := Barrier.regular_exists_finite_prefix_exclusion hω
    (by norm_num : 1 ≤ 4) C hCray hCnot (max sm sp)
  have hsepm : ¬ AgreeUpTo (Gn ω 0) (Gm ω 0) m :=
    fun h => hsm (fun i hi => h i (hi.trans ((le_max_left _ _).trans hmin)))
  have hsepp : ¬ AgreeUpTo (Gnr ω 0) (Gp ω 0) m :=
    fun h => hsp (fun i hi => h i (hi.trans ((le_max_right _ _).trans hmin)))
  have hcaseM : ∀ᶠ n in atTop, AgreeUpTo (Lm n ω) (Gm ω 0) m ∨
      (Lm n ω = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fm ω 0) g (Gm ω 0)) := by
    by_cases hA : ω ∈ Am
    · exact (Barrier.eventually_agreeUpTo_of_tendsto (hlLim hA) m).mono fun _ h => Or.inl h
    · exact Eventually.of_forall fun n => Or.inr ((hml n).2.2.2.2 hA)
  have hcaseP : ∀ᶠ n in atTop, AgreeUpTo (Lp n ω) (Gp ω 0) m ∨
      (Lp n ω = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (Fp ω 0)) := by
    by_cases hA : ω ∈ Ap
    · exact (Barrier.eventually_agreeUpTo_of_tendsto (hrLim hA) m).mono fun _ h => Or.inl h
    · exact Eventually.of_forall fun n => Or.inr ((hpl n).2.2.2.2.2 hA)
  obtain ⟨n, hcaseM, hcaseP⟩ := (hcaseM.and hcaseP).exists
  obtain ⟨hl, hwm, hextL, hsignM, _⟩ := hml n
  obtain ⟨hr, hwp, hextR, hrel, hsignP, _⟩ := hpl n
  rcases hcases with ⟨heq, _hI⟩ | ⟨hne, horient⟩
  · obtain ⟨hpaths, hnegpaths⟩ := hsameω heq
    have hr' : EndsCCW (Lp n ω) (Gn ω 0) (Gm ω 0) := by
      simpa only [hpaths, hnegpaths] using hextR
    have hcaseP' : AgreeUpTo (Lp n ω) (Gm ω 0) m ∨
        (Lp n ω = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gm ω 0) g (Fp ω 0)) := by
      simpa only [hpaths] using hcaseP
    exact Barrier.regular_eventually_not_midpoint_singleton hω hwmContact (hgm 0) (hfm 0)
      (hfp 0) (hgn 0) hl hr hextL hr' (hdirm 0) hwm hwp hsignM hsignP hm
      (hbad 0) (hbad 2) (hbad 3) hsepm hcaseM hcaseP' huv hv
  · have hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0) := (horder 0).mpr
      (Barrier.slopeCCW_neg_of_supportInterior_orientation hp hmS hpS hne horient)
    have hcornerMem : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω (hgm 0) (hgp 0) (hgn 0) (Or.inr hext) := by
      by_cases hmid : w ∈ dir (Gm ω 0) ∨ w ∈ dir (Gp ω 0)
      · exact Barrier.regular_eventually_corner_of_boundary_direction hω (hgm 0) (hgp 0)
          (hfm 0) (hfp 0) (hgn 0) (hgnr 0) hl hr hext hextL hextR hrel hw hwm hwp hmid
          hm (hbad 0) (hbad 1) (hbad 2) (hbad 3) hsepm hsepp hcaseM hcaseP huv hv
      · have hno := not_or.mp hmid
        have hsep := Barrier.regular_corner_contacts_order hmS.1 hpS.1
          (Barrier.regular_normal_det_pos_left
            (Barrier.slopeCCW_neg_right_of_supportInterior_orientation hp hmS hpS hne horient))
          hwmContact hwpContact (hdirm 0) (hdirp 0) hno.1 hno.2
        exact (Barrier.eventually_mem_wedge_of_ccw_direction hω (hgm 0) (hgp 0) (hgn 0)
          hext hno.1 hno.2 hsep
          (Barrier.tendsto_norm_of_supnorm (tendsto_atTop_mono (fun k => min_le_right _ _) huv)) hv).mono
            fun k hk _ => hk
    filter_upwards [hcornerMem, hcornerNot hne hω (hgm 0) (hgp 0) (hgn 0) hext]
      with k hmem hnot hthrough
    exact hnot hthrough (hmem hthrough)

end AhlbergHoffman.A2.PartC
