/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.GeomMinorArcs
public import AhlbergHoffman.A2.PartC.Obligations.RootedGap
public import AhlbergHoffman.A2.PartC.Barrier.InnerGapProbability
public import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes
public import AhlbergHoffman.A2.PartC.Barrier.SupportDirection
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.Barrier.Support
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder
public import AhlbergHoffman.A2.PartC.Barrier.GapEndpoints
public import AhlbergHoffman.A2.PartC.Barrier.SlopeLimits
public import AhlbergHoffman.A2.PartC.Barrier.SupportingCircle
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeAngles

/-!
# The outer barrier system at an active corner, with its minor-gap arcs

Outer barriers of the exterior-exclusion lemma, in each of its cases, together with the direction arcs
of the minor-gap lemma.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

theorem expectationOuter_mem_contactArc {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {q : Plane}
    (hq : μ.1 q = 1) (hr : r q = 1) : ‖q‖⁻¹ • q ∈ contactArc μ r := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hpos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  refine ⟨?_, ?_⟩
  · rw [norm_smul]; simp [hpos.ne']
  · rw [map_smul_eq_mul (μ.1) (‖q‖⁻¹) q, map_smul]; simp [hq, hr]

theorem expectationOuter_eventually_slopeCCW_of_clockwise {μ : PlaneNorm}
    {r q : Plane →L[ℝ] ℝ} {s : ℕ → Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hq : IsSupporting μ q) (hs : ∀ n, IsSupporting μ (s n))
    (hhalf : ∀ n, SlopeCCW r (-r) (s n)) (hlim : Tendsto s atTop (𝓝 r)) (hqr : q ≠ r) :
    ∀ᶠ n in atTop, SlopeCCW q (s n) r := by
  let e := Barrier.supportingCircle μ
  let p := e ⟨r, hr⟩
  let t : ℕ → Circle := fun n => e ⟨s n, hs n⟩
  let q' := e ⟨q, hq⟩
  have hsub : Tendsto (fun n : ℕ => (⟨s n, hs n⟩ : {r | IsSupporting μ r})) atTop
      (𝓝 ⟨r, hr⟩) := tendsto_subtype_rng.mpr hlim
  have htlim : Tendsto t atTop (𝓝 p) := (e.continuous.tendsto ⟨r, hr⟩).comp hsub
  have hthalf (n : ℕ) : Real.pi ≤ Circle.angleDiff p (t n) := by
    have hh := (Barrier.supportingCircle_slopeCCW_iff μ ⟨r, hr⟩
      ⟨-r, Barrier.isSupporting_neg hr⟩ ⟨s n, hs n⟩).mpr (hhalf n)
    rw [Barrier.supportingCircle_neg μ ⟨r, hr⟩ (Barrier.isSupporting_neg hr)] at hh
    have ht := (InnerCone.argCCW_iff_angleDiff (p := p) (s := -p) (q := t n)).mp hh
    rw [Barrier.angleDiff_neg] at ht
    exact ht.2.le
  have hne : q' ≠ p := fun he => hqr (congrArg Subtype.val (e.injective he))
  filter_upwards [Barrier.eventually_argCCW_of_clockwise_tendsto hthalf htlim hne] with n hn
  exact (Barrier.supportingCircle_slopeCCW_iff μ ⟨q, hq⟩ ⟨s n, hs n⟩ ⟨r, hr⟩).mp hn

theorem expectationOuter_left (P : Measure Config) [IsProbabilityMeasure P]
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
    {w : Plane} (hw : ‖w‖ = 1) (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w))
    {rm rp : Plane →L[ℝ] ℝ}
    (hrm : rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ)
    (hrp : rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp)
    {Gm Gp Gn Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm rm)
    (hGp : IsCanonicalFamily P Gp rp) (hGn : IsCanonicalFamily P Gn (-rm))
    (hGnr : IsCanonicalFamily P Gnr (-rp)) :
    ∃ Lm : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n i, Measurable fun ω => Lm n ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, Lm n ω ∈ rays ω 0 ∧ w ∉ dir (Lm n ω) ∧
        EndsCCW (Gm ω 0) (Gn ω 0) (Lm n ω)) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Lm n ω) atTop (𝓝 (Gm ω 0))) ∨
        ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) a rm ∧ a ∉ supportSet μ ((μ.1 w)⁻¹ • w) ∧
          IsCanonicalFamily P F a ∧ GapEmpty P a rm ∧ ∀ n ω, Lm n ω = F ω 0) ∧
      (∀ n, ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
        IsConnected A ∧ w ∈ A ∧
        (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
        ∀ᵐ ω ∂P, dir (Lm n ω) ⊆ A ∧ dir (Gm ω 0) ⊆ A) ∧
      (∀ᵐ ω ∂P, ∀ n, EndsCCW (Gnr ω 0) (Lm n ω) (Gm ω 0) ∨ Lm n ω = Gnr ω 0) := by
  classical
  have hp : μ.1 ((μ.1 w)⁻¹ • w) = 1 := hact.1.1
  have hmS : rm ∈ supportSet μ ((μ.1 w)⁻¹ • w) := extremePoints_subset hrm
  have hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x :=
    fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw
    exact zero_ne_one hw
  have hμw := Convex.pos_of_ne_zero μ.2 hw0
  have hpdir : ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμw.le), hw, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hμw.ne', one_smul]
  have hwm : w ∈ contactArc μ rm := by
    have := expectationOuter_mem_contactArc hp hmS.2
    rwa [hpdir] at this
  have hmS' := hDs rm ⟨Gm, hGm⟩
  have hnrpS := hDs (-rp) ⟨Gnr, hGnr⟩
  have hnegne : -rp ≠ rm := by
    intro he
    have hh := hmS.2
    rw [← he, neg_apply, (extremePoints_subset hrp).2] at hh
    norm_num at hh
  have hmeas (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : Measurable G) (i : ℕ) :
      Measurable fun ω => G ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  rcases Barrier.exists_clockwise_outer_slopes_or_gap hp hDc hDs hrm hrp hne horient
      (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
      (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) with
    ⟨s, hs, hmono, hlim⟩ | ⟨a, hab, hanot, -⟩
  · have hfamilies : ∀ n, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCanonicalFamily P G (s n) := fun n => (hs n).1
    choose Gs hGs using hfamilies
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((expectationGeom_eventually_arc_of_tendsto (μ := μ) hlim hwm).and
        (expectationOuter_eventually_slopeCCW_of_clockwise hmS' hnrpS
          (fun n => hDs _ (hs n).1) (fun n => (hs n).2.2.1) hlim hnegne))
    have hlim' : Tendsto (fun n => s (N + n)) atTop (𝓝 rm) :=
      hlim.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
    refine ⟨fun n ω => Gs (N + n) ω 0, fun n i => hmeas _ (hGs _).1.1 i, ?_, Or.inl ?_, fun n => ?_, ?_⟩
    · apply ae_all_iff.mpr
      intro n
      filter_upwards [(hGs (N + n)).1.2.1, hA15 (hGs (N + n)),
        hA21 hGm hGn (hGs (N + n))] with ω hgeo hdir horder
      refine ⟨hgeo 0, ?_, (horder 0).mpr (hs (N + n)).2.2.1⟩
      exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
        (hDs _ (hs (N + n)).1) hw (hs (N + n)).2.1 (hdir 0 hwdir)
    · have hc := hA31 (fun n => s (N + n)) rm (fun n => (hs (N + n)).1)
        (Or.inl fun n => Or.inr (Or.inr (hmono (N + n)))) hlim' (fun n => Gs (N + n)) Gm
        (fun n => hGs (N + n)) hGm
      exact hc.mono fun ω hω => hω.1 0
    · obtain ⟨⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩, -⟩ := hN (N + n) (Nat.le_add_right N n)
      refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
      filter_upwards [hA15 (hGs (N + n)), hA15 hGm] with ω h1 h2
      exact ⟨fun z hz => hAsub (Or.inl (h1 0 hz)), fun z hz => hAsub (Or.inr (h2 0 hz))⟩
    · apply ae_all_iff.mpr
      intro n
      filter_upwards [hA21 hGnr (hGs (N + n)) hGm] with ω ho
      exact Or.inl ((ho 0).mpr (hN (N + n) (Nat.le_add_right N n)).2)
  · obtain ⟨Ga, hGa⟩ := hab.1
    have haS := hDs a hab.1
    have hmS' := hDs rm ⟨Gm, hGm⟩
    obtain ⟨q, hq, -, hscope⟩ := hA29 hab
    have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW a r rm) :
        r q = 1 := (hscope r hr ho).1.2
    obtain ⟨haq, hmq⟩ := Barrier.mem_supportSet_endpoints_of_arc haS hmS' hab.2.2.1 hJ
    have hqne : q ≠ (μ.1 w)⁻¹ • w := fun he => hanot (he ▸ haq)
    have hqdir := Barrier.unit_direction_ne_of_ne_normalized hq hqne
    have hext : SlopeCCW rm (-rm) a :=
      (Barrier.slopeCCW_neg_of_norming_arc haS hmS' hab.2.2.1 hJ).1
    have hordA : ∀ᵐ ω ∂P, Ga ω 0 = Gnr ω 0 ∨ EndsCCW (Gnr ω 0) (Ga ω 0) (Gm ω 0) := by
      by_cases hae : a = -rp
      · subst hae
        filter_upwards [hA20 hGa hGnr] with ω h
        exact Or.inl (h 0)
      · have hor := Barrier.slopeCCW_or_swap hnrpS haS hmS' (Ne.symm hae) hab.2.2.1 hnegne
        have hord : SlopeCCW (-rp) a rm := by
          rcases hor with h | h
          · exact h
          · exact False.elim (hab.2.2.2 (-rp) ⟨Gnr, hGnr⟩
              ((h : ArgCCW _ _ _).rotate.rotate))
        filter_upwards [hA21 hGnr hGa hGm] with ω h
        exact Or.inr ((h 0).mpr hord)
    by_cases hemp : GapEmpty P a rm
    · refine ⟨fun _ ω => Ga ω 0, fun _ i => hmeas Ga hGa.1.1 i, ?_,
        Or.inr ⟨a, Ga, hab, hanot, hGa, hemp, fun _ _ => rfl⟩, fun n => ?_, ?_⟩
      · filter_upwards [hGa.1.2.1, hA15 hGa, hA21 hGm hGn hGa] with ω hga hdir ho
        intro n
        exact ⟨hga 0, fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet haS hw hanot
          (hdir 0 hwdir), (ho 0).mpr hext⟩
      · obtain ⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩ :=
          expectationGeom_arc_of_gapEmpty P hP μ hμ hA33 hDs hact haS hmS' hab hemp hq hscope
            (Or.inr hwm)
        refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
        filter_upwards [hA15 hGa, hA15 hGm] with ω h1 h2
        exact ⟨fun z hz => hAsub (Or.inl (h1 0 hz)), fun z hz => hAsub (Or.inr (h2 0 hz))⟩
      · filter_upwards [hordA] with ω h n
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl h
    · obtain ⟨Hm, Hp, -, hHpMeas, hchoices⟩ :=
        exists_rooted_gap_rays P hP μ hμ hab hGa hGm hq hJ
      have hrooted := Barrier.ae_rooted_interval_nonempty_of_not_gapEmpty P hP hGa hGm
        (hB06 hab hGa hGm) hemp
      have hselected : ∀ᵐ ω ∂P,
          (∀ n, Hp n ω ∈ rays ω 0 ∧ dir (Hp n ω) = {‖q‖⁻¹ • q} ∧
            EndsCCW (Ga ω 0) (Hp n ω) (Gm ω 0)) ∧
          Tendsto (fun n => Hp n ω) atTop (𝓝 (Gm ω 0)) := by
        filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hchoices, hrooted]
          with ω hω hga hgm hs' hr
        have hc := hs' (hr 0)
        refine ⟨fun n => ?_, hc.2.2⟩
        obtain ⟨-, hpn, -, hdn, -, -, hn, hn'⟩ := hc.1 n
        exact ⟨hpn, hdn, Barrier.endsCCW_trans_left hω (hga 0) hpn
          (hc.1 (n + 1)).2.1 (hgm 0) hn hn'⟩
      obtain ⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩ :=
        expectationGeom_arc_of_contactArc hrot hmS' hwm
      refine ⟨Hp, hHpMeas, ?_, Or.inl (hselected.mono fun ω h => h.2), fun n => ?_, ?_⟩
      · filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hGn.1.2.1,
          hselected, hA21 hGm hGn hGa] with ω hω hga hgm hgn hs' ho
        intro n
        have hn := hs'.1 n
        refine ⟨hn.1, ?_, (Barrier.endsCCW_exterior_of_between hω (hga 0) hn.1
          (hgm 0) (hgn 0) hn.2.2 ((ho 0).mpr hext)).1⟩
        intro hwdir
        exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
      · refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
        filter_upwards [hselected, hA15 hGm] with ω hs' h2
        refine ⟨fun z hz => hAsub ?_, fun z hz => hAsub (h2 0 hz)⟩
        have hz' := mem_singleton_iff.mp ((hs'.1 n).2.1 ▸ hz)
        rw [hz']
        exact expectationOuter_mem_contactArc hq hmq.2
      · filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGm.1.2.1, hGnr.1.2.1, hselected,
          hordA] with ω hω hga hgm hgnr hs' ho n
        have hn := hs'.1 n
        rcases ho with ho | ho
        · exact Or.inl (ho ▸ hn.2.2)
        · exact Or.inl (Barrier.endsCCW_trans_right hω (hgnr 0) (hga 0) hn.1 (hgm 0) ho hn.2.2)

theorem expectationOuter_right (P : Measure Config) [IsProbabilityMeasure P]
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
    {w : Plane} (hw : ‖w‖ = 1) (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w))
    {rm rp : Plane →L[ℝ] ℝ}
    (hrm : rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ)
    (hrp : rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp)
    {Gp Gn Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGp : IsCanonicalFamily P Gp rp) (hGn : IsCanonicalFamily P Gn (-rm))
    (hGnr : IsCanonicalFamily P Gnr (-rp)) {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) :
    ∃ Lp : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n i, Measurable fun ω => Lp n ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, Lp n ω ∈ rays ω 0 ∧ w ∉ dir (Lp n ω) ∧
        EndsCCW (Lp n ω) (Gnr ω 0) (Gp ω 0) ∧
        (EndsCCW (Gp ω 0) (Lp n ω) (Gn ω 0) ∨ Lp n ω = Gn ω 0)) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Lp n ω) atTop (𝓝 (Gp ω 0))) ∨
        ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) rp b ∧ b ∉ supportSet μ ((μ.1 w)⁻¹ • w) ∧
          IsCanonicalFamily P F b ∧ GapEmpty P rp b ∧ ∀ n ω, Lp n ω = F ω 0) ∧
      (∀ n, ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
        IsConnected A ∧ w ∈ A ∧
        (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
        ∀ᵐ ω ∂P, dir (Gp ω 0) ⊆ A ∧ dir (Lp n ω) ⊆ A) := by
  classical
  have hp : μ.1 ((μ.1 w)⁻¹ • w) = 1 := hact.1.1
  have hmS : rm ∈ supportSet μ ((μ.1 w)⁻¹ • w) := extremePoints_subset hrm
  have hpS : rp ∈ supportSet μ ((μ.1 w)⁻¹ • w) := extremePoints_subset hrp
  have hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x :=
    fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw
    exact zero_ne_one hw
  have hμw := Convex.pos_of_ne_zero μ.2 hw0
  have hpdir : ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμw.le), hw, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hμw.ne', one_smul]
  have hwp : w ∈ contactArc μ rp := by
    have := expectationOuter_mem_contactArc hp hpS.2
    rwa [hpdir] at this
  have hmeas (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : Measurable G) (i : ℕ) :
      Measurable fun ω => G ω 0 i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  rcases Barrier.exists_counterclockwise_outer_slopes_or_gap hp hDc hDs hrm hrp hne horient
      (show rm ∈ slopeSet P from ⟨Gm, hGm⟩) (show rp ∈ slopeSet P from ⟨Gp, hGp⟩)
      (show -rm ∈ slopeSet P from ⟨Gn, hGn⟩) (show -rp ∈ slopeSet P from ⟨Gnr, hGnr⟩) with
    ⟨s, hs, hmono, hlim⟩ | ⟨b, hab, hbnot, -, hrel⟩
  · have hfamilies : ∀ n, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCanonicalFamily P G (s n) := fun n => (hs n).1
    choose Gs hGs using hfamilies
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (expectationGeom_eventually_arc_of_tendsto (μ := μ) hlim hwp)
    have hlim' : Tendsto (fun n => s (N + n)) atTop (𝓝 rp) :=
      hlim.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
    refine ⟨fun n ω => Gs (N + n) ω 0, fun n i => hmeas _ (hGs _).1.1 i, ?_, Or.inl ?_, fun n => ?_⟩
    · apply ae_all_iff.mpr
      intro n
      filter_upwards [(hGs (N + n)).1.2.1, hA15 (hGs (N + n)),
        hA21 (hGs (N + n)) hGnr hGp, hA21 hGp (hGs (N + n)) hGn]
        with ω hgeo hdir hext horder
      refine ⟨hgeo 0, ?_, (hext 0).mpr (hs (N + n)).2.2.1,
        Or.inl ((horder 0).mpr (hs (N + n)).2.2.2.2)⟩
      exact fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet
        (hDs _ (hs (N + n)).1) hw (hs (N + n)).2.1 (hdir 0 hwdir)
    · have hc := hA31 (fun n => s (N + n)) rp (fun n => (hs (N + n)).1)
        (Or.inr fun n => Or.inr (Or.inr (hmono (N + n)))) hlim' (fun n => Gs (N + n)) Gp
        (fun n => hGs (N + n)) hGp
      exact hc.mono fun ω hω => hω.1 0
    · obtain ⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩ := hN (N + n) (Nat.le_add_right N n)
      refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
      filter_upwards [hA15 (hGs (N + n)), hA15 hGp] with ω h1 h2
      exact ⟨fun z hz => hAsub (Or.inr (h2 0 hz)), fun z hz => hAsub (Or.inl (h1 0 hz))⟩
  · obtain ⟨Gb, hGb⟩ := hab.2.1
    have hbS := hDs b hab.2.1
    have hpS' := hDs rp ⟨Gp, hGp⟩
    obtain ⟨q, hq, -, hscope⟩ := hA29 hab
    have hJ (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (ho : SlopeCCW rp r b) :
        r q = 1 := (hscope r hr ho).1.2
    obtain ⟨hpq, hbq⟩ := Barrier.mem_supportSet_endpoints_of_arc hpS' hbS hab.2.2.1 hJ
    have hqne : q ≠ (μ.1 w)⁻¹ • w := fun he => hbnot (he ▸ hbq)
    have hqdir := Barrier.unit_direction_ne_of_ne_normalized hq hqne
    have hrelative : ∀ᵐ ω ∂P, EndsCCW (Gp ω 0) (Gb ω 0) (Gn ω 0) ∨ Gb ω 0 = Gn ω 0 := by
      rcases hrel with he | ho
      · subst b
        filter_upwards [hA20 hGb hGn] with ω hω
        exact Or.inr (hω 0)
      · filter_upwards [hA21 hGp hGb hGn] with ω hω
        exact Or.inl ((hω 0).mpr ho)
    have hext : SlopeCCW b (-rp) rp :=
      (Barrier.slopeCCW_neg_of_norming_arc hpS' hbS hab.2.2.1 hJ).2
    by_cases hemp : GapEmpty P rp b
    · refine ⟨fun _ ω => Gb ω 0, fun _ i => hmeas Gb hGb.1.1 i, ?_,
        Or.inr ⟨b, Gb, hab, hbnot, hGb, hemp, fun _ _ => rfl⟩, fun n => ?_⟩
      · filter_upwards [hGb.1.2.1, hA15 hGb, hrelative, hA21 hGb hGnr hGp] with ω hgb hdir hr' ho
        intro n
        exact ⟨hgb 0, fun hwdir => Barrier.not_mem_contactArc_of_not_mem_supportSet hbS hw hbnot
          (hdir 0 hwdir), (ho 0).mpr hext, hr'⟩
      · obtain ⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩ :=
          expectationGeom_arc_of_gapEmpty P hP μ hμ hA33 hDs hact hpS' hbS hab hemp hq hscope
            (Or.inl hwp)
        refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
        filter_upwards [hA15 hGp, hA15 hGb] with ω h1 h2
        exact ⟨fun z hz => hAsub (Or.inl (h1 0 hz)), fun z hz => hAsub (Or.inr (h2 0 hz))⟩
    · obtain ⟨Hm, Hp, hHmMeas, -, hchoices⟩ :=
        exists_rooted_gap_rays P hP μ hμ hab hGp hGb hq hJ
      have hrooted := Barrier.ae_rooted_interval_nonempty_of_not_gapEmpty P hP hGp hGb
        (hB06 hab hGp hGb) hemp
      have hselected : ∀ᵐ ω ∂P,
          (∀ n, Hm n ω ∈ rays ω 0 ∧ dir (Hm n ω) = {‖q‖⁻¹ • q} ∧
            EndsCCW (Gp ω 0) (Hm n ω) (Gb ω 0)) ∧
          Tendsto (fun n => Hm n ω) atTop (𝓝 (Gp ω 0)) := by
        filter_upwards [ae_isMetricConfig P hP, hGp.1.2.1, hGb.1.2.1, hchoices, hrooted]
          with ω hω hgp hgb hs' hr
        have hc := hs' (hr 0)
        refine ⟨fun n => ?_, hc.2.1⟩
        obtain ⟨hmn, hpn, hdn, -, -, hn, hn', hn''⟩ := hc.1 n
        have hpnext := (hc.1 (n + 1)).2.1
        exact ⟨hmn, hdn, Barrier.endsCCW_trans_left hω (hgp 0) hmn hpnext (hgb 0)
          (Barrier.endsCCW_trans_left hω (hgp 0) hmn hpn hpnext hn hn') hn''⟩
      obtain ⟨A, hAs, hAc, hAcon, hwA, hAsub, hξ⟩ :=
        expectationGeom_arc_of_contactArc hrot hpS' hwp
      refine ⟨Hm, hHmMeas, ?_, Or.inl (hselected.mono fun ω h => h.2), fun n => ?_⟩
      · filter_upwards [ae_isMetricConfig P hP, hGp.1.2.1, hGb.1.2.1, hGnr.1.2.1,
          hGn.1.2.1, hselected, hrelative, hA21 hGb hGnr hGp]
          with ω hω hgp hgb hgnr hgn hs' hr' ho
        intro n
        have hn := hs'.1 n
        refine ⟨hn.1, ?_, (Barrier.endsCCW_exterior_of_between hω (hgp 0) hn.1
          (hgb 0) (hgnr 0) hn.2.2 ((ho 0).mpr hext)).2, ?_⟩
        · intro hwdir
          exact hqdir (mem_singleton_iff.mp (hn.2.1 ▸ hwdir)).symm
        · rcases hr' with hr' | hr'
          · exact Or.inl (Barrier.endsCCW_trans_left hω (hgp 0) hn.1 (hgb 0) (hgn 0) hn.2.2 hr')
          · exact Or.inl (hr' ▸ hn.2.2)
      · refine ⟨A, hAs, hAc, hAcon, hwA, hξ, ?_⟩
        filter_upwards [hselected, hA15 hGp] with ω hs' h2
        refine ⟨fun z hz => hAsub (h2 0 hz), fun z hz => hAsub ?_⟩
        have hz' := mem_singleton_iff.mp ((hs'.1 n).2.1 ▸ hz)
        rw [hz']
        exact expectationOuter_mem_contactArc hq hpq.2

theorem expectation_exists_outer_barrier_system_ordered (P : Measure Config) [IsProbabilityMeasure P]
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
    {w : Plane} (hw : ‖w‖ = 1) (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w))
    {rm rp : Plane →L[ℝ] ℝ}
    (hrm : rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ)
    (hrp : rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp)
    {Gm Gp Gn Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm rm)
    (hGp : IsCanonicalFamily P Gp rp) (hGn : IsCanonicalFamily P Gn (-rm))
    (hGnr : IsCanonicalFamily P Gnr (-rp)) :
    ∃ Lm Lp : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n i, Measurable fun ω => Lm n ω i) ∧ (∀ n i, Measurable fun ω => Lp n ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, Lm n ω ∈ rays ω 0 ∧ Lp n ω ∈ rays ω 0 ∧
        w ∉ dir (Lm n ω) ∧ w ∉ dir (Lp n ω) ∧
        EndsCCW (Gm ω 0) (Gn ω 0) (Lm n ω) ∧ EndsCCW (Lp n ω) (Gnr ω 0) (Gp ω 0) ∧
        (EndsCCW (Gp ω 0) (Lp n ω) (Gn ω 0) ∨ Lp n ω = Gn ω 0)) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Lm n ω) atTop (𝓝 (Gm ω 0))) ∨
        ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) a rm ∧ a ∉ supportSet μ ((μ.1 w)⁻¹ • w) ∧
          IsCanonicalFamily P F a ∧ GapEmpty P a rm ∧ ∀ n ω, Lm n ω = F ω 0) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => Lp n ω) atTop (𝓝 (Gp ω 0))) ∨
        ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) rp b ∧ b ∉ supportSet μ ((μ.1 w)⁻¹ • w) ∧
          IsCanonicalFamily P F b ∧ GapEmpty P rp b ∧ ∀ n ω, Lp n ω = F ω 0) ∧
      (∀ n, ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
        IsConnected A ∧ w ∈ A ∧
        (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
        ∀ᵐ ω ∂P, dir (Lm n ω) ⊆ A ∧ dir (Gm ω 0) ⊆ A) ∧
      (∀ n, ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
        IsConnected A ∧ w ∈ A ∧
        (∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1) ∧
        ∀ᵐ ω ∂P, dir (Gp ω 0) ⊆ A ∧ dir (Lp n ω) ⊆ A) ∧
      (∀ᵐ ω ∂P, ∀ n, EndsCCW (Gnr ω 0) (Lm n ω) (Gm ω 0) ∨ Lm n ω = Gnr ω 0) := by
  obtain ⟨Lm, hm1, hm2, hm3, hm4, hm5⟩ := expectationOuter_left P hP μ hμ hA15 hA20 hA21 hA29 hA31 hA33 hB06
    hDc hDs hw hact hrm hrp hne horient hGm hGp hGn hGnr
  obtain ⟨Lp, hp1, hp2, hp3, hp4⟩ := expectationOuter_right P hP μ hμ hA15 hA20 hA21 hA29 hA31
    hA33 hB06 hDc hDs hw hact hrm hrp hne horient hGp hGn hGnr hGm
  refine ⟨Lm, Lp, hm1, hp1, ?_, hm3, hp3, hm4, hp4, hm5⟩
  filter_upwards [hm2, hp2] with ω h1 h2 n
  exact ⟨(h1 n).1, (h2 n).1, (h1 n).2.1, (h2 n).2.1, (h1 n).2.2, (h2 n).2.2.1, (h2 n).2.2.2⟩

end AhlbergHoffman.A2.PartC
