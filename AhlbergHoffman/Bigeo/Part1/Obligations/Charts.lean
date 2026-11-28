/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part1.LocalOrderAux
public import AhlbergHoffman.Bigeo.Part1.ChartCoverChartAux
public import AhlbergHoffman.Bigeo.Part1.BigeoEventMeasAux
public import AhlbergHoffman.Bigeo.Part1.ChartOrderAux
public import AhlbergHoffman.Bigeo.Part1.ConfinedSublinAux2
public import AhlbergHoffman.Bigeo.Part1.DisjointTailsAux
public import AhlbergHoffman.Bigeo.Part1.OppFuncAux
public import AhlbergHoffman.Bigeo.Part1.OppFuncLabelAux
public import AhlbergHoffman.Bigeo.Part1.RayConeAux
public import AhlbergHoffman.Bigeo.Part1.SepCrossAux
public import AhlbergHoffman.Bigeo.Part1.TildeRAux
public import AhlbergHoffman.Bigeo.Part1.TrapAux
public import AhlbergHoffman.Bigeo.Part1.Planar.ChartOrder
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm

/-!
# Charts, `Ω₀`, ray order, cone confinement

Opposite functionals on a bigeodesic, the countable chart cover, its nested partitions, the orientation
of bigeodesics, the local horizontal ray order, the uniform all-ray cone confinement, the data and the event
`Ω₀`, the confinement events and the measurability of `B(z)`, and the separated ray crossing.

The event `Ω₀` is built from the data of `Core/Omega`; the events `R̃_z(H)` and `B(z)` are
`CanonicalData.tildeR` and `bigeoEvent S.Ω₀` (`Core/Cone`). The pathwise lemmas are usually stated on
`Ω₀`; here they are almost-sure statements for each fixed chart (deterministic data before `∀ᵐ`). Upper
and lower rays, cones and rows are those of the chart (`Core/Chart`, `Core/Cone`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- **The Busemann functions of the two arms of a bigeodesic**: for a bigeodesic `p` through `z = p₀`
with forward and backward rays `p^±`, `B_{p⁺}(z, w) + B_{p⁻}(z, w) ≤ 0` for every `w`. (Deterministic: only the
optimality of the segments `p[-j, i]` is used.) -/
theorem busemann_add_le_zero (ω : Config) (g : ℤ → ℤ × ℤ) (hg : IsBigeodesic ω g)
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (upperArm g) Bp)
    (hBm : IsBusemann ω (lowerArm g) Bm) (w : ℤ × ℤ) :
    Bp (g 0) w + Bm (g 0) w ≤ 0 := by
  have h1 := hBp (g 0) w
  have h2 := hBm (g 0) w
  refine le_of_tendsto_of_tendsto' (h1.add h2) tendsto_const_nhds fun n => ?_
  have a := passageTime_bigeodesic_add hg n n
  have t := R418.passageTime_tri ω (g (-(n : ℤ))) w (g n)
  have c1 := R418.passageTime_comm ω (g (-(n : ℤ))) w
  have c2 := R418.passageTime_comm ω (g 0) (g (-(n : ℤ)))
  simp only [upperArm_apply, lowerArm_apply]
  linarith

/-- **Opposite labels on a bigeodesic**: on a bigeodesic, `ρ_{p⁻} = -ρ_{p⁺}`, and
shifting the basepoint along `p` leaves the Busemann functions of both arms unchanged. -/
theorem label_neg_and_basepoint (ω : Config) (g : ℤ → ℤ × ℤ) (hg : IsBigeodesic ω g) :
    (∀ ρp ρm : Plane →L[ℝ] ℝ, BusemannLinearTo ω (upperArm g) ρp →
        BusemannLinearTo ω (lowerArm g) ρm → ρm = -ρp) ∧
      ∀ (m : ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (IsBusemann ω (upperArm fun n => g (n + m)) B ↔ IsBusemann ω (upperArm g) B) ∧
          (IsBusemann ω (lowerArm fun n => g (n + m)) B ↔ IsBusemann ω (lowerArm g) B) := by
  refine ⟨?_, fun m B => ⟨isBusemann_upper_shift ω g m B, isBusemann_lower_shift ω g m B⟩⟩
  rintro ρp ρm ⟨Bp, hBp, hAp⟩ ⟨Bm, hBm, hAm⟩
  refine eq_neg_of_asymp_sum_le (Bp 0) (Bm 0) ρp ρm (Bp 0 (g 0) + Bm 0 (g 0)) hAp hAm fun y => ?_
  have h1 := R418.isBusemann_add hBp 0 (g 0) y
  have h2 := R418.isBusemann_add hBm 0 (g 0) y
  have h3 := busemann_add_le_zero ω g hg Bp Bm hBp hBm y
  linarith

/-- **The chart coordinate is injective**: in any lattice frame, `r(ρ) = ρ(e₁)` is injective on the
open upper arc `𝒮⁺ = {ρ ∈ 𝒮 : ∃ d ∈ S_ρ, d₂ > 0}`. -/
theorem injOn_r_upperDual (μ : PlaneNorm) (F : R418.Frame) :
    InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ F.e₁) (upperDual μ F) := by
  rintro ρ₁ ⟨⟨p₁, -, -, hp₁⟩, d₁, hd₁, hpos₁⟩ ρ₂ ⟨⟨p₂, -, -, hp₂⟩, d₂, hd₂, hpos₂⟩ h
  have a := le_of_contact μ F ρ₁ ρ₂ hp₂ h d₁ hd₁.2 hpos₁
  have b := le_of_contact μ F ρ₂ ρ₁ hp₁ h.symm d₂ hd₂.2 hpos₂
  have h2 : ρ₁ F.e₂ = ρ₂ F.e₂ := le_antisymm b a
  ext x
  rw [frame_expand F x]
  simp only [map_add, map_smul, h, h2]

/-- **A countable chart cover**: under (A1), for a base label set `D₀`, countably many charts
cover `𝒮 \ D₀` by their relative interiors. -/
theorem exists_chart_cover (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀) :
    ∃ C : Set (Chart μ D₀), C.Countable ∧
      ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ → ρ ∉ D₀ → ∃ J ∈ C, ρ ∈ J.interior :=
  exists_chart_cover_of_smooth μ (AhlbergHoffman.R418.Deductions.smooth hP hμ) D₀ hD₀

/-- **P1-25** (lines 1163–1167): every chart admits nested finite label sets `{ρ_ℓ, ρ_r} ⊆ D_{J,1} ⊆ ⋯ ⊆ J`
whose union is dense in `J`. -/
theorem nonempty_chartPartition {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    Nonempty (ChartPartition J) := by
  classical
  obtain ⟨T, hTsub, hTc, hTd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace J.arc).exists_countable_dense_subset
  have hne : (insert J.ρl T).Nonempty := ⟨J.ρl, Set.mem_insert _ _⟩
  obtain ⟨t, ht⟩ := (hTc.insert J.ρl).exists_eq_range hne
  have htmem : ∀ n, t n ∈ J.arc := fun n => by
    have : t n ∈ insert J.ρl T := ht ▸ Set.mem_range_self n
    rcases this with h | h
    · exact h ▸ J.ρl_mem_arc
    · exact hTsub h
  refine ⟨{ D := fun j => {J.ρl, J.ρr} ∪ (Finset.range (j + 1)).image t
            ends := ?_, mono := ?_, sub := ?_, dense := ?_ }⟩
  · simp
  · intro i j hij
    exact Finset.union_subset_union le_rfl
      (Finset.image_subset_image (Finset.range_subset_range.mpr (by omega)))
  · intro j x hx
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image] at hx
    rcases hx with (rfl | rfl) | ⟨n, -, rfl⟩
    · exact J.ρl_mem_arc
    · exact J.ρr_mem_arc
    · exact htmem n
  · refine hTd.trans (closure_mono fun x hx => ?_)
    have : x ∈ Set.range t := ht ▸ Set.mem_insert_of_mem _ hx
    obtain ⟨n, rfl⟩ := this
    exact Set.mem_iUnion.2 ⟨n, by simp; exact Or.inr (Or.inr ⟨n, le_rfl, rfl⟩)⟩

/-- **Existence of the canonical data**: under (A1), for a base label set `D₀` there
are canonical data `S` (`CanonicalData`): the event `Ω_ray` of `IsRayEvent`, a countable dense set `Q`, a
countable chart family covering `𝒮 \ D₀` by relative interiors, nested partitions of every
chart, and an event `Ω_γ` with a canonical family `G_γ` as in `IsCanonicalTree` for every `γ ∈ Q_all`; the
event `Ω₀ = Ω_ray ∩ ⋂_{γ ∈ Q_all} Ω_γ` of these data is then a shift-invariant Borel event of probability one
(`IsCanonicalData.measurableSet_Ω₀`, `measure_Ω₀`, `preimage_envAct_Ω₀`). -/
theorem exists_canonicalData (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀) :
    ∃ S : CanonicalData μ D₀, IsCanonicalData P μ D₀ S := by
  classical
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  obtain ⟨C, hCc, hCcov⟩ := exists_chart_cover P hP μ hμ D₀ hD₀
  let pick : (Plane →L[ℝ] ℝ) → (Set Config × (Config → ℤ × ℤ → ℕ → ℤ × ℤ)) := fun γ =>
    if h : IsSupporting μ γ then
      ⟨(canonical_family P hP μ hμ γ h).choose, (canonical_family P hP μ hμ γ h).choose_spec.choose⟩
    else ⟨Set.univ, fun _ x _ => x⟩
  let S : CanonicalData μ D₀ :=
    { Ωray := Ωray, Q := D₀, C := C, DJ := fun J => Classical.choice (nonempty_chartPartition J)
      Ωγ := fun γ => (pick γ).1, G := fun γ => (pick γ).2 }
  have hsupp : ∀ γ ∈ S.Qall, IsSupporting μ γ := by
    intro γ hγ
    rcases hγ with (hγ | hγ) | hγ
    · exact hD₀.2.1 γ hγ
    · exact hD₀.2.1 γ hγ
    · obtain ⟨J, -, hγJ⟩ := Set.mem_iUnion₂.1 hγ
      rcases hγJ with hγJ | hγJ
      · exact J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hγJ)
      · exact isSupporting_neg_iff.1 (J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hγJ))
  refine ⟨S, hD₀, ⟨hD₀.1, hD₀.2.1, hD₀.2.2.2.1, hD₀.2.2.2.2⟩, ⟨hCc, hCcov⟩, hR, fun γ hγ => ?_⟩
  have h := hsupp γ hγ
  have e := (canonical_family P hP μ hμ γ h).choose_spec.choose_spec
  simp only [S, pick, dite_eq_left h]
  exact e

/-- **The labels of a bigeodesic** (from `busemann_all_rays` and `label_neg_and_basepoint`): almost surely
every bigeodesic has an upper label `ρ ∈ 𝒮` and lower label `-ρ`. -/
theorem ae_bigeodesic_labels (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω (upperArm g) ρ ∧
        BusemannLinearTo ω (lowerArm g) (-ρ) := by
  obtain ⟨Ωray, hmeas, hP1, -, hall⟩ := busemann_all_rays P hP μ hμ
  have hae : ∀ᵐ ω ∂P, ω ∈ Ωray := by
    rw [ae_iff]
    have := prob_compl_eq_zero_iff hmeas |>.2 hP1
    exact this
  filter_upwards [hae] with ω hωm g _ hg
  obtain ⟨-, hr, -⟩ := hall ω hωm
  obtain ⟨ρ, ⟨hρS, hρB⟩, -⟩ := (hr (g 0) _ (upperArm_mem_rays hg)).2.1
  obtain ⟨-, ⟨σ, ⟨-, hσB⟩, -⟩, -⟩ := hr (g 0) _ (lowerArm_mem_rays hg)
  have := (label_neg_and_basepoint ω g hg).1 ρ σ hρB hσB
  exact ⟨ρ, hρS, hρB, this ▸ hσB⟩

/-- **A stable order of first arrivals**: almost surely two upper
rays with disjoint tails have a stable left-to-right order at their first arrivals on the rows `{w₂ = N}` as
`N → +∞`; two lower rays with disjoint tails have one as `N → -∞`. -/
theorem stable_row_order (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P,
      (∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, IsUpperRay J ω p → IsUpperRay J ω q →
        DisjointTails p q →
          (∀ᶠ N in atTop, J.ArrivesLeft p q N) ∨ ∀ᶠ N in atTop, J.ArrivesLeft q p N) ∧
      ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, IsLowerRay J ω p → IsLowerRay J ω q →
        DisjointTails p q →
          (∀ᶠ N in atBot, J.ArrivesLeft p q N) ∨ ∀ᶠ N in atBot, J.ArrivesLeft q p N := by
  filter_upwards [ae_upperRay_cone P hP μ hμ J, ae_lowerRay_cone P hP μ hμ J] with ω hu hl
  have adj : ∀ {x : ℤ × ℤ} {p : ℕ → ℤ × ℤ}, p ∈ rays ω x → ∀ n, grid.Adj (p n) (p (n + 1)) :=
    fun hp => ((R418.Exist.isRay_iff ω _).1 hp.2).1
  refine ⟨?_, ?_⟩
  · intro x y p hp q hq ⟨_, _, ρ, hρ, hb⟩ ⟨_, _, ρ', hρ', hb'⟩ hd
    exact arrivesLeft_or_arrivesLeft_atTop J (adj hp) (adj hq) (hu x p hp ρ hρ hb).2
      (hu y q hq ρ' hρ' hb').2 hd
  · intro x y p hp q hq ⟨_, _, ρ, hρ, hb⟩ ⟨_, _, ρ', hρ', hb'⟩ hd
    exact arrivesLeft_or_arrivesLeft_atBot J (adj hp) (adj hq) (hl x p hp (-ρ) (by show - -ρ ∈ J.arc; rwa [neg_neg]) hb).2
      (hl y q hq (-ρ') (by show - -ρ' ∈ J.arc; rwa [neg_neg]) hb').2 hd

/-- **The order of first arrivals bounds the order of labels**: almost surely, if an upper ray `p`
arrives strictly left of an upper ray `q` with disjoint tails on all high rows, then `r(ρ_p) ≤ r(ρ_q)`; for
lower rays (labels in `-J`), arriving strictly left on all low rows gives `r(ρ_p) ≤ r(ρ_q)`. -/
theorem le_r_of_arrivesLeft (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P,
      (∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
        BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → DisjointTails p q →
          (∀ᶠ N in atTop, J.ArrivesLeft p q N) → J.r ρp ≤ J.r ρq) ∧
      ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ lp ∈ J.negArc, ∀ lq ∈ J.negArc,
        BusemannLinearTo ω p lp → BusemannLinearTo ω q lq → DisjointTails p q →
          (∀ᶠ N in atBot, J.ArrivesLeft p q N) → J.r lp ≤ J.r lq := by
  have hPc := hP
  obtain ⟨F, hF, hIID, -, -⟩ := hPc
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  filter_upwards [R418.ae_abs_passageTime_sub_le hIID hμ,
    ae_upperRay_cone P hP μ hμ J, ae_lowerRay_cone P hP μ hμ J,
    ((mem_ae_iff_prob_eq_one hR.1).2 hR.2.1 : ∀ᵐ ω ∂P, ω ∈ Ωray)] with ω hs hup hdown hΩ
  have hgeo : ∀ a b : ℤ × ℤ, ∃ π : grid.Walk a b, IsGeodesic ω π :=
    fun a b => ((hR.2.2.2 ω hΩ).1 a b).exists
  refine ⟨?_, ?_⟩
  · intro x y p hp q hq ρp hρp ρq hρq hbp hbq _ hord
    by_contra hn
    obtain ⟨Bp, Bq, u, v, θ, hBp, hBq, hu, hv, hθ, hsepv, hsepu, hrev⟩ :=
      localOrder_witness J (localOrder_gap J hρp) (localOrder_gap J hρq)
        hbp hbq hs (lt_of_not_ge hn)
    exact (not_lt_of_ge (busemann_le_of_crossing_up J hgeo hp hq hBp hBq
      (hup x p hp ρp hρp hbp).2 (hup y q hq ρq hρq hbq).2 hord
      hu hv hθ hsepv hsepu)) hrev
  · intro x y p hp q hq lp hlp lq hlq hbp hbq _ hord
    by_contra hn
    obtain ⟨Bp, Bq, u, v, θ, hBp, hBq, hu, hv, hθ, hsepv, hsepu, hrev⟩ :=
      localOrder_witness J (localOrder_gap_both J (Or.inr hlp))
        (localOrder_gap_both J (Or.inr hlq)) hbp hbq hs (lt_of_not_ge hn)
    exact (not_lt_of_ge (busemann_le_of_crossing_down J hgeo hp hq hBp hBq
      (hdown x p hp lp hlp hbp).2 (hdown y q hq lq hlq hbq).2 hord
      hu hv hθ hsepv hsepu)) hrev

/-- **Rays with labels in strict order**: almost surely upper rays with
`r(ρ_p) < r(ρ_q)` have disjoint tails and strictly ordered first arrivals on all high rows, and lower rays
with `r(ρ_p) < r(ρ_q)` (labels in `-J`) on all low rows. -/
theorem disjointTails_of_r_lt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P,
      (∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
        BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J.r ρp < J.r ρq →
          DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N) ∧
      ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ lp ∈ J.negArc, ∀ lq ∈ J.negArc,
        BusemannLinearTo ω p lp → BusemannLinearTo ω q lq → J.r lp < J.r lq →
          DisjointTails p q ∧ ∀ᶠ N in atBot, J.ArrivesLeft p q N := by
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  filter_upwards [ae_upperRay_cone P hP μ hμ J, ae_lowerRay_cone P hP μ hμ J,
    le_r_of_arrivesLeft P hP μ hμ D₀ J,
    ((mem_ae_iff_prob_eq_one hR.1).2 hR.2.1 : ∀ᵐ ω ∂P, ω ∈ Ωray)] with ω hup hlow hle hΩ
  obtain ⟨hu, hray⟩ := (hR.2.2.2 ω hΩ)
  have hd : ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ρq : Plane →L[ℝ] ℝ,
      IsSupporting μ ρp → IsSupporting μ ρq → BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
      ρp ≠ ρq → DisjointTails p q := by
    intro x y p hp q hq ρp ρq hsp hsq hlp hlq hne
    by_contra hnd
    exact hne (eq_of_coalesce_label (coalesce_of_not_disjointTails hu hp hq hnd) hlp hlq hsp hsq
      (hray.1 y q hq).2.1)
  refine ⟨?_, ?_⟩
  · intro x y p hp q hq ρp hρp ρq hρq hlp hlq hlt
    have hdis : DisjointTails p q :=
      hd x y p hp q hq ρp ρq (J.isSupporting_of_mem_arc hρp) (J.isSupporting_of_mem_arc hρq) hlp hlq
        (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    refine ⟨hdis, ?_⟩
    obtain ⟨hpa, -⟩ := hp.2
    obtain ⟨hqa, -⟩ := hq.2
    rcases arrivesLeft_or_arrivesLeft_atTop J hpa hqa (hup x p hp ρp hρp hlp).2
      (hup y q hq ρq hρq hlq).2 hdis with h | h
    · exact h
    · exact absurd (hlt.trans_le ((hle.1 y x q hq p hp ρq hρq ρp hρp hlq hlp
        (disjointTails_symm hdis) h))) (lt_irrefl _)
  · intro x y p hp q hq lp hlp lq hlq hbp hbq hlt
    have hdis : DisjointTails p q :=
      hd x y p hp q hq lp lq
        (isSupporting_neg_iff.1 (J.isSupporting_of_mem_arc hlp))
        (isSupporting_neg_iff.1 (J.isSupporting_of_mem_arc hlq)) hbp hbq
        (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    refine ⟨hdis, ?_⟩
    obtain ⟨hpa, -⟩ := hp.2
    obtain ⟨hqa, -⟩ := hq.2
    rcases arrivesLeft_or_arrivesLeft_atBot J hpa hqa (hlow x p hp lp hlp hbp).2
      (hlow y q hq lq hlq hbq).2 hdis with h | h
    · exact h
    · exact absurd (hlt.trans_le ((hle.2 y x q hq p hp lq hlq lp hlp hbq hbp
        (disjointTails_symm hdis) h))) (lt_irrefl _)

/-- **Confinement by the rays of the endpoint labels**: almost surely, whenever the rays from
`z` of labels `ρ_ℓ, ρ_r` lie in `Q⁺(z, H)` and those of labels `-ρ_ℓ, -ρ_r` lie in `Q⁻(z, H)` (`H ≥ 1`), every
upper ray from `z` lies in `Q⁺(z, H)` and every lower ray from `z` lies in `Q⁻(z, H)`. -/
theorem confined_of_endpoints (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H →
      (∀ g ∈ rays ω z, (BusemannLinearTo ω g J.ρl ∨ BusemannLinearTo ω g J.ρr) →
        ∀ n, toPlane (g n) ∈ upperCone J z H) →
      (∀ g ∈ rays ω z, (BusemannLinearTo ω g (-J.ρl) ∨ BusemannLinearTo ω g (-J.ρr)) →
        ∀ n, toPlane (g n) ∈ lowerCone J z H) →
      Confined J ω z H := by
  obtain ⟨Ωray, hR⟩ := busemann_all_rays P hP μ hμ
  filter_upwards [disjointTails_of_r_lt P hP μ hμ D₀ J,
    ((mem_ae_iff_prob_eq_one hR.1).2 hR.2.1 : ∀ᵐ ω ∂P, ω ∈ Ωray)] with ω h29 hΩ
  obtain ⟨hu, hray⟩ := hR.2.2.2 ω hΩ
  intro z H _ hup hlow
  have hr_neg : ∀ σ : Plane →L[ℝ] ℝ, J.r (-σ) = -J.r σ := fun σ => rfl
  refine ⟨?_, ?_⟩
  · rintro p hp ⟨-, -, ρ, hρ, hlin⟩ n₀
    by_contra hn₀
    by_cases e1 : J.r ρ = J.r J.ρl
    · have e : ρ = J.ρl := injOn_r_upperDual μ J.F hρ.1 J.ρl_upper e1
      exact hn₀ (hup p hp (Or.inl (by rw [← e]; exact hlin)) n₀)
    by_cases e2 : J.r ρ = J.r J.ρr
    · have e : ρ = J.ρr := injOn_r_upperDual μ J.F hρ.1 J.ρr_upper e2
      exact hn₀ (hup p hp (Or.inr (by rw [← e]; exact hlin)) n₀)
    have hl : J.r J.ρl < J.r ρ := lt_of_le_of_ne hρ.2.1 (Ne.symm e1)
    have hr : J.r ρ < J.r J.ρr := lt_of_le_of_ne hρ.2.2 e2
    obtain ⟨a, ha, hla⟩ := hray.2 z J.ρl (J.isSupporting_of_mem_arc J.ρl_mem_arc)
    obtain ⟨b, hb, hlb⟩ := hray.2 z J.ρr (J.isSupporting_of_mem_arc J.ρr_mem_arc)
    obtain ⟨-, hev1⟩ := h29.1 z z a ha p hp J.ρl J.ρl_mem_arc ρ hρ hla hlin hl
    obtain ⟨-, hev2⟩ := h29.1 z z p hp b hb ρ hρ J.ρr J.ρr_mem_arc hlin hlb hr
    obtain ⟨M, hM⟩ := exists_abs_le (fun k => J.x2 (p k)) n₀
    obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hev1.and hev2).and (Filter.eventually_gt_atTop M)).exists
    exact upper_trap J hu ha hb hp (fun n => hup a ha (Or.inl hla) n)
      (fun n => hup b hb (Or.inr hlb) n) hn₀
      (fun k hk => lt_of_le_of_lt (le_trans (le_abs_self _) (hM k hk)) hN3) hN1 hN2
  · rintro p hp ⟨-, -, ρ, hρ, hlin⟩ n₀
    by_contra hn₀
    by_cases e1 : J.r ρ = J.r J.ρl
    · have e : ρ = J.ρl := injOn_r_upperDual μ J.F hρ.1 J.ρl_upper e1
      exact hn₀ (hlow p hp (Or.inl (by rw [← e]; exact hlin)) n₀)
    by_cases e2 : J.r ρ = J.r J.ρr
    · have e : ρ = J.ρr := injOn_r_upperDual μ J.F hρ.1 J.ρr_upper e2
      exact hn₀ (hlow p hp (Or.inr (by rw [← e]; exact hlin)) n₀)
    have hl : J.r J.ρl < J.r ρ := lt_of_le_of_ne hρ.2.1 (Ne.symm e1)
    have hr : J.r ρ < J.r J.ρr := lt_of_le_of_ne hρ.2.2 e2
    have hnr : -J.ρr ∈ J.negArc := by
      show - -J.ρr ∈ J.arc
      rw [neg_neg]; exact J.ρr_mem_arc
    have hnl : -J.ρl ∈ J.negArc := by
      show - -J.ρl ∈ J.arc
      rw [neg_neg]; exact J.ρl_mem_arc
    have hnρ : -ρ ∈ J.negArc := by
      show - -ρ ∈ J.arc
      rw [neg_neg]; exact hρ
    obtain ⟨a, ha, hla⟩ := hray.2 z (-J.ρr)
      (isSupporting_neg (J.isSupporting_of_mem_arc J.ρr_mem_arc))
    obtain ⟨b, hb, hlb⟩ := hray.2 z (-J.ρl)
      (isSupporting_neg (J.isSupporting_of_mem_arc J.ρl_mem_arc))
    obtain ⟨-, hev1⟩ := h29.2 z z a ha p hp (-J.ρr) hnr (-ρ) hnρ hla hlin
      (by rw [hr_neg, hr_neg]; linarith)
    obtain ⟨-, hev2⟩ := h29.2 z z p hp b hb (-ρ) hnρ (-J.ρl) hnl hlin hlb
      (by rw [hr_neg, hr_neg]; linarith)
    obtain ⟨M, hM⟩ := exists_abs_le (fun k => J.x2 (p k)) n₀
    obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((hev1.and hev2).and (Filter.eventually_lt_atBot (-M))).exists
    exact lower_trap J hu ha hb hp (fun n => hlow a ha (Or.inr hla) n)
      (fun n => hlow b hb (Or.inl hlb) n) hn₀
      (fun k hk => by have := hM k hk; have := neg_abs_le (J.x2 (p k)); omega)
      hN1 hN2

/-- **Sublinear cone offsets**: almost surely every
vertex is confined with some finite integer offset, and for every `L` and `ε > 0`, for all large `n` every
vertex `z` with `|z| ≤ L n` is confined with offset `ε n` (the offsets `H_J(z)` are `o(n)` on `|z| ≤ L n`). -/
theorem ae_confined_sublinear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, (∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H) ∧
      ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
        Confined J ω z (ε * n) := by
  obtain ⟨F, hF, hIID, -, -⟩ := id hP
  have hfam : ∀ lam : Plane →L[ℝ] ℝ, IsSupporting μ lam → ∀ᵐ ω ∂P, ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ z, G z ∈ rays ω z ∧ BusemannLinearTo ω (G z) lam) ∧
        (∀ z g, g ∈ rays ω z → BusemannLinearTo ω g lam → g = G z) ∧
        ∀ x y, R418.Coalesce (G x) (G y) := fun lam hl => ae_family P hP μ hμ lam hl
  have hsl := J.isSupporting_of_mem_arc J.ρl_mem_arc
  have hsr := J.isSupporting_of_mem_arc J.ρr_mem_arc
  filter_upwards [R418.ae_abs_passageTime_sub_le hIID hμ, hfam _ hsl, hfam _ hsr,
    hfam _ (isSupporting_neg hsl), hfam _ (isSupporting_neg hsr),
    confined_of_endpoints P hP μ hμ D₀ J] with ω hT h1 h2 h3 h4 h30
  refine sublinear_det J ω hT ?_ h30
  intro lam hlam
  rcases hlam with rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4]

/-- **The event `R̃_z(H)` and the confinement of rays**: almost surely, for every vertex `z` and every `H ≥ 1`, the
event `R̃_z(H)` of the data `S` (the canonical rays `G_{±ρ_ℓ}(z)`, `G_{±ρ_r}(z)` lie in the cones;
`CanonicalData.tildeR`, Borel by `IsCanonicalData.measurableSet_tildeR`) holds if and only if every upper ray from
`z` lies in `Q⁺(z, H)` and every lower ray from `z` lies in `Q⁻(z, H)` (`Confined`). (The equivalence is stated
almost surely rather than on `Ω₀`.) -/
theorem ae_mem_tildeR_iff_confined (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H) := by
  have hl : J.ρl ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ J.ρl_mem
  have hr : J.ρr ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ J.ρr_mem
  have hnl : -J.ρl ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ (hS.chartBase.2.2.1 _ J.ρl_mem)
  have hnr : -J.ρr ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ (hS.chartBase.2.2.1 _ J.ρr_mem)
  have hae : ∀ γ ∈ S.Qall, ∀ᵐ ω ∂P, ω ∈ S.Ωγ γ := fun γ hγ =>
    (mem_ae_iff_prob_eq_one (hS.canonicalTree hγ).1).2 (hS.canonicalTree hγ).2.1
  filter_upwards [confined_of_endpoints P hP μ hμ D₀ J, ae_pos_and_existsUnique_geodesic P hP,
    hae _ hl, hae _ hr, hae _ hnl, hae _ hnr] with ω hC hpos h1 h2 h3 h4
  have T : ∀ γ ∈ S.Qall, ω ∈ S.Ωγ γ → ∀ x : ℤ × ℤ, S.G γ ω x ∈ rays ω x ∧
      BusemannLinearTo ω (S.G γ ω x) γ ∧ (∀ g ∈ rays ω x, BusemannLinearTo ω g γ → g = S.G γ ω x) :=
    fun γ hγ hω x => by
      have := ((hS.canonicalTree hγ).2.2.2.2.2 ω hω).1 x
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  have inj : ∀ γ ∈ S.Qall, ω ∈ S.Ωγ γ → ∀ x, Function.Injective (S.G γ ω x) := fun γ hγ hω x =>
    injective_of_isRay_of_pos hpos.1 (T γ hγ hω x).1.2
  intro z H hH
  constructor
  · rintro ⟨a, b, c, d⟩
    refine hC z H hH ?_ ?_
    · intro g hg hb
      rcases hb with hb | hb
      · rw [(T _ hl h1 z).2.2 g hg hb]; exact a
      · rw [(T _ hr h2 z).2.2 g hg hb]; exact b
    · intro g hg hb
      rcases hb with hb | hb
      · rw [(T _ hnl h3 z).2.2 g hg hb]; exact c
      · rw [(T _ hnr h4 z).2.2 g hg hb]; exact d
  · intro hc
    exact ⟨hc.1 _ (T _ hl h1 z).1 ⟨inj _ hl h1 z, (T _ hl h1 z).1.2, _, J.ρl_mem_arc, (T _ hl h1 z).2.1⟩,
      hc.1 _ (T _ hr h2 z).1 ⟨inj _ hr h2 z, (T _ hr h2 z).1.2, _, J.ρr_mem_arc, (T _ hr h2 z).2.1⟩,
      hc.2 _ (T _ hnl h3 z).1 ⟨inj _ hnl h3 z, (T _ hnl h3 z).1.2, _, J.ρl_mem_arc, (T _ hnl h3 z).2.1⟩,
      hc.2 _ (T _ hnr h4 z).1 ⟨inj _ hnr h4 z, (T _ hnr h4 z).1.2, _, J.ρr_mem_arc, (T _ hnr h4 z).2.1⟩⟩

/-- **Measurability of `B(z)`**: for the data `S` and a chart `J` of its family, the event `B(z)` (`ω ∈ Ω₀`
and a confined bigeodesic through `z` with upper label in `J \ D_J`) is measurable for the completion of
`P`. (The pathwise lemmas are proved almost surely, which gives this form; its uses, in the selector and the
events `E_{k,R}`, need no more.) -/
theorem nullMeasurableSet_bigeoEvent (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA1 P)
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (_hJ : J ∈ S.C) (H₀ : ℕ) (z : ℤ × ℤ) :
    NullMeasurableSet (bigeoEvent S.Ω₀ J (S.DJ J) H₀ z) P :=
  nullMeasurableSet_bigeoEvent_aux P hS.measurableSet_Ω₀ J (S.DJ J) H₀ z

/-- **Separated rays cross**: almost surely, if `x₁ < y₁`, an upper ray
`p` from `x` lies in `Q⁺(x, H_x)`, an upper ray `q` from `y` lies in `Q⁺(y, H_y)`, `r(ρ_p) > r(ρ_q)` and
`s_J (y₁ - x₁) > H_x + H_y + |x₂ - y₂|`, then `p` and `q` meet; likewise for lower rays in the lower cones
(labels in `-J`). -/
theorem separated_crossing (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P,
      (∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y →
        ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
          BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J.r ρq < J.r ρp →
          (∀ n, toPlane (p n) ∈ upperCone J x Hx) → (∀ n, toPlane (q n) ∈ upperCone J y Hy) →
          Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
          ∃ i j : ℕ, p i = q j) ∧
      ∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y →
        ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ lp ∈ J.negArc, ∀ lq ∈ J.negArc,
          BusemannLinearTo ω p lp → BusemannLinearTo ω q lq → J.r lq < J.r lp →
          (∀ n, toPlane (p n) ∈ lowerCone J x Hx) → (∀ n, toPlane (q n) ∈ lowerCone J y Hy) →
          Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
          ∃ i j : ℕ, p i = q j := by
  filter_upwards [ae_upperRay_cone P hP μ hμ J, ae_lowerRay_cone P hP μ hμ J,
    disjointTails_of_r_lt P hP μ hμ D₀ J] with ω hU hL hD
  refine ⟨?_, ?_⟩
  · intro x y Hx Hy _ p hp q hq ρp hρp ρq hρq hlp hlq hr hpc hqc sep
    by_contra hcon
    have hne : ∀ i j, p i ≠ q j := fun i j h => hcon ⟨i, j, h⟩
    obtain ⟨hpa, -⟩ := hp.2
    obtain ⟨hqa, -⟩ := hq.2
    have h1 := arrivesLeft_of_sep_upper J hpa hqa (hU x p hp ρp hρp hlp).2
      (hU y q hq ρq hρq hlq).2 hp.1 hq.1 hpc hqc sep hne
    have h2 := (hD.1 y x q hq p hp ρq hρq ρp hρp hlq hlp hr).2
    obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
    exact not_arrivesLeft_and J ⟨hN1, hN2⟩
  · intro x y Hx Hy _ p hp q hq lp hlp0 lq hlq0 hlp hlq hr hpc hqc sep
    by_contra hcon
    have hne : ∀ i j, p i ≠ q j := fun i j h => hcon ⟨i, j, h⟩
    obtain ⟨hpa, -⟩ := hp.2
    obtain ⟨hqa, -⟩ := hq.2
    have h1 := arrivesLeft_of_sep_lower J hpa hqa (hL x p hp lp hlp0 hlp).2
      (hL y q hq lq hlq0 hlq).2 hp.1 hq.1 hpc hqc sep hne
    have h2 := (hD.2 y x q hq p hp lq hlq0 lp hlp0 hlq hlp hr).2
    obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
    exact not_arrivesLeft_and J ⟨hN1, hN2⟩

end AhlbergHoffman.Bigeo.Part1
