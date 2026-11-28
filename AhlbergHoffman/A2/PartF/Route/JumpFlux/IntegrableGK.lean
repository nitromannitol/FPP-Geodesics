/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableGKBound
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableGKMeasurable
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableGKPalm
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The truncated observable `g_K`

The pointwise bounds (`IntegrableGKBound`),
the Borel version `ψ = gKpalm` of the summand of `g_K` on `𝒳` (`IntegrableGKMeasurable`) and the Palm integral
formula for nonnegative Borel functions (`IntegrableGKPalm`) give: `g_K = (𝔼-sum of ψ)` almost
surely, hence `g_K` is measurable and integrable (`ψ ≤ K`, `𝐐₀` finite), and
`𝔼[g_K] = ∫ ψ d𝐐₀`, which is the displayed integral because `ψ` agrees `𝐐₀`-almost everywhere with the
integrand on its domain (`𝐐₀`-almost every point lies in `𝒳` and has a good first component).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

open JumpFluxAux in
/-- **The truncated observable `g_K`.** -/
theorem Route.F536 (hF222 : Stmt.F222) (hF258 : Stmt.F258) (hF500 : Stmt.F500) (hF503 : Stmt.F503)
    (hF504 : Stmt.F504) (hF506 : Stmt.F506) (hF508 : Stmt.F508) : Stmt.F536 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ J' hJ' gK hgK K hK
  obtain ⟨Ω₂, hΩ₂, hΩ₂ae, hG⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨E, hE, hE0, hEB⟩ := hF222 P hP hμ hQ hC hJ hO
  have h506 := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have hfin : IsFiniteMeasure Q₀ := h506.1
  have h500 := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  have hθ : ∀ y : Vertex, Measurable (latticeShift y) := fun y => (hP.ergodic.1 y).measurable
  have hB : ∀ y : Vertex, Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) =>
      O.Bp (p.2 : Slope) (p.1 : Config) 0 y - O.Bm (p.2 : Slope) (p.1 : Config) 0 y) := fun y =>
    (hEB 0 y).2.2.1.sub (hEB 0 y).2.2.2.1
  set ψ := gKpalm μ C J t₀ (H₀ : ℝ) O Ω₂ E J' K with hψ
  have hψm : Measurable ψ := measurable_gKpalm hJ' hG hθ hE K hB
  have hψle : ∀ z, ψ z ≤ ENNReal.ofReal (K : ℝ) := fun z => gKpalm_le Ω₂ E J' K z
  have hPM := palm_lintegral_eq (P := P) (Q₀ := Q₀)
    (fun ω => heavyBigeoSlopes μ J t₀ ω 0)
    (fun ω => (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω) hQ₀
    (fun F hF => hF504 P hP hμ hQ hC hJ hc H₀ hH₀ hF) ψ hψm
  set a : Config → ℝ≥0∞ := fun ω =>
    (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω with ha
  set Φ : Config → ℝ≥0∞ := fun ω =>
    ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0), ψ (ω, (ρ : Slope)) * a ω with hΦ
  have hH₀' : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
  have key : ∀ ω : Config, (∀ y : Vertex, latticeShift y ω ∈ Ω₂) → ω ∈ E →
      (∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
        IsSiteEnumeration μ C J t₀ (H₀ : ℝ) ω ρ (X ω ρ)) →
      (∀ y : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) y ↔
        latticeShift y ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0) →
      (∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 →
        (ell H : ℤ) ≤ y.1 - x.1 → coneHeight C J ω x ≤ (H : EReal) →
          coneHeight C J ω y ≤ (H : EReal) → 0 ≤ O.Bp ρ ω x y - O.Bm ρ ω x y) →
      (0 ≤ gK K ω ∧ ENNReal.ofReal (gK K ω) ≤ (K : ℝ≥0∞) *
        ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω) ∧ gK K ω = (Φ ω).toReal := by
    intro ω hΩ hωE h508ω hAcov hnnω
    have hmemJ : ∀ ρ ∈ J' ω, ρ ∈ slopeSet P ∩ J.int μ := fun ρ hρ =>
      mem_slopeSet_inter_int_of_mem hJ' hρ
    have hs : ∀ ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        0 ≤ gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ ∧
          gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ ≤ K := fun ρ =>
      gKsummand_mem_Icc hH₀' K (h508ω ρ) ρ.2.2
        (fun H hH x y h2 h3 h4 h5 => hnnω ρ (hmemJ ρ ρ.2.1) H hH x y h2 h3 h4 h5)
    have hgK' : gK K ω = ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
        gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ := hgK K ω
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hgK']
      exact tsum_nonneg fun ρ => (hs ρ).1
    · by_cases hAω : ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0
      · calc ENNReal.ofReal (gK K ω)
            = ENNReal.ofReal (∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
                gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ) := by rw [hgK']
          _ ≤ (K : ℝ≥0∞) * ((J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0).encard : ℝ≥0∞) :=
            ofReal_tsum_le_encard_mul _ _ K (fun ρ => (hs ρ).1) (fun ρ => (hs ρ).2)
          _ ≤ (K : ℝ≥0∞) * ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
                heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω := by
            gcongr
            exact (ENat.toENNReal_le.2 (Set.encard_le_encard Set.inter_subset_right)).trans
              (encard_heavy_le hAω)
      · have h0 : gK K ω = 0 := by
          rw [hgK']
          exact (tsum_congr fun ρ => by
            simp only [gKsummand, Set.indicator_of_notMem hAω, zero_mul]).trans tsum_zero
        rw [h0]
        simp
    · have hAG : ∀ ρ ∈ heavyBigeoSlopes μ J t₀ ω 0, ψ (ω, ρ) * a ω =
          (J' ω).indicator (fun ρ => ENNReal.ofReal
            (gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ)) ρ := by
        intro ρ hρ
        by_cases hAω : ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0
        · have hz : (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := ⟨hρ.1, hAω, hρ⟩
          have hgp := gKpalm_eq_of_good (O := O) (J' := J') K hΩ hωE hz hAcov
            (fun y => h500.1 ω y) (h508ω ρ hz)
          have ha1 : a ω = 1 := Set.indicator_of_mem hAω _
          rw [ha1, mul_one]
          show gKpalm μ C J t₀ (H₀ : ℝ) O Ω₂ E J' K (ω, ρ) = _
          rw [hgp]
          by_cases hρJ : ρ ∈ J' ω
          · rw [Set.indicator_of_mem hρJ, Set.indicator_of_mem hρJ]
            simp only [gKsummand, Set.indicator_of_mem hAω, one_mul]
          · rw [Set.indicator_of_notMem hρJ, Set.indicator_of_notMem hρJ]
        · have ha0 : a ω = 0 := Set.indicator_of_notMem hAω _
          rw [ha0, mul_zero]
          by_cases hρJ : ρ ∈ J' ω
          · rw [Set.indicator_of_mem hρJ]
            simp only [gKsummand, Set.indicator_of_notMem hAω, zero_mul, ENNReal.ofReal_zero]
          · rw [Set.indicator_of_notMem hρJ]
      have hΦeq : Φ ω = ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
          ENNReal.ofReal (gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ) := by
        have h1 : Φ ω = ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0), (J' ω).indicator (fun ρ =>
            ENNReal.ofReal (gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ)) ρ :=
          tsum_congr fun ρ => hAG ρ ρ.2
        rw [h1, tsum_subtype (heavyBigeoSlopes μ J t₀ ω 0) (J' ω |>.indicator (fun ρ =>
            ENNReal.ofReal (gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ))),
          tsum_subtype (J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0) (fun ρ =>
            ENNReal.ofReal (gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ)),
          Set.indicator_indicator, Set.inter_comm]
      rw [hgK', hΦeq, ENNReal.tsum_toReal_eq (fun ρ => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun ρ => (ENNReal.toReal_ofReal (hs ρ).1).symm
  have hPM' : ∫⁻ z, ψ z ∂Q₀ = ∫⁻ ω, Φ ω ∂P ∧ AEMeasurable Φ P := hPM
  have hgood : ∀ᵐ ω ∂P, (∀ y : Vertex, latticeShift y ω ∈ Ω₂) ∧ ω ∈ E ∧
      (∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
        IsSiteEnumeration μ C J t₀ (H₀ : ℝ) ω ρ (X ω ρ)) ∧
      (∀ y : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) y ↔
        latticeShift y ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0) ∧
      (∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 →
        (ell H : ℤ) ≤ y.1 - x.1 → coneHeight C J ω x ≤ (H : EReal) →
          coneHeight C J ω y ≤ (H : EReal) → 0 ≤ O.Bp ρ ω x y - O.Bm ρ ω x y) := by
    have h508 := hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX
    have hΩshift : ∀ᵐ ω ∂P, ∀ y : Vertex, latticeShift y ω ∈ Ω₂ :=
      ae_all_iff.2 fun y => (hP.ergodic.1 y).quasiMeasurePreserving.ae hΩ₂ae
    have h258 := hF258 P hP hμ hQ hC hJ hO
    filter_upwards [hΩshift, mem_ae_iff.2 hE0, h508, h500.2, h258] with ω hΩ hωE h508ω h500ω h258ω
    refine ⟨hΩ, hωE, h508ω, fun y => (h500ω (H₀ : ℝ) y).1, ?_⟩
    intro ρ hρ H hH x y h2 h3 h4 h5
    obtain ⟨z₁, z₂, -, -, hle, hnn⟩ := h258ω H hH x y h2 h3 h4 h5 ρ hρ
    exact hnn.trans hle
  have hkey : ∀ᵐ ω ∂P, (0 ≤ gK K ω ∧ ENNReal.ofReal (gK K ω) ≤ (K : ℝ≥0∞) *
        ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω) ∧ gK K ω = (Φ ω).toReal := by
    filter_upwards [hgood] with ω h
    exact key ω h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hψint : ∫⁻ z, ψ z ∂Q₀ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (K : ℝ) * Q₀ univ) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · calc ∫⁻ z, ψ z ∂Q₀ ≤ ∫⁻ _z, ENNReal.ofReal (K : ℝ) ∂Q₀ := lintegral_mono hψle
        _ = ENNReal.ofReal (K : ℝ) * Q₀ univ := lintegral_const _
  have hΦint : ∫⁻ ω, Φ ω ∂P ≠ ⊤ := hPM'.1 ▸ hψint
  have hΦfin : ∀ᵐ ω ∂P, Φ ω < ⊤ := ae_lt_top' hPM'.2 hΦint
  have hgKint : Integrable (gK K) P :=
    (integrable_toReal_of_lintegral_ne_top hPM'.2 hΦint).congr (hkey.mono fun ω h => h.2.symm)
  have hL : ∫ ω, gK K ω ∂P = (∫⁻ z, ψ z ∂Q₀).toReal := by
    rw [integral_congr_ae (hkey.mono fun ω h => h.2), integral_toReal hPM'.2 hΦfin, ← hPM'.1]
  set W : Set (Config × Slope) := {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1 ∧
    (X z.1 z.2 1).1 ≤ (K : ℤ)} with hW
  set W' : Set (Config × Slope) := ⋃ y : Vertex, (firstSiteSet μ C J t₀ (H₀ : ℝ) Ω₂ y ∩
    {z | z.1 ∈ E} ∩ {z | z.2 ∈ J' z.1}) ∩ {_z | y.1 ≤ (K : ℤ)} with hW'
  have hW'm : MeasurableSet W' :=
    MeasurableSet.iUnion fun y =>
      (((measurableSet_firstSiteSet hG hθ y).inter (measurable_fst hE)).inter hJ'.2.2).inter
        (MeasurableSet.const _)
  have hQ₀pal : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := mem_ae_iff.2 h506.2.1
  have hQ₀good := ae_of_ae_map (measurable_fst.aemeasurable (μ := Q₀))
    (h506.2.2.2.2.2.2.ae_le hgood)
  have hkeyQ : ∀ᵐ z ∂Q₀, (z ∈ W ↔ z ∈ W') ∧
      (z ∈ W' → min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) =
        (ψ z).toReal) ∧ (z ∉ W' → (ψ z).toReal = 0) := by
    filter_upwards [hQ₀pal, hQ₀good] with z hz hG
    obtain ⟨ω, ρ⟩ := z
    obtain ⟨hΩ, hωE, h508ω, hAcov, hnnω⟩ := hG
    have hen := h508ω ρ hz
    have hgp := gKpalm_eq_of_good (O := O) (J' := J') K hΩ hωE hz hAcov
      (fun y => h500.1 ω y) hen
    have hψz : ψ (ω, ρ) = (J' ω).indicator (fun ρ => ENNReal.ofReal
        (if (X ω ρ 1).1 ≤ (K : ℤ) then
          min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)) ρ := hgp
    have hWW' : (ω, ρ) ∈ W ↔ (ω, ρ) ∈ W' := by
      constructor
      · rintro ⟨-, hρJ, hxK⟩
        exact Set.mem_iUnion.2 ⟨X ω ρ 1,
          ⟨⟨(firstSiteSet_iff hΩ hz hAcov (fun y => h500.1 ω y) hen _).2 rfl, hωE⟩, hρJ⟩, hxK⟩
      · intro h
        obtain ⟨y, ⟨⟨hfs, -⟩, hρJ⟩, hyK⟩ := Set.mem_iUnion.1 h
        have := (firstSiteSet_iff hΩ hz hAcov (fun y => h500.1 ω y) hen y).1 hfs
        subst this
        exact ⟨hz, hρJ, hyK⟩
    refine ⟨hWW', fun hmem => ?_, fun hmem => ?_⟩
    · obtain ⟨-, hρJ, hxK⟩ := hWW'.2 hmem
      have hsum := (gKsummand_mem_Icc (O := O) (X := X) hH₀' K (fun _ => hen) hz.2.2
        (fun H hH x y h2 h3 h4 h5 =>
          hnnω ρ (mem_slopeSet_inter_int_of_mem hJ' hρJ) H hH x y h2 h3 h4 h5)).1
      have hsv : gKsummand μ C J t₀ (H₀ : ℝ) O X K ω ρ =
          min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) := by
        simp only [gKsummand, Set.indicator_of_mem hz.2.1, one_mul, ite_eq_left hxK]
      rw [hsv] at hsum
      rw [hψz, Set.indicator_of_mem hρJ, ite_eq_left hxK, ENNReal.toReal_ofReal hsum]
    · by_cases hρJ : ρ ∈ J' ω
      · have hxK : ¬ (X ω ρ 1).1 ≤ (K : ℤ) := fun h => hmem (hWW'.1 ⟨hz, hρJ, h⟩)
        rw [hψz, Set.indicator_of_mem hρJ, ite_eq_right hxK]
        simp
      · rw [hψz, Set.indicator_of_notMem hρJ]
        simp
  have hR : ∫ z in W, min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) ∂Q₀ =
      (∫⁻ z, ψ z ∂Q₀).toReal := by
    calc ∫ z in W, min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) ∂Q₀
        = ∫ z in W', min (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) (K : ℝ) ∂Q₀ :=
          setIntegral_congr_set (eventuallyEqSet_iff.2 (hkeyQ.mono fun z h => h.1))
      _ = ∫ z in W', (ψ z).toReal ∂Q₀ :=
          setIntegral_congr_ae hW'm (hkeyQ.mono fun z h hz => h.2.1 hz)
      _ = ∫ z, (ψ z).toReal ∂Q₀ :=
          setIntegral_eq_integral_of_ae_compl_eq_zero (hkeyQ.mono fun z h hz => h.2.2 hz)
      _ = (∫⁻ z, ψ z ∂Q₀).toReal :=
          integral_toReal hψm.aemeasurable
            (ae_of_all _ fun z => (hψle z).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hkey.mono fun ω h => h.1, hgKint, hL.trans hR.symm⟩

end AhlbergHoffman.A2.PartF
