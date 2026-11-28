/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.DriftLinear
public import AhlbergHoffman.A2.PartE.Route.DriftSmall
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
public import AhlbergHoffman.A2.PartE.Route.StepAsymptotics
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable
public import AhlbergHoffman.A2.PartE.Route.ReturnIndexAe
public import AhlbergHoffman.A2.PartE.Route.RecordWrappers

/-!
# The asymptotic defect and the vanishing of `D_Ũ` by Birkhoff

Facts for the last step of the gap-emptiness theorem.

* `tendsto_defect_div_returnIndex_route`: `ñ_q⁻¹ [T_ω(w_0, w_{ñ_q}) - B_a^ω(w_0, w_{ñ_q})] → 0`. The vertices
  `w_{ñ_q}` satisfy `ñ_q ≥ q` and `S^{ñ_q} χ ∈ Ũ ⊆ U`, so `w_{ñ_q}/ñ_q → c u_J` (the core of the asymptotics of `w_{n_m}`,
  `stepAsym_wPos_core`); the shape theorem at the base point `w_0` (the countably many base points are handled by the
  shift `θ_{w_0}`, which preserves `P`, and `π_Ω # P_σ ≪ P`) gives `T(w_0, w_{ñ_q})/ñ_q → c μ(u_J)`, the linear bound
  for `b_0 = B_a` gives `B_a(w_0, w_{ñ_q})/ñ_q → c a(u_J)`, and `a(u_J) = μ(u_J)`.
* `recordDefect_ae_eq_zero_route_of_h183_h186_h188`: Birkhoff's theorem for `(S_Ũ, P_σ(· | Ũ))` applied to `r_Ũ`
  (`ñ_q = ∑_{i<q} r_Ũ(S_Ũ^i χ)`) and to `D_Ũ`, the telescoping identity and the asymptotic defect give
  `E[D_Ũ | 𝓘] = 0`, and `D_Ũ ≥ 0` integrable forces `D_Ũ = 0`. The pointwise bounds, the integrability
  and the telescoping identity are explicit hypotheses `h183`, `h186`, `h188`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- Vertices whose Euclidean norm tends to infinity leave every finite set. -/
theorem recBirk_tendsto_cofinite {W : ℕ → Vertex}
    (h : Tendsto (fun m : ℕ => ‖toPlane (W m)‖) atTop atTop) : Tendsto W atTop cofinite := by
  refine Filter.tendsto_def.2 fun s hs => ?_
  have hfin : (sᶜ).Finite := hs
  obtain ⟨C, hC⟩ := (hfin.image fun v : Vertex => ‖toPlane v‖).bddAbove
  filter_upwards [h.eventually_gt_atTop C] with m hm
  by_contra hmem
  have : ‖toPlane (W m)‖ ≤ C := hC ⟨W m, hmem, rfl⟩
  linarith

/-- The shape theorem at the base point `x₀`: almost surely `T(x₀, z) = μ(z - x₀) + o(|z|)` as `z → ∞`, for every
`x₀` (the shifts `θ_{x₀}` preserve `P`, and there are countably many base points). -/
theorem recBirk_ae_shape_base (P : Measure Config) (hP : AssumptionA2 P) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x₀ : Vertex, Tendsto (fun z : Vertex =>
      |(passageTime ω x₀ z : ℝ) - μ.1 (toPlane (z - x₀))| / ‖toPlane (z - x₀)‖) cofinite (𝓝 0) := by
  refine ae_all_iff.2 fun x₀ => ?_
  filter_upwards [(hP.ergodic.1 x₀).quasiMeasurePreserving.ae hμ] with ω h
  have h1 := h.comp (sub_left_injective (b := x₀)).tendsto_cofinite
  refine h1.congr fun z => ?_
  simp [AhlbergHoffman.A2.passageTime_latticeShift]

/-- If `N m → ±∞`, `N⁻¹ W m → c u ≠ 0` and `T` has the shape expansion at `x₀`, then `N⁻¹ T(W m) → c μ(u)`
(`c ≥ 0`, `N m > 0` eventually). -/
theorem recBirk_tendsto_passage {μ : PlaneNorm} {T : Vertex → ℝ} {x₀ : Vertex} {c : ℝ} {u : Plane}
    (hshape : Tendsto (fun z : Vertex => |T z - μ.1 (toPlane (z - x₀))| / ‖toPlane (z - x₀)‖) cofinite
      (𝓝 0))
    (hc : 0 ≤ c) (hv : c • u ≠ 0) {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) (hNpos : ∀ᶠ m : ℕ in atTop, 0 < N m)
    {W : ℕ → Vertex}
    (hW : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m)) atTop (𝓝 (c • u))) :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * T (W m)) atTop (𝓝 (c * μ.1 u)) := by
  have hinv : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹) (fun m => ?_)
      (tendsto_inv_atTop_zero.comp hN)
    rw [norm_inv, Real.norm_eq_abs]
  have hZ : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m - x₀)) atTop (𝓝 (c • u)) := by
    have h2 := hinv.smul_const (toPlane x₀)
    have h3 := hW.sub h2
    simpa [stepAsym_toPlane_sub, smul_sub] using h3
  have hnormZ : Tendsto (fun m : ℕ => ‖toPlane (W m - x₀)‖) atTop atTop :=
    stepAsym_norm_tendsto hN hv hZ
  have hcof : Tendsto W atTop cofinite :=
    recBirk_tendsto_cofinite (stepAsym_norm_tendsto hN hv hW)
  have h1 := hshape.comp hcof
  have herr : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * (T (W m) - μ.1 (toPlane (W m - x₀))))
      atTop (𝓝 0) := by
    have h2 := h1.mul hZ.norm
    rw [zero_mul] at h2
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h2.congr' ?_)
    filter_upwards [hnormZ.eventually_gt_atTop 0, hNpos] with m hm hNm
    have hN0 : ((N m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hNm.ne'
    have hNp : (0 : ℝ) < ((N m : ℤ) : ℝ) := by exact_mod_cast hNm
    simp only [Function.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hNp]
    field_simp
  have hmain : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * μ.1 (toPlane (W m - x₀))) atTop
      (𝓝 (c * μ.1 u)) := by
    have h2 := ((AhlbergHoffman.Convex.continuous_seminorm μ.1).tendsto _).comp hZ
    have h3 : μ.1 (c • u) = c * μ.1 u := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hc]
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [hNpos] with m hNm
    have hNp : (0 : ℝ) < ((N m : ℤ) : ℝ) := by exact_mod_cast hNm
    simp only [Function.comp_apply]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hNp]
  have := herr.add hmain
  rw [zero_add] at this
  refine this.congr fun m => ?_
  ring

/-- `ñ_q⁻¹ [T_ω(w_0, w_{ñ_q}) - B_a^ω(w_0, w_{ñ_q})] → 0` as `q → ∞`, for `P_σ`-almost every `χ ∈ Ũ` (`B_a = b_0`). The
return times of `Ũ` (`returnIndex_recordSet_route`) give `ñ_q ≥ q` and `S^{ñ_q} χ ∈ Ũ ⊆ U`, so `w_{ñ_q}/ñ_q → c u_J`
(`stepAsym_wPos_core`); the shape theorem at the base point `w_0` and the linear bound for `b_0` give
`ñ_q⁻¹ T_ω(w_0, w_{ñ_q}) → c μ(u_J)` and `ñ_q⁻¹ B_a(w_0, w_{ñ_q}) → c a(u_J)`, and `a(u_J) = μ(u_J)`. -/
theorem tendsto_defect_div_returnIndex_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      Tendsto (fun q : ℕ => ((returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ) : ℤ) : ℝ)⁻¹ *
          ((passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))) : ℝ) -
            D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))))) atTop (𝓝 0) := by

  obtain ⟨-, -, -, -, -, hac⟩ := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  obtain ⟨ha, -, hμpos⟩ := gapDirection_apply_eq_route P hP hab hμ hu
  have hshape := ae_of_ae_map (crossMeas_measurable_ω D).aemeasurable
    (hac.ae_le (recBirk_ae_shape_base P hP hμ))
  have hlin := ae_of_ae_map (crossMeas_measurable_ω D).aemeasurable
    (hac.ae_le (ae_busemann_zero_linear_route P hGa hD))
  have h172r := returnIndex_recordSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  filter_upwards [h172r, hshape, hlin] with ξ h hs hl hU
  have hret := (h hU).2.2.1
  obtain ⟨c, hc, hp, -⟩ := stepAsym_wPos_core
    (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) hU.1
    (fun m => ((h hU).1 m).1) hret
  have hN := stepAsym_abs_tendsto_pos fun m => (hret m).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hμpos
  have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu0
  have hseg : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (a (toPlane (y - x))) - ε * n ≤ D.b ξ.ω 0 x y ∧
            D.b ξ.ω 0 x y ≤ max (a (toPlane (y - x))) (a (toPlane (y - x))) + ε * n :=
    fun R ε hε => (hl R ε hε).mono fun n hn x y hx hy => by
      rw [min_self, max_self]
      obtain ⟨h1, h2⟩ := abs_le.1 (hn x y hx hy)
      exact ⟨by linarith, by linarith⟩
  have hB := stepAsym_tendsto_busemann (B := D.b ξ.ω 0) (a := a) (b := a) ha ha hN (wPos D G σ ξ 0) hp hseg
  have hNpos : ∀ᶠ m : ℕ in atTop,
      0 < returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have := (hret m).1
    omega
  have hT := recBirk_tendsto_passage (μ := μ) (T := fun z => (passageTime ξ.ω (wPos D G σ ξ 0) z : ℝ))
    (x₀ := wPos D G σ ξ 0) (hs _) hc.le hcu hN hNpos hp
  have := hT.sub hB
  rw [sub_self] at this
  refine this.congr fun m => ?_
  simp only [mul_sub]

/-- `E[D_Ũ | 𝓘_{S_Ũ}] = 0` and `D_Ũ = 0`
`P_σ(· | Ũ)`-almost surely, with the pointwise bounds of the defect (`h183`), its integrability
(`h186`) and the telescoping identity (`h188`) as hypotheses. Birkhoff's theorem for `(S_Ũ, P_σ(· | Ũ))` applied to `r_Ũ` and to `D_Ũ` gives
`q⁻¹ ñ_q → E[r_Ũ | 𝓘] < ∞` and `q⁻¹ ∑_{i<q} D_Ũ(S_Ũ^i χ) → E[D_Ũ | 𝓘]`; by the telescoping identity and the asymptotic defect the latter equals
`(q⁻¹ ñ_q) · ñ_q⁻¹ [T - B_a] → 0`; then `E[D_Ũ] = E[E[D_Ũ | 𝓘]] = 0` with `D_Ũ ≥ 0`. -/
theorem recordDefect_ae_eq_zero_route_of_h183_h186_h188 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀))
    (h183 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      0 ≤ recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) -
        D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ≤ 2 * (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ∧
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ≤
        (passageTime ξ.ω 0 (y0 D G σ ξ) : ℝ) +
          (∑ j ∈ Finset.range (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ),
            (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ)) +
          (passageTime ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ).ω 0
            (y0 D G σ ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ)) : ℝ))
    (h186 : Integrable (recordDefect D G Gm Ga Gb Ω u σ R₀) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]))
    (h188 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q))) :
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0 := by

  obtain ⟨hprob, -, -, -, -, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  have hmeas : MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀) :=
    (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2
  obtain ⟨hmp, -, -, hrint⟩ :=
    inducedMap_recordSet_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  have h189 := tendsto_defect_div_returnIndex_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
  have h172r := returnIndex_recordSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  set ν := (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀] with hν
  have hνac : ν ≪ sigmaMeasure D G P Gm Ga Gb Ω u σ := cond_absolutelyContinuous
  have hmem : ∀ᵐ ξ ∂ν, ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ := ae_cond_mem hmeas
  have e172 := hνac.ae_le h172r
  have e189 := hνac.ae_le h189
  have e188 := hνac.ae_le h188
  have e183 := hνac.ae_le h183
  have hBf := ae_tendsto_birkhoffAverage_condExp hmp h186
  have hBr := ae_tendsto_birkhoffAverage_condExp hmp hrint
  have hzero : ∀ᵐ ξ ∂ν, ν[recordDefect D G Gm Ga Gb Ω u σ R₀ |
      MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] ξ = 0 := by
    filter_upwards [hBf, hBr, e172, e189, e188, hmem] with ξ hf hr h1 h2 h3 hξ
    set n : ℕ → ℤ := fun q => returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ)
      with hn
    have hnq : ∀ q : ℕ, (q : ℤ) ≤ n q := fun q => (h1 hξ).2.2.1 q |>.1
    have hsum : ∀ q : ℕ, ∑ i ∈ Finset.range q,
        ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ) : ℕ) : ℝ) = (n q : ℝ) := by
      intro q
      have : n q = ∑ i ∈ Finset.range q, (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ) : ℤ) := rfl
      rw [this]
      push_cast
      rfl
    have hr' : Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * (n q : ℝ)) atTop
        (𝓝 (ν[fun ξ : CrossState D => ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℝ) |
          MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] ξ)) := by
      refine hr.congr fun q => ?_
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hsum q]
    have hprod := hr'.mul (h2 hξ)
    rw [mul_zero] at hprod
    refine tendsto_nhds_unique hf (hprod.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hn0 : (n q : ℝ) ≠ 0 := by
      have : (1 : ℤ) ≤ n q := le_trans (by exact_mod_cast hq) (hnq q)
      have : (0 : ℝ) < (n q : ℝ) := by exact_mod_cast this
      exact this.ne'
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hn0' : ((returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ) : ℤ) : ℝ) ≠ 0 :=
      hn0
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, (h3 hξ q).2, hn]
    field_simp
  refine ⟨hzero, ?_⟩
  have hI := MeasurableSpace.invariants_le
    (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))
  have hint := integral_condExp (μ := ν) (f := recordDefect D G Gm Ga Gb Ω u σ R₀) hI
  have h0 : ∫ ξ, recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ∂ν = 0 := by
    rw [← hint]
    exact integral_eq_zero_of_ae hzero
  have hnn : 0 ≤ᵐ[ν] recordDefect D G Gm Ga Gb Ω u σ R₀ := by
    filter_upwards [e183, hmem] with ξ h hξ
    exact (h hξ).1
  exact (integral_eq_zero_iff_of_nonneg_ae hnn h186).1 h0

end AhlbergHoffman.A2.PartE
