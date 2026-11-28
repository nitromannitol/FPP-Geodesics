/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.EndsChart

/-!
# The reflected one-sided data

* `Route.F602`: the reflected chart `J' = (Hs ρ_r, Hs ρ_ℓ)`, canonical data `C'` and one-sided data `O'` are given by
  the displayed equations. `J'` is a chart (with the rational bin `(ρ_ℓ, ρ_r)_J`, `r(ρ_ℓ) < r(ρ_r)`),
  `C'` is canonical, and the specification of `O'` at `ω` is the specification of `O` at `Hc ω` with `+`
  and `-` exchanged: `Hs` carries `D`, `Q`, `int(J')`, `D_acc^±` of `J'` to `D`, `Q`, `int(J)`, `D_acc^∓` of `J`
  and the approach filters of `J'` to those of `J` (the order coordinate changes sign), and the reflection of rays is
  continuous. The almost sure event is transported by the measure preserving map `Hc`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoringAux

open TwoSidedAux

theorem Hv_Hv {Hv : Vertex → Vertex} (hHv : ∀ x, Hv x = (-x.1, x.2)) (x : Vertex) : Hv (Hv x) = x := by
  rw [hHv, hHv]
  simp

theorem Hr_Hr {Hv : Vertex → Vertex} (hHv : ∀ x, Hv x = (-x.1, x.2)) {Hr : Ray → Ray}
    (hHr : ∀ g n, Hr g n = Hv (g n)) (g : Ray) : Hr (Hr g) = g := by
  funext n
  rw [hHr, hHr, Hv_Hv hHv]

theorem Hr_injective {Hv : Vertex → Vertex} (hHv : ∀ x, Hv x = (-x.1, x.2)) {Hr : Ray → Ray}
    (hHr : ∀ g n, Hr g n = Hv (g n)) : Function.Injective Hr :=
  Function.LeftInverse.injective (Hr_Hr hHv hHr)

theorem continuous_Hr {Hv : Vertex → Vertex} {Hr : Ray → Ray} (hHr : ∀ g n, Hr g n = Hv (g n)) :
    Continuous Hr := by
  have h : Hr = fun g n => Hv (g n) := funext fun g => funext fun n => hHr g n
  rw [h]
  exact continuous_pi fun n => (continuous_of_discreteTopology (f := Hv)).comp (continuous_apply n)

theorem Hc_Hc {Hc : Config → Config}
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω))) (ω : Config) :
    Hc (Hc ω) = ω := by
  rw [hHc, hHc, reflectConfig_rotateConfig_rotateConfig, reflectConfig_rotateConfig_rotateConfig,
    configMap_gridHRefl_gridHRefl]

theorem measurePreserving_Hc {P : Measure Config} (hP : AssumptionA2 P) {Hc : Config → Config}
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω))) :
    MeasurePreserving Hc P P := by
  have h : Hc = PartA.configMap gridHRefl :=
    funext fun ω => (hHc ω).trans (reflectConfig_rotateConfig_rotateConfig ω)
  rw [h]
  exact measurePreserving_configMap_gridHRefl hP

section Slopes

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {Q : Set Slope}
  {Hs : Slope → Slope} {J J' : Chart}

/-- `Hs` preserves the slope set and its complement. -/
theorem Hs_mem_slopeSet_iff (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hP : AssumptionA2 P) (ρ : Slope) :
    Hs ρ ∈ slopeSet P ↔ ρ ∈ slopeSet P :=
  ⟨fun h => by simpa only [Hs_Hs hHs] using Hs_mem_slopeSet hHs P hP h,
    fun h => Hs_mem_slopeSet hHs P hP h⟩

/-- The slopes accumulated from the right in `J'` are those whose reflection is accumulated from the left in `J`. -/
theorem mem_accRight_Hs_iff (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hP : AssumptionA2 P) (hQ : IsSlopeNet (slopeSet P) Q)
    (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) (ρ : Slope) :
    ρ ∈ accRight μ (slopeSet P) Q J' ↔ Hs ρ ∈ accLeft μ (slopeSet P) Q J := by
  have hHH := Hs_Hs hHs
  have harc := mem_arc_Hs_iff hsym hHs hJ'l hJ'r
  refine and_congr (Hs_mem_slopeSet_iff hHs hP ρ).symm (and_congr (mem_int_Hs_iff hsym hHs hJ'l hJ'r ρ) ?_)
  constructor
  · intro h ε hε
    obtain ⟨q, ⟨hqQ, hqJ⟩, h1, h2⟩ := h ε hε
    refine ⟨Hs q, ⟨Hs_mem_net hHs hQ hqQ, (harc q).1 hqJ⟩, ?_, ?_⟩ <;> rw [r_Hs hHs] <;>
      rw [r_Hs hHs] at * <;> linarith
  · intro h ε hε
    obtain ⟨q, ⟨hqQ, hqJ⟩, h1, h2⟩ := h ε hε
    refine ⟨Hs q, ⟨Hs_mem_net hHs hQ hqQ, (harc _).2 (by rw [hHH]; exact hqJ)⟩, ?_, ?_⟩ <;>
      rw [r_Hs hHs] <;> rw [r_Hs hHs] at * <;> linarith

/-- The accumulated-from-the-left slopes of `J'` are those whose reflection is accumulated from the right in `J`. -/
theorem mem_accLeft_Hs_iff (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (hP : AssumptionA2 P) (hQ : IsSlopeNet (slopeSet P) Q)
    (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) (ρ : Slope) :
    ρ ∈ accLeft μ (slopeSet P) Q J' ↔ Hs ρ ∈ accRight μ (slopeSet P) Q J := by
  have hHH := Hs_Hs hHs
  have harc := mem_arc_Hs_iff hsym hHs hJ'l hJ'r
  refine and_congr (Hs_mem_slopeSet_iff hHs hP ρ).symm (and_congr (mem_int_Hs_iff hsym hHs hJ'l hJ'r ρ) ?_)
  constructor
  · intro h ε hε
    obtain ⟨q, ⟨hqQ, hqJ⟩, h1, h2⟩ := h ε hε
    refine ⟨Hs q, ⟨Hs_mem_net hHs hQ hqQ, (harc q).1 hqJ⟩, ?_, ?_⟩ <;> rw [r_Hs hHs] <;>
      rw [r_Hs hHs] at * <;> linarith
  · intro h ε hε
    obtain ⟨q, ⟨hqQ, hqJ⟩, h1, h2⟩ := h ε hε
    refine ⟨Hs q, ⟨Hs_mem_net hHs hQ hqQ, (harc _).2 (by rw [hHH]; exact hqJ)⟩, ?_, ?_⟩ <;>
      rw [r_Hs hHs] <;> rw [r_Hs hHs] at * <;> linarith

/-- `Hs` carries the right approach filter of `J'` at `ρ` to the left approach filter of `J` at `Hs ρ`. -/
theorem tendsto_Hs_rightFilter (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) {D : Set Slope} (hQ : IsSlopeNet D Q)
    (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) (ρ : Slope) :
    Tendsto Hs (rightFilter μ Q J' ρ) (leftFilter μ Q J (Hs ρ)) := by
  unfold rightFilter leftFilter
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · rw [tendsto_comap_iff, r_Hs hHs ρ]
    have h1 : Tendsto Chart.r (comap Chart.r (𝓝[>] Chart.r ρ) ⊓ 𝓟 (Q ∩ J'.arc μ)) (𝓝[>] Chart.r ρ) :=
      tendsto_comap.mono_left inf_le_left
    refine (tendsto_neg_nhdsGT.comp h1).congr fun q => ?_
    simp only [Function.comp_apply, r_Hs hHs]
  · refine (tendsto_principal_principal.2 fun q hq => ?_).mono_left inf_le_right
    exact ⟨Hs_mem_net hHs hQ hq.1, (mem_arc_Hs_iff hsym hHs hJ'l hJ'r q).1 hq.2⟩

/-- `Hs` carries the left approach filter of `J'` at `ρ` to the right approach filter of `J` at `Hs ρ`. -/
theorem tendsto_Hs_leftFilter (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) {D : Set Slope} (hQ : IsSlopeNet D Q)
    (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl) (ρ : Slope) :
    Tendsto Hs (leftFilter μ Q J' ρ) (rightFilter μ Q J (Hs ρ)) := by
  unfold rightFilter leftFilter
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · rw [tendsto_comap_iff, r_Hs hHs ρ]
    have h1 : Tendsto Chart.r (comap Chart.r (𝓝[<] Chart.r ρ) ⊓ 𝓟 (Q ∩ J'.arc μ)) (𝓝[<] Chart.r ρ) :=
      tendsto_comap.mono_left inf_le_left
    refine (tendsto_neg_nhdsLT.comp h1).congr fun q => ?_
    simp only [Function.comp_apply, r_Hs hHs]
  · refine (tendsto_principal_principal.2 fun q hq => ?_).mono_left inf_le_right
    exact ⟨Hs_mem_net hHs hQ hq.1, (mem_arc_Hs_iff hsym hHs hJ'l hJ'r q).1 hq.2⟩

end Slopes

/-- The specification of the reflected one-sided objects on one side is the specification of the original objects at
the reflected data on the opposite side. -/
theorem oneSideSpec_reflect {C C' : Canon} {Hv : Vertex → Vertex} {Hr : Ray → Ray}
    {Hc : Config → Config} {Hs : Slope → Slope}
    (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (hHsn : ∀ ρ, Hs (-ρ) = -Hs ρ) (hHr : Continuous Hr)
    {acc acc' : Prop} (hacc : acc' ↔ acc) {F F' : Filter Slope} (hF : Tendsto Hs F' F) {ρ : Slope}
    {ω : Config} {x y : Vertex} {g gn : Ray} {b bn : ℝ}
    (h : OneSideSpec C acc F (Hs ρ) (Hc ω) (Hv x) (Hv y) g gn b bn) :
    OneSideSpec C' acc' F' ρ ω x y (Hr g) (Hr gn) b bn := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨t1, t2, t3, t4⟩ := h1 (hacc.1 ha)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((hHr.tendsto g).comp (t1.comp hF)).congr fun q => ?_
      simp only [Function.comp_apply, hC'G]
    · refine (t2.comp hF).congr fun q => ?_
      simp only [Function.comp_apply, hC'B]
    · refine ((hHr.tendsto gn).comp (t3.comp hF)).congr fun q => ?_
      simp only [Function.comp_apply, hC'G, hHsn]
    · refine (t4.comp hF).congr fun q => ?_
      simp only [Function.comp_apply, hC'B, hHsn]
  · obtain ⟨e1, e2, e3, e4⟩ := h2 (fun ha' => ha (hacc.2 ha'))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hC'G, e1]
    · rw [hC'B, e2]
    · rw [hC'G, hHsn, e3]
    · rw [hC'B, hHsn, e4]

end AnchoringAux

open AnchoringAux TwoSidedAux in
/-- **The reflected chart, canonical data and one-sided objects exist.** -/
theorem Route.F602 (hF230 : Stmt.F230) (hF460 : Stmt.F460) (hF461 : Stmt.F461) (hF462 : Stmt.F462) :
    Stmt.F602 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Hv hHv Hr hHr Hc hHc Hs hHs
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hHsn := Hs_neg hHs'
  obtain ⟨J', hJ'l, hJ'r⟩ : ∃ J' : Chart, J'.ρl = Hs J.ρr ∧ J'.ρr = Hs J.ρl := ⟨⟨_, _⟩, rfl, rfl⟩
  obtain ⟨C', hC'G, hC'B⟩ : ∃ C' : Canon, (∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x))) ∧
      ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y) :=
    ⟨⟨fun r ω x => Hr (C.G (Hs r) (Hc ω) (Hv x)), fun r ω x y => C.B (Hs r) (Hc ω) (Hv x) (Hv y)⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨O', hGp, hGm, hBp, hBm, hGnp, hGnm, hBnp, hBnm⟩ : ∃ O' : OneSided,
      (∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      (∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x))) ∧
      (∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y)) ∧
      ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y) :=
    ⟨⟨fun ρ ω x => Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)), fun ρ ω x => Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)),
      fun ρ ω x y => O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y), fun ρ ω x y => O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y),
      fun ρ ω x => Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)), fun ρ ω x => Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)),
      fun ρ ω x y => O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y),
      fun ρ ω x y => O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y)⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hI : IsRationalBin μ Q J J.ρl J.ρr :=
    ⟨hJ.1, ⟨hJ.2.2.2.1, Or.inl rfl⟩, hJ.2.1, ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩,
      hF230 hJ.2.2.2.2.2.1 J.ρl ⟨hJ.2.2.2.1, Or.inl rfl⟩ J.ρr ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
        (Or.inl ⟨rfl, hJ.2.2.1.symm⟩)⟩
  have hO' : IsOneSided P μ Q J' C' O' := by
    filter_upwards [(measurePreserving_Hc hP hHc).quasiMeasurePreserving.ae hO] with ω hω ρ hρ x y
    have hρ' : Hs ρ ∈ slopeSet P ∩ J.int μ :=
      ⟨(Hs_mem_slopeSet_iff hHs' hP ρ).2 hρ.1, (mem_int_Hs_iff hsym hHs' hJ'l hJ'r ρ).1 hρ.2⟩
    obtain ⟨hR, hL⟩ := hω (Hs ρ) hρ' (Hv x) (Hv y)
    refine ⟨?_, ?_⟩
    · rw [hGp, hGnp, hBp, hBnp]
      exact oneSideSpec_reflect hC'G hC'B hHsn (continuous_Hr hHr)
        (mem_accRight_Hs_iff hsym hHs' hP hQ hJ'l hJ'r ρ)
        (tendsto_Hs_rightFilter hsym hHs' hQ hJ'l hJ'r ρ) hL
    · rw [hGm, hGnm, hBm, hBnm]
      exact oneSideSpec_reflect hC'G hC'B hHsn (continuous_Hr hHr)
        (mem_accLeft_Hs_iff hsym hHs' hP hQ hJ'l hJ'r ρ)
        (tendsto_Hs_leftFilter hsym hHs' hQ hJ'l hJ'r ρ) hR
  exact ⟨J', C', O', hJ'l, hJ'r, hC'G, hC'B, hGp, hGm, hBp, hBm, hGnp, hGnm, hBnp, hBnm,
    (hF460 P hP hμ hQ hJ Hs hHs J' hJ'l hJ'r hI).1,
    fun r hr => ⟨hF461 P hP hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G r hr,
      hF462 P hP hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G hC'B r hr⟩, hO'⟩

end AhlbergHoffman.A2.PartF
