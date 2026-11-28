/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDCommon

/-!
# The divergence sets `D_±` are Borel

`u ∈ D_+(ω, ρ)` means `u ∈ K_ρ(ω)` and
`(B_{ρ+} - b_{ρ,u})(0, G_{ρ+}(0)_m) → +∞`; for each `m` the evaluation at the vertex `G_{ρ+}(0)_m`
is measurable because the vertex takes countably many values, and divergence is a countable
intersection of countable unions of such events.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F740 (hF708 : Stmt.F708) (hF735 : Stmt.F735) (hF738 : Stmt.F738)
    (hF739 : Stmt.F739) (hF219 : Stmt.F219) (hF222 : Stmt.F222) : Stmt.F740 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm D hD
  obtain ⟨E₀, hm₀, hf₀, hU₀, hgood, hmeas⟩ :=
    VarParamGraphAux.exists_borel_domain_with_rays hF735 hF222 hF219 P hP hμ hQ hC hJ hO Ms Xint
      hXm
  obtain ⟨E₁, hm₁, hf₁, hOm⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨E₂, hm₂, hf₂, -, hK₂, -⟩ := hF738 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₃, hm₃, hf₃, -, hb₃⟩ := hF739 P hP hμ hQ hC hJ hO Ms Xint hXm D hD
  obtain ⟨E₄, hm₄, hf₄, h708⟩ := VarParamGraphAux.exists_measurable_full_subset
    (hF708 P hP hμ hQ hC hJ hO Ms Xint D hD)
  let E := E₀ ∩ E₁ ∩ E₂ ∩ E₃ ∩ E₄
  have hmE : MeasurableSet E := (((hm₀.inter hm₁).inter hm₂).inter hm₃).inter hm₄
  have hfE : P Eᶜ = 0 :=
    VarParamGraphAux.compl_inter_null
      (VarParamGraphAux.compl_inter_null
        (VarParamGraphAux.compl_inter_null (VarParamGraphAux.compl_inter_null hf₀ hf₁) hf₂)
        hf₃) hf₄
  have hE₀ : ∀ ω ∈ E, ω ∈ E₀ := fun ω h => h.1.1.1.1
  have hE₁ : ∀ ω ∈ E, ω ∈ E₁ := fun ω h => h.1.1.1.2
  have hE₂ : ∀ ω ∈ E, ω ∈ E₂ := fun ω h => h.1.1.2
  have hE₃ : ∀ ω ∈ E, ω ∈ E₃ := fun ω h => h.1.2
  have hE₄ : ∀ ω ∈ E, ω ∈ E₄ := fun ω h => h.2
  have hK : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} :=
    VarParamGraphAux.measurableSet_dom_mono (R := fun q : Config × Slope × ℝ =>
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1)
      hmE (fun ω h => hE₂ ω h) hK₂
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  let K := {q : Config × Slope × ℝ // q.1 ∈ E ∧
    q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1}
  let π : K → U := fun q => ⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩
  have hπ : Measurable π :=
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp
      measurable_subtype_coe).subtype_mk
  have hGp : Measurable (fun q : K => O.Gp q.1.2.1 q.1.1 0) := by
    have h := VarParamGraphAux.measurable_subtype_mono (p := fun p : Config × Slope =>
        p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1)
      (q := fun p : Config × Slope => p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1)
      (fun p hp => ⟨hE₀ _ hp.1, hp.2⟩) (f := fun p : Config × Slope => O.Gp p.2 p.1 0)
      (hmeas 0).2.1
    exact h.comp hπ
  have hGm : Measurable (fun q : K => O.Gm q.1.2.1 q.1.1 0) := by
    have h := VarParamGraphAux.measurable_subtype_mono (p := fun p : Config × Slope =>
        p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1)
      (q := fun p : Config × Slope => p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1)
      (fun p hp => ⟨hE₀ _ hp.1, hp.2⟩) (f := fun p : Config × Slope => O.Gm p.2 p.1 0)
      (hmeas 0).2.2.1
    exact h.comp hπ
  let f₁ : K → ↥E₁ × ↥(slopeSet P ∩ J.int μ) := fun q =>
    (⟨q.1.1, hE₁ _ q.2.1⟩, ⟨q.1.2.1, q.2.2.1.1.1, q.2.2.1.1.2.1⟩)
  have hf₁m : Measurable f₁ :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk
  have hBp (z : Vertex) : Measurable (fun q : K => O.Bp q.1.2.1 q.1.1 0 z) :=
    (hOm 0 z).2.2.1.comp hf₁m
  have hBm (z : Vertex) : Measurable (fun q : K => O.Bm q.1.2.1 q.1.1 0 z) :=
    (hOm 0 z).2.2.2.1.comp hf₁m
  have hb (z : Vertex) : Measurable (fun q : K => D.b q.1.1 q.1.2.1 q.1.2.2 0 z) := by
    have h := VarParamGraphAux.measurable_subtype_mono (p := fun q : Config × Slope × ℝ =>
        q.1 ∈ E₃ ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1))
      (q := fun q : Config × Slope × ℝ => q.1 ∈ E ∧
        q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1)
      (fun q hq => ⟨hE₃ _ hq.1, hq.2.1,
        (h708 q.1 (hE₄ _ hq.1) q.2.1 hq.2.1).2.1 hq.2.2⟩)
      (f := fun q : Config × Slope × ℝ => D.b q.1 q.2.1 q.2.2 0 z) (hb₃ 0 z)
    exact h
  have key : ∀ (G : K → Ray) (B : K → Vertex → ℝ), Measurable G →
      (∀ z, Measurable (fun q => B q z)) →
      MeasurableSet {q : Config × Slope × ℝ | ∃ h : q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1,
        divergesAlong (G ⟨q, h⟩) (B ⟨q, h⟩ ·)} := by
    intro G B hG hB
    exact VarParamGraphAux.measurableSet_of_subtype hK
      (VarParamGraphAux.measurableSet_divergesAlong (γ := G) (F := B) hG hB)
  refine ⟨E, hmE, hfE, ?_, ?_⟩
  · have h := key (fun q => O.Gp q.1.2.1 q.1.1 0)
      (fun q z => O.Bp q.1.2.1 q.1.1 0 z - D.b q.1.1 q.1.2.1 q.1.2.2 0 z) hGp
      (fun z => (hBp z).sub (hb z))
    convert h using 1
    ext q
    constructor
    · rintro ⟨he, hj, hd⟩
      exact ⟨⟨he, hj, hd.1⟩, hd.2⟩
    · rintro ⟨⟨he, hj, hk⟩, hd⟩
      exact ⟨he, hj, hk, hd⟩
  · have h := key (fun q => O.Gm q.1.2.1 q.1.1 0)
      (fun q z => O.Bm q.1.2.1 q.1.1 0 z - D.b q.1.1 q.1.2.1 q.1.2.2 0 z) hGm
      (fun z => (hBm z).sub (hb z))
    convert h using 1
    ext q
    constructor
    · rintro ⟨he, hj, hd⟩
      exact ⟨⟨he, hj, hd.1⟩, hd.2⟩
    · rintro ⟨⟨he, hj, hk⟩, hd⟩
      exact ⟨he, hj, hk, hd⟩

end AhlbergHoffman.A2.PartF
