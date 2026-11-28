/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationNonempty

/-! # Countable Borel enumeration of cylinder extrema -/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Coalescent extrema from a common root coincide. -/
theorem cutMin_unique {C : Canon} {J : Chart} {ω : Config} (hω : IsMetricConfig ω)
    {v : Vertex} {S : Set Ray} {g h : Ray} (hg : g ∈ rays ω v) (hh : h ∈ rays ω v)
    (hmin : IsCutMin C J ω v S g) (hmin' : IsCutMin C J ω v S h) : g = h :=
  (PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hg hh).1
    (PartD.coalesce_of_endsLE_of_endsLE (hmin.2 h hmin'.1) (hmin'.2 g hmin.1))

/-- Coalescent maxima from a common root coincide. -/
theorem cutMax_unique {C : Canon} {J : Chart} {ω : Config} (hω : IsMetricConfig ω)
    {v : Vertex} {S : Set Ray} {g h : Ray} (hg : g ∈ rays ω v) (hh : h ∈ rays ω v)
    (hmax : IsCutMax C J ω v S g) (hmax' : IsCutMax C J ω v S h) : g = h :=
  (PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hg hh).1
    (PartD.coalesce_of_endsLE_of_endsLE (hmax'.2 g hmax.1) (hmax.2 h hmax'.1))

end VarParamGraphAux

theorem Route.F736 (hF735 : Stmt.F735) (hF753 : Stmt.F753) (hF754 : Stmt.F754)
    (hF222 : Stmt.F222) (hF219 : Stmt.F219) : Stmt.F736 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E₀, hm₀, hf₀, hU₀, hgood, hOmeas⟩ :=
    VarParamGraphAux.exists_borel_domain_with_rays hF735 hF222 hF219
      P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₁, hm₁, hf₁, hU₁, hA⟩ := hF753 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₂, hm₂, hf₂, hU₂, hsel⟩ := hF754 P hP hμ hQ hC hJ hO Ms Xint hXm
  choose a b ham hbm hspec using hsel
  let E := E₀ ∩ E₁ ∩ E₂
  have hmE : MeasurableSet E := (hm₀.inter hm₁).inter hm₂
  have hfE : P Eᶜ = 0 := by
    apply mem_ae_iff.mp
    filter_upwards [mem_ae_iff.mpr hf₀, mem_ae_iff.mpr hf₁, mem_ae_iff.mpr hf₂]
      with ω h₀ h₁ h₂
    exact ⟨⟨h₀, h₁⟩, h₂⟩
  have hU : MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
    convert hU₀.inter ((hm₁.inter hm₂).preimage measurable_fst) using 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E]
    tauto
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  let inc₀ : U → {p : Config × Slope // p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} :=
    fun p => ⟨p.1, p.2.1.1.1, p.2.2⟩
  let inc₂ : U → {p : Config × Slope // p.1 ∈ E₂ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} :=
    fun p => ⟨p.1, p.2.1.2, p.2.2⟩
  have hi₀ : Measurable inc₀ := measurable_subtype_coe.subtype_mk
  have hi₂ : Measurable inc₂ := measurable_subtype_coe.subtype_mk
  let active (y : Vertex) (pfx : List Vertex) (ω : Config) (ρ : Slope) :=
    pfx ≠ PartD.pathPrefix (C.G J.rStar ω y) pfx.length ∧
      (PartD.cyl ω y pfx ∩ endInterval C J O ω y ρ).Nonempty
  have hact (y : Vertex) (pfx : List Vertex) : MeasurableSet {p : U | active y pfx p.1.1 p.1.2} := by
    have hh := (hA y pfx).preimage (measurable_subtype_coe : Measurable (fun p : U => p.1))
    convert hh using 1
    ext p
    simp only [mem_preimage, mem_ofPred_eq, p.2.1.1.2, p.2.2, true_and, active]
  let I := Vertex × Bool × Option (List Vertex)
  let raw : I → Config → Slope → Ray := fun i ω ρ =>
    match i.2.2 with
    | none => if i.2.1 then O.Gm ρ ω i.1 else O.Gp ρ ω i.1
    | some pfx => if active i.1 pfx ω ρ then
        if i.2.1 then b i.1 pfx ω ρ else a i.1 pfx ω ρ
      else O.Gp ρ ω i.1
  have hrawm (i : I) (n : ℕ) : Measurable (fun p : U => raw i p.1.1 p.1.2 n) := by
    rcases i with ⟨y, side, pfx⟩
    cases pfx with
    | none =>
      cases side
      · exact (measurable_pi_apply n).comp ((hOmeas y).2.1.comp hi₀)
      · exact (measurable_pi_apply n).comp ((hOmeas y).2.2.1.comp hi₀)
    | some pfx =>
      cases side
      · simp only [raw, Bool.false_eq_true, ite_false, ite_apply]
        exact ((ham y pfx n).comp hi₂).ite (hact y pfx)
          ((measurable_pi_apply n).comp ((hOmeas y).2.1.comp hi₀))
      · simp only [raw, ite_true, ite_apply]
        exact ((hbm y pfx n).comp hi₂).ite (hact y pfx)
          ((measurable_pi_apply n).comp ((hOmeas y).2.1.comp hi₀))
  have hraw (i : I) (ω : Config) (hω : ω ∈ E) (ρ : Slope)
      (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω) :
      raw i ω ρ ∈ rays ω i.1 ∧ raw i ω ρ ∈ varFamily C J O ω ρ := by
    have hg := hgood ω hω.1.1
    have hr := (hOmeas i.1).2.2.2 ω hω.1.1 ρ hρ
    have plus : O.Gp ρ ω i.1 ∈ varFamily C J O ω ρ :=
      Gp_mem_varFamily i.1 (by simpa only [hr.1.1] using hr.1)
    have minus : O.Gm ρ ω i.1 ∈ varFamily C J O ω ρ :=
      Gm_mem_varFamily i.1 (by simpa only [hr.2.1] using hr.2)
    rcases i with ⟨y, side, pfx⟩
    cases pfx with
    | none => cases side <;> first | exact ⟨hr.1, plus⟩ | exact ⟨hr.2, minus⟩
    | some pfx =>
      by_cases ha : active y pfx ω ρ
      · have hs := hspec y pfx ω hω.2 ρ hρ ha.1 ha.2
        have hc := VarParamGraphAux.isCompact_cyl_interval hg.1 (hg.2 y) hr.1 hr.2 ha.1
        cases side
        · have hray := hs.1.1.1.1
          refine ⟨?_, ?_⟩
          · simpa only [raw, ha, ite_true, Bool.false_eq_true, ite_false] using hray
          · have hmem : a y pfx ω ρ ∈ varFamily C J O ω ρ :=
              ⟨by simpa only [hray.1] using hray,
                Or.inr ⟨y, pfx, ha.1, hc, ha.2, Or.inl hs.1⟩⟩
            simpa only [raw, ha, ite_true, Bool.false_eq_true, ite_false] using hmem
        · have hray := hs.2.1.1.1
          refine ⟨?_, ?_⟩
          · simpa only [raw, ha, ite_true] using hray
          · have hmem : b y pfx ω ρ ∈ varFamily C J O ω ρ :=
              ⟨by simpa only [hray.1] using hray,
                Or.inr ⟨y, pfx, ha.1, hc, ha.2, Or.inr hs.2⟩⟩
            simpa only [raw, ha, ite_true] using hmem
      · simpa only [raw, ha, ite_false] using And.intro hr.1 plus
  have hcover (ω : Config) (hω : ω ∈ E) (ρ : Slope)
      (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω) :
      varFamily C J O ω ρ = range (fun i => raw i ω ρ) := by
    apply Set.Subset.antisymm
    · intro g hg
      rcases hg.2 with ⟨y, hgp | hgm⟩ | ⟨y, pfx, hn, hc, hnon, hmin | hmax⟩
      · exact ⟨(y, false, none), hgp.symm⟩
      · exact ⟨(y, true, none), hgm.symm⟩
      · have hs := (hspec y pfx ω hω.2 ρ hρ hn hnon).1
        have heq := VarParamGraphAux.cutMin_unique (hgood ω hω.1.1).1
          hmin.1.1.1 hs.1.1.1 hmin hs
        refine ⟨(y, false, some pfx), ?_⟩
        have hactive : active y pfx ω ρ := ⟨hn, hnon⟩
        simpa only [raw, ite_eq_left hactive, Bool.false_eq_true, ite_false] using heq.symm
      · have hs := (hspec y pfx ω hω.2 ρ hρ hn hnon).2
        have heq := VarParamGraphAux.cutMax_unique (hgood ω hω.1.1).1
          hmax.1.1.1 hs.1.1.1 hmax hs
        refine ⟨(y, true, some pfx), ?_⟩
        have hactive : active y pfx ω ρ := ⟨hn, hnon⟩
        simpa only [raw, ite_eq_left hactive, ite_true] using heq.symm
    · rintro g ⟨i, rfl⟩
      exact (hraw i ω hω ρ hρ).2
  obtain ⟨index, hindex⟩ := exists_surjective_nat I
  let g : ℕ → Config → Slope → Ray := fun k ω ρ n =>
    if n = 0 then (index k).1 else raw (index k) ω ρ n
  have hgeq (k : ℕ) (ω : Config) (hω : ω ∈ E) (ρ : Slope)
      (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω) : g k ω ρ = raw (index k) ω ρ := by
    funext n
    by_cases hn : n = 0
    · subst n
      exact (hraw (index k) ω hω ρ hρ).1.1.symm
    · exact ite_eq_right hn
  refine ⟨E, hmE, hfE, hU, g, fun k => (index k).1, fun k ω ρ => rfl, ?_, ?_⟩
  · intro k n
    by_cases hn : n = 0
    · subst n
      exact measurable_const
    · simpa only [g, ite_eq_right hn] using hrawm (index k) n
  · intro ω hω ρ hρ
    rw [hcover ω hω ρ hρ]
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨k, rfl⟩ := hindex i
      exact ⟨k, hgeq k ω hω ρ hρ⟩
    · rintro ⟨k, rfl⟩
      exact ⟨index k, (hgeq k ω hω ρ hρ).symm⟩

end AhlbergHoffman.A2.PartF
