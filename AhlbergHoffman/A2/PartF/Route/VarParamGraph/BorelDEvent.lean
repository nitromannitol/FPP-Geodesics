/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDDeriv
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph

/-!
# The Borel event of the marked cocycles and the measurability of their derivatives

The pathwise facts about the cocycles on a Borel event of full measure (`MarkedGood`), the Borel domain of the
variation parameter with its measurable cocycle, the measurability of the length `D.L` on the domain, and the joint
measurability of `∂_t b_{ρ,t}(x, y)` on the open domain `0 < t < D.L`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- The pathwise facts about the cocycles at `(ω, ρ)`: `D.L ≥ 0` and, for `t ∈ [0, D.L]`, additivity, domination
and the edge Lipschitz bound. -/
def MarkedGood (D : MarkedVarData) (ω : Config) (ρ : Slope) : Prop :=
  0 ≤ D.L ω ρ ∧ ∀ t ∈ Icc 0 (D.L ω ρ), Additive (D.b ω ρ t) ∧
    (∀ x y : Vertex, |D.b ω ρ t x y| ≤ (passageTime ω x y : ℝ)) ∧
    ∀ s ∈ Icc 0 (D.L ω ρ), ∀ e : EdgeIndex,
      |edgeValue (D.b ω ρ s) e - edgeValue (D.b ω ρ t) e| ≤ (edgeCoeff e)⁻¹ * |s - t|

theorem MarkedGood.continuousOn {D : MarkedVarData} {ω : Config} {ρ : Slope}
    (h : MarkedGood D ω ρ) (x y : Vertex) :
    ContinuousOn (fun t => D.b ω ρ t x y) (Icc 0 (D.L ω ρ)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coordinate (B := D.b ω ρ) (s := Icc 0 (D.L ω ρ))
    (fun t ht => (h.2 t ht).1) (fun e u v hu hv => (h.2 v hv).2.2 u hu e) x y
  exact hK.continuousOn

/-- The domain `{(ω, ρ) : ω ∈ E, ρ ∈ 𝒥(ω)}`. -/
abbrev UDom (E : Set Config) (Jset : Config → Set Slope) : Type :=
  {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ Jset p.1}

/-- The domain `{(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥(ω), 0 ≤ t ≤ 𝔏_ρ(ω)}`. -/
abbrev KDom (E : Set Config) (Jset : Config → Set Slope) (D : MarkedVarData) : Type :=
  {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)}

/-- The projection of the triple domain to the base domain. -/
def KDom.proj {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (q : KDom E Jset D) : UDom E Jset :=
  ⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩

theorem measurable_KDom_proj {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData} :
    Measurable (KDom.proj : KDom E Jset D → UDom E Jset) :=
  ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp
    measurable_subtype_coe).subtype_mk

/-- The length is measurable on the base domain: `{L ≥ c}` is the section at `c` of the triple domain. -/
theorem measurable_length_of_dom {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hS : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧
      q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)})
    (hL0 : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, 0 ≤ D.L ω ρ) :
    Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2) := by
  refine measurable_of_Ici fun c => ?_
  by_cases hc : c ≤ 0
  · have : (fun p : UDom E Jset => D.L p.1.1 p.1.2) ⁻¹' Ici c = univ := by
      ext p
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hc.trans (hL0 _ p.2.1 _ p.2.2)
    rw [this]
    exact MeasurableSet.univ
  · have hc' : 0 ≤ c := (not_le.mp hc).le
    have : (fun p : UDom E Jset => D.L p.1.1 p.1.2) ⁻¹' Ici c =
        (fun p : UDom E Jset => (p.1.1, p.1.2, c)) ⁻¹' {q : Config × Slope × ℝ | q.1 ∈ E ∧
          q.2.1 ∈ Jset q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} := by
      ext p
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq, mem_Icc]
      exact ⟨fun h => ⟨p.2.1, p.2.2, hc', h⟩, fun h => h.2.2.2⟩
    rw [this]
    exact hS.preimage ((measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).prodMk measurable_const))

/-- The Borel event on which the domains, the measurability of the cocycle and the pathwise facts hold. -/
theorem exists_marked_dom (hF711 : Stmt.F711) (hF739 : Stmt.F739)
    (Sx : Config → Prop)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (hXm : MeasurableSet Xint) (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D)
    (hSx : ∀ᵐ ω ∂P, Sx ω) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} ∧
      (∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, MarkedGood D ω ρ) ∧
      (∀ ω ∈ E, Sx ω) ∧
      ∀ x y : Vertex, Measurable (fun q : KDom E (jumpSetIntPlus P μ J O Ms Xint) D =>
        D.b q.1.1 q.1.2.1 q.1.2.2 x y) := by
  obtain ⟨E₃, hm₃, hf₃, hS₃, hb₃⟩ := hF739 P hP hμ hQ hC hJ hO Ms Xint hXm D hD
  obtain ⟨E₁, hm₁, hf₁, hgood⟩ := exists_measurable_full_subset (P := P)
    (S := fun ω => (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, MarkedGood D ω ρ) ∧ Sx ω)
    (by
      filter_upwards [hD.length, hF711 P hP hμ hQ hC hJ hO Ms Xint D hD, hSx] with ω h1 h2 h3
      exact ⟨fun ρ hρ => ⟨(h1 ρ hρ).1, h2 ρ hρ⟩, h3⟩)
  have hmE : MeasurableSet (E₃ ∩ E₁) := hm₃.inter hm₁
  have hS : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E₃ ∩ E₁ ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} := by
    have h := measurableSet_dom_mono (R := fun q : Config × Slope × ℝ =>
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)) hmE
      Set.inter_subset_left hS₃
    exact h
  have hgood' : ∀ ω ∈ E₃ ∩ E₁, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, MarkedGood D ω ρ :=
    fun ω hω => (hgood ω hω.2).1
  refine ⟨E₃ ∩ E₁, hmE, compl_inter_null hf₃ hf₁, ?_, hS, hgood', fun ω hω => (hgood ω hω.2).2, ?_⟩
  · have : {p : Config × Slope | p.1 ∈ E₃ ∩ E₁ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} =
        (fun p : Config × Slope => (p.1, p.2, (0 : ℝ))) ⁻¹' {q : Config × Slope × ℝ |
          q.1 ∈ E₃ ∩ E₁ ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
            q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} := by
      ext p
      simp only [mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨he, hj⟩
        exact ⟨he, hj, le_rfl, (hgood' _ he _ hj).1⟩
      · rintro ⟨he, hj, -⟩
        exact ⟨he, hj⟩
    rw [this]
    exact hS.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  · intro x y
    exact measurable_subtype_mono (p := fun q : Config × Slope × ℝ => q.1 ∈ E₃ ∧
        q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1))
      (q := fun q : Config × Slope × ℝ => q.1 ∈ E₃ ∩ E₁ ∧
        q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1))
      (fun q hq => ⟨hq.1.1, hq.2⟩) (f := fun q : Config × Slope × ℝ => D.b q.1 q.2.1 q.2.2 x y)
      (hb₃ x y)

/-- The derivative of the cocycle coordinates, extended by clamping, is jointly measurable on the base
domain times `ℝ`. -/
theorem measurable_deriv_cocycle {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hL : Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2))
    (hgood : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, MarkedGood D ω ρ)
    (hb : ∀ x y : Vertex, Measurable (fun q : KDom E Jset D => D.b q.1.1 q.1.2.1 q.1.2.2 x y))
    (x y : Vertex) :
    Measurable (fun p : UDom E Jset × ℝ =>
      deriv (fun r => D.b p.1.1.1 p.1.1.2 (clampTo (D.L p.1.1.1 p.1.1.2) r) x y) p.2) := by
  refine measurable_deriv_clamp (Ω := UDom E Jset) (L := fun p => D.L p.1.1 p.1.2) hL
    (fun p => (hgood _ p.2.1 _ p.2.2).1) (F := fun p t => D.b p.1.1 p.1.2 t x y) ?_ ?_
  · have hφ : Measurable (fun q : {q : UDom E Jset × ℝ // q.2 ∈ Icc 0 (D.L q.1.1.1 q.1.1.2)} =>
        (⟨(q.1.1.1.1, q.1.1.1.2, q.1.2), q.1.1.2.1, q.1.1.2.2, q.2⟩ : KDom E Jset D)) :=
      ((((measurable_fst.comp measurable_subtype_coe).comp
          (measurable_fst.comp measurable_subtype_coe)).prodMk
        (((measurable_snd.comp measurable_subtype_coe).comp
          (measurable_fst.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp measurable_subtype_coe)))).subtype_mk
    exact (hb x y).comp hφ
  · intro p
    exact (hgood _ p.2.1 _ p.2.2).continuousOn x y

/-- The open domain `{(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥(ω), 0 < t < 𝔏_ρ(ω)}`. -/
abbrev VDom (E : Set Config) (Jset : Config → Set Slope) (D : MarkedVarData) : Type :=
  {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1}

/-- The projection of the open domain to the base domain times `ℝ`. -/
def VDom.proj {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (q : VDom E Jset D) : UDom E Jset × ℝ :=
  (⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩, q.1.2.2)

theorem measurable_VDom_proj {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData} :
    Measurable (VDom.proj : VDom E Jset D → UDom E Jset × ℝ) :=
  (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp
    measurable_subtype_coe).subtype_mk).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))

/-- The time derivative of every cocycle coordinate is measurable on the open domain. -/
theorem measurable_deriv_VDom {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hL : Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2))
    (hgood : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, MarkedGood D ω ρ)
    (hb : ∀ x y : Vertex, Measurable (fun q : KDom E Jset D => D.b q.1.1 q.1.2.1 q.1.2.2 x y))
    (x y : Vertex) :
    Measurable (fun q : VDom E Jset D => deriv (fun r => D.b q.1.1 q.1.2.1 r x y) q.1.2.2) := by
  have h := (measurable_deriv_cocycle hL hgood hb x y).comp
    (measurable_VDom_proj (E := E) (Jset := Jset) (D := D))
  convert h using 1
  funext q
  exact (deriv_clamp_eq ⟨q.2.2.2.1, q.2.2.2.2⟩ (fun r => D.b q.1.1 q.1.2.1 r x y)).symm

/-- The open-domain set is Borel. -/
theorem measurableSet_VDom_set {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hS : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧
      q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)})
    (hL : Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2)) :
    MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧ 0 < q.2.2 ∧
      q.2.2 < D.L q.1 q.2.1} := by
  have h := measurableSet_inter_subtype hS
    (R := fun q : Config × Slope × ℝ => 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1) (by
      have hq : Measurable (fun a : KDom E Jset D => a.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
      exact (measurableSet_lt measurable_const hq).inter
        (measurableSet_lt hq (hL.comp measurable_KDom_proj)))
  convert h using 1
  ext q
  constructor
  · rintro ⟨he, hj, h0, hl⟩
    exact ⟨⟨he, hj, h0.le, hl.le⟩, h0, hl⟩
  · rintro ⟨⟨he, hj, -⟩, h0, hl⟩
    exact ⟨he, hj, h0, hl⟩

/-- A function measurable on the triple domain is measurable on the clamped part of the base domain
times `ℝ`. -/
def KDom.ofIcc {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (q : {q : UDom E Jset × ℝ // q.2 ∈ Icc 0 (D.L q.1.1.1 q.1.1.2)}) : KDom E Jset D :=
  ⟨(q.1.1.1.1, q.1.1.1.2, q.1.2), q.1.1.2.1, q.1.1.2.2, q.2⟩

theorem measurable_KDom_ofIcc {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData} :
    Measurable (KDom.ofIcc : {q : UDom E Jset × ℝ // q.2 ∈ Icc 0 (D.L q.1.1.1 q.1.1.2)} →
      KDom E Jset D) :=
  (((measurable_fst.comp measurable_subtype_coe).comp
      (measurable_fst.comp measurable_subtype_coe)).prodMk
    (((measurable_snd.comp measurable_subtype_coe).comp
      (measurable_fst.comp measurable_subtype_coe)).prodMk
    (measurable_snd.comp measurable_subtype_coe))).subtype_mk

/-- A function measurable on the triple domain, composed with clamping, is measurable on the base
domain times `ℝ`. -/
theorem measurable_clamp_of_KDom {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hL : Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2))
    (hL0 : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, 0 ≤ D.L ω ρ) {f : KDom E Jset D → ℝ} (hf : Measurable f)
    {F : UDom E Jset → ℝ → ℝ}
    (hFf : ∀ (u : UDom E Jset) (t : ℝ) (h : t ∈ Icc 0 (D.L u.1.1 u.1.2)),
      F u t = f ⟨(u.1.1, u.1.2, t), u.2.1, u.2.2, h⟩) :
    Measurable (fun p : UDom E Jset × ℝ => F p.1 (clampTo (D.L p.1.1.1 p.1.1.2) p.2)) := by
  refine measurable_clamp_comp (L := fun p : UDom E Jset => D.L p.1.1 p.1.2) hL
    (fun p => hL0 _ p.2.1 _ p.2.2) ?_
  have h := hf.comp (measurable_KDom_ofIcc (E := E) (Jset := Jset) (D := D))
  convert h using 1
  funext q
  exact hFf _ _ q.2

/-- The clamped cocycle coordinates are continuous in the parameter. -/
theorem continuous_cocycle_clamp {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hgood : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, MarkedGood D ω ρ) (u : UDom E Jset) (x y : Vertex) :
    Continuous (fun r => D.b u.1.1 u.1.2 (clampTo (D.L u.1.1 u.1.2) r) x y) :=
  continuous_clamp_comp (hgood _ u.2.1 _ u.2.2).1 ((hgood _ u.2.1 _ u.2.2).continuousOn x y)

/-- The clamped cocycle coordinates are jointly measurable. -/
theorem measurable_cocycle_clamp {E : Set Config} {Jset : Config → Set Slope} {D : MarkedVarData}
    (hL : Measurable (fun p : UDom E Jset => D.L p.1.1 p.1.2))
    (hgood : ∀ ω ∈ E, ∀ ρ ∈ Jset ω, MarkedGood D ω ρ)
    (hb : ∀ x y : Vertex, Measurable (fun q : KDom E Jset D => D.b q.1.1 q.1.2.1 q.1.2.2 x y))
    (x y : Vertex) :
    Measurable (fun p : UDom E Jset × ℝ =>
      D.b p.1.1.1 p.1.1.2 (clampTo (D.L p.1.1.1 p.1.1.2) p.2) x y) :=
  measurable_clamp_of_KDom hL (fun ω hω ρ hρ => (hgood ω hω ρ hρ).1) (hb x y)
    (F := fun u t => D.b u.1.1 u.1.2 t x y) fun _ _ _ => rfl

end VarParamGraphAux

end AhlbergHoffman.A2.PartF
