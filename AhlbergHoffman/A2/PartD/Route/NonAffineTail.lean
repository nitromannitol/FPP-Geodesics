/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffineTailAux
public import AhlbergHoffman.A2.PartD.Route.Wrappers
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurable
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder
public import AhlbergHoffman.A2.PartD.Route.FlowStabilization
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic

/-!
# Non-affinity tail: cell-mass limits, sandwich, interval of full label mass

The chain of weak-limit statements (the mixture limit) is not used here; its output is the hypothesis
`hconc : ConcLimit …` (`NonAffineTailAux.lean`), the last hypothesis before `δ` of every `_of` variant below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

section
variable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0))
    (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂
      ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))
      ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))))

include hP hab hGa hGb hGm hne hM hHm hH hL hBm hBH hEs hLam hl hEΛ hconc

omit hab hGa hGb hne hH hBm hBH hLam hl in
/-- **Concentration, upper side**, as the variant `_of` with the concentration limit `ConcLimit` (the output of the
chain of weak-limit statements) as the hypothesis `hconc`:
`(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] > c_a + λ₂ (c_b - c_a) + 2δ) → 0`. Otherwise
`q_m ≥ q_* > 0` along a subsequence and `hconc` gives a limit `≤ c_a + λ₂ (c_b - c_a)`, contradicting the
pointwise lower bound on the event. -/
theorem tendsto_measure_cellMass_gt_of {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ <
        cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0)}) atTop (𝓝 0) := by
  have hGmm : ∀ x k, Measurable fun ω => Gm ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm.1.1)
  refine conc_tendsto_zero_of P hP hM hGmm hHm hEs hconc hL hEΛ
    (Rs := Ioi (((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) + 2 * δ))
    (convex_Ioi _) measurableSet_Ioi ?_
  rw [closure_Ioi]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  simp only [mem_Ici, mem_Icc] at hx hx'
  linarith [hx'.2]

omit hab hGa hGb hne hH hBm hBH hLam hl in
/-- **Concentration, lower side**, as the variant `_of` with
`hconc`: the same for `M_0^{L_m}[Γ⋆, end h] < c_a + λ₁ (c_b - c_a) - 2δ`. -/
theorem tendsto_measure_cellMass_lt_of {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) <
        (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ}) atTop (𝓝 0) := by
  have hGmm : ∀ x k, Measurable fun ω => Gm ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm.1.1)
  refine conc_tendsto_zero_of P hP hM hGmm hHm hEs hconc hL hEΛ
    (Rs := Iio (((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) - 2 * δ))
    (convex_Iio _) measurableSet_Iio ?_
  rw [closure_Iio]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  simp only [mem_Iic, mem_Icc] at hx hx'
  linarith [hx'.1]

omit hab hGa hGb hne hH hBm hBH hLam hl in
/-- **The concentration claim**, as the variant `_of` with `hconc`:
`(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] ∉ J_δ) → 0` (upper and lower sides, union bound). -/
theorem tendsto_measure_cellMass_notMem_of {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∉
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_cellMass_gt_of P hP hGm M hM H hHm L hL B Es hEs Lam l₁ l₂ hEΛ hconc hδ
  have h2 := tendsto_measure_cellMass_lt_of P hP hGm M hM H hHm L hL B Es hEs Lam l₁ l₂ hEΛ hconc hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun m => zero_le) (fun m => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro p ⟨hp1, hp2⟩
  simp only [mem_Icc, not_and_or, not_le] at hp2
  rcases hp2 with h | h
  · exact Or.inr ⟨hp1, h⟩
  · exact Or.inl ⟨hp1, h⟩

end

theorem sand_order {c A gm H gp B : ℕ → ℤ × ℤ} (h1 : EndsCCW c A B) (h2 : EndsCCW A gm H)
    (h3 : EndsCCW A H B) (h4 : EndsCCW H gp B) :
    EndsCCW A gm B ∧ EndsCCW A gp B ∧ EndsCCW c gm H ∧ EndsCCW c H gp := by
  have trans := @PartB.B09.endsCCW_trans_cut
  refine ⟨trans h2 h3, ?_, ?_, ?_⟩
  · exact (trans h3.rotate.rotate h4.rotate.rotate).rotate
  · have hAHc : EndsCCW A H c := trans h3 h1.rotate
    have hHcA : EndsCCW H c A := hAHc.rotate
    exact (trans hHcA h2.rotate.rotate).rotate
  · have hHBc : EndsCCW H B c := (trans h1.rotate.rotate h3.rotate.rotate).rotate.rotate
    exact (trans h4 hHBc).rotate.rotate

theorem sand_adj_default : grid.Adj ((0 : ℤ), (0 : ℤ)) (1, 0) := by
  simp [grid, SimpleGraph.fromRel_adj]

/-- The directed edge `(x, y)` when `x ~ y`, and a fixed edge otherwise. -/
noncomputable def sandEdge (x y : ℤ × ℤ) : DirEdge :=
  open Classical in if h : grid.Adj x y then ⟨(x, y), h⟩ else ⟨((0, 0), (1, 0)), sand_adj_default⟩

theorem sandEdge_val {x y : ℤ × ℤ} (h : grid.Adj x y) : (sandEdge x y).1 = (x, y) := by
  unfold sandEdge
  simp [h]

theorem sandEdge_val_ray {ω : Config} {g : ℕ → ℤ × ℤ} {x : ℤ × ℤ} (hg : g ∈ rays ω x) {k : ℕ}
    (hk : 1 ≤ k) : (sandEdge (g (k - 1)) (g k)).1 = (g (k - 1), g k) := by
  have h := hg.2.1 (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  rw [h1] at h
  exact sandEdge_val h

/-- The pointwise good event for the sandwich (all a.s. facts used at one configuration). -/
def SandGood (Ga Gb Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (gm gp : Config → ℕ → ℤ × ℤ)
    (Kh : Config → ℕ) (ω : Config) : Prop :=
  IsMetricConfig ω ∧ Gm ω 0 ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0) ∧
    EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
    IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω) ∧
    EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0)

theorem SandGood.one_le {Ga Gb Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {gm gp : Config → ℕ → ℤ × ℤ}
    {Kh : Config → ℕ} {ω : Config} (h : SandGood Ga Gb Gm H gm gp Kh ω) : 1 ≤ Kh ω := by
  by_contra h0
  have h00 : Kh ω = 0 := by omega
  have hg := h.2.2.2.2.2.1
  rw [h00] at hg
  exact hg.2.1 rfl

theorem SandGood.ccw_ends {Ga Gb Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {gm gp : Config → ℕ → ℤ × ℤ}
    {Kh : Config → ℕ} {ω : Config} (h : SandGood Ga Gb Gm H gm gp Kh ω) :
    EndsCCW (Ga ω 0) (gm ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (gp ω) (Gb ω 0) := by
  obtain ⟨-, -, h3, h2, h4, -, -, h1⟩ := h
  exact (sand_order h1 h2 h3 h4).imp id (fun h => h.1)

theorem SandGood.flow_bounds {Ga Gb Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {gm gp : Config → ℕ → ℤ × ℤ}
    {Kh : Config → ℕ} {ω : Config} (h : SandGood Ga Gb Gm H gm gp Kh ω)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hωs : ω ∈ Ωs) {k : ℕ} (hk : Kh ω ≤ k) (N : ℕ) (U : ℤ × ℤ) :
    (flowN M Gm Ωs N ω U 0 (sandEdge (gm ω (k - 1)) (gm ω k)) : ℝ) ≤
        cellMass M (Gm ω 0) N ω U 0 (H ω 0) ∧
      cellMass M (Gm ω 0) N ω U 0 (H ω 0) ≤
        (flowN M Gm Ωs N ω U 0 (sandEdge (gp ω (k - 1)) (gp ω k)) : ℝ) := by
  have h1k := h.one_le
  obtain ⟨hω, hE0, h3, h2, h4, hgm, hgp, h1⟩ := h
  obtain ⟨-, -, hc1, hc2⟩ := sand_order h1 h2 h3 h4
  have hcoal : Coalesce (Gm ω 0) (Gm ω 0) := ⟨0, 0, fun _ => rfl⟩
  have e1 := flowN_eq_cellMass_of_isGoodRay_proof hω hωs M Gm hcoal hgm N U hk
    (sandEdge (gm ω (k - 1)) (gm ω k)) (sandEdge_val_ray hgm.1 (by omega))
  have e2 := flowN_eq_cellMass_of_isGoodRay_proof hω hωs M Gm hcoal hgp N U hk
    (sandEdge (gp ω (k - 1)) (gp ω k)) (sandEdge_val_ray hgp.1 (by omega))
  rw [e1, e2]
  exact ⟨flowOrd_cellMass_mono (Or.inr (Or.inr hc1)), flowOrd_cellMass_mono (Or.inr (Or.inr hc2))⟩

abbrev SandZ : Type := Bool × Bool × DirEdge × DirEdge

private instance sandPolishZ : PolishSpace SandZ := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace SandZ := inferInstance
  have : TopologicalSpace.SeparableSpace SandZ := inferInstance
  infer_instance

private instance sandPolishFlow : PolishSpace FlowSpace := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace FlowSpace := inferInstance
  have : TopologicalSpace.SeparableSpace FlowSpace := inferInstance
  infer_instance

theorem sand_flowLaw_fst (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ) :
    (flowLaw P M Gm Ωs N (aemeasurable_flowN_proof P hP M hM hGm hΩs N)).map Prod.fst = P := by
  unfold flowLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (aemeasurable_flowN_proof P hP M hM hGm hΩs N)]
  have : (Prod.fst ∘ fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

/-- The sandwich inequality for an abstract interval `[jlo, jhi]`, given that the cell mass leaves it
with vanishing probability on `E_*`. -/
theorem sandwich_core (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a : Plane →L[ℝ] ℝ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm (-a)) (hΩs : IsOmegaStar P Gm Ωs) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hH : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (Es : Set Config) (hEs : MeasurableSet Es)
    (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω))
    (hord : ∀ᵐ ω ∂P, EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0)) (jlo jhi : ℝ)
    (h139 : Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∉ Icc jlo jhi}) atTop (𝓝 0))
    (k : ℕ) :
    P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace))
      {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈ Icc jlo jhi} := by
  classical
  have hgood : ∀ᵐ ω ∂P, SandGood Ga Gb Gm H gm gp Kh ω := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hH, hbr, hord] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2 0, h3, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5⟩
  -- the coding of the bracketing data
  let ξ : Config → SandZ := fun ω => (decide (ω ∈ Es), decide (Kh ω ≤ k),
    sandEdge (gm ω (k - 1)) (gm ω k), sandEdge (gp ω (k - 1)) (gp ω k))
  have hξ : Measurable ξ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · refine measurable_to_bool ?_
      have : (fun ω : Config => decide (ω ∈ Es)) ⁻¹' {true} = Es := by ext ω; simp
      rw [this]; exact hEs
    · refine measurable_to_bool ?_
      have : (fun ω : Config => decide (Kh ω ≤ k)) ⁻¹' {true} = Kh ⁻¹' Iic k := by ext ω; simp
      rw [this]; exact hKh measurableSet_Iic
    · exact (measurable_of_countable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => sandEdge q.1 q.2)).comp
        ((hgm (k - 1)).prodMk (hgm k))
    · exact (measurable_of_countable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => sandEdge q.1 q.2)).comp
        ((hgp (k - 1)).prodMk (hgp k))
  let F : Set (SandZ × FlowSpace) := {q | q.1.1 = true ∧ q.1.2.1 = true ∧
    ((q.2 0 q.1.2.2.1 : unitInterval) : ℝ) ≤ jhi ∧ jlo ≤ ((q.2 0 q.1.2.2.2 : unitInterval) : ℝ)}
  have hFc : IsClosed F := by
    have hev : ∀ j : SandZ → DirEdge,
        Continuous fun q : SandZ × FlowSpace => ((q.2 0 (j q.1) : unitInterval) : ℝ) := by
      intro j
      have : Continuous fun q : SandZ × FlowSpace => (q.2 0 (j q.1)) := by
        rw [continuous_prod_of_discrete_left]
        intro z
        exact (continuous_apply (j z)).comp (continuous_apply 0)
      exact continuous_subtype_val.comp this
    have c1 : IsClosed {q : SandZ × FlowSpace | q.1.1 = true} :=
      isClosed_eq (continuous_fst.comp continuous_fst) continuous_const
    have c2 : IsClosed {q : SandZ × FlowSpace | q.1.2.1 = true} :=
      isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst)) continuous_const
    have c3 : IsClosed {q : SandZ × FlowSpace |
        ((q.2 0 q.1.2.2.1 : unitInterval) : ℝ) ≤ jhi} :=
      isClosed_le (hev fun z => z.2.2.1) continuous_const
    have c4 : IsClosed {q : SandZ × FlowSpace |
        jlo ≤ ((q.2 0 q.1.2.2.2 : unitInterval) : ℝ)} :=
      isClosed_le continuous_const (hev fun z => z.2.2.2)
    exact c1.inter (c2.inter (c3.inter c4))
  -- the marginals
  have hmapm : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact sand_flowLaw_fst P hP M hM hGm hΩs (L m)
  have hmν : (ν : Measure (Config × FlowSpace)).map Prod.fst = P := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν continuous_fst
    have h2 : (fun m => (νs m).map Prod.fst) =
        fun _ => (⟨P, inferInstance⟩ : ProbabilityMeasure Config) := by
      funext m; exact Subtype.ext (hmapm m)
    rw [h2] at h1
    exact congrArg (fun q : ProbabilityMeasure Config => (q : Measure Config))
      (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hmarg : ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (νs m : Measure (Config × FlowSpace)) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B')) := by
    intro B' hB'
    have : ∀ m, (νs m : Measure (Config × FlowSpace)) (Prod.fst ⁻¹' B') = P B' := fun m => by
      rw [← Measure.map_apply measurable_fst hB', hmapm m]
    simp only [this]
    exact tendsto_const_nhds
  have hlim := limsup_measure_le_of_common_marginal_proof P νs ν hν hmarg hξ hFc
  -- the finite-`m` inequality
  have hmain : ∀ m, P (Es ∩ {ω | Kh ω ≤ k}) ≤
      (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ F} +
        (P.prod (uniformBox (L m)))
          {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∉ Icc jlo jhi} := by
    intro m
    have hAm : MeasurableSet {q : Config × FlowSpace | (ξ q.1, q.2) ∈ F} :=
      haveI : BorelSpace (SandZ × FlowSpace) := Prod.borelSpace
      hFc.measurableSet.preimage ((hξ.comp measurable_fst).prodMk measurable_snd)
    have h1 : (νs m : Measure (Config × FlowSpace)) {q | (ξ q.1, q.2) ∈ F} =
        (P.prod (uniformBox (L m))) {p | (ξ p.1, flowN M Gm Ωs (L m) p.1 p.2) ∈ F} := by
      rw [(hνs m).choose_spec]
      unfold flowLaw
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_flowN_proof P hP M hM hGm hΩs (L m)) hAm]
      rfl
    have h2 : (P.prod (uniformBox (L m))) {p : Config × (ℤ × ℤ) | p.1 ∈ Es ∩ {ω | Kh ω ≤ k}} =
        P (Es ∩ {ω | Kh ω ≤ k}) := by
      have : {p : Config × (ℤ × ℤ) | p.1 ∈ Es ∩ {ω | Kh ω ≤ k}} =
          (Es ∩ {ω | Kh ω ≤ k}) ×ˢ (univ : Set (ℤ × ℤ)) := by ext; simp
      rw [this, Measure.prod_prod]; simp
    rw [← h2, h1]
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    have hae : ∀ᵐ p ∂(P.prod (uniformBox (L m))), SandGood Ga Gb Gm H gm gp Kh p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hgood
    filter_upwards [hae, Measure.quasiMeasurePreserving_fst.ae hΩs.ae_mem] with p hp hωs hmem
    by_cases hJ : cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∈ Icc jlo jhi
    · left
      obtain ⟨b1, b2⟩ := hp.flow_bounds M hωs hmem.2 (L m) p.2
      refine ⟨by simpa [ξ] using hmem.1, by simpa [ξ] using hmem.2, ?_, ?_⟩
      · exact b1.trans hJ.2
      · exact hJ.1.trans b2
    · right
      exact ⟨hmem.1, hJ⟩
  -- limsup
  have hle : P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ F} := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have ht := (ENNReal.tendsto_nhds_zero.1 h139) (ε : ℝ≥0∞) (by exact_mod_cast hε)
    have h3 : ∀ᶠ m in atTop, P (Es ∩ {ω | Kh ω ≤ k}) ≤
        (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ F} + ε :=
      ht.mono fun m hm => (hmain m).trans (by gcongr)
    calc P (Es ∩ {ω | Kh ω ≤ k})
        ≤ atTop.limsup (fun m => (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ F} + ε) :=
          le_limsup_of_frequently_le h3.frequently (by isBoundedDefault)
      _ = atTop.limsup (fun m => (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ F}) + ε :=
          limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ _ := by gcongr
  refine hle.trans (measure_mono_ae ?_)
  have hνgood : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), SandGood Ga Gb Gm H gm gp Kh p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hmν]; exact hgood)
  filter_upwards [hνgood, hΨa] with p hp hΨ hmemF
  obtain ⟨h1, h2, h3, h4⟩ := hmemF
  have hEs' : p.1 ∈ Es := by simpa [ξ] using h1
  have hKh' : Kh p.1 ≤ k := by simpa [ξ] using h2
  have hk1 : 1 ≤ k := le_trans hp.one_le hKh'
  have hccw := hp.ccw_ends
  have e1 := hΨ 0 (Kh p.1) (gm p.1) hp.2.2.2.2.2.1 hccw.1 k hKh'
    (sandEdge (gm p.1 (k - 1)) (gm p.1 k)) (sandEdge_val_ray hp.2.2.2.2.2.1.1 hk1)
  have e2 := hΨ 0 (Kh p.1) (gp p.1) hp.2.2.2.2.2.2.1 hccw.2 k hKh'
    (sandEdge (gp p.1 (k - 1)) (gp p.1 k)) (sandEdge_val_ray hp.2.2.2.2.2.2.1.1 hk1)
  exact ⟨hEs', hKh', by rw [← e2]; exact h4, by rw [← e1]; exact h3⟩

theorem sand_interval_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (lo hi : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → μ (Icc (lo - 2 * δ) (hi + 2 * δ)) = 1) : μ (Icc lo hi) = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_Icc]
  have hsub : (Icc lo hi)ᶜ ⊆ ⋃ n : ℕ,
      (Icc (lo - 2 * (1 / ((n : ℝ) + 1))) (hi + 2 * (1 / ((n : ℝ) + 1))))ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (lo - x) / 2 by linarith)
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
      left; linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (x - hi) / 2 by linarith)
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
      right; linarith
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  rw [prob_compl_eq_zero_iff measurableSet_Icc]
  exact h _ (by positivity)

/-- **The sandwich inequality**, as the variant `_of` with `hord` (the order `G_{-a}, G_a, G_b`) and `hconc` (the
concentration limit, so that the concentration claim holds) as extra hypotheses:
`P(E_* ∩ {K_h ≤ k}) ≤ ν(ω ∈ E_*, K_h ≤ k, Ψ ∈ J_δ)`. -/
theorem measure_le_flowLimit_sandwich_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm (-a)) (hΩs : IsOmegaStar P Gm Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0))
    (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω))
    (hord : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x))
    (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂ ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace))
      {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)} := by
  have h139 := tendsto_measure_cellMass_notMem_of P hP hGm M hM H hHm L hL B
    Es hEs Lam l₁ l₂ hEΛ hconc hδ
  exact sandwich_core P hP hGm hΩs M hM H (hH.mono fun ω h => h.2) L Es hEs νs hνs ν hν Ψ hΨa gm gp hgm hgp
    Kh hKh hbr (hord.mono fun ω h => h 0) _ _ h139 k

/-- **The support of `μ_Ψ`**, as the variant `_of` with `hord` and
`hconc` (see the sandwich inequality): if moreover `P(E_*) > 0` and `Ψ` is independent of `ω`, then
`μ_Ψ([c_a + λ₁ (c_b - c_a), c_a + λ₂ (c_b - c_a)]) = 1`. -/
theorem measure_flowLabel_interval_eq_one_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm (-a)) (hΩs : IsOmegaStar P Gm Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0))
    (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (hΨb : (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
      P.prod ((ν : Measure (Config × FlowSpace)).map Ψ))
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω))
    
    (hord : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x))
    (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂ ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) (hpos : 0 < P Es) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
      (Icc (((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) (((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))))) = 1 := by
  refine sand_interval_one _ _ _ fun δ hδ => ?_
  have hmeas : Measurable fun p : Config × FlowSpace => (p.1, Ψ p) := measurable_fst.prodMk hΨm
  have hkey : ∀ k : ℕ, P (Es ∩ {ω | Kh ω ≤ k}) ≠ 0 →
      ((ν : Measure (Config × FlowSpace)).map Ψ)
        (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)) = 1 := by
    intro k hk
    have h141 := measure_le_flowLimit_sandwich_of P hP hGm hΩs M hM H hHm hH L hL B Es hEs
      Lam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨa gm gp hgm hgp Kh hKh hbr hord hconc hδ k
    have hE : MeasurableSet (Es ∩ {ω | Kh ω ≤ k}) := hEs.inter (hKh measurableSet_Iic)
    have hnu : (ν : Measure (Config × FlowSpace)) {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)} =
        P (Es ∩ {ω | Kh ω ≤ k}) * ((ν : Measure (Config × FlowSpace)).map Ψ)
          (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)) := by
      rw [← Measure.prod_prod, ← hΨb, Measure.map_apply hmeas (hE.prod measurableSet_Icc)]
      congr 1
      ext p
      simp [and_assoc]
    rw [hnu] at h141
    refine le_antisymm prob_le_one ?_
    by_contra hb
    push Not at hb
    exact absurd h141 (not_le.2 ((ENNReal.mul_lt_mul_iff_right hk (measure_ne_top _ _)).2 hb |>.trans_eq (mul_one _)))
  by_contra hall
  have hnone : ∀ k : ℕ, P (Es ∩ {ω | Kh ω ≤ k}) = 0 := fun k => by_contra fun h => hall (hkey k h)
  have hsub : Es ⊆ ⋃ k : ℕ, Es ∩ {ω | Kh ω ≤ k} := fun x hx =>
    mem_iUnion.2 ⟨Kh x, hx, show Kh x ≤ Kh x from le_rfl⟩
  have : P Es = 0 := measure_mono_null hsub (measure_iUnion_null hnone)
  exact hpos.ne' this

end AhlbergHoffman.A2.PartD
