/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.BoxWeight.Basic
public import AhlbergHoffman.A2.PartE.Infra.CurrentFibre
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.DriftSmall
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable

/-!
# The box-weight bounds and the integrability of `f`

Bounds for the first step of the gap-emptiness theorem.

* `driftBox_boxWeight_eq_edgeBoxWeight`: the `boxWeight ω R` of `PartE.Core` is `edgeBoxWeight R ω`, so that
  the passage-time bound, the fibre bound and the `L²` bound of `Infra/BoxWeight` and `Infra/CurrentFibre`
  apply;
* `abs_driftObservable_le_route`: `|f(χ)| ≤ 2 T(x̃_0^-, x̃_{-1}^-) ≤ 2 W_{K_2}(ω)` on `Σ_cross`;
* `map_env_crossMeasure_le_route`: the environment marginal of `M` has density at most `4 W_{K_1}`;
* `memLp_two_boxWeight_route`: `W_{K_R} ∈ L²(P)`;
* `aemeasurable_driftObservable_route`: `f` is Borel on the space of crossing states;
* `integrable_driftObservable_route`: `f ∈ L¹(P_+)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The bridge `boxWeight ω R = edgeBoxWeight R ω` -/

/-- Membership in the box in terms of the sup norm. -/
private theorem driftBox_mem_box_iff {R : ℕ} {x : ℤ × ℤ} :
    x ∈ Shape.box R ↔ max |x.1| |x.2| ≤ (R : ℤ) := by
  simp only [Shape.box, Finset.mem_product, Finset.mem_Icc, max_le_iff, abs_le]

/-- The horizontal edge `{x, x + (1, 0)}` lies in `E(K_R)` iff both endpoints lie in `K_R`. -/
private theorem driftBox_isBoxEdge_hEdge_iff {R : ℕ} {x : ℤ × ℤ} :
    PartB.IsBoxEdge R (hEdge x) ↔ x ∈ Shape.box R ∧ x + (1, 0) ∈ Shape.box R := by
  unfold PartB.IsBoxEdge
  have h : ((hEdge x : Edge) : Sym2 (ℤ × ℤ)) = s(x, x + (1, 0)) := rfl
  rw [h]
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, driftBox_mem_box_iff]

/-- The vertical edge `{x, x + (0, 1)}` lies in `E(K_R)` iff both endpoints lie in `K_R`. -/
private theorem driftBox_isBoxEdge_vEdge_iff {R : ℕ} {x : ℤ × ℤ} :
    PartB.IsBoxEdge R (vEdge x) ↔ x ∈ Shape.box R ∧ x + (0, 1) ∈ Shape.box R := by
  unfold PartB.IsBoxEdge
  have h : ((vEdge x : Edge) : Sym2 (ℤ × ℤ)) = s(x, x + (0, 1)) := rfl
  rw [h]
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, driftBox_mem_box_iff]

private theorem driftBox_hEdge_injective : Function.Injective hEdge := by
  intro x y h
  have h' : s(x, x + (1, 0)) = s(y, y + (1, 0)) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · have := congrArg Prod.fst h1
    have := congrArg Prod.fst h2
    simp only [Prod.fst_add] at *
    omega

private theorem driftBox_vEdge_injective : Function.Injective vEdge := by
  intro x y h
  have h' : s(x, x + (0, 1)) = s(y, y + (0, 1)) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · have := congrArg Prod.snd h1
    have := congrArg Prod.snd h2
    simp only [Prod.snd_add] at *
    omega

private theorem driftBox_hEdge_ne_vEdge (x y : ℤ × ℤ) : hEdge x ≠ vEdge y := by
  intro h
  have h' : s(x, x + (1, 0)) = s(y, y + (0, 1)) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at h'
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h1 h2 <;> omega

/-- Every edge of `ℤ²` is a horizontal or a vertical edge `{x, x + e}`. -/
private theorem driftBox_edge_cases (e : Edge) :
    (∃ x, e = hEdge x) ∨ ∃ x, e = vEdge x := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ p q =>
    have h : grid.Adj p q := he
    rw [grid, SimpleGraph.fromRel_adj] at h
    obtain ⟨-, h | h⟩ := h
    · rcases h with h | h
      · left
        refine ⟨p, Subtype.ext ?_⟩
        show s(p, q) = s(p, p + (1, 0))
        rw [h]
      · right
        refine ⟨p, Subtype.ext ?_⟩
        show s(p, q) = s(p, p + (0, 1))
        rw [h]
    · rcases h with h | h
      · left
        refine ⟨q, Subtype.ext ?_⟩
        show s(p, q) = s(q, q + (1, 0))
        rw [h, Sym2.eq_swap]
      · right
        refine ⟨q, Subtype.ext ?_⟩
        show s(p, q) = s(q, q + (0, 1))
        rw [h, Sym2.eq_swap]

/-- The box weight `W_{K_R}(ω)` of `PartE.Core` is `edgeBoxWeight R ω`. -/
theorem driftBox_boxWeight_eq_edgeBoxWeight (ω : Config) (R : ℕ) :
    boxWeight ω R = edgeBoxWeight R ω := by
  classical
  have h1 : boxWeight ω R =
      ∑ x ∈ (Shape.box R).filter (fun x => x + (1, 0) ∈ Shape.box R), (ω (hEdge x) : ℝ) +
        ∑ x ∈ (Shape.box R).filter (fun x => x + (0, 1) ∈ Shape.box R), (ω (vEdge x) : ℝ) := by
    unfold boxWeight
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hdisj : Disjoint
      (((Shape.box R).filter (fun x => x + (1, 0) ∈ Shape.box R)).image hEdge)
      (((Shape.box R).filter (fun x => x + (0, 1) ∈ Shape.box R)).image vEdge) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 he'
    exact driftBox_hEdge_ne_vEdge x y hy.symm
  have hset : ((Shape.box R).filter (fun x => x + (1, 0) ∈ Shape.box R)).image hEdge ∪
      ((Shape.box R).filter (fun x => x + (0, 1) ∈ Shape.box R)).image vEdge =
        (finite_isBoxEdge R).toFinset := by
    ext e
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_ofPred_eq]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact driftBox_isBoxEdge_hEdge_iff.2 hx
      · exact driftBox_isBoxEdge_vEdge_iff.2 hx
    · intro he
      rcases driftBox_edge_cases e with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨x, driftBox_isBoxEdge_hEdge_iff.1 he, rfl⟩
      · exact Or.inr ⟨x, driftBox_isBoxEdge_vEdge_iff.1 he, rfl⟩
  rw [h1, edgeBoxWeight_eq_sum, ← hset, Finset.sum_union hdisj,
    Finset.sum_image (f := fun e : Edge => (ω e : ℝ)) (fun x _ y _ h => driftBox_hEdge_injective h),
    Finset.sum_image (f := fun e : Edge => (ω e : ℝ)) (fun x _ y _ h => driftBox_vEdge_injective h)]

/-- The weight `W_{K_R}` is nonnegative. -/
private theorem driftBox_boxWeight_nonneg (ω : Config) (R : ℕ) : 0 ≤ boxWeight ω R := by
  rw [driftBox_boxWeight_eq_edgeBoxWeight, edgeBoxWeight_eq_sum]
  exact Finset.sum_nonneg fun e _ => NNReal.coe_nonneg _

/-! ### The pointwise bound -/

/-- **The pointwise bound:** for every state of `Σ_cross`,
`|f(χ)| ≤ 2 T(x̃_0^-, x̃_{-1}^-) ≤ 2 W_{K_2}(ω)`. -/
theorem abs_driftObservable_le_route (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) :
    |driftObservable D ξ| ≤ 2 * (passageTime ξ.ω (xMinus D ξ 0) (xMinus D ξ (-1)) : ℝ) ∧
      (passageTime ξ.ω (xMinus D ξ 0) (xMinus D ξ (-1)) : ℝ) ≤ boxWeight ξ.ω 2 := by
  obtain ⟨hq, hωΩ, -⟩ := hξ
  have hpath := hΩ.path ξ.ω hωΩ
  have hbox := xMinus_mem_box_route (D := D) hq
  have ht : ξ.t ∈ Ioo 0 (D.L ξ.ω) := ξ.time_window
  have htIcc : ξ.t ∈ Icc 0 (D.L ξ.ω) := Ioo_subset_Icc_self ht
  have hup := D.tUpper_mem ξ.ω htIcc
  have hmemU : D.tUpper ξ.ω ξ.t htIcc ∈ Icc 0 (D.L ξ.ω) := ⟨ht.1.le.trans hup.2.1, hup.2.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (D.L ξ.ω) := ⟨le_rfl, hpath.length_pos.le⟩
  have d1 := hpath.dominated _ hmemU (xMinus D ξ 0) (xMinus D ξ (-1))
  have d2 := hpath.dominated 0 h0 (xMinus D ξ 0) (xMinus D ξ (-1))
  rw [abs_le] at d1 d2
  refine ⟨?_, ?_⟩
  · have hdef : driftObservable D ξ =
        D.b ξ.ω (D.tUpper ξ.ω ξ.t htIcc) (xMinus D ξ 0) (xMinus D ξ (-1)) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-1)) := rfl
    rw [hdef, abs_le]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2]
  · rw [driftBox_boxWeight_eq_edgeBoxWeight]
    refine passageTime_le_edgeBoxWeight ?_ ?_
    · exact (driftBox_mem_box_iff.1 hbox.1).trans (by norm_num)
    · exact driftBox_mem_box_iff.1 hbox.2

/-! ### The fibre bound -/

/-- **The fibre bound:** the environment marginal of `M`
has density at most `4 W_{K_1}` with respect to `P`. -/
theorem map_env_crossMeasure_le_route (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {Ω : Set Config} :
    (crossMeasure P D Ω).map (fun ξ : CrossState D => ξ.ω) ≤
      P.withDensity (fun ω => ENNReal.ofReal (4 * boxWeight ω 1)) := by
  have hle := currentMeasure_map_env_le P hD.family hD.path
  have h1 : (crossMeasure P D Ω).map (fun ξ : CrossState D => ξ.ω) ≤
      (currentMeasure P D.L D.b).map (crossingEnvironment D.L D.b) :=
    Measure.map_mono Measure.restrict_le_self measurable_crossingEnvironment
  have heq : (fun ω => ENNReal.ofReal (4 * boxWeight ω 1)) =
      (4 : ℝ≥0∞) • (fun ω => ENNReal.ofReal (edgeBoxWeight 1 ω)) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, driftBox_boxWeight_eq_edgeBoxWeight]
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [heq, withDensity_smul' _ _ (by simp)]
  exact h1.trans hle

/-! ### The `L²` bound -/

/-- **The `L²` bound:** `W_{K_R} ∈ L²(P)`. -/
theorem memLp_two_boxWeight_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (R : ℕ) : MemLp (fun ω => boxWeight ω R) 2 P := by
  have h : (fun ω => boxWeight ω R) = edgeBoxWeight R :=
    funext fun ω => driftBox_boxWeight_eq_edgeBoxWeight ω R
  rw [h]
  exact memLp_two_edgeBoxWeight hP R

/-! ### Measurability of the observable -/

/-- A cocycle coordinate at a Borel parameter and Borel vertices is Borel. -/
private theorem driftBox_measurable_eval {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {u : CrossState D → ℝ} (hu : Measurable u)
    {x y : CrossState D → Vertex} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ξ : CrossState D => D.b ξ.ω (u ξ) (x ξ) (y ξ)) := by
  have hm : Measurable (fun q : CrossState D × (Vertex × Vertex) => D.b q.1.ω (u q.1) q.2.1 q.2.2) :=
    measurable_from_prod_countable_left fun p =>
      (hD.family.coordinate_measurable p.1 p.2).comp ((crossMeas_measurable_ω D).prodMk hu)
  exact hm.comp (measurable_id.prodMk (hx.prodMk hy))

/-- The observable `f` is Borel on the space of crossing states. -/
private theorem driftBox_measurable_driftObservable {P : Measure Config} [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) : Measurable (driftObservable D) := by
  have hside := (measurable_sideRay_route hD hG false).1
  have hx0 := crossMeas_measurable_xMinus hD 0
  have hx1 := crossMeas_measurable_xMinus hD (-1)
  have h1 := driftBox_measurable_eval hD hside hx0 hx1
  have h2 := driftBox_measurable_eval hD (u := fun _ => (0 : ℝ)) measurable_const hx0 hx1
  exact h1.sub h2

/-- **Measurability of the observable:** `f` is almost
everywhere measurable for `P_+`. -/
theorem aemeasurable_driftObservable_route (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} {u : Plane} :
    AEMeasurable (driftObservable D) (plusMeasure P D Ω u) :=
  (driftBox_measurable_driftObservable hD hG).aemeasurable

/-! ### Integrability of `f` -/

/-- **Integrability of `f`:** `f ∈ L¹(P_+)`. -/
theorem integrable_driftObservable_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} (hG : IsContourGraph P Ga Gb D G)
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane} :
    Integrable (driftObservable D) (plusMeasure P D Ω u) := by
  have hmeas := driftBox_measurable_driftObservable hD hG
  have hW1 : MemLp (fun ω => 4 * boxWeight ω 1) 2 P :=
    (memLp_two_boxWeight_route P hP 1).const_mul 4
  have hW2 : MemLp (fun ω => boxWeight ω 2) 2 P := memLp_two_boxWeight_route P hP 2
  have hW0 : (0 : Config → ℝ) ≤ fun ω => 4 * boxWeight ω 1 := fun ω =>
    mul_nonneg (by norm_num) (driftBox_boxWeight_nonneg ω 1)
  have hfib : (crossMeasure P D Ω).map (fun ξ : CrossState D => ξ.ω) ≤
      (1 : ℝ≥0∞) • P.withDensity (fun ω => ENNReal.ofReal (4 * boxWeight ω 1)) := by
    rw [one_smul]
    exact map_env_crossMeasure_le_route P hD
  have hint : Integrable (fun ξ : CrossState D => boxWeight ξ.ω 2) (crossMeasure P D Ω) :=
    integrable_comp_of_fibre_bound (π := fun ξ : CrossState D => ξ.ω) (crossMeas_measurable_ω D)
      ENNReal.one_ne_top hW1 hW2 hW0 hfib
  have hcs : MeasurableSet (crossSet D Ω) := crossMeas_measurableSet_crossSet hD hΩ
  have hcross : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω := ae_restrict_mem hcs
  have hae : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ‖driftObservable D ξ‖ ≤ 2 * boxWeight ξ.ω 2 := by
    have hac : plusMeasure P D Ω u ≪ crossMeasure P D Ω := cond_absolutelyContinuous
    filter_upwards [hac.ae_le hcross] with ξ hξ
    have h := abs_driftObservable_le_route P hΩ hξ
    rw [Real.norm_eq_abs]
    linarith [h.1, h.2]
  have hint' : Integrable (fun ξ : CrossState D => 2 * boxWeight ξ.ω 2) (plusMeasure P D Ω u) := by
    unfold plusMeasure ProbabilityTheory.cond
    by_cases h0 : crossMeasure P D Ω (plusSet D Ω u) = 0
    · rw [Measure.restrict_eq_zero.2 h0, smul_zero]
      exact integrable_zero_measure
    · exact ((hint.const_mul 2).mono_measure Measure.restrict_le_self).smul_measure
        (ENNReal.inv_ne_top.2 h0)
  exact hint'.mono' hmeas.aestronglyMeasurable hae

end AhlbergHoffman.A2.PartE
