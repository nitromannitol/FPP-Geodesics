/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.VelocityParallelUClasses
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartE.Route.EndsOrder
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# The pocket of the marked crossing: lattice data and the planar step

The proofs of the pocket in `PartE` (`PartE.endsOrder_*`) are reused. The curve
`Λ_m` is the line of the two simple rays `g_m^+`, `g_m^-` (disjoint, joined by the crossed edge), both with the single
direction `u_ρ`: the direction of a ray calibrated by `b_{ρ,u}` is in the contact arc, which is
`{u_ρ}` for the smooth slope. The planar steps are those of `PartE` for the line `pocketLineOfRays`, which is `Λ_m`
shifted by one index.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

section Planar

variable {gp gm : ℕ → ℤ × ℤ} {Λ : ℤ → ℤ × ℤ}

theorem pocketLine_eq_shift (hdisj : Disjoint (Set.range gp) (Set.range gm))
    (hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat) :
    Λ = fun k => PartE.pocketLineOfRays gp gm (k + 1) := by
  have hne : gp 1 ≠ gm 0 := fun h => Set.disjoint_left.1 hdisj ⟨1, rfl⟩ ⟨0, h.symm⟩
  funext k
  rw [PartE.pocketLineOfRays_comp_succ_of_ne hne k, hΛ]

theorem pocketLine_range_subset (hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat)
    {w : ℤ × ℤ} (hp : w ∉ Set.range gp) (hm : w ∉ Set.range gm) : w ∉ Set.range Λ := by
  rintro ⟨k, rfl⟩
  rw [hΛ k] at hp hm
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk] at hm
    exact hm ⟨_, rfl⟩
  · rw [ite_eq_right hk] at hp
    exact hp ⟨_, rfl⟩

/-- The pocket is thin: planar part, for the line `Λ` of two rays with the single direction `u`. -/
theorem pocket_thin_of_ref (hgp : Planar.IsRay Planar.squareLattice gp) (hgm : Planar.IsRay Planar.squareLattice gm)
    (hadj : Planar.squareLattice.Adj (gp 0) (gm 0)) (hdisj : Disjoint (Set.range gp) (Set.range gm))
    (hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat) {u : Plane} (hu : ‖u‖ = 1)
    (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u}) {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (hzu : u ∉ dir z) (hzl : ∀ᶠ k in atTop, Planar.IsLeftOf Λ (z k)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ w : ℤ × ℤ, Planar.IsRightOf Λ w → R ≤ ‖toPlane w‖ → ‖(‖toPlane w‖)⁻¹ • toPlane w - u‖ < ε := by
  have hΛ' := pocketLine_eq_shift hdisj hΛ
  subst hΛ'
  simp only [PartE.isLeftOf_comp_add_iff] at hzl
  obtain ⟨R, hR⟩ := PartE.endsOrder_thin_of_ref hgp hgm hadj hdisj hu hdp hdm hz hzu hzl ε hε
  exact ⟨R, fun w hw hRw => hR w ((PartE.isRightOf_comp_add_iff _ 1 w).1 hw) hRw⟩

/-- A path to infinity avoiding `u` and not on the right of the line is eventually on its left. -/
theorem pocket_eventually_left_of_notRight (hline : Planar.IsLine Planar.squareLattice Λ)
    (hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat) {u : Plane}
    (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u}) {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (hzu : u ∉ dir z) (hnr : ∀ᶠ k in atTop, ¬ Planar.IsRightOf Λ (z k)) :
    ∀ᶠ k in atTop, Planar.IsLeftOf Λ (z k) := by
  filter_upwards [PartE.eventually_notMem_range_of_dir hdp hz hzu,
    PartE.eventually_notMem_range_of_dir hdm hz hzu, hnr] with k h1 h2 h3
  exact (Planar.isLeftOf_or_isRightOf hline (pocketLine_range_subset hΛ h1 h2)).resolve_right h3

/-- Every path to infinity avoiding `u` is eventually on the left of the line, given one that is. -/
theorem pocket_eventually_left (hgp : Planar.IsRay Planar.squareLattice gp) (hgm : Planar.IsRay Planar.squareLattice gm)
    (hadj : Planar.squareLattice.Adj (gp 0) (gm 0)) (hdisj : Disjoint (Set.range gp) (Set.range gm))
    (hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat) {u : Plane} (hu : ‖u‖ = 1)
    (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u}) {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (hzu : u ∉ dir z) (hzl : ∀ᶠ k in atTop, Planar.IsLeftOf Λ (z k)) {c : ℕ → ℤ × ℤ}
    (hc : Tendsto c atTop cofinite) (hcu : u ∉ dir c) : ∀ᶠ n in atTop, Planar.IsLeftOf Λ (c n) := by
  have hΛ' := pocketLine_eq_shift hdisj hΛ
  subst hΛ'
  simp only [PartE.isLeftOf_comp_add_iff] at hzl ⊢
  exact PartE.endsOrder_eventually_isLeftOf hgp hgm hadj hdisj hu hdp hdm hz hzu hzl hc hcu

end Planar

/-- A path with velocity `-(c u)` read as a path to infinity avoiding `u`. -/
theorem ref_path_data {x : ℕ → ℤ × ℤ} {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (x n)) atTop (𝓝 (-(c • u)))) :
    Tendsto x atTop cofinite ∧ u ∉ dir x := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hw : -(c • u) ≠ 0 := by
    rw [neg_ne_zero]
    exact smul_ne_zero hc.ne' hu0
  obtain ⟨h1, h2⟩ := PartE.endsOrder_unitDir_tendsto hw hv
  refine ⟨PartE.endsOrder_tendsto_cofinite h2, PartE.endsOrder_notMem_dir_of_tendsto h1 ?_⟩
  have hn : ‖-(c • u)‖ = c := by
    rw [norm_neg, norm_smul, hu, Real.norm_of_nonneg hc.le, mul_one]
  rw [hn, smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  intro h
  have h2 : u + u = 0 := by
    nth_rewrite 1 [h]
    exact neg_add_cancel u
  rw [← two_smul ℝ u] at h2
  exact hu0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The contact direction of a slope of the chart arc points upwards. -/
theorem smoothDir_pos {μ : PlaneNorm} {J : Chart} {ρ : Slope} {u : Plane} (hC1 : J.C1 μ)
    (hρ : ρ ∈ J.arc μ) (hu : IsSmoothDir μ ρ u) : 0 < u 1 := by
  obtain ⟨c, hc, w, hw, hcontact, hcone⟩ := hC1
  have hmem : u ∈ contactArc μ ρ := by rw [hu]; rfl
  have h := hcone u hmem.1 (hcontact ρ hρ u hmem)
  have h0 : 0 ≤ 2 * sJ * |u 0| := by unfold sJ; positivity
  linarith

theorem inner_toPlane_zero_one (v : Plane) : inner ℝ v (toPlane (0, 1)) = v 1 := by
  simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two]

/-- Tight edge equalities telescope to calibration from the initial vertex. -/
theorem calibration_of_tight' {ω : Config} {B : Cocycle} (hadd : Additive B) {g : Ray}
    (hg : TightFor ω B g) (n : ℕ) : B (g 0) (g n) = (passageTime ω (g 0) (g n) : ℝ) := by
  induction n with
  | zero => rw [hadd.self, Shape.passageTime_self, NNReal.coe_zero]
  | succ n ih =>
    rw [hadd _ (g n), ih, hg.2 n, R418.passageTime_ray_add hg.1 (Nat.zero_le n) (Nat.le_succ n)]

/-- Calibrated rays with a linear asymptote at a smooth supporting slope have the contact direction. -/
theorem dir_subset_of_tight {μ : PlaneNorm} {ω : Config} (hmet : IsMetricConfig ω)
    (hU : R418.UniformShape μ ω) {ρ : Slope} (hsupp : IsSupporting μ ρ) {u : Plane}
    (hsm : IsSmoothDir μ ρ u) {B : Cocycle} (hadd : Additive B)
    (hlin : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
      |B 0 z - ρ (toPlane z)| ≤ ε * ‖toPlane z‖)
    {x : Vertex} {g : Ray} (hg : g ∈ tightRaysFrom ω B x) : dir g ⊆ {u} := by
  have hr : g ∈ rays ω x := by simpa only [hg.1] using hg.2.1
  have ha : R418.AsympLinearTo (B 0) ρ := by
    rw [R418.AsympLinearTo, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hlin (ε / 2) (by positivity)
    filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually_ge_atTop N,
      R418.tendsto_norm_toPlane_cofinite.eventually_gt_atTop 0] with z hz hpos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le)]
    exact ((div_le_iff₀ hpos).mpr (hN z hz)).trans_lt (by linarith)
  have hdir := R418.Exist.isDirectedIn_of_calibrated hU hsupp
    (R418.isRay_injective_of_pos hmet.1 hr.2) hadd (calibration_of_tight' hadd hg.2) ha
  intro v hv
  have hv' := R418.Sector.mem_of_mem_dir (Convex.isCompact_contactArc (μ := μ.1) ρ).isClosed hdir hv
  have : v ∈ contactArc μ ρ := hv'
  rw [hsm] at this
  exact this

/-- The lattice data of the pocket of the `m`-th crossed edge: the rays `g_m^±` are simple rays with the single
direction `u`, disjoint, with adjacent roots, and `u` points upwards. -/
theorem ae_marked_pocket_data (hF828 : Stmt.F828) (hF747 : Stmt.F747) (hF711 : Stmt.F711)
    (hF744 : Stmt.F744)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (hG : IsMarkedGraph P μ C J O Ms Xb D G) :
    ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m : ℤ) (u : Plane),
        IsSmoothDir μ ξ.ρ u →
        Planar.IsRay Planar.squareLattice (markedRightRay C J O D G ξ m hl) ∧
        Planar.IsRay Planar.squareLattice (markedLeftRay C J O D G ξ m hu) ∧
        Planar.squareLattice.Adj (markedRightRay C J O D G ξ m hl 0) (markedLeftRay C J O D G ξ m hu 0) ∧
        Disjoint (Set.range (markedRightRay C J O D G ξ m hl)) (Set.range (markedLeftRay C J O D G ξ m hu)) ∧
        ‖u‖ = 1 ∧ 0 < u 1 ∧ dir (markedRightRay C J O D G ξ m hl) ⊆ {u} ∧
        dir (markedLeftRay C J O D G ξ m hu) ⊆ {u} := by
  filter_upwards [hF828 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0, hF711 P hP hμ hQ hC hJ hO Ms Xb D hD,
    hF744 P hP hμ hQ hC hJ hO Ms Xb D hD, ae_isMetricConfig P hP,
    PartA.ae_uniformShape_of_assumptionA2 P hP hμ] with ω h828 h747 h711 h744 hmet hU
  intro ξ hω hξ hl hu m u hsm
  subst hω
  obtain ⟨hdisj, -, -⟩ := h828 ξ rfl hξ hl hu
  have hρ := hξ.2.1
  have hρint : ξ.ρ ∈ J.int μ := hρ.1.2.1
  have hsupp : IsSupporting μ ξ.ρ := hρint.1
  have htw := ξ.time_window
  have hupos : 0 < u 1 := smoothDir_pos hJ.2.2.2.2.2.1 ⟨hρint.1, Or.inr (Or.inr hρint.2)⟩ hsm
  have hunit : ‖u‖ = 1 := by
    have : u ∈ contactArc μ ξ.ρ := by rw [hsm]; rfl
    exact this.1
  -- the two tight rays
  have hmin := tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl
  have hmax := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu
  have hI1 : tMinus C J O ξ.ω ξ.ρ ξ.t hl ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
    ⟨hmin.2.1, hmin.2.2.trans htw.2.le⟩
  have hI2 : tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
    ⟨htw.1.le.trans hmax.2.1, hmax.2.2⟩
  have hlin : ∀ v ∈ Icc 0 (D.L ξ.ω ξ.ρ), ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
      |D.b ξ.ω ξ.ρ v 0 z - ξ.ρ (toPlane z)| ≤ ε * ‖toPlane z‖ := by
    intro v hv ε hε
    obtain ⟨N, hN⟩ := (h744 ξ.ρ hρ v hv 0).1 ε hε
    exact ⟨N, fun z hz => by simpa only [zero_add] using hN z hz⟩
  have hgp := (h747 ξ.ρ hρ _ hmin.1 (markedXPlus D ξ m)).2.1
  have hgm := (h747 ξ.ρ hρ _ hmax.1 (markedXMinus D ξ m)).2.1
  refine ⟨Glue.isRay_planar hmet.1 hgp.2.1.2, Glue.isRay_planar hmet.1 hgm.2.1.2, ?_, (hdisj m m).symm,
    hunit, hupos, ?_, ?_⟩
  · exact (Separation.adj_corner (markedAt D ξ m).q (markedAt D ξ m).i).symm
  · exact dir_subset_of_tight hmet hU hsupp hsm (h711 ξ.ρ hρ _ hI1).1 (hlin _ hI1) hgp
  · exact dir_subset_of_tight hmet hU hsupp hsm (h711 ξ.ρ hρ _ hI2).1 (hlin _ hI2) hgm

/-- A fact about the environment of the states of `Σ_var` that holds for almost every environment holds
`P_+`-almost surely (the environment marginal of `M_var` is absolutely continuous). -/
theorem ae_markedPlus_of_ae_env {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hSg : NullMeasurableSet (markedSigma P μ J O Ms Xb D) M)
    (hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P)
    {Q : MarkedState D → Prop}
    (h : ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D → Q ξ) :
    ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), Q ξ := by
  have h1 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSigma P μ J O Ms Xb D :=
    ae_restrict_mem₀ hSg
  have h2' : ∀ᵐ ω ∂(Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M)),
      ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D → Q ξ := hac.ae_le h
  have h2 := ae_of_ae_map (measurable_markedState_env D).aemeasurable h2'
  refine cond_absolutelyContinuous.ae_le ?_
  filter_upwards [h1, h2] with ξ hξ hQ
  exact hQ ξ rfl hξ

/-- The environment marginal of `M_var` is absolutely continuous with respect to `P`. -/
theorem env_absolutelyContinuous_of_le {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)} {f : Config → ℝ≥0∞}
    (h : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≤ P.withDensity f) :
    Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
  (Measure.absolutelyContinuous_of_le h).trans (withDensity_absolutelyContinuous _ _)

/-- The limit of the crossing sequence is unique. -/
theorem hasMarkedVelocity_unique {D : MarkedVarData} {ξ : MarkedState D} {v w : Plane}
    (hv : HasMarkedVelocity D ξ v) (hw : HasMarkedVelocity D ξ w) : v = w :=
  tendsto_nhds_unique hv.1 hw.1

/-- `Σ_var^+` is null-measurable for `M_var`, from the measurable velocity. -/
theorem nullMeasurableSet_markedSigmaPlus {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hSg : NullMeasurableSet (markedSigma P μ J O Ms Xb D) M) {V : MarkedState D → Plane}
    (hVae : AEMeasurable V (markedMeasure P μ J O Ms Xb D M))
    (hVv : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), HasMarkedVelocity D ξ (V ξ)) :
    NullMeasurableSet (markedSigmaPlus P μ J O Ms Xb D) (markedMeasure P μ J O Ms Xb D M) := by
  have hSg' : NullMeasurableSet (markedSigma P μ J O Ms Xb D) (markedMeasure P μ J O Ms Xb D M) :=
    hSg.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hf : AEMeasurable (fun ξ => inner ℝ (V ξ) (toPlane (0, 1))) (markedMeasure P μ J O Ms Xb D M) :=
    (continuous_id.inner (continuous_const (y := toPlane (0, 1)))).measurable.comp_aemeasurable hVae
  have hT : NullMeasurableSet {ξ | 0 < inner ℝ (V ξ) (toPlane (0, 1))}
      (markedMeasure P μ J O Ms Xb D M) := hf.nullMeasurable measurableSet_Ioi
  refine (hSg'.inter hT).congr ?_
  filter_upwards [hVv] with ξ h
  refine propext ⟨fun ⟨h1, h2⟩ => ⟨h1, V ξ, h, h2⟩, fun ⟨h1, v, hv, hpos⟩ => ⟨h1, ?_⟩⟩
  show 0 < inner ℝ (V ξ) (toPlane (0, 1))
  rw [← hasMarkedVelocity_unique hv h]
  exact hpos

/-- `P_+`-almost surely the velocity exists, is a positive multiple of every upward contact direction. -/
theorem ae_markedPlus_velocity {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hSg : NullMeasurableSet (markedSigma P μ J O Ms Xb D) M) {V : MarkedState D → Plane}
    (hVae : AEMeasurable V (markedMeasure P μ J O Ms Xb D M))
    (hVv : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), HasMarkedVelocity D ξ (V ξ))
    (h811 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∀ v : Plane, HasMarkedVelocity D ξ v →
      ∀ u : Plane, IsSmoothDir μ ξ.ρ u → v = inner ℝ v u • u) :
    ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ξ ∈ markedSigma P μ J O Ms Xb D ∧
      ∀ u : Plane, IsSmoothDir μ ξ.ρ u → 0 < u 1 →
        ∃ c : ℝ, 0 < c ∧ HasMarkedVelocity D ξ (c • u) := by
  have hmem : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ξ ∈ markedSigmaPlus P μ J O Ms Xb D :=
    ae_cond_mem₀ (nullMeasurableSet_markedSigmaPlus hSg hVae hVv)
  filter_upwards [hmem, cond_absolutelyContinuous.ae_le h811] with ξ hξ h
  obtain ⟨hSgξ, v, hv, hpos⟩ := hξ
  refine ⟨hSgξ, fun u hu hu1 => ⟨inner ℝ v u, ?_, ?_⟩⟩
  · have e : v 1 = inner ℝ v u * u 1 := by
      have := congrArg (fun w : Plane => w 1) (h v hv u hu)
      simpa using this
    rw [inner_toPlane_zero_one, e] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).2 hu1
  · rw [← h v hv u hu]
    exact hv

end MarkedCoalescenceAux

end AhlbergHoffman.A2.PartF
