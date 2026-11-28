/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareIntervals
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistCalibration
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExist

/-!
# Isolation of jumps above a fixed threshold

One-sided limits imply that, near a given jump, every other jump is small.
This supplies rational isolating intervals for enumeration.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux
open PartB.CornerFlux
open OneSidedLimitsAux

theorem right_limit_interval {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {f : Slope → ℝ} {b ε : ℝ} (hε : 0 < ε)
    (h : Tendsto f (rightFilter μ Q J ρ) (𝓝 b)) :
    ∃ u > Chart.r ρ, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q → Chart.r q < u →
      |f q - b| < ε := by
  have he := h.eventually (Metric.ball_mem_nhds b hε)
  obtain ⟨u, hu, hq⟩ := (((nhdsGT_basis (Chart.r ρ)).comap Chart.r).inf_principal
    (Q ∩ J.arc μ)).mem_iff.mp he
  refine ⟨u, hu, fun q hqU hlo hhi => ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, Set.mem_ofPred_eq] using hq ⟨⟨hlo, hhi⟩, hqU⟩

theorem left_limit_interval {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {f : Slope → ℝ} {b ε : ℝ} (hε : 0 < ε)
    (h : Tendsto f (leftFilter μ Q J ρ) (𝓝 b)) :
    ∃ l < Chart.r ρ, ∀ q ∈ Q ∩ J.arc μ, l < Chart.r q → Chart.r q < Chart.r ρ →
      |f q - b| < ε := by
  have he := h.eventually (Metric.ball_mem_nhds b hε)
  obtain ⟨l, hl, hq⟩ := (((nhdsLT_basis (Chart.r ρ)).comap Chart.r).inf_principal
    (Q ∩ J.arc μ)).mem_iff.mp he
  refine ⟨l, hl, fun q hqU hlo hhi => ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, Set.mem_ofPred_eq] using hq ⟨⟨hlo, hhi⟩, hqU⟩

theorem limit_bound_of_interval {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {f : Slope → ℝ} {l u b ε v : ℝ} (hl : l < Chart.r ρ) (hu : Chart.r ρ < u)
    (hb : ∀ q ∈ Q ∩ J.arc μ, l < Chart.r q → Chart.r q < u → |f q - b| < ε)
    {F : Filter Slope} [F.NeBot] (hF : Tendsto Chart.r F (𝓝 (Chart.r ρ)))
    (hU : ∀ᶠ q in F, q ∈ Q ∩ J.arc μ) (hv : Tendsto f F (𝓝 v)) :
    |v - b| ≤ ε := by
  apply le_of_tendsto ((hv.sub_const b).abs)
  filter_upwards [hU, hF.eventually (Ioo_mem_nhds hl hu)] with q hq hqr
  exact (hb q hq hqr.1 hqr.2).le

theorem jump_bound_interval {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {J : Chart} {C : Canon} {O : OneSided} {ω : Config} {ρ : Slope} {x y : Vertex}
    {l u b ε : ℝ} (hl : l < Chart.r ρ) (hu : Chart.r ρ < u)
    (hb : ∀ q ∈ Q ∩ J.arc μ, l < Chart.r q → Chart.r q < u → |C.B q ω x y - b| < ε)
    (ha : ρ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J)
    (hO : OneSideSpec C (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ)
      ρ ω x y (O.Gp ρ ω x) (O.Gnp ρ ω x) (O.Bp ρ ω x y) (O.Bnp ρ ω x y) ∧
      OneSideSpec C (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ)
        ρ ω x y (O.Gm ρ ω x) (O.Gnm ρ ω x) (O.Bm ρ ω x y) (O.Bnm ρ ω x y)) :
    |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤ 2 * ε := by
  have hp : |O.Bp ρ ω x y - b| ≤ ε := by
    have := rightFilter_neBot_of_acc ha.2
    exact limit_bound_of_interval hl hu hb tendsto_chart_r_right
      (eventually_principal.mpr (fun q hq => hq) |>.filter_mono inf_le_right)
      (hO.1.1 ha.2).2.1
  have hm : |O.Bm ρ ω x y - b| ≤ ε := by
    have := leftFilter_neBot_of_acc ha.1
    exact limit_bound_of_interval hl hu hb tendsto_chart_r_left
      (eventually_principal.mpr (fun q hq => hq) |>.filter_mono inf_le_right)
      (hO.2.1 ha.1).2.1
  calc |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤
      |O.Bp ρ ω x y - b| + |b - O.Bm ρ ω x y| := abs_sub_le _ _ _
    _ ≤ 2 * ε := by rw [abs_sub_comm b]; linarith

/-- Other jumps near an accumulated slope have arbitrarily small size. -/
theorem jumps_small_near {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {J : Chart} {C : Canon} {O : OneSided} {ω : Config} {ρ : Slope} {x y : Vertex}
    (hO : ∀ t ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      OneSideSpec C (t ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J t)
        t ω x y (O.Gp t ω x) (O.Gnp t ω x) (O.Bp t ω x y) (O.Bnp t ω x y) ∧
      OneSideSpec C (t ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J t)
        t ω x y (O.Gm t ω x) (O.Gnm t ω x) (O.Bm t ω x y) (O.Bnm t ω x y))
    (hs : jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
      accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J)
    (hρ : ρ ∈ jumpSet P μ J O ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℝ, l < Chart.r ρ ∧ Chart.r ρ < u ∧
      ∀ t ∈ jumpSet P μ J O ω, l < Chart.r t → Chart.r t < u → Chart.r t ≠ Chart.r ρ →
        |O.Bp t ω x y - O.Bm t ω x y| < ε := by
  have hρacc := hs hρ
  have hρO := hO ρ ⟨hρ.1, hρ.2.1⟩ x y
  obtain ⟨l, hl, hleft⟩ := left_limit_interval (by linarith : 0 < ε / 4)
    (hρO.2.1 hρacc.1.2).2.1
  obtain ⟨u, hu, hright⟩ := right_limit_interval (by linarith : 0 < ε / 4)
    (hρO.1.1 hρacc.2).2.1
  refine ⟨l, u, hl, hu, fun t ht hlt htu hne => ?_⟩
  have htacc := hs ht
  have htO := hO t ⟨ht.1, ht.2.1⟩ x y
  rcases lt_or_gt_of_ne hne with h | h
  · have hb := jump_bound_interval (P := P) hlt h hleft ⟨htacc.1.2, htacc.2⟩ htO
    linarith
  · have hb := jump_bound_interval (P := P) h htu hright ⟨htacc.1.2, htacc.2⟩ htO
    linarith

theorem chart_coordinate_bounds_injective (hF231 : Stmt.F231)
    {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChart P μ Q J) :
    InjOn Chart.r (J.arc μ) ∧ ∀ s ∈ J.int μ,
      Chart.r J.ρl < Chart.r s ∧ Chart.r s < Chart.r J.ρr := by
  obtain ⟨h, hh⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hinj : InjOn Chart.r (J.arc μ) := by
    intro s hs t ht he
    have heh : h ⟨s, hs⟩ = h ⟨t, ht⟩ := Subtype.ext (by simpa only [hh] using he)
    exact congrArg Subtype.val (h.injective heh)
  refine ⟨hinj, fun s hs => ?_⟩
  have hsarc := J.int_subset_arc μ hs
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hb := (h ⟨s, hsarc⟩).property
  rw [hh] at hb
  have hne := PartA.slopeCCW_pairwise_ne hs.2
  exact ⟨lt_of_le_of_ne hb.1 (fun he => hne.2.1 (hinj hsarc hl he.symm)),
    lt_of_le_of_ne hb.2 (fun he => hne.1 (hinj hsarc hr he).symm)⟩

theorem exists_isolating_interval (hF231 : Stmt.F231)
    {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {C : Canon} {O : OneSided}
    (hJ : IsChart P μ Q J) {ω : Config} {ρ : Slope}
    (hO : ∀ t ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      OneSideSpec C (t ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J t)
        t ω x y (O.Gp t ω x) (O.Gnp t ω x) (O.Bp t ω x y) (O.Bnp t ω x y) ∧
      OneSideSpec C (t ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J t)
        t ω x y (O.Gm t ω x) (O.Gnm t ω x) (O.Bm t ω x y) (O.Bnm t ω x y))
    (hs : jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
      accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J)
    (hρ : ρ ∈ jumpSet P μ J O ω) :
    ∃ (x y : Vertex) (n : ℕ) (a b : ℚ), Chart.r J.ρl ≤ a ∧ a < b ∧
      (b : ℝ) ≤ Chart.r J.ρr ∧ intervalJumps P μ J O x y n a b ω = {ρ} := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, O.Bp ρ ω x y ≠ O.Bm ρ ω x y := by
    by_contra! h
    exact hρ.2.2 (funext fun x => funext fun y => h x y)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hxy))
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨l, u, hl, hu, hsmall⟩ := jumps_small_near (x := x) (y := y) hO hs hρ hε
  obtain ⟨hinj, hbds⟩ := chart_coordinate_bounds_injective hF231 hJ
  have hρbds := hbds ρ hρ.2.1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt hl hρbds.1)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min hu hρbds.2)
  have ha0 := (le_max_right l (Chart.r J.ρl)).trans ha1.le
  have hb0 := hb2.le.trans (min_le_right u (Chart.r J.ρr))
  have hab : a < b := by exact_mod_cast ha2.trans hb1
  refine ⟨x, y, n, a, b, ha0, hab, hb0, ?_⟩
  ext t
  constructor
  · intro ht
    have htjump : t ∈ jumpSet P μ J O ω := by
      refine ⟨ht.1.1, ht.1.2, ?_⟩
      intro he
      have hval := congrFun (congrFun he x) y
      have hpos := ht.2.2.2
      rw [hval, sub_self, abs_zero] at hpos
      linarith
    apply Set.mem_singleton_iff.mpr
    apply hinj (J.int_subset_arc μ ht.1.2) (J.int_subset_arc μ hρ.2.1)
    by_contra hne
    have hsm := hsmall t htjump ((le_max_left _ _).trans_lt (ha1.trans ht.2.1))
      ((ht.2.2.1.trans hb2).trans_le (min_le_left _ _)) hne
    exact (not_lt_of_ge hsm.le) ht.2.2.2
  · intro ht
    have he : t = ρ := Set.mem_singleton_iff.mp ht
    subst t
    exact ⟨⟨hρ.1, hρ.2.1⟩, ha2, hb1, hn⟩

end JumpFluxAux
end AhlbergHoffman.A2.PartF
