/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.FamilyBusemannAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux

/-!
# Calibration of the one-sided limits

Additivity, domination, rayhood, tightness and
compatibility pass to the limits specified by `IsOneSided`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace OneSidedLimitsAux

theorem rightFilter_neBot_of_acc {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ accRight μ D Q J) : (rightFilter μ Q J ρ).NeBot := by
  apply ((nhdsGT_basis (Chart.r ρ)).comap Chart.r).inf_principal_neBot_iff.mpr
  intro b hb
  obtain ⟨q, hq, hlo, hhi⟩ := hρ.2.2 (b - Chart.r ρ) (sub_pos.mpr hb)
  exact ⟨q, ⟨hlo, by linarith⟩, hq⟩

theorem leftFilter_neBot_of_acc {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ accLeft μ D Q J) : (leftFilter μ Q J ρ).NeBot := by
  apply ((nhdsLT_basis (Chart.r ρ)).comap Chart.r).inf_principal_neBot_iff.mpr
  intro b hb
  obtain ⟨q, hq, hlo, hhi⟩ := hρ.2.2 (Chart.r ρ - b) (sub_pos.mpr hb)
  exact ⟨q, ⟨by linarith, hhi⟩, hq⟩

theorem calibratedGraph_of_busemann {ω : Config} (hω : IsMetricConfig ω)
    {G : Vertex → Ray} {B : Cocycle} (hg : ∀ x, G x ∈ rays ω x)
    (hc : ∀ x y, Coalesce (G x) (G y)) (hb : ∀ x, IsBusemann ω (G x) B) :
    IsCocycle B ∧ IsDominated ω B ∧ (∀ x, G x ∈ rays ω x) ∧
      (∀ x, TightFor ω B (G x)) ∧ ∀ x k n, G (G x k) n = G x (k + n) := by
  refine ⟨isCocycle_of_isBusemann (hb 0), isDominated_of_isBusemann (hb 0), hg, ?_, ?_⟩
  · intro x
    exact ⟨by simpa only [(hg x).1] using hg x,
      fun k => R418.isBusemann_calibration (hb x) (hg x).2 (Nat.le_succ k)⟩
  · intro x k n
    exact congrFun (PartA.coalescingFamily_tail_eq hω hg hc x k) n

theorem calibratedGraph_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {ω : Config} {Gs : ι → Vertex → Ray} {Bs : ι → Cocycle}
    {G : Vertex → Ray} {B : Cocycle}
    (hs : ∀ᶠ i in F, IsCocycle (Bs i) ∧ IsDominated ω (Bs i) ∧
      (∀ x, Gs i x ∈ rays ω x) ∧ (∀ x, TightFor ω (Bs i) (Gs i x)) ∧
      ∀ x k n, Gs i (Gs i x k) n = Gs i x (k + n))
    (hg : ∀ x, Tendsto (fun i => Gs i x) F (𝓝 (G x)))
    (hb : ∀ x y, Tendsto (fun i => Bs i x y) F (𝓝 (B x y))) :
    IsCocycle B ∧ IsDominated ω B ∧ (∀ x, G x ∈ rays ω x) ∧
      (∀ x, TightFor ω B (G x)) ∧ ∀ x k n, G (G x k) n = G x (k + n) := by
  have hcoord (x : Vertex) (k : ℕ) : ∀ᶠ i in F, Gs i x k = G x k :=
    (((continuous_apply k).tendsto (G x)).comp (hg x)).eventually (isOpen_discrete {G x k} |>.mem_nhds rfl)
  have hrays (x : Vertex) : G x ∈ rays ω x :=
    (PartA.isCompact_rays ω x).isClosed.mem_of_tendsto (hg x)
      (hs.mono fun i hi => hi.2.2.1 x)
  refine ⟨?_, ?_, hrays, ?_, ?_⟩
  · intro x y z
    exact tendsto_nhds_unique (hb x z)
      (((hb x y).add (hb y z)).congr' (hs.mono fun i hi => (hi.1 x y z).symm))
  · intro x y
    exact le_of_tendsto ((hb x y).abs) (hs.mono fun i hi => hi.2.1 x y)
  · intro x
    refine ⟨by simpa only [(hrays x).1] using hrays x, fun k => ?_⟩
    apply tendsto_nhds_unique (hb (G x k) (G x (k + 1)))
    apply tendsto_const_nhds.congr'
    filter_upwards [hs, hcoord x k, hcoord x (k + 1)] with i hi hk hk'
    simpa only [hk, hk'] using ((hi.2.2.2.1 x).2 k).symm
  · intro x k n
    have heq : ∀ᶠ i in F, G (G x k) n = G x (k + n) := by
      filter_upwards [hs, hcoord x k, hcoord (G x k) n, hcoord x (k + n)]
        with i hi hk hn hkn
      simpa only [hk, hn, hkn] using hi.2.2.2.2 x k n
    exact heq.exists.choose_spec

theorem net_neg_closed_for_limits {D Q : Set Slope} (hQ : IsSlopeNet D Q)
    {q : Slope} (hq : q ∈ Q) : -q ∈ Q := by
  obtain ⟨a, ha, hea⟩ := (hQ.2.2.2.2 q hq).1
  obtain ⟨b, hb, heb⟩ := (hQ.2.2.2.2 a ha).1
  convert hb using 1
  ext x
  rw [heb x, hea (planeRot x)]
  have hrot : planeRot (planeRot x) = -x := by
    ext i
    fin_cases i <;> simp [planeRot]
  simp only [hrot, map_neg, neg_apply]

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F219 (hF213 : Stmt.F213) : Stmt.F219 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcanon : ∀ᵐ ω ∂P, ∀ q ∈ Q,
      IsCocycle (C.B q ω) ∧ IsDominated ω (C.B q ω) ∧
        (∀ x, C.G q ω x ∈ rays ω x) ∧
        (∀ x, TightFor ω (C.B q ω) (C.G q ω x)) ∧
        ∀ x k n, C.G q ω (C.G q ω x k) n = C.G q ω x (k + n) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro q hq
    obtain ⟨hG, hB⟩ := hC q (hQ.1 hq)
    filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hG.1.2.2.2, hB]
      with ω hω hg hc hb
    exact calibratedGraph_of_busemann hω hg hc hb
  have hiso := hF213 P hP hμ hQ hJ.isChartArc
  filter_upwards [hcanon, hO] with ω hc ho
  intro ρ hρ GB hGB
  have hside (acc : Prop) (F : Filter Slope)
      (g gn : Vertex → Ray) (b bn : Cocycle)
      (hF : acc → F.NeBot) (hFQ : ∀ᶠ q in F, q ∈ Q)
      (hi : ¬ acc → ρ ∈ Q)
      (hs : ∀ x y, OneSideSpec C acc F ρ ω x y (g x) (gn x) (b x y) (bn x y)) :
      (IsCocycle b ∧ IsDominated ω b ∧ (∀ x, g x ∈ rays ω x) ∧
        (∀ x, TightFor ω b (g x)) ∧ ∀ x k n, g (g x k) n = g x (k + n)) ∧
      (IsCocycle bn ∧ IsDominated ω bn ∧ (∀ x, gn x ∈ rays ω x) ∧
        (∀ x, TightFor ω bn (gn x)) ∧ ∀ x k n, gn (gn x k) n = gn x (k + n)) := by
    by_cases ha : acc
    · have := hF ha
      constructor
      · exact calibratedGraph_of_tendsto (hFQ.mono fun q hq => hc q hq)
          (fun x => ((hs x 0).1 ha).1) (fun x y => ((hs x y).1 ha).2.1)
      · exact calibratedGraph_of_tendsto
          (hFQ.mono fun q hq => hc (-q) (net_neg_closed_for_limits hQ hq))
          (fun x => ((hs x 0).1 ha).2.2.1) (fun x y => ((hs x y).1 ha).2.2.2)
    · have hg : g = C.G ρ ω := funext fun x => ((hs x 0).2 ha).1
      have hb : b = C.B ρ ω := funext fun x => funext fun y => ((hs x y).2 ha).2.1
      have hgn : gn = C.G (-ρ) ω := funext fun x => ((hs x 0).2 ha).2.2.1
      have hbn : bn = C.B (-ρ) ω := funext fun x => funext fun y => ((hs x y).2 ha).2.2.2
      rw [hg, hb, hgn, hbn]
      exact ⟨hc ρ (hi ha), hc (-ρ) (net_neg_closed_for_limits hQ (hi ha))⟩
  have hp := hside (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ)
    (O.Gp ρ ω) (O.Gnp ρ ω) (O.Bp ρ ω) (O.Bnp ρ ω)
    rightFilter_neBot_of_acc
    (show ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q from
      (eventually_principal.mpr (fun q hq => hq.1)).filter_mono inf_le_right)
    (fun ha => (hiso.2.2 ⟨hρ, ha⟩).1) (fun x y => (ho ρ hρ x y).1)
  have hm := hside (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ)
    (O.Gm ρ ω) (O.Gnm ρ ω) (O.Bm ρ ω) (O.Bnm ρ ω)
    leftFilter_neBot_of_acc
    (show ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q from
      (eventually_principal.mpr (fun q hq => hq.1)).filter_mono inf_le_right)
    (fun ha => (hiso.2.1 ⟨hρ, ha⟩).1) (fun x y => (ho ρ hρ x y).2)
  simp only [mem_insert_iff, mem_singleton_iff] at hGB
  rcases hGB with rfl | rfl | rfl | rfl
  · exact hp.1
  · exact hm.1
  · exact hp.2
  · exact hm.2

end AhlbergHoffman.A2.PartF
