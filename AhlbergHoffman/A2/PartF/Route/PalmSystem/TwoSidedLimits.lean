/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovData

/-!
# Translation of one-sided limits

Uniqueness of limits transports accumulated
sides; accumulation in the chart coordinate puts the remaining slopes in the countable canonical net.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace PalmSystemAux

private theorem right_neBot {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (h : ρ ∈ accRight μ D Q J) : (rightFilter μ Q J ρ).NeBot := by
  unfold rightFilter
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨q, hq, hq1, hq2⟩ := h.2.2 (u - Chart.r ρ) (sub_pos.2 hu)
  exact ⟨q, htU (hut ⟨hq1, by linarith⟩), hq⟩

private theorem left_neBot {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (h : ρ ∈ accLeft μ D Q J) : (leftFilter μ Q J ρ).NeBot := by
  unfold leftFilter
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨u, hu, hut⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨q, hq, hq1, hq2⟩ := h.2.2 (Chart.r ρ - u) (sub_pos.2 hu)
  exact ⟨q, htU (hut ⟨by linarith, hq2⟩), hq⟩

/-- Canonical rays and their cocycles are simultaneously covariant on a countable net. -/
theorem ae_canon_net_covariant {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x y z : Vertex,
      C.G q (latticeShift x ω) z = (fun n => C.G q ω (z + x) n - x) ∧
      C.B q (latticeShift x ω) y z = C.B q ω (y + x) (z + x) := by
  apply (ae_ball_iff hQ.2.1).mpr
  intro q hq
  have hb := (hC q (hQ.1 hq)).2
  have hs : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ z, IsBusemann (latticeShift x ω)
      (C.G q (latticeShift x ω) z) (C.B q (latticeShift x ω)) := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae hb
  filter_upwards [(hC q (hQ.1 hq)).1.1.2.2.1, hb, hs] with ω hg hb hs x y z
  refine ⟨hg z x, ?_⟩
  have he := busemann_cov_of_canonical (G := C.G q) (z := x)
    (fun k => by rw [hg 0 x]; simp only [sub_add_cancel, zero_add]) (hs x 0) (hb x)
  exact congrFun (congrFun he y) z

private theorem ray_limit_translate {F : Filter Slope} [F.NeBot]
    {f f' : Slope → Ray} {g g' : Ray} (x : Vertex)
    (h : Tendsto f F (𝓝 g)) (h' : Tendsto f' F (𝓝 g'))
    (he : ∀ᶠ q in F, f' q = fun n => f q n - x) :
    g' = (fun n => g n - x) := by
  have hc : Continuous (fun a : Ray => fun n => a n - x) := by fun_prop
  exact tendsto_nhds_unique h' ((hc.tendsto g).comp h |>.congr' (he.mono fun _ h => h.symm))

private theorem scalar_limit_eq {F : Filter Slope} [F.NeBot]
    {f f' : Slope → ℝ} {b b' : ℝ}
    (h : Tendsto f F (𝓝 b)) (h' : Tendsto f' F (𝓝 b'))
    (he : f' =ᶠ[F] f) : b' = b :=
  tendsto_nhds_unique h' (h.congr' he.symm)

private theorem side_covariant {C : Canon} {Q : Set Slope}
    {acc : Prop} {F : Filter Slope} {ρ : Slope} {ω : Config} {x a b : Vertex}
    {g gn g' gn' : Ray} {v vn v' vn' : ℝ}
    (h : OneSideSpec C acc F ρ ω (a + x) (b + x) g gn v vn)
    (h' : OneSideSpec C acc F ρ (latticeShift x ω) a b g' gn' v' vn')
    (hne : acc → F.NeBot) (hq : ¬ acc → ρ ∈ Q)
    (hf : ∀ᶠ q in F, q ∈ Q)
    (hc : ∀ q ∈ Q, ∀ y z : Vertex,
      C.G q (latticeShift x ω) z = (fun n => C.G q ω (z + x) n - x) ∧
      C.B q (latticeShift x ω) y z = C.B q ω (y + x) (z + x))
    (hn : ∀ q ∈ Q, -q ∈ Q) :
    g' = (fun n => g n - x) ∧ gn' = (fun n => gn n - x) ∧ v' = v ∧ vn' = vn := by
  by_cases ha : acc
  · have := hne ha
    obtain ⟨hg, hv, hgn, hvn⟩ := h.1 ha
    obtain ⟨hg', hv', hgn', hvn'⟩ := h'.1 ha
    exact ⟨ray_limit_translate x hg hg' (hf.mono fun q hq => (hc q hq b a).1),
      ray_limit_translate x hgn hgn' (hf.mono fun q hq => (hc (-q) (hn q hq) b a).1),
      scalar_limit_eq hv hv' (hf.mono fun q hq => (hc q hq a b).2),
      scalar_limit_eq hvn hvn' (hf.mono fun q hq => (hc (-q) (hn q hq) a b).2)⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h.2 ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'.2 ha
    exact ⟨(hc ρ (hq ha) b a).1, (hc (-ρ) (hn ρ (hq ha)) b a).1,
      (hc ρ (hq ha) a b).2, (hc (-ρ) (hn ρ (hq ha)) a b).2⟩

end PalmSystemAux

theorem Route.F502 (hF213 : Stmt.F213) : Stmt.F502 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hs : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ a b : Vertex,
      OneSideSpec C (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ) ρ
        (latticeShift x ω) a b (O.Gp ρ (latticeShift x ω) a)
        (O.Gnp ρ (latticeShift x ω) a) (O.Bp ρ (latticeShift x ω) a b)
        (O.Bnp ρ (latticeShift x ω) a b) ∧
      OneSideSpec C (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ) ρ
        (latticeShift x ω) a b (O.Gm ρ (latticeShift x ω) a)
        (O.Gnm ρ (latticeShift x ω) a) (O.Bm ρ (latticeShift x ω) a b)
        (O.Bnm ρ (latticeShift x ω) a b) := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae hO
  have hi := hF213 P hP hμ hQ hJ.isChartArc
  filter_upwards [hO, hs, PalmSystemAux.ae_canon_net_covariant hP hQ hC] with ω ho hs hc x ρ hρ y z
  have hr (a b : Vertex) := PalmSystemAux.side_covariant
    (ho ρ hρ (a + x) (b + x)).1 (hs x ρ hρ a b).1
    PalmSystemAux.right_neBot (fun ha => (hi.2.2 ⟨hρ, ha⟩).1)
    (show ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q from
      (show ∀ᶠ q in 𝓟 (Q ∩ J.arc μ), q ∈ Q from
        (Filter.mem_principal.mpr (fun q hq => hq.1))).filter_mono inf_le_right)
    (fun q hq a b => hc q hq x a b) (fun q hq => ConeConfinementAux.neg_mem_slopeNet hQ hq)
  have hl (a b : Vertex) := PalmSystemAux.side_covariant
    (ho ρ hρ (a + x) (b + x)).2 (hs x ρ hρ a b).2
    PalmSystemAux.left_neBot (fun ha => (hi.2.1 ⟨hρ, ha⟩).1)
    (show ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q from
      (show ∀ᶠ q in 𝓟 (Q ∩ J.arc μ), q ∈ Q from
        (Filter.mem_principal.mpr (fun q hq => hq.1))).filter_mono inf_le_right)
    (fun q hq a b => hc q hq x a b) (fun q hq => ConeConfinementAux.neg_mem_slopeNet hQ hq)
  exact ⟨(hr z z).1, (hl z z).1, (hr z z).2.1, (hl z z).2.1,
    (hr y z).2.2.1, (hl y z).2.2.1, (hr y z).2.2.2, (hl y z).2.2.2⟩

end AhlbergHoffman.A2.PartF
