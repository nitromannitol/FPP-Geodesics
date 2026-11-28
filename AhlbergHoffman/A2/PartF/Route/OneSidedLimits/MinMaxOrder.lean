/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicBins

/-!
# Closed interval arguments for the one-sided extrema

Deterministic ingredients for the minimum and maximum rays of a slope and of the opposite slope. Shrinking
closed slope bins identify the labels of the prefix limits. Closed rooted
intervals then give the extremal inequalities.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.OneSidedLimitsAux
open PartB.CornerFlux

theorem minMax_leftFilter_neBot {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (h : ρ ∈ accLeft μ D Q J) : (leftFilter μ Q J ρ).NeBot := by
  unfold leftFilter
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨u, hu, hut⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨q, hq, hq1, hq2⟩ := h.2.2 (Chart.r ρ - u) (sub_pos.mpr hu)
  exact ⟨q, htU (hut ⟨by linarith, hq2⟩), hq⟩

theorem minMax_rightFilter_neBot {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (h : ρ ∈ accRight μ D Q J) : (rightFilter μ Q J ρ).NeBot := by
  unfold rightFilter
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨q, hq, hq1, hq2⟩ := h.2.2 (u - Chart.r ρ) (sub_pos.mpr hu)
  exact ⟨q, htU (hut ⟨hq1, by linarith⟩), hq⟩

theorem minMax_eventually_bin {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ a b : Slope}
    (ha : Chart.r a < Chart.r ρ) (hb : Chart.r ρ < Chart.r b) :
    (∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ ∧ Chart.r a < Chart.r q ∧ Chart.r q < Chart.r b) ∧
    (∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q ∩ J.arc μ ∧ Chart.r a < Chart.r q ∧ Chart.r q < Chart.r b) := by
  have hp : ∀ᶠ q in comap Chart.r (𝓝 (Chart.r ρ)), Chart.r q ∈ Ioo (Chart.r a) (Chart.r b) :=
    preimage_mem_comap (Ioo_mem_nhds ha hb)
  constructor
  · filter_upwards [mem_inf_of_right (mem_principal_self (Q ∩ J.arc μ)),
      mem_inf_of_left (Filter.comap_mono nhdsWithin_le_nhds hp)] with q hq hqr
    exact ⟨hq, hqr⟩
  · filter_upwards [mem_inf_of_right (mem_principal_self (Q ∩ J.arc μ)),
      mem_inf_of_left (Filter.comap_mono nhdsWithin_le_nhds hp)] with q hq hqr
    exact ⟨hq, hqr⟩

theorem minMax_of_limits {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    {ω : Config} {x : Vertex} (hω : IsMetricConfig ω)
    {E : Ray} (hE : E ∈ rays ω x) {G : Slope → Ray} {L : Ray → Slope → Prop}
    (hG : ∀ q ∈ Q ∩ J.arc μ, G q ∈ rays ω x)
    (hL : ∀ q ∈ Q ∩ J.arc μ, L (G q) q)
    (hu : ∀ g s t, L g s → L g t → s = t)
    (hb : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b →
      ∀ g ∈ rays ω x, (PartD.EndsLE E (G b) g ∧ PartD.EndsLE E g (G a)) ↔
        ∃ s ∈ J.closedBin μ a b, L g s)
    (hne : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b → G b ≠ E)
    (hinj : ∀ s ∈ J.arc μ, ∀ t ∈ J.arc μ, Chart.r s = Chart.r t → s = t)
    {ρ : Slope} (hl : ρ ∈ accLeft μ D Q J) (hr : ρ ∈ accRight μ D Q J)
    {gp gm : Ray} (hgp : gp ∈ rays ω x) (hgm : gm ∈ rays ω x)
    (hp : Tendsto G (rightFilter μ Q J ρ) (𝓝 gp))
    (hm : Tendsto G (leftFilter μ Q J ρ) (𝓝 gm)) :
    (L gp ρ ∧ ∀ g ∈ rays ω x, L g ρ → PartD.EndsLE E gp g) ∧
      (L gm ρ ∧ ∀ g ∈ rays ω x, L g ρ → PartD.EndsLE E g gm) := by
  have := minMax_rightFilter_neBot hr
  have := minMax_leftFilter_neBot hl
  have hbr : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
      (PartD.EndsLE E (G b) gp ∧ PartD.EndsLE E gp (G a)) ∧
        (PartD.EndsLE E (G b) gm ∧ PartD.EndsLE E gm (G a)) := by
    intro a ha b hb' har hrb
    have hab := har.trans hrb
    have hord := (hb a ha b hb' hab (G b) (hG b hb')).mpr ⟨b, ⟨hb'.2, hab.le, le_rfl⟩, hL b hb'⟩
    have hc := PartD.isClosed_rootedInterval_proof hω hE (hG b hb') (hG a ha) hord.2
      (hne a ha b hb' hab)
    have hev := minMax_eventually_bin (μ := μ) (Q := Q) (J := J) har hrb
    have hev' : ∀ q, q ∈ Q ∩ J.arc μ ∧ Chart.r a < Chart.r q ∧ Chart.r q < Chart.r b →
        G q ∈ {g | g ∈ rays ω x ∧ PartD.EndsLE E (G b) g ∧ PartD.EndsLE E g (G a)} := by
      intro q hq
      exact ⟨hG q hq.1, (hb a ha b hb' hab (G q) (hG q hq.1)).mpr
        ⟨q, ⟨hq.1.2, hq.2.1.le, hq.2.2.le⟩, hL q hq.1⟩⟩
    exact ⟨(hc.mem_of_tendsto hp (hev.1.mono hev')).2,
      (hc.mem_of_tendsto hm (hev.2.mono hev')).2⟩
  obtain ⟨a, ha, -, har⟩ := hl.2.2 1 zero_lt_one
  obtain ⟨b, hb', hrb, -⟩ := hr.2.2 1 zero_lt_one
  have label_of_brackets : ∀ g ∈ rays ω x,
      (∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
        Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
          PartD.EndsLE E (G b) g ∧ PartD.EndsLE E g (G a)) → L g ρ := by
    intro g hg hbrg
    obtain ⟨s, hs, hsg⟩ := (hb a ha b hb' (har.trans hrb) g hg).mp (hbrg a ha b hb' har hrb)
    have he : Chart.r s = Chart.r ρ := by
      rcases lt_trichotomy (Chart.r s) (Chart.r ρ) with h | h | h
      · obtain ⟨c, hc, hcs, hcr⟩ := hl.2.2 (Chart.r ρ - Chart.r s) (sub_pos.mpr h)
        obtain ⟨t, ht, htg⟩ := (hb c hc b hb' (hcr.trans hrb) g hg).mp (hbrg c hc b hb' hcr hrb)
        have het := hu g t s htg hsg
        rw [het] at ht
        linarith [ht.2.1]
      · exact h
      · obtain ⟨c, hc, hrc, hcs⟩ := hr.2.2 (Chart.r s - Chart.r ρ) (sub_pos.mpr h)
        obtain ⟨t, ht, htg⟩ := (hb a ha c hc (har.trans hrc) g hg).mp (hbrg a ha c hc har hrc)
        have het := hu g t s htg hsg
        rw [het] at ht
        linarith [ht.2.2]
    exact (hinj s hs.1 ρ (J.int_subset_arc μ hl.2.1) he) ▸ hsg
  have hpl : L gp ρ := label_of_brackets gp hgp (fun a ha b hb har hrb => (hbr a ha b hb har hrb).1)
  have hml : L gm ρ := label_of_brackets gm hgm (fun a ha b hb har hrb => (hbr a ha b hb har hrb).2)
  have hbg : ∀ g ∈ rays ω x, L g ρ → PartD.EndsLE E (G b) g ∧ PartD.EndsLE E g (G a) := by
    intro g hg hlg
    exact (hb a ha b hb' (har.trans hrb) g hg).mpr
      ⟨ρ, ⟨J.int_subset_arc μ hl.2.1, har.le, hrb.le⟩, hlg⟩
  constructor
  · refine ⟨hpl, ?_⟩
    intro g hg hlg
    have hc := PartD.isClosed_rootedInterval_proof hω hE (hG b hb') hg (hbg g hg hlg).1
      (hne a ha b hb' (har.trans hrb))
    have hev := (minMax_eventually_bin (μ := μ) (Q := Q) (J := J) har hrb).1
    have hside : ∀ᶠ q in rightFilter μ Q J ρ, Chart.r ρ < Chart.r q :=
      mem_inf_of_left (preimage_mem_comap self_mem_nhdsWithin)
    have hmem : gp ∈ {g' | g' ∈ rays ω x ∧ PartD.EndsLE E (G b) g' ∧ PartD.EndsLE E g' g} :=
      hc.mem_of_tendsto hp (by
        filter_upwards [hev, hside] with q hq hρq
        exact ⟨hG q hq.1,
          ((hb a ha b hb' (har.trans hrb) (G q) (hG q hq.1)).mpr
            ⟨q, ⟨hq.1.2, hq.2.1.le, hq.2.2.le⟩, hL q hq.1⟩).1,
          ((hb a ha q hq.1 (har.trans hρq) g hg).mpr
            ⟨ρ, ⟨J.int_subset_arc μ hl.2.1, har.le, hρq.le⟩, hlg⟩).1⟩)
    exact hmem.2.2
  · refine ⟨hml, ?_⟩
    intro g hg hlg
    have hgE : g ≠ E := by
      intro he
      exact PartD.cutCylinder_not_endsLE_cut hω hE (hG b hb')
        (hne a ha b hb' (har.trans hrb)) (he ▸ (hbg g hg hlg).1)
    have hc := PartD.isClosed_rootedInterval_proof hω hE hg (hG a ha) (hbg g hg hlg).2 hgE
    have hev := (minMax_eventually_bin (μ := μ) (Q := Q) (J := J) har hrb).2
    have hside : ∀ᶠ q in leftFilter μ Q J ρ, Chart.r q < Chart.r ρ :=
      mem_inf_of_left (preimage_mem_comap self_mem_nhdsWithin)
    have hmem : gm ∈ {g' | g' ∈ rays ω x ∧ PartD.EndsLE E g g' ∧ PartD.EndsLE E g' (G a)} :=
      hc.mem_of_tendsto hm (by
        filter_upwards [hev, hside] with q hq hqρ
        exact ⟨hG q hq.1,
          ((hb q hq.1 b hb' (hqρ.trans hrb) g hg).mpr
            ⟨ρ, ⟨J.int_subset_arc μ hl.2.1, hqρ.le, hrb.le⟩, hlg⟩).2,
          ((hb a ha b hb' (har.trans hrb) (G q) (hG q hq.1)).mpr
            ⟨q, ⟨hq.1.2, hq.2.1.le, hq.2.2.le⟩, hL q hq.1⟩).2⟩)
    exact hmem.2.1

end AhlbergHoffman.A2.PartF.OneSidedLimitsAux
