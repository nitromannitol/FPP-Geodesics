/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMax

/-!
# The rays of one label form the endpoint interval

Closed bins squeeze the label between accumulated
slopes; fixed-slope uniqueness handles slopes in the countable net.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

 theorem Route.F617 (hF220 : Stmt.F220) (hF211 : Stmt.F211) (hF213 : Stmt.F213) : Stmt.F617 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [hF220 P hP hμ hQ hC hJ hO,
    hF211 P hP hμ hQ hC hJ.isChartArc,
    fixed_slope_uniqueness P hP Q hQ.2.1 C.G hcan, ae_isMetricConfig P hP]
    with ω hext hbin huniq hmetric
  intro ρ hρ hρJ x
  obtain ⟨hp, hm⟩ := hext ρ ⟨hρ, hρJ⟩ x
  apply Set.ext
  intro g
  constructor
  · intro hg
    exact ⟨hg.1, hp.2 g hg, hm.2 g hg⟩
  · rintro ⟨hg, hlo, hhi⟩
    by_cases hn : ρ ∈ Q
    · have he := huniq ρ hn x (O.Gp ρ ω x) hp.1.1 hp.1.2
      have he' := huniq ρ hn x (O.Gm ρ ω x) hm.1.1 hm.1.2
      have hreverse : cutLE C J ω x g (O.Gp ρ ω x) := by simpa only [he, he'] using hhi
      have hc := PartD.coalesce_of_endsLE_of_endsLE hlo hreverse
      have hge := (PartB.Ideal.coalesce_iff_eq_of_mem_rays hmetric hp.1.1 hg).mp hc
      exact hge ▸ hp.1
    · obtain ⟨hl, hr⟩ := OneSidedLimitsAux.minMax_acc_of_not_mem_net hF213 hP hμ hQ hJ ⟨hρ, hρJ⟩ hn
      have brackets : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
          Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
          cutLE C J ω x (C.G b ω x) g ∧ cutLE C J ω x g (C.G a ω x) := by
        intro a ha b hb har hrb
        have hbp := (hbin x a ha b hb (har.trans hrb) _ hp.1.1).mpr
          ⟨ρ, ⟨hρ, J.int_subset_arc μ hρJ, har.le, hrb.le⟩, hp.1.2⟩
        have hbm := (hbin x a ha b hb (har.trans hrb) _ hm.1.1).mpr
          ⟨ρ, ⟨hρ, J.int_subset_arc μ hρJ, har.le, hrb.le⟩, hm.1.2⟩
        exact ⟨PartD.EndsLE.trans hbp.1 hlo, PartD.EndsLE.trans hhi hbm.2⟩
      obtain ⟨a, ha, -, har⟩ := hl.2.2 1 zero_lt_one
      obtain ⟨b, hb, hrb, -⟩ := hr.2.2 1 zero_lt_one
      obtain ⟨s, hs, hgs⟩ := (hbin x a ha b hb (har.trans hrb) g hg).mp (brackets a ha b hb har hrb)
      have he : Chart.r s = Chart.r ρ := by
        rcases lt_trichotomy (Chart.r s) (Chart.r ρ) with h | h | h
        · obtain ⟨c, hc, hcs, hcr⟩ := hl.2.2 (Chart.r ρ - Chart.r s) (sub_pos.mpr h)
          obtain ⟨t, ht, hgt⟩ := (hbin x c hc b hb (hcr.trans hrb) g hg).mp (brackets c hc b hb hcr hrb)
          have het := busemannLinearTo_unique hgt hgs
          rw [het] at ht
          linarith [ht.2.2.1]
        · exact h
        · obtain ⟨c, hc, hrc, hcs⟩ := hr.2.2 (Chart.r s - Chart.r ρ) (sub_pos.mpr h)
          obtain ⟨t, ht, hgt⟩ := (hbin x a ha c hc (har.trans hrc) g hg).mp (brackets a ha c hc har hrc)
          have het := busemannLinearTo_unique hgt hgs
          rw [het] at ht
          linarith [ht.2.2.2]
      have hsρ := OneSidedLimitsAux.minMax_chart_injective hJ.isChartArc s hs.2.1 ρ
        (J.int_subset_arc μ hρJ) he
      exact ⟨hg, hsρ ▸ hgs⟩

end AhlbergHoffman.A2.PartF
