/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.BasicOpposite
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicLabels
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
public import AhlbergHoffman.A2.PartA.NoBigeodesicAux
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry

/-!
# Excluding countably many slopes from bigeodesics

Gap emptiness in `PartE` and retained
linearity in `PartA` give slopes to all rays. Fixed-slope uniqueness and finite ancestry
exclude every slope in the countable exceptional set, simultaneously.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace SmoothReductionAux

/-- The all-ray existence clause, assembled without importing the Extension surface. -/
theorem ae_exists_ray_slope (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
      ∃ r ∈ slopeSet P, BusemannLinearTo ω g r := by
  obtain ⟨Q, G, hQ, hG⟩ := exists_labelSkeleton_canonical P hP
  have hgap : ∀ ab ∈ {ab : Slope × Slope | IsGap (slopeSet P) ab.1 ab.2},
      ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
        ¬ EndsCCW (G ab.1 ω x) g (G ab.2 ω x) := by
    rintro ⟨a, b⟩ hab
    exact PartE.gap_end_interval_empty P hP hab (hG a hab.1) (hG b hab.2.1)
  filter_upwards [(ae_ball_iff (countable_isGap P hP)).2 hgap,
    ae_retained_linear_to_label P hP Q hQ G (fun q hq => hG q (hQ.1 hq))]
    with ω hgapω hret x g hg
  apply hret x g hg
  intro a b hab
  rw [hg.1]
  exact hgapω (a, b) hab x g hg

/-- Each prescribed countable subset of the slope set is excluded from forward arms. -/
theorem ae_bigeodesic_slope_not_mem (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {S : Set Slope} (hS : S.Countable) (hSD : S ⊆ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, IsBigeodesic ω q →
      ∀ r ∈ S, ¬ BusemannLinearTo ω (fun n : ℕ => q n) r := by
  obtain ⟨Q, G, hQ, hG⟩ := exists_labelSkeleton_canonical P hP
  have hf : ∀ r ∈ S, ∀ᵐ ω ∂P,
      (∀ x, G r ω x ∈ rays ω x) ∧
      (∀ x y, Coalesce (G r ω x) (G r ω y)) ∧
      (∀ y, (ancestors (G r ω) y).Finite) ∧
      ∃ B, IsBusemann ω (G r ω 0) B := by
    intro r hr
    have hc := hG r (hSD hr)
    filter_upwards [hc.1.2.1, hc.1.2.2.2, ae_finite_ancestors P hP hc.1,
      hc.2] with ω hgray hcoal hfin hlin
    obtain ⟨B, hB, -⟩ := hlin
    exact ⟨hgray, hcoal, hfin, B, hB⟩
  filter_upwards [(ae_ball_iff hS).2 hf, ae_isMetricConfig P hP,
    fixed_slope_uniqueness P hP S hS G (fun r hr => hG r (hSD hr))]
    with ω hfω hmetric huniq q hq r hr hlin
  have hqp : (fun n : ℕ => q n) ∈ rays ω (q 0) :=
    ⟨rfl, by simpa using hq 0⟩
  have he := huniq r hr (q 0) _ hqp hlin
  obtain ⟨hgray, hcoal, hfin, B, hB⟩ := hfω r hr
  apply no_bigeodesic_of_coalesce hmetric hgray hcoal hB hfin hq
  rw [he]
  exact ⟨0, 0, fun _ => rfl⟩

end SmoothReductionAux

theorem Route.F136 (hF134 : Stmt.F134) : Stmt.F136 := by
  intro P _ hP μ hμ Q hQ
  have hbad := (hF134 P hP hμ hQ).2.2.2
  have hsub : badSlopes μ (slopeSet P) Q ⊆ slopeSet P := by
    rintro r ((hr | hr) | hr)
    · exact hr.1
    · exact hr.1
    · exact hQ.1 hr
  filter_upwards [SmoothReductionAux.ae_exists_ray_slope P hP,
    SmoothReductionAux.ae_bigeodesic_slope_not_mem P hP hbad hsub]
    with ω hlin hex q hqi hq
  have hf : ∀ q : ℤ → Vertex, IsBigeodesic ω q →
      ∀ r : Slope, BusemannLinearTo ω (fun n : ℕ => q n) r →
        r ∈ smoothSlopes μ (slopeSet P) Q := by
    intro q hq r hr
    obtain ⟨s, hs, hslin⟩ := hlin (q 0) _ ⟨rfl, by simpa using hq 0⟩
    have he := busemannLinearTo_unique hr hslin
    refine ⟨he ▸ hs, ?_⟩
    intro hb
    exact hex q hq r hb hr
  refine ⟨hf q hq, ?_⟩
  exact hf (fun j => q (-j)) (R418.Sector.isBigeodesic_neg hq)

theorem Route.F138 (hF136 : Stmt.F136) (hF137 : Stmt.F137) : Stmt.F138 := by
  intro P _ hP μ hμ Q hQ
  filter_upwards [hF136 P hP hμ hQ, hF137 P hP hμ (Q := Q),
    SmoothReductionAux.ae_exists_ray_slope P hP] with ω hsm hopp hlin
  intro q hqi hq r hr
  have hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω (q 0) :=
    ⟨rfl, by simpa using R418.Sector.isBigeodesic_neg hq 0⟩
  obtain ⟨s, -, hs⟩ := hlin (q 0) _ hqm
  have hm := hsm q hqi hq
  obtain ⟨he, u, hu, hp, hn⟩ := hopp q hqi hq r s hr hs (hm.1 r hr) (hm.2 s hs)
  subst s
  exact ⟨hm.1 r hr, ⟨hs, fun s hs' => busemannLinearTo_unique hs' hs⟩,
    hm.2 (-r) hs, u, hu, SmoothReductionAux.smoothDir_neg hu, hp, hn⟩

end AhlbergHoffman.A2.PartF
