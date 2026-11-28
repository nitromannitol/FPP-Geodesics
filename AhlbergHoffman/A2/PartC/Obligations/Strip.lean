/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.StripAux
public import AhlbergHoffman.A2.PartC.StripLimitAux
public import AhlbergHoffman.A2.PartC.StripLimit.Assembly
public import AhlbergHoffman.A2.PartC.Obligations.Lines
public import AhlbergHoffman.Statements.Dir
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import AhlbergHoffman.A2.PartC.Obligations.Wedge
import AhlbergHoffman.A2.PartC.DisplacementAux
import AhlbergHoffman.A2.PartC.BracketAux.Geometry
import AhlbergHoffman.A2.PartC.BracketAux.Measurability
import AhlbergHoffman.A2.PartC.BracketAux.Shift
import AhlbergHoffman.A2.PartC.BracketAux.FinitePath
import AhlbergHoffman.R413.Travel.ShapeProb

/-!
# General-normal strips and shifted wedge brackets

Reading of the bracket proposition. The deterministic compact arc `Â_i` is a compact connected subset of the unit
circle containing both boundary direction sets and missing the exterior direction set; inside the open half
circle `{±ξ·z > 0}` this is the same as containing the counterclockwise closed arc between the boundary
direction sets that avoids the exterior direction set. "With exterior reference rays `E_1(0), E_2(0)`" is the
wedge's domain (`Core/Wedge.lean`), almost surely: `R_i^- = R_i^+` or `E_i(0)` strictly outside `[R_i^-, R_i^+]`
(`EndsCCW R_i^+ E_i R_i^-`). The shifted wedge `W^{(1)}(x) = x + W_0(R_1^-(0), R_1^+(0))(θ_x ω)` gives
`v ∈ W^{(1)}(u) ↔ v − u ∈ W_0(…)(θ_u ω)`; the event `v ∈ W^{(1)}(u)` includes that this wedge is defined at
`θ_u ω` (the metric event, the three rays from `0` and the exterior condition hold there), which is almost sure
by the hypotheses and translation invariance.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- **Order of geodesics in a strip**: on the metric event, for a primitive `ξ`,
`η = Rot ξ` and geodesics `P_i` from `u + iη` to `v + iη` (`i ∈ I`) that stay in the strip `D^ξ`:
`P_i ∩ P_ℓ ⊆ P_j` for `i < j < ℓ` in `I`, and the union of finitely many of them is a forest. -/
theorem strip_interval_forest {ω : Config} (hω : IsMetricConfig ω) {ξ : ℤ × ℤ}
    (hξ : IsPrimitiveVec ξ) {u v : ℤ × ℤ} (huv : dotZ ξ u < dotZ ξ v) {I : Set ℤ}
    (p : ∀ i : ℤ, grid.Walk (u + i • rotZ ξ) (v + i • rotZ ξ)) (hp : ∀ i ∈ I, IsGeodesic ω (p i))
    (hstrip : ∀ i ∈ I, ∀ z ∈ (p i).support, z ∈ strip ξ u v) :
    (∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I, i < j → j < l →
      ∀ z ∈ (p i).support, z ∈ (p l).support → z ∈ (p j).support) ∧
      ∀ F : Finset ℤ, (F : Set ℤ) ⊆ I →
        (SimpleGraph.fromEdgeSet (⋃ i ∈ F, {e | e ∈ (p i).edges})).IsAcyclic := by
  have hinterval := strip_interval_geodesic hω hξ huv p hp hstrip
  exact ⟨hinterval, strip_forest_of_interval hω p hp hinterval⟩

/-- **Geodesics confined to a strip**: under A2, for a primitive `ξ` and deterministic `u_k, v_k` with
`ξ·u_k → −∞`, `ξ·v_k → +∞`, `P(0 ∈ Geo(u_k, v_k), Geo(u_k, v_k) ⊆ D_k^ξ) → 0`. -/
theorem tendsto_strip_midpoint (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) (u v : ℕ → ℤ × ℤ)
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧ geoSet ω (u k) (v k) ⊆ strip ξ (u k) (v k)})
      atTop (𝓝 0) := by
  classical
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_contra hnot
  obtain ⟨p, hp, hpε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hfreq : ∃ᶠ k in atTop, ENNReal.ofReal (p : ℝ) ≤
      P {ω | 0 ∈ geoSet ω (u k) (v k) ∧ geoSet ω (u k) (v k) ⊆ strip ξ (u k) (v k)} := by
    apply (Filter.not_eventually.mp hnot).mono
    intro k hk
    have hpe : ENNReal.ofReal (p : ℝ) ≤ ε := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hpε.le
    exact hpe.trans (le_of_not_ge hk)
  obtain ⟨Ω, mΩ, Q, hQ, σ, π, H, A, Γ, hσ, hπ, hπσ, hHm, hAm, hΓm,
    hHcov, hAcov, hΓcov, hforest, hΓ, hcover, horder, hmass⟩ :=
    exists_strip_limit P hP hξ u v hu hv hfreq
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure Q := hQ
  have hlines : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y →
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧
        (∀ n, (H w).Adj (ℓ n) (ℓ (n + 1))) ∧ ℓ 0 = x ∧ ℓ 1 = y := by
    filter_upwards [hΓ, hcover] with w hΓw hc x y hxy
    exact StripLimit.line_through_edge (fun i hi => ⟨(hΓw i hi).1, (hΓw i hi).2.2⟩) hc hxy
  have hη : rotZ ξ ≠ 0 := RowVelocity.rotZ_ne_zero hξ
  have hdegree := ae_no_branch P hP hσ hπ hη hπσ hHm hHcov hforest hlines
  have hgrid : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y → grid.Adj x y := by
    filter_upwards [hlines] with w hw x y hxy
    obtain ⟨ℓ, hℓ, -, h0, h1⟩ := hw x y hxy
    simpa only [zero_add, h0, h1] using RowVelocity.line_adj hℓ 0
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hπ.quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  obtain ⟨hpack, hsub⟩ := rayPacking_measurable_and_sublinear P hP
  have hsingle := StripLimit.ae_single_lineUnion hσ hπ hη hAm hΓm hAcov hΓcov
    hmetric hgrid hdegree hΓ horder hpack hsub
  have hac : Q.map π ≪ P := by rw [hπ.map_eq]
  have hempty := ae_no_single_line P hP hξ hσ hπ.measurable hac hπσ
    (StripLimit.measurableSet_lineUnion hAm hΓm)
    (StripLimit.lineUnion_shift hAcov hΓcov) hsingle
  have hnull : Q {w | (0 : ℤ) ∈ A w} = 0 := by
    apply measure_mono_null (t := {w | StripLimit.lineUnion A Γ w ≠ ∅})
    · intro w hw he
      have hz : Γ w 0 0 ∈ StripLimit.lineUnion A Γ w :=
        StripLimit.mem_lineUnion.mpr ⟨0, hw, 0, rfl⟩
      simp only [he, mem_empty_iff_false] at hz
    · simpa only [ae_iff] using hempty
  rw [hnull] at hmass
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hpReal)) hmass

/-- **Shifted wedge brackets**: under A2, for a primitive `ξ`, two measurable pairs of
root-`0` rays with exterior references (almost surely: rays from `0`, and each pair equal or its exterior
reference strictly outside its counterclockwise interval) whose directions lie, almost surely, in deterministic
compact arcs `Â_1 ⊆ {ξ·z > 0}` and `Â_2 ⊆ {ξ·z < 0}` missing the exterior directions, and every pair of
deterministic sequences with `min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`,
`P(0 ∈ Geo(u_k, v_k), v_k ∈ W^{(1)}(u_k), u_k ∈ W^{(2)}(v_k)) → 0`. -/
theorem tendsto_bracket_midpoint (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) (R1m R1p E1 R2m R2p E2 : Config → ℕ → ℤ × ℤ)
    (hmeas : ∀ k, Measurable (fun ω => R1m ω k) ∧ Measurable (fun ω => R1p ω k) ∧
      Measurable (fun ω => E1 ω k) ∧ Measurable (fun ω => R2m ω k) ∧
      Measurable (fun ω => R2p ω k) ∧ Measurable (fun ω => E2 ω k))
    (A1 A2 : Set Plane) (hA1s : A1 ⊆ Metric.sphere (0 : Plane) 1) (hA1c : IsCompact A1)
    (hA1k : IsConnected A1) (hA1ξ : ∀ z ∈ A1, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1)
    (hA2s : A2 ⊆ Metric.sphere (0 : Plane) 1) (hA2c : IsCompact A2) (hA2k : IsConnected A2)
    (hA2ξ : ∀ z ∈ A2, (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 < 0)
    (hrays : ∀ᵐ ω ∂P, R1m ω ∈ rays ω 0 ∧ R1p ω ∈ rays ω 0 ∧ E1 ω ∈ rays ω 0 ∧
      R2m ω ∈ rays ω 0 ∧ R2p ω ∈ rays ω 0 ∧ E2 ω ∈ rays ω 0)
    (hext : ∀ᵐ ω ∂P, (R1m ω = R1p ω ∨ EndsCCW (R1p ω) (E1 ω) (R1m ω)) ∧
      (R2m ω = R2p ω ∨ EndsCCW (R2p ω) (E2 ω) (R2m ω)))
    (hdir1 : ∀ᵐ ω ∂P, dir (R1m ω) ⊆ A1 ∧ dir (R1p ω) ⊆ A1 ∧ Disjoint (dir (E1 ω)) A1)
    (hdir2 : ∀ᵐ ω ∂P, dir (R2m ω) ⊆ A2 ∧ dir (R2p ω) ⊆ A2 ∧ Disjoint (dir (E2 ω)) A2)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop) :
    Tendsto (fun k => P {ω |
      let ω₁ := latticeShift (u k) ω
      let ω₂ := latticeShift (v k) ω
      0 ∈ geoSet ω (u k) (v k) ∧
        (∃ (h₁ : IsMetricConfig ω₁) (hm : R1m ω₁ ∈ rays ω₁ 0) (hp : R1p ω₁ ∈ rays ω₁ 0)
          (he : E1 ω₁ ∈ rays ω₁ 0) (hx : R1m ω₁ = R1p ω₁ ∨ EndsCCW (R1p ω₁) (E1 ω₁) (R1m ω₁)),
          v k - u k ∈ wedge (R1m ω₁) (R1p ω₁) (E1 ω₁) h₁ hm hp he hx) ∧
        ∃ (h₂ : IsMetricConfig ω₂) (hm : R2m ω₂ ∈ rays ω₂ 0) (hp : R2p ω₂ ∈ rays ω₂ 0)
          (he : E2 ω₂ ∈ rays ω₂ 0) (hx : R2m ω₂ = R2p ω₂ ∨ EndsCCW (R2p ω₂) (E2 ω₂) (R2m ω₂)),
          u k - v k ∈ wedge (R2m ω₂) (R2p ω₂) (E2 ω₂) h₂ hm hp he hx}) atTop (𝓝 0) := by
  classical
  obtain ⟨a01, ha01⟩ := hA1k.nonempty
  obtain ⟨a02, ha02⟩ := hA2k.nonempty
  have hpair1 : ∀ z ∈ A1, 0 < bracketPairing ξ z := by
    simpa [bracketPairing] using hA1ξ
  have hpair2 : ∀ z ∈ A2, 0 < bracketPairing (-ξ) z := by
    intro z hz
    rw [bracketPairing_neg_left]
    exact neg_pos.mpr (hA2ξ z hz)
  obtain ⟨c1, hc1, hmargin1⟩ := exists_bracket_margin hA1c hA1k hpair1
  obtain ⟨c2, hc2, hmargin2⟩ := exists_bracket_margin hA2c hA2k hpair2
  let good1 := bracketConeGoodSet R1m R1p ξ A1 a01 c1
  let good2 := bracketConeGoodSet R2m R2p (-ξ) A2 a02 c2
  have hR1m : ∀ i, Measurable fun ω => R1m ω i := fun i => (hmeas i).1
  have hR1p : ∀ i, Measurable fun ω => R1p ω i := fun i => (hmeas i).2.1
  have hE1 : ∀ i, Measurable fun ω => E1 ω i := fun i => (hmeas i).2.2.1
  have hR2m : ∀ i, Measurable fun ω => R2m ω i := fun i => (hmeas i).2.2.2.1
  have hR2p : ∀ i, Measurable fun ω => R2p ω i := fun i => (hmeas i).2.2.2.2.1
  have hE2 : ∀ i, Measurable fun ω => E2 ω i := fun i => (hmeas i).2.2.2.2.2
  have hconeAE1 : ∀ᵐ ω ∂P, ∃ n, ω ∈ good1 n := by
    filter_upwards [AhlbergHoffman.A2.ae_isMetricConfig P hP, hrays, hext, hdir1] with ω hω hr hx hd
    rcases hr with ⟨hm, hp, he, -, -, -⟩
    rcases hx with ⟨hx, -⟩
    rcases hd with ⟨hmA, hpA, hdisj⟩
    obtain ⟨e, hedir⟩ := R418.Sector.dir_nonempty
      (Glue.isRay_planar hω.1 he.2).tendsto_cofinite
    have heA : e ∉ A1 := fun ha => Set.disjoint_left.mp hdisj hedir ha
    obtain ⟨q, r, hNo, hNc, hAN, heN, hpair⟩ :=
      exists_rational_bracket_neighborhood ha01 hc1 hA1s hA1c hA1k hmargin1
        (InnerCone.dir_subset_sphere (E1 ω) hedir)
        heA
    let N : Set Plane := bracketConeRegion a01 (q, r)
    have hCand : (q, r) ∈ bracketConeCandidates ξ A1 a01 c1 := by
      change A1 ⊆ InnerCone.angularRegion
          (InnerCone.circleArc (InnerCone.directionCircle (-a01)) q r) ∧ _
      constructor
      · exact hAN
      · intro z hz hn
        exact hpair z hz hn
    have hrad : ∃ R : ℝ, ∀ z, ω ∈ bracketWedgeTest R1m R1p z →
        R < ‖toPlane z‖ → unitDir z ∈ N := by
      rcases hx with heq | hends
      · obtain ⟨R, hR⟩ := exists_radius_rayRange_direction hω hm N hNo
          (hmA.trans (by simpa [N, bracketConeRegion] using hAN))
        refine ⟨R, ?_⟩
        intro z hmem hzR
        exact hR z ((mem_bracketWedgeTest_iff_range hω heq).mp hmem) hzR
      · obtain ⟨R, hR⟩ := exists_wedge_dir_mem hω hm hp he hends hNo hNc
          (hmA.trans (by simpa [N, bracketConeRegion] using hAN))
          (hpA.trans (by simpa [N, bracketConeRegion] using hAN))
          ⟨e, hedir, heN⟩
        refine ⟨R, ?_⟩
        intro z hmem hzR
        have hzR' : R < ‖toPlane (z - 0)‖ := by simpa using hzR
        simpa [N, bracketConeRegion] using
          hR z ((mem_bracketWedgeTest_iff_wedge hω hm hp he (Or.inr hends) z).mp hmem) hzR'
    obtain ⟨R, hR⟩ := hrad
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, ?_⟩
    change ω ∈ bracketConeGoodSet R1m R1p ξ A1 a01 c1 n
    refine Set.mem_iUnion.mpr ⟨⟨(q, r), hCand⟩, ?_⟩
    intro z hz hmem
    exact hR z hmem (lt_trans hn hz)
  have hconeAE2 : ∀ᵐ ω ∂P, ∃ n, ω ∈ good2 n := by
    filter_upwards [AhlbergHoffman.A2.ae_isMetricConfig P hP, hrays, hext, hdir2] with ω hω hr hx hd
    rcases hr with ⟨-, -, -, hm, hp, he⟩
    rcases hx with ⟨-, hx⟩
    rcases hd with ⟨hmA, hpA, hdisj⟩
    obtain ⟨e, hedir⟩ := R418.Sector.dir_nonempty
      (Glue.isRay_planar hω.1 he.2).tendsto_cofinite
    have heA : e ∉ A2 := fun ha => Set.disjoint_left.mp hdisj hedir ha
    obtain ⟨q, r, hNo, hNc, hAN, heN, hpair⟩ :=
      exists_rational_bracket_neighborhood ha02 hc2 hA2s hA2c hA2k hmargin2
        (InnerCone.dir_subset_sphere (E2 ω) hedir) heA
    let N : Set Plane := bracketConeRegion a02 (q, r)
    have hCand : (q, r) ∈ bracketConeCandidates (-ξ) A2 a02 c2 := by
      change A2 ⊆ InnerCone.angularRegion
          (InnerCone.circleArc (InnerCone.directionCircle (-a02)) q r) ∧ _
      constructor
      · exact hAN
      · intro z hz hn
        exact hpair z hz hn
    have hrad : ∃ R : ℝ, ∀ z, ω ∈ bracketWedgeTest R2m R2p z →
        R < ‖toPlane z‖ → unitDir z ∈ N := by
      rcases hx with heq | hends
      · obtain ⟨R, hR⟩ := exists_radius_rayRange_direction hω hm N hNo
          (hmA.trans (by simpa [N, bracketConeRegion] using hAN))
        refine ⟨R, ?_⟩
        intro z hmem hzR
        exact hR z ((mem_bracketWedgeTest_iff_range hω heq).mp hmem) hzR
      · obtain ⟨R, hR⟩ := exists_wedge_dir_mem hω hm hp he hends hNo hNc
          (hmA.trans (by simpa [N, bracketConeRegion] using hAN))
          (hpA.trans (by simpa [N, bracketConeRegion] using hAN))
          ⟨e, hedir, heN⟩
        refine ⟨R, ?_⟩
        intro z hmem hzR
        have hzR' : R < ‖toPlane (z - 0)‖ := by simpa using hzR
        simpa [N, bracketConeRegion] using
          hR z ((mem_bracketWedgeTest_iff_wedge hω hm hp he (Or.inr hends) z).mp hmem) hzR'
    obtain ⟨R, hR⟩ := hrad
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, ?_⟩
    change ω ∈ bracketConeGoodSet R2m R2p (-ξ) A2 a02 c2 n
    refine Set.mem_iUnion.mpr ⟨⟨(q, r), hCand⟩, ?_⟩
    intro z hz hmem
    exact hR z hmem (lt_trans hn hz)
  have hconeTail1 := tendsto_measure_compl_bracketConeGoodSet P hR1m hR1p ξ A1 a01 c1 hconeAE1
  have hconeTail2 := tendsto_measure_compl_bracketConeGoodSet P hR2m hR2p (-ξ) A2 a02 c2 hconeAE2
  let F : ℕ → Set Config := fun k => {ω |
    0 ∈ geoSet ω (u k) (v k) ∧
      (∃ (h₁ : IsMetricConfig (latticeShift (u k) ω))
        (hm : R1m (latticeShift (u k) ω) ∈ rays (latticeShift (u k) ω) 0)
        (hp : R1p (latticeShift (u k) ω) ∈ rays (latticeShift (u k) ω) 0)
        (he : E1 (latticeShift (u k) ω) ∈ rays (latticeShift (u k) ω) 0)
        (hx : R1m (latticeShift (u k) ω) = R1p (latticeShift (u k) ω) ∨
          EndsCCW (R1p (latticeShift (u k) ω)) (E1 (latticeShift (u k) ω))
            (R1m (latticeShift (u k) ω))),
        v k - u k ∈ wedge (R1m (latticeShift (u k) ω)) (R1p (latticeShift (u k) ω))
          (E1 (latticeShift (u k) ω)) h₁ hm hp he hx) ∧
      (∃ (h₂ : IsMetricConfig (latticeShift (v k) ω))
        (hm : R2m (latticeShift (v k) ω) ∈ rays (latticeShift (v k) ω) 0)
        (hp : R2p (latticeShift (v k) ω) ∈ rays (latticeShift (v k) ω) 0)
        (he : E2 (latticeShift (v k) ω) ∈ rays (latticeShift (v k) ω) 0)
        (hx : R2m (latticeShift (v k) ω) = R2p (latticeShift (v k) ω) ∨
          EndsCCW (R2p (latticeShift (v k) ω)) (E2 (latticeShift (v k) ω))
            (R2m (latticeShift (v k) ω))),
        u k - v k ∈ wedge (R2m (latticeShift (v k) ω)) (R2p (latticeShift (v k) ω))
          (E2 (latticeShift (v k) ω)) h₂ hm hp he hx)}
  change Tendsto (fun k => P (F k)) atTop (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hnot
  have hPbound : ∀ k, P (F k) ≤ 1 := by
    intro k
    calc
      P (F k) ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have heps_lt_one : ε < 1 := by
    by_contra hh
    have h1eps : 1 ≤ ε := le_of_not_gt hh
    have hev : ∀ᶠ k in atTop, P (F k) ≤ ε :=
      Filter.Eventually.of_forall fun k => (hPbound k).trans h1eps
    exact hnot hev
  have hfreq : ∃ᶠ k in atTop, ε < P (F k) := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨σ, hσ, hσF⟩ := Filter.extraction_of_frequently_atTop hfreq
  have huvσ := huv.comp hσ.tendsto_atTop
  have huSup : Tendsto (fun k => max |(u (σ k)).1| |(u (σ k)).2|) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [Filter.tendsto_atTop.1 huvσ B] with k hk
    exact hk.trans (min_le_left _ _)
  have hvSup : Tendsto (fun k => max |(v (σ k)).1| |(v (σ k)).2|) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [Filter.tendsto_atTop.1 huvσ B] with k hk
    exact hk.trans (min_le_right _ _)
  have huSupR : Tendsto (fun k => ((max |(u (σ k)).1| |(u (σ k)).2| : ℤ) : ℝ))
      atTop atTop := by
    have hcast := (tendsto_intCast_atTop_atTop (R := ℝ)).comp huSup
    change Tendsto (fun k => ((max |(u (σ k)).1| |(u (σ k)).2| : ℤ) : ℝ)) atTop atTop at hcast
    simpa only [Int.cast_max, Int.cast_abs] using hcast
  have hvSupR : Tendsto (fun k => ((max |(v (σ k)).1| |(v (σ k)).2| : ℤ) : ℝ))
      atTop atTop := by
    have hcast := (tendsto_intCast_atTop_atTop (R := ℝ)).comp hvSup
    change Tendsto (fun k => ((max |(v (σ k)).1| |(v (σ k)).2| : ℤ) : ℝ)) atTop atTop at hcast
    simpa only [Int.cast_max, Int.cast_abs] using hcast
  have hnormU : Tendsto (fun k => ‖toPlane (u (σ k))‖) atTop atTop := by
    apply Filter.tendsto_atTop_mono' (l := atTop)
      (Filter.Eventually.of_forall fun k => ?_) huSupR
    have hcoord := R413.toPlane_apply_le_norm (u (σ k))
    have h1 : (|(u (σ k)).1| : ℝ) ≤ ‖toPlane (u (σ k))‖ := by exact_mod_cast hcoord.1
    have h2 : (|(u (σ k)).2| : ℝ) ≤ ‖toPlane (u (σ k))‖ := by exact_mod_cast hcoord.2
    simpa only [Int.cast_max, Int.cast_abs] using max_le h1 h2
  have hnormV : Tendsto (fun k => ‖toPlane (v (σ k))‖) atTop atTop := by
    apply Filter.tendsto_atTop_mono' (l := atTop)
      (Filter.Eventually.of_forall fun k => ?_) hvSupR
    have hcoord := R413.toPlane_apply_le_norm (v (σ k))
    have h1 : (|(v (σ k)).1| : ℝ) ≤ ‖toPlane (v (σ k))‖ := by exact_mod_cast hcoord.1
    have h2 : (|(v (σ k)).2| : ℝ) ≤ ‖toPlane (v (σ k))‖ := by exact_mod_cast hcoord.2
    simpa only [Int.cast_max, Int.cast_abs] using max_le h1 h2
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have htimeU (M : ℝ) := tendsto_measure_le_passageTime_of_supNorm_escape
    P μ hμ (fun k => u (σ k)) huSup M
  have htimeV (M : ℝ) := tendsto_measure_le_passageTime_of_supNorm_escape
    P μ hμ (fun k => v (σ k)) hvSup M
  have hη : 0 < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  have htail1 : ∀ᶠ n : ℕ in atTop, P (good1 n)ᶜ ≤ ε / 8 :=
    (ENNReal.tendsto_nhds_zero.mp hconeTail1) (ε / 8) hη
  have htail2 : ∀ᶠ n : ℕ in atTop, P (good2 n)ᶜ ≤ ε / 8 :=
    (ENNReal.tendsto_nhds_zero.mp hconeTail2) (ε / 8) hη
  obtain ⟨n1, hn1⟩ := (eventually_atTop.1 htail1)
  obtain ⟨n2, hn2⟩ := (eventually_atTop.1 htail2)
  have hconeBound1 : P (good1 n1)ᶜ ≤ ε / 8 := hn1 n1 le_rfl
  have hconeBound2 : P (good2 n2)ᶜ ≤ ε / 8 := hn2 n2 le_rfl
  have hηle : ε / 8 ≤ ε := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    calc
      ε = ε * 1 := by simp
      _ ≤ ε * 8 := by gcongr; norm_num
  let B1 : ℕ → Set Config := fun k =>
    (latticeShift (u (σ k))) ⁻¹' (good1 n1)ᶜ
  let B2 : ℕ → Set Config := fun k =>
    (latticeShift (v (σ k))) ⁻¹' (good2 n2)ᶜ
  have hB1measure (k : ℕ) : P (B1 k) = P (good1 n1)ᶜ := by
    change P ((latticeShift (u (σ k))) ⁻¹' (good1 n1)ᶜ) = P (good1 n1)ᶜ
    exact (hP.ergodic.1 (u (σ k))).measure_preimage
      ((measurableSet_bracketConeGoodSet hR1m hR1p ξ A1 a01 c1 n1).compl.nullMeasurableSet)
  have hB2measure (k : ℕ) : P (B2 k) = P (good2 n2)ᶜ := by
    change P ((latticeShift (v (σ k))) ⁻¹' (good2 n2)ᶜ) = P (good2 n2)ᶜ
    exact (hP.ergodic.1 (v (σ k))).measure_preimage
      ((measurableSet_bracketConeGoodSet hR2m hR2p (-ξ) A2 a02 c2 n2).compl.nullMeasurableSet)
  have hprojU (k : ℕ) (hk : (n1 : ℝ) < ‖toPlane (u (σ k))‖) :
      (dotZ ξ (u (σ k)) : ℝ) < -(c1 * ‖toPlane (u (σ k))‖) := by
    by_contra hproj
    have hsub : F (σ k) ⊆ B1 k := by
      intro ω hω
      by_contra hnot
      have hgood : latticeShift (u (σ k)) ω ∈ good1 n1 := by
        simpa [B1] using hnot
      rcases hω with ⟨hgeo, hfirst, hsecond⟩
      rcases hfirst with ⟨hmetric, hm, hp, he, hx, hend⟩
      have hgeoShift : -u (σ k) ∈ geoSet (latticeShift (u (σ k)) ω) 0
          (v (σ k) - u (σ k)) := by
        apply (mem_geoSet_latticeShift_iff (u (σ k)) ω).2
        simpa using hgeo
      have hW : -u (σ k) ∈ wedge (R1m (latticeShift (u (σ k)) ω))
          (R1p (latticeShift (u (σ k)) ω)) (E1 (latticeShift (u (σ k)) ω))
          hmetric hm hp he hx :=
        geoSet_subset_wedge hmetric hm hp he hx hend hgeoShift
      have htest : latticeShift (u (σ k)) ω ∈
          bracketWedgeTest R1m R1p (-u (σ k)) :=
        (mem_bracketWedgeTest_iff_wedge hmetric hm hp he hx (-u (σ k))).2 hW
      have hk' : (n1 : ℝ) < ‖toPlane (-u (σ k))‖ := by
        rw [R418.toPlane_neg, norm_neg]
        exact hk
      have hne : -u (σ k) ≠ 0 := by
        intro hz
        have hu0 : u (σ k) = 0 := neg_eq_zero.mp hz
        have hz' : ‖toPlane (u (σ k))‖ = 0 := by
          rw [hu0, R418.toPlane_zero', norm_zero]
        rw [hz'] at hk
        exact (not_lt_of_ge (Nat.cast_nonneg n1)) hk
      have hunit : ‖unitDir (-u (σ k))‖ = 1 := R418.Sector.norm_unitDir hne
      obtain ⟨qr, hqr, hpair⟩ :=
        exists_pairing_of_mem_bracketConeGoodSet hgood hunit htest hk'
      have hdot := dotZ_lt_of_bracketPairing_unitDir_gt (ξ := ξ) (z := -u (σ k))
        (by exact norm_pos_iff.mpr (R418.Sector.toPlane_ne_zero' hne)) hpair
      simp only [dotZ_neg_right, Int.cast_neg] at hdot
      have hnormneg : ‖toPlane (-u (σ k))‖ = ‖toPlane (u (σ k))‖ := by
        rw [R418.toPlane_neg, norm_neg]
      rw [hnormneg] at hdot
      exact hproj (by linarith [hdot])
    have hle : P (F (σ k)) ≤ P (B1 k) := measure_mono hsub
    rw [hB1measure] at hle
    exact (not_lt_of_ge ((hle.trans hconeBound1).trans hηle)) (hσF k)
  have hprojV (k : ℕ) (hk : (n2 : ℝ) < ‖toPlane (v (σ k))‖) :
      c2 * ‖toPlane (v (σ k))‖ < (dotZ ξ (v (σ k)) : ℝ) := by
    by_contra hproj
    have hsub : F (σ k) ⊆ B2 k := by
      intro ω hω
      by_contra hnot
      have hgood : latticeShift (v (σ k)) ω ∈ good2 n2 := by
        simpa [B2] using hnot
      rcases hω with ⟨hgeo, hfirst, hsecond⟩
      rcases hsecond with ⟨hmetric, hm, hp, he, hx, hend⟩
      have hgeoShift : -v (σ k) ∈ geoSet (latticeShift (v (σ k)) ω) 0
          (u (σ k) - v (σ k)) := by
        apply (mem_geoSet_latticeShift_iff (v (σ k)) ω).2
        have hsymm : (0 : ℤ × ℤ) ∈ geoSet ω (v (σ k)) (u (σ k)) := by
          rcases AhlbergHoffman.A2.mem_geoSet.mp hgeo with ⟨p, hp, hzero⟩
          exact ⟨p.reverse, strip_isGeodesic_reverse hp, by
            simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hzero⟩
        simpa using hsymm
      have hW : -v (σ k) ∈ wedge (R2m (latticeShift (v (σ k)) ω))
          (R2p (latticeShift (v (σ k)) ω)) (E2 (latticeShift (v (σ k)) ω))
          hmetric hm hp he hx :=
        geoSet_subset_wedge hmetric hm hp he hx hend hgeoShift
      have htest : latticeShift (v (σ k)) ω ∈
          bracketWedgeTest R2m R2p (-v (σ k)) :=
        (mem_bracketWedgeTest_iff_wedge hmetric hm hp he hx (-v (σ k))).2 hW
      have hnegNorm : ‖toPlane (-v (σ k))‖ = ‖toPlane (v (σ k))‖ := by
        rw [R418.toPlane_neg, norm_neg]
      have hk' : (n2 : ℝ) < ‖toPlane (-v (σ k))‖ := hnegNorm ▸ hk
      have hne : -v (σ k) ≠ 0 := by
        intro hz
        have hv0 : v (σ k) = 0 := neg_eq_zero.mp hz
        have hz' : ‖toPlane (v (σ k))‖ = 0 := by
          rw [hv0, R418.toPlane_zero', norm_zero]
        rw [hz'] at hk
        exact (not_lt_of_ge (Nat.cast_nonneg n2)) hk
      have hunit : ‖unitDir (-v (σ k))‖ = 1 := R418.Sector.norm_unitDir hne
      obtain ⟨qr, hqr, hpair⟩ :=
        exists_pairing_of_mem_bracketConeGoodSet hgood hunit htest hk'
      have hdot := dotZ_lt_of_bracketPairing_unitDir_gt (ξ := -ξ) (z := -v (σ k))
        (by exact norm_pos_iff.mpr (R418.Sector.toPlane_ne_zero' hne)) hpair
      simp only [dotZ_neg_left, dotZ_neg_right, Int.cast_neg] at hdot
      simp only [neg_neg] at hdot
      rw [hnegNorm] at hdot
      exact hproj (by linarith [hdot])
    have hle : P (F (σ k)) ≤ P (B2 k) := measure_mono hsub
    rw [hB2measure] at hle
    exact (not_lt_of_ge ((hle.trans hconeBound2).trans hηle)) (hσF k)
  have huReal : Tendsto (fun k => (dotZ ξ (u (σ k)) : ℝ)) atTop atBot := by
    have hscale := (Filter.Tendsto.const_mul_atTop hc1 hnormU)
    have hrhs : Tendsto (fun k => -(c1 * ‖toPlane (u (σ k))‖)) atTop atBot := by
      exact Filter.tendsto_neg_atTop_atBot.comp hscale
    apply Filter.tendsto_atBot_mono' (l := atTop) ?_ hrhs
    filter_upwards [hnormU.eventually (eventually_gt_atTop (n1 : ℝ))] with k hk
    exact le_of_lt (hprojU k hk)
  have hvReal : Tendsto (fun k => (dotZ ξ (v (σ k)) : ℝ)) atTop atTop := by
    have hscale := (Filter.Tendsto.const_mul_atTop hc2 hnormV)
    apply Filter.tendsto_atTop_mono' (l := atTop) ?_ hscale
    filter_upwards [hnormV.eventually (eventually_gt_atTop (n2 : ℝ))] with k hk
    exact le_of_lt (hprojV k hk)
  have huInt : Tendsto (fun k => dotZ ξ (u (σ k))) atTop atBot := by
    apply Filter.tendsto_atBot.2
    intro b
    filter_upwards [Filter.tendsto_atBot.1 huReal (b : ℝ)] with k hk
    exact_mod_cast hk
  have hvInt : Tendsto (fun k => dotZ ξ (v (σ k))) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.tendsto_atTop.1 hvReal (b : ℝ)] with k hk
    exact_mod_cast hk
  let N : ℕ := max n1 n2
  let L : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let K : Finset (ℤ × ℤ) := L.product L
  have hK : K.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp [K, L]
  let J : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := K.product K
  let G (a b : ℤ × ℤ) (k : ℕ) : Set Config :=
    {ω | 0 ∈ geoSet ω (u (σ k) + a) (v (σ k) + b) ∧
      geoSet ω (u (σ k) + a) (v (σ k) + b) ⊆
        strip ξ (u (σ k) + a) (v (σ k) + b)}
  have huShift (a : ℤ × ℤ) :
      Tendsto (fun k => dotZ ξ (u (σ k) + a)) atTop atBot := by
    have h := tendsto_atBot_add_const_right atTop (dotZ ξ a) huInt
    convert h using 1
    ext k
    simp [AhlbergHoffman.A2.dotZ]
    ring
  have hvShift (b : ℤ × ℤ) :
      Tendsto (fun k => dotZ ξ (v (σ k) + b)) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (dotZ ξ b) hvInt
    convert h using 1
    ext k
    simp [AhlbergHoffman.A2.dotZ]
    ring
  have hG (a b : ℤ × ℤ) : Tendsto (fun k => P (G a b k)) atTop (𝓝 0) := by
    simpa [G] using tendsto_strip_midpoint P hP hξ
      (fun k => u (σ k) + a) (fun k => v (σ k) + b) (huShift a) (hvShift b)
  have hGsum : Tendsto (fun k => ∑ j ∈ J, P (G j.1 j.2 k)) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum J (fun j hj => hG j.1 j.2)
    simpa using hsum
  have hGsmall : ∀ᶠ k in atTop, (∑ j ∈ J, P (G j.1 j.2 k)) ≤ ε / 8 :=
    ENNReal.tendsto_nhds_zero.mp hGsum (ε / 8) hη
  let C : ℕ → Set Config := fun k => ⋃ j ∈ J, G j.1 j.2 k
  have hCsmall : ∀ᶠ k in atTop, P (C k) ≤ ε / 8 := by
    filter_upwards [hGsmall] with k hk
    have hle : P (C k) ≤ ∑ j ∈ J, P (G j.1 j.2 k) := by
      exact measure_biUnion_finset_le J (fun j => G j.1 j.2 k)
    exact hle.trans hk
  have hLocalTail := tendsto_measure_bracketLocalTimeBadEvent P K hK
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.mp hLocalTail (ε / 8) hη)
  let Local : Set Config := bracketLocalTimeBadEvent K M
  let LowU : ℕ → Set Config := fun k =>
    {ω | (passageTime ω 0 (u (σ k)) : ℝ) ≤ M}
  let LowV : ℕ → Set Config := fun k =>
    {ω | (passageTime ω 0 (v (σ k)) : ℝ) ≤ M}
  let LocalU : ℕ → Set Config := fun k =>
    (latticeShift (u (σ k))) ⁻¹' Local
  let LocalV : ℕ → Set Config := fun k =>
    (latticeShift (v (σ k))) ⁻¹' Local
  have hLowUsmall : ∀ᶠ k in atTop, P (LowU k) ≤ ε / 8 := by
    simpa [LowU] using
      (ENNReal.tendsto_nhds_zero.mp (htimeU M) (ε / 8) hη)
  have hLowVsmall : ∀ᶠ k in atTop, P (LowV k) ≤ ε / 8 := by
    simpa [LowV] using
      (ENNReal.tendsto_nhds_zero.mp (htimeV M) (ε / 8) hη)
  have hLocalUsmall (k : ℕ) : P (LocalU k) ≤ ε / 8 := by
    have hmeasure : P (LocalU k) = P Local := by
      exact (hP.ergodic.1 (u (σ k))).measure_preimage
        (measurableSet_bracketLocalTimeBadEvent K M).nullMeasurableSet
    rw [hmeasure]
    exact hM M le_rfl
  have hLocalVsmall (k : ℕ) : P (LocalV k) ≤ ε / 8 := by
    have hmeasure : P (LocalV k) = P Local := by
      exact (hP.ergodic.1 (v (σ k))).measure_preimage
        (measurableSet_bracketLocalTimeBadEvent K M).nullMeasurableSet
    rw [hmeasure]
    exact hM M le_rfl
  have hcoord_mem_L (i : ℤ) (hi : |i| ≤ N) : i ∈ L := by
    simp only [L, Finset.mem_Icc]
    have h := abs_le.mp hi
    exact ⟨by omega, by omega⟩
  have hoffset_mem_K (z : ℤ × ℤ) (hz : ‖toPlane z‖ ≤ (N : ℝ)) : z ∈ K := by
    have hcoord := R413.toPlane_apply_le_norm z
    have h1coord : (|z.1| : ℝ) ≤ ‖toPlane z‖ := by exact_mod_cast hcoord.1
    have h2coord : (|z.2| : ℝ) ≤ ‖toPlane z‖ := by exact_mod_cast hcoord.2
    have h1 : (|z.1| : ℝ) ≤ (N : ℝ) := h1coord.trans hz
    have h2 : (|z.2| : ℝ) ≤ (N : ℝ) := h2coord.trans hz
    have h1Z : |z.1| ≤ N := by exact_mod_cast h1
    have h2Z : |z.2| ≤ N := by exact_mod_cast h2
    change z ∈ L.product L
    simpa [Finset.product] using
      (show z.1 ∈ L ∧ z.2 ∈ L from
        ⟨hcoord_mem_L z.1 h1Z, hcoord_mem_L z.2 h2Z⟩)
  have hAllSmall : ∀ᶠ k in atTop,
      P (LowU k) ≤ ε / 8 ∧ P (LowV k) ≤ ε / 8 ∧
      (∑ j ∈ J, P (G j.1 j.2 k)) ≤ ε / 8 ∧
      (n1 : ℝ) < ‖toPlane (u (σ k))‖ ∧ (n2 : ℝ) < ‖toPlane (v (σ k))‖ := by
    filter_upwards [hLowUsmall, hLowVsmall, hGsmall,
      hnormU.eventually (eventually_gt_atTop (n1 : ℝ)),
      hnormV.eventually (eventually_gt_atTop (n2 : ℝ))]
      with k hU hV hGk hnorm1 hnorm2
    exact ⟨hU, hV, hGk, hnorm1, hnorm2⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hAllSmall
  let Bad : ℕ → Set Config := fun k =>
    B1 k ∪ (B2 k ∪ (LowU k ∪ (LowV k ∪ (LocalU k ∪ (LocalV k ∪ C k)))))
  have hsplit (k : ℕ) (hnorm1 : (n1 : ℝ) < ‖toPlane (u (σ k))‖)
      (hnorm2 : (n2 : ℝ) < ‖toPlane (v (σ k))‖) : F (σ k) ⊆ Bad k := by
    intro ω hω
    by_cases hB1ω : ω ∈ B1 k
    · exact Or.inl hB1ω
    right
    by_cases hB2ω : ω ∈ B2 k
    · exact Or.inl hB2ω
    right
    by_cases hLowUω : ω ∈ LowU k
    · exact Or.inl hLowUω
    right
    by_cases hLowVω : ω ∈ LowV k
    · exact Or.inl hLowVω
    right
    by_cases hLocalUω : ω ∈ LocalU k
    · exact Or.inl hLocalUω
    right
    by_cases hLocalVω : ω ∈ LocalV k
    · exact Or.inl hLocalVω
    right
    rcases hω with ⟨hzero, hfirst, hsecond⟩
    rcases hfirst with ⟨hmetricU, hm1, hp1, he1, hx1, hend1⟩
    rcases hsecond with ⟨hmetricV, hm2, hp2, he2, hx2, hend2⟩
    have hmetricBase : IsMetricConfig ω := by
      simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using
        isMetricConfig_latticeShift hmetricU (-(u (σ k)))
    obtain ⟨p, hp, hzeroP⟩ := (AhlbergHoffman.A2.mem_geoSet).mp hzero
    obtain ⟨s, t, hs, ht, hextrema, hcases⟩ :=
      exists_bracket_extrema hmetricBase hp hzeroP ξ
    have hsGeo : s ∈ geoSet ω (u (σ k)) (v (σ k)) := ⟨p, hp, hs⟩
    have hsShift : s - u (σ k) ∈ geoSet (latticeShift (u (σ k)) ω) 0
        (v (σ k) - u (σ k)) := by
      apply (mem_geoSet_latticeShift_iff (u (σ k)) ω).2
      simpa using hsGeo
    have hsWedge : s - u (σ k) ∈
        wedge (R1m (latticeShift (u (σ k)) ω)) (R1p (latticeShift (u (σ k)) ω))
          (E1 (latticeShift (u (σ k)) ω)) hmetricU hm1 hp1 he1 hx1 :=
      geoSet_subset_wedge hmetricU hm1 hp1 he1 hx1 hend1 hsShift
    have hsTest : latticeShift (u (σ k)) ω ∈
        bracketWedgeTest R1m R1p (s - u (σ k)) :=
      (mem_bracketWedgeTest_iff_wedge hmetricU hm1 hp1 he1 hx1 _).2 hsWedge
    have hgood1 : latticeShift (u (σ k)) ω ∈ good1 n1 := by
      by_contra hbad
      apply hB1ω
      simpa [B1] using hbad
    have hsNear : ‖toPlane (s - u (σ k))‖ ≤ (N : ℝ) := by
      by_contra hfarNot
      have hfar : (n1 : ℝ) < ‖toPlane (s - u (σ k))‖ := by
        have hnot : ¬ ‖toPlane (s - u (σ k))‖ ≤ (n1 : ℝ) := by
          intro hle
          apply hfarNot
          exact hle.trans (by exact_mod_cast (Nat.le_max_left n1 n2))
        exact lt_of_not_ge hnot
      have hnonneg := norm_nonneg (toPlane (s - u (σ k)))
      have hnormpos : 0 < ‖toPlane (s - u (σ k))‖ := lt_of_le_of_lt (Nat.cast_nonneg n1) hfar
      have hne : s - u (σ k) ≠ 0 := by
        intro hz
        rw [hz, R418.toPlane_zero', norm_zero] at hfar
        exact (not_lt_of_ge (Nat.cast_nonneg n1)) hfar
      obtain ⟨qr, hqr, hpair⟩ := exists_pairing_of_mem_bracketConeGoodSet
        hgood1 (R418.Sector.norm_unitDir hne) hsTest hfar
      have hdot := dotZ_lt_of_bracketPairing_unitDir_gt (ξ := ξ)
        (z := s - u (σ k)) (norm_pos_iff.mpr (R418.Sector.toPlane_ne_zero' hne)) hpair
      have hdotSub : dotZ ξ (s - u (σ k)) = dotZ ξ s - dotZ ξ (u (σ k)) := by
        simp [AhlbergHoffman.A2.dotZ]
        ring
      have hmin : dotZ ξ s ≤ dotZ ξ (u (σ k)) := (hextrema (u (σ k)) p.start_mem_support).1
      have hdotSubR : (dotZ ξ (s - u (σ k)) : ℝ) =
          (dotZ ξ s : ℝ) - (dotZ ξ (u (σ k)) : ℝ) := by exact_mod_cast hdotSub
      rw [hdotSubR] at hdot
      have hminR : (dotZ ξ s : ℝ) ≤ (dotZ ξ (u (σ k)) : ℝ) := by exact_mod_cast hmin
      have hprod : 0 < c1 * ‖toPlane (s - u (σ k))‖ := mul_pos hc1 hnormpos
      linarith
    have haK : s - u (σ k) ∈ K := hoffset_mem_K _ hsNear
    have htGeoRev : t ∈ geoSet ω (v (σ k)) (u (σ k)) := by
      obtain ⟨p', hp', ht'⟩ := (AhlbergHoffman.A2.mem_geoSet).mp
        (show t ∈ geoSet ω (u (σ k)) (v (σ k)) from ⟨p, hp, ht⟩)
      exact ⟨p'.reverse, strip_isGeodesic_reverse hp', by
        simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using ht'⟩
    have htShift : t - v (σ k) ∈ geoSet (latticeShift (v (σ k)) ω) 0
        (u (σ k) - v (σ k)) := by
      apply (mem_geoSet_latticeShift_iff (v (σ k)) ω).2
      simpa using htGeoRev
    have htWedge : t - v (σ k) ∈
        wedge (R2m (latticeShift (v (σ k)) ω)) (R2p (latticeShift (v (σ k)) ω))
          (E2 (latticeShift (v (σ k)) ω)) hmetricV hm2 hp2 he2 hx2 :=
      geoSet_subset_wedge hmetricV hm2 hp2 he2 hx2 hend2 htShift
    have htTest : latticeShift (v (σ k)) ω ∈
        bracketWedgeTest R2m R2p (t - v (σ k)) :=
      (mem_bracketWedgeTest_iff_wedge hmetricV hm2 hp2 he2 hx2 _).2 htWedge
    have hgood2 : latticeShift (v (σ k)) ω ∈ good2 n2 := by
      by_contra hbad
      apply hB2ω
      simpa [B2] using hbad
    have htNear : ‖toPlane (t - v (σ k))‖ ≤ (N : ℝ) := by
      by_contra hfarNot
      have hfar : (n2 : ℝ) < ‖toPlane (t - v (σ k))‖ := by
        have hnot : ¬ ‖toPlane (t - v (σ k))‖ ≤ (n2 : ℝ) := by
          intro hle
          apply hfarNot
          exact hle.trans (by exact_mod_cast (Nat.le_max_right n1 n2))
        exact lt_of_not_ge hnot
      have hnormpos : 0 < ‖toPlane (t - v (σ k))‖ := lt_of_le_of_lt (Nat.cast_nonneg n2) hfar
      have hne : t - v (σ k) ≠ 0 := by
        intro hz
        rw [hz, R418.toPlane_zero', norm_zero] at hfar
        exact (not_lt_of_ge (Nat.cast_nonneg n2)) hfar
      obtain ⟨qr, hqr, hpair⟩ := exists_pairing_of_mem_bracketConeGoodSet
        hgood2 (R418.Sector.norm_unitDir hne) htTest hfar
      have hdot := dotZ_lt_of_bracketPairing_unitDir_gt (ξ := -ξ)
        (z := t - v (σ k)) (norm_pos_iff.mpr (R418.Sector.toPlane_ne_zero' hne)) hpair
      simp only [dotZ_neg_left, Int.cast_neg] at hdot
      have hdotSub : dotZ ξ (t - v (σ k)) = dotZ ξ t - dotZ ξ (v (σ k)) := by
        simp [AhlbergHoffman.A2.dotZ]
        ring
      have hmax : dotZ ξ (v (σ k)) ≤ dotZ ξ t := (hextrema (v (σ k)) p.end_mem_support).2
      have hdotSubR : (dotZ ξ (t - v (σ k)) : ℝ) =
          (dotZ ξ t : ℝ) - (dotZ ξ (v (σ k)) : ℝ) := by exact_mod_cast hdotSub
      rw [hdotSubR] at hdot
      have hmaxR : (dotZ ξ (v (σ k)) : ℝ) ≤ (dotZ ξ t : ℝ) := by exact_mod_cast hmax
      have hprod : 0 < c2 * ‖toPlane (t - v (σ k))‖ := mul_pos hc2 hnormpos
      linarith
    have hbK : t - v (σ k) ∈ K := hoffset_mem_K _ htNear
    have hlocalUtime (a : ℤ × ℤ) (ha : a ∈ K) :
        (passageTime (latticeShift (u (σ k)) ω) 0 a : ℝ) ≤ M := by
      have hnot : latticeShift (u (σ k)) ω ∉ Local := by
        change latticeShift (u (σ k)) ω ∉ bracketLocalTimeBadEvent K M
        exact hLocalUω
      apply le_of_not_gt
      intro hgt
      apply hnot
      change latticeShift (u (σ k)) ω ∈ bracketLocalTimeBadEvent K M
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hgt⟩
    have hlocalVtime (b : ℤ × ℤ) (hb : b ∈ K) :
        (passageTime (latticeShift (v (σ k)) ω) 0 b : ℝ) ≤ M := by
      have hnot : latticeShift (v (σ k)) ω ∉ Local := by
        change latticeShift (v (σ k)) ω ∉ bracketLocalTimeBadEvent K M
        exact hLocalVω
      apply le_of_not_gt
      intro hgt
      apply hnot
      change latticeShift (v (σ k)) ω ∈ bracketLocalTimeBadEvent K M
      exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hgt⟩
    rcases hcases with hsegment | hleft | hright
    · rcases hsegment with ⟨q, hq, hzeroq, hsub⟩
      let a := s - u (σ k)
      let b := t - v (σ k)
      obtain ⟨q₀, hq₀geo, huniq⟩ := hmetricBase.2.2 s t
      have hstripQst : geoSet ω s t ⊆ strip ξ s t := by
        intro z hz
        obtain ⟨r, hr, hz⟩ := (AhlbergHoffman.A2.mem_geoSet).mp hz
        have hrEq : r = q₀ := huniq r hr
        have hqEq : q = q₀ := huniq q hq
        have hzQ : z ∈ q.support := by simpa [hrEq, hqEq] using hz
        have hzP : z ∈ p.support := hsub hzQ
        have hzBounds := hextrema z hzP
        exact hzBounds
      have hstripQ : geoSet ω (u (σ k) + a) (v (σ k) + b) ⊆
          strip ξ (u (σ k) + a) (v (σ k) + b) := by
        simpa [a, b] using hstripQst
      have hzeroShift : (0 : ℤ × ℤ) ∈ geoSet ω (u (σ k) + a) (v (σ k) + b) := by
        simpa [a, b] using
          (AhlbergHoffman.A2.mem_geoSet).mpr ⟨q, hq, hzeroq⟩
      have hGmem : ω ∈ C k := by
        change ω ∈ ⋃ j ∈ J, G j.1 j.2 k
        refine Set.mem_iUnion.mpr ⟨(a, b), ?_⟩
        refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
        · simpa [J, Finset.product] using ⟨haK, hbK⟩
        · exact ⟨hzeroShift, hstripQ⟩
      exact hGmem
    · obtain ⟨r, hr, hzeroR⟩ := (AhlbergHoffman.A2.mem_geoSet).mp hleft
      have hpass : passageTime ω (u (σ k)) 0 ≤ passageTime ω (u (σ k)) s := by
        rw [← hr]
        exact passageTime_le_of_mem_support ω r hzeroR
      let a := s - u (σ k)
      have htrans : passageTime (latticeShift (u (σ k)) ω) 0 a =
          passageTime ω (u (σ k)) s := by
        rw [AhlbergHoffman.A2.passageTime_latticeShift]
        simp [a]
      have hlow : ω ∈ LowU k := by
        change (passageTime ω 0 (u (σ k)) : ℝ) ≤ M
        rw [AhlbergHoffman.Shape.passageTime_symm ω 0 (u (σ k))]
        calc
          (passageTime ω (u (σ k)) 0 : ℝ) ≤
              (passageTime ω (u (σ k)) s : ℝ) := by exact_mod_cast hpass
          _ = (passageTime (latticeShift (u (σ k)) ω) 0 a : ℝ) := by rw [← htrans]
          _ ≤ M := hlocalUtime a haK
      exact False.elim (hLowUω hlow)
    · obtain ⟨r, hr, hzeroR⟩ := (AhlbergHoffman.A2.mem_geoSet).mp hright
      have hpass : passageTime ω (v (σ k)) 0 ≤ passageTime ω (v (σ k)) t := by
        have hrev : IsGeodesic ω r.reverse := strip_isGeodesic_reverse hr
        have hpass' := passageTime_le_of_mem_support ω r.reverse
          (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hzeroR)
        rw [hrev] at hpass'
        simpa only [AhlbergHoffman.Shape.passageTime_symm ω t (v (σ k))] using hpass'
      let b := t - v (σ k)
      have htrans : passageTime (latticeShift (v (σ k)) ω) 0 b =
          passageTime ω (v (σ k)) t := by
        rw [AhlbergHoffman.A2.passageTime_latticeShift]
        simp [b]
      have hlow : ω ∈ LowV k := by
        change (passageTime ω 0 (v (σ k)) : ℝ) ≤ M
        rw [AhlbergHoffman.Shape.passageTime_symm ω 0 (v (σ k))]
        calc
          (passageTime ω (v (σ k)) 0 : ℝ) ≤
              (passageTime ω (v (σ k)) t : ℝ) := by exact_mod_cast hpass
          _ = (passageTime (latticeShift (v (σ k)) ω) 0 b : ℝ) := by rw [← htrans]
          _ ≤ M := hlocalVtime b hbK
      exact False.elim (hLowVω hlow)
  rcases hk₀ k₀ le_rfl with ⟨hLowU₀, hLowV₀, hG₀, hnormU₀, hnormV₀⟩
  have hB1₀ : P (B1 k₀) ≤ ε / 8 := by
    rw [hB1measure]
    exact hconeBound1
  have hB2₀ : P (B2 k₀) ≤ ε / 8 := by
    rw [hB2measure]
    exact hconeBound2
  have hC₀ : P (C k₀) ≤ ε / 8 := by
    have hle : P (C k₀) ≤ ∑ j ∈ J, P (G j.1 j.2 k₀) :=
      measure_biUnion_finset_le J (fun j => G j.1 j.2 k₀)
    exact hle.trans hG₀
  let E : Fin 8 → Set Config := fun i =>
    if i.val = 0 then B1 k₀ else if i.val = 1 then B2 k₀ else
    if i.val = 2 then LowU k₀ else if i.val = 3 then LowV k₀ else
    if i.val = 4 then LocalU k₀ else if i.val = 5 then LocalV k₀ else
    if i.val = 6 then C k₀ else ∅
  have hEbound (i : Fin 8) : P (E i) ≤ ε / 8 := by
    fin_cases i
    · simpa [E] using hB1₀
    · simpa [E] using hB2₀
    · simpa [E] using hLowU₀
    · simpa [E] using hLowV₀
    · simpa [E] using hLocalUsmall k₀
    · simpa [E] using hLocalVsmall k₀
    · simpa [E] using hC₀
    · simp [E]
  have hBadCover : Bad k₀ ⊆ ⋃ i : Fin 8, E i := by
    intro ω hω
    change ω ∈ B1 k₀ ∪ (B2 k₀ ∪ (LowU k₀ ∪ (LowV k₀ ∪
      (LocalU k₀ ∪ (LocalV k₀ ∪ C k₀))))) at hω
    rcases hω with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [E] using h1⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa [E] using h2⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simpa [E] using h3⟩
    · exact Set.mem_iUnion.mpr ⟨3, by simpa [E] using h4⟩
    · exact Set.mem_iUnion.mpr ⟨4, by simpa [E] using h5⟩
    · exact Set.mem_iUnion.mpr ⟨5, by simpa [E] using h6⟩
    · exact Set.mem_iUnion.mpr ⟨6, by simpa [E] using h7⟩
  have hsumBound : (∑ i : Fin 8, P (E i)) ≤ ∑ i : Fin 8, ε / 8 := by
    apply Finset.sum_le_sum
    intro i hi
    exact hEbound i
  have hsumEight : (∑ i : Fin 8, ε / 8) = ε := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simpa [mul_comm] using
      (ENNReal.div_mul_cancel (by norm_num : (8 : ENNReal) ≠ 0)
        (by norm_num : (8 : ENNReal) ≠ ⊤) : ε / 8 * 8 = ε)
  have hupper : P (F (σ k₀)) ≤ ε := by
    calc
      P (F (σ k₀)) ≤ P (⋃ i : Fin 8, E i) :=
        measure_mono ((hsplit k₀ hnormU₀ hnormV₀).trans hBadCover)
      _ ≤ ∑ i : Fin 8, P (E i) := measure_iUnion_fintype_le P E
      _ ≤ ∑ i : Fin 8, ε / 8 := hsumBound
      _ = ε := hsumEight
  exact (not_lt_of_ge hupper) (hσF k₀)

end AhlbergHoffman.A2.PartC
