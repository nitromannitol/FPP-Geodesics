/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartC.StabilityAux
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartC.SectorAux.Basic
public import AhlbergHoffman.A2.PartC.SectorAux.Shortcut
public import AhlbergHoffman.A2.PartC.SectorAux.Probability
public import AhlbergHoffman.A2.PartC.SectorAux.Avoid
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Sector avoidance and stability of finite geodesics

"The counterclockwise normal angle
separation from `r` to `s` lies in `(0, π)`" is `r(e₁) s(e₂) − r(e₂) s(e₁) > 0`; the wedge `W_x` uses the
exterior reference `G_{−r}(x)`. The wedge is defined only on its domain (`Core/Wedge.lean`: metric
event, rays from `x`, `G_{−r}(x)` strictly outside `[G_r(x), G_s(x)]`, i.e. `EndsCCW (G_s x) (G_{−r} x) (G_r x)`);
that `G_{−r}(x)` lies outside the closed ray interval `I_x = [G_r(x), G_s(x)]` follows from the comparison of
the order of ends with the order of slopes. The first two statements below conclude that this domain holds
almost surely, and the event of the third is "the wedge `W_0` is defined and contains `u` and `v`".
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- **Shortcut from far points of a wedge**: under A2, almost surely at every root `x` the wedge
`W_x = W_x(G_r(x), G_s(x))` with exterior reference `G_{−r}(x)` is defined (metric event, three rays from `x`,
`G_{−r}(x)` strictly outside `[G_r(x), G_s(x)]`), and there are a vertex `z_x` and a radius `R_x` with
`T(z_x, v) < T(x, v)` for every `v ∈ W_x` with `|v − x| ≥ R_x`. -/
theorem ae_sector_shortcut (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r s : Plane →L[ℝ] ℝ}
    (hrs : 0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) - r (toPlane (0, 1)) * s (toPlane (1, 0)))
    {Gr Gs Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : IsCanonicalFamily P Gr r)
    (hGs : IsCanonicalFamily P Gs s) (hGm : IsCanonicalFamily P Gm (-r)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ (hω : IsMetricConfig ω) (hr : Gr ω x ∈ rays ω x) (hs : Gs ω x ∈ rays ω x)
      (hm : Gm ω x ∈ rays ω x) (hext : EndsCCW (Gs ω x) (Gm ω x) (Gr ω x)),
      ∃ (z : ℤ × ℤ) (R : ℝ), ∀ v ∈ wedge (Gr ω x) (Gs ω x) (Gm ω x) hω hr hs hm (Or.inr hext),
        R ≤ ‖toPlane (v - x)‖ → (passageTime ω z v : ℝ) < passageTime ω x v := by
  classical
  have hSlope : SlopeCCW s (-r) r := slopeCCW_s_neg_r_r_of_det_pos hrs
  have hOrder := PartA.ae_endsCCW_iff_slopeCCW P hP hGs hGm hGr
  filter_upwards [ae_isMetricConfig P hP, hGr.1.2.1, hGs.1.2.1, hGm.1.2.1,
      hGr.1.2.2.2, hGs.1.2.2.2, hGm.1.2.2.2, hGr.2, hGs.2, hGm.2, hOrder]
      with ω hω hGrRays hGsRays hGmRays hGrCo hGsCo hGmCo hGrLinear hGsLinear hGmLinear hOrder
  intro x
  have hext : EndsCCW (Gs ω x) (Gm ω x) (Gr ω x) := (hOrder x).2 hSlope
  rcases hGrLinear with ⟨Br, hBr0, hBrLinear⟩
  rcases hGsLinear with ⟨Bs, hBs0, hBsLinear⟩
  rcases hGmLinear with ⟨Bm, hBm0, hBmLinear⟩
  have hBr : IsBusemann ω (Gr ω x) Br :=
    R418.IsBusemann.of_coalesce hBr0 (hGrCo 0 x)
  have hBs : IsBusemann ω (Gs ω x) Bs :=
    R418.IsBusemann.of_coalesce hBs0 (hGsCo 0 x)
  have hBm : IsBusemann ω (Gm ω x) Bm :=
    R418.IsBusemann.of_coalesce hBm0 (hGmCo 0 x)
  obtain ⟨w, hwR, hwS⟩ := exists_lattice_vector_pos_of_det_pos hrs
  have hRpos := eventually_busemann_pos_along_lattice_ray hBr hBrLinear hwR x
  have hSpos := eventually_busemann_pos_along_lattice_ray hBs hBsLinear hwS x
  have hwM : (-r) (toPlane w) < 0 := by
    simpa using (neg_neg_of_pos hwR)
  have hMneg := eventually_busemann_neg_along_lattice_ray hBm hBmLinear hwM x
  have hAll : ∀ᶠ n : ℕ in atTop,
      0 < Br x (x + n • w) ∧ 0 < Bs x (x + n • w) ∧ Bm x (x + n • w) < 0 :=
    hRpos.and (hSpos.and hMneg)
  obtain ⟨n, hn⟩ := hAll.exists
  rcases hn with ⟨hnR, ⟨hnS, hnM⟩⟩
  let z : ℤ × ℤ := x + n • w
  have hRz : 0 < Br x z := by simpa [z] using hnR
  have hSz : 0 < Bs x z := by simpa [z] using hnS
  have hMz : Bm x z < 0 := by simpa [z] using hnM
  have hpass {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
      (hB : IsBusemann ω g B) (hBz : 0 < B x z) :
      ∃ k, (passageTime ω z (g k) : ℝ) < passageTime ω x (g k) := by
    have hevent : ∀ᶠ k : ℕ in atTop,
        0 < (passageTime ω x (g k) : ℝ) - passageTime ω z (g k) :=
      (hB x z).eventually (isOpen_Ioi.mem_nhds hBz)
    obtain ⟨k, hk⟩ := hevent.exists
    exact ⟨k, by linarith⟩
  have hpos : ∀ g ∈ rays ω x,
      (g = Gr ω x ∨ g = Gs ω x ∨ EndsCCW (Gr ω x) g (Gs ω x)) →
        ∃ k, (passageTime ω z (g k) : ℝ) < passageTime ω x (g k) := by
    intro g hg hcase
    rcases hcase with hgR | hgS | hsector
    · subst g
      exact hpass hBr hRz
    · subst g
      exact hpass hBs hSz
    · obtain ⟨h012, h023⟩ := endsCCW_interval_split hsector.rotate hext
      obtain ⟨Bg, hBg⟩ := R418.exists_isBusemann ω hg.2
      let rays₄ : Fin 4 → ℕ → ℤ × ℤ := ![g, Gs ω x, Gm ω x, Gr ω x]
      let B₄ : Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ := ![Bg, Bs, Bm, Br]
      have hrays₄ : ∀ i, rays₄ i ∈ rays ω (rays₄ i 0) := by
        intro i
        fin_cases i
        · simpa [rays₄, rays] using hg.2
        · simpa [rays₄, rays] using (hGsRays x).2
        · simpa [rays₄, rays] using (hGmRays x).2
        · simpa [rays₄, rays] using (hGrRays x).2
      have hends012 : EndsCCW (rays₄ 0) (rays₄ 1) (rays₄ 2) := by
        simpa [rays₄] using h012
      have hends023 : EndsCCW (rays₄ 0) (rays₄ 2) (rays₄ 3) := by
        simpa [rays₄] using h023
      have hB₄ : ∀ i, IsBusemann ω (rays₄ i) (B₄ i) := by
        intro i
        fin_cases i
        · simpa [rays₄, B₄] using hBg
        · simpa [rays₄, B₄] using hBs
        · simpa [rays₄, B₄] using hBm
        · simpa [rays₄, B₄] using hBr
      let θ : ℝ := min (Br x z) (Bs x z) / 2
      have hθ : 0 < θ := by
        dsimp [θ]
        positivity
      have hθs : θ < Bs x z := by
        dsimp [θ]
        have hm := min_le_right (Br x z) (Bs x z)
        linarith
      have hθr : θ < Br x z := by
        dsimp [θ]
        have hm := min_le_left (Br x z) (Bs x z)
        linarith
      have hθm : Bm x z < θ := lt_trans hMz hθ
      have halternate := PartA.not_busemann_alternate hω hrays₄ hends012 hends023 hB₄ x z θ
      have hBgz : 0 < Bg x z := by
        by_contra hnot
        have hnonpos : Bg x z ≤ 0 := le_of_not_gt hnot
        have hfirst : B₄ 0 x z < θ := by
          simpa [B₄] using (lt_of_le_of_lt hnonpos hθ)
        exact halternate ⟨hfirst, hθs, hθm, hθr⟩
      exact hpass hBg hBgz
  obtain ⟨R, hR⟩ := exists_radius_passageTime_lt_of_interval hω (hGrRays x)
    (hGsRays x) (hGmRays x) hext hpos
  exact ⟨hω, hGrRays x, hGsRays x, hGmRays x, hext, z, R, hR⟩

/-- **Sector avoidance, pathwise**: under A2, almost surely the wedge `W_0` (with
exterior reference `G_{−r}(0)`) is defined and, for every finite `K`, there is a radius beyond which no geodesic
between two points of `W_0` meets `K`. -/
theorem ae_sector_avoid (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r s : Plane →L[ℝ] ℝ}
    (hrs : 0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) - r (toPlane (0, 1)) * s (toPlane (1, 0)))
    {Gr Gs Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : IsCanonicalFamily P Gr r)
    (hGs : IsCanonicalFamily P Gs s) (hGm : IsCanonicalFamily P Gm (-r)) :
    ∀ᵐ ω ∂P, ∃ (hω : IsMetricConfig ω) (hr : Gr ω 0 ∈ rays ω 0) (hs : Gs ω 0 ∈ rays ω 0)
      (hm : Gm ω 0 ∈ rays ω 0) (hext : EndsCCW (Gs ω 0) (Gm ω 0) (Gr ω 0)),
      ∀ K : Finset (ℤ × ℤ), ∃ R : ℝ,
        ∀ u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext),
          ∀ v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext),
            R ≤ ‖toPlane u‖ → R ≤ ‖toPlane v‖ → ∀ z ∈ K, z ∉ geoSet ω u v := by
  exact ae_sector_avoid_proof P hGr hGs hGm (ae_sector_shortcut P hP hrs hGr hGs hGm)

/-- **Sector avoidance in probability**: under A2, for every finite `K`,
`sup_{|u|, |v| ≥ N} P(Geo(u, v) ∩ K ≠ ∅, u, v ∈ W_0) → 0` as `N → ∞` (the event `u, v ∈ W_0` includes that
`W_0` is defined, which holds almost surely by the pathwise statement). -/
theorem tendsto_sector_probability (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r s : Plane →L[ℝ] ℝ}
    (hrs : 0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) - r (toPlane (0, 1)) * s (toPlane (1, 0)))
    {Gr Gs Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : IsCanonicalFamily P Gr r)
    (hGs : IsCanonicalFamily P Gs s) (hGm : IsCanonicalFamily P Gm (-r)) (K : Finset (ℤ × ℤ)) :
    Tendsto (fun N : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
      (_ : (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖),
        P {ω | (∃ z ∈ K, z ∈ geoSet ω u v) ∧
          ∃ (hω : IsMetricConfig ω) (hr : Gr ω 0 ∈ rays ω 0) (hs : Gs ω 0 ∈ rays ω 0)
            (hm : Gm ω 0 ∈ rays ω 0) (hext : EndsCCW (Gs ω 0) (Gm ω 0) (Gr ω 0)),
            u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext) ∧
              v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext)}) atTop (𝓝 0) := by
  classical
  let bad : ℕ → Set Config := fun N => sectorProbabilityBadEvent Gr Gs K N
  have hC13 := ae_sector_avoid P hP hrs hGr hGs hGm
  have hbadMeas (N : ℕ) : MeasurableSet (bad N) := by
    exact measurableSet_sectorProbabilityBadEvent Gr Gs hGr.1.1 hGs.1.1 K N
  have hbadAnti : Antitone bad := by
    intro n m hnm ω hω
    change ω ∈ sectorProbabilityBadEvent Gr Gs K m at hω
    change ω ∈ sectorProbabilityBadEvent Gr Gs K n
    rcases Set.mem_iUnion.mp hω with ⟨u, hu⟩
    rcases Set.mem_iUnion.mp hu with ⟨v, hv⟩
    change (m : ℝ) ≤ ‖toPlane u‖ ∧ (m : ℝ) ≤ ‖toPlane v‖ ∧
      (∃ z ∈ K, z ∈ geoSet ω u v) ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v at hv
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, ?_⟩⟩
    change (n : ℝ) ≤ ‖toPlane u‖ ∧ (n : ℝ) ≤ ‖toPlane v‖ ∧
      (∃ z ∈ K, z ∈ geoSet ω u v) ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v
    rcases hv with ⟨hmu, hmv, hhit, huW, hvW⟩
    exact ⟨(Nat.cast_le.mpr hnm).trans hmu, (Nat.cast_le.mpr hnm).trans hmv,
      hhit, huW, hvW⟩
  have hbadInterNull : P (⋂ n, bad n) = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp hC13)
    intro ω hω hgood
    rcases hgood with ⟨hmetric, hr, hs, hm, hext, havoid⟩
    obtain ⟨R, hR⟩ := havoid K
    let n : ℕ := ⌈max R 0⌉₊
    have hRleN : R ≤ (n : ℝ) := by
      dsimp [n]
      exact (le_max_left R 0).trans (Nat.le_ceil (max R 0))
    rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hω n) with ⟨u, hu⟩
    rcases Set.mem_iUnion.mp hu with ⟨v, hv⟩
    change (n : ℝ) ≤ ‖toPlane u‖ ∧ (n : ℝ) ≤ ‖toPlane v‖ ∧
      (∃ z ∈ K, z ∈ geoSet ω u v) ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v at hv
    rcases hv with ⟨hnu, hnv, hhit, huWalk, hvWalk⟩
    have huW : u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0)
        hmetric hr hs hm (Or.inr hext) :=
      (Barrier.mem_wedgeByWalkEvent_iff (a := fun ω => Gr ω 0)
        (b := fun ω => Gs ω 0) hmetric hr hs hm hext u).mp huWalk
    have hvW : v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0)
        hmetric hr hs hm (Or.inr hext) :=
      (Barrier.mem_wedgeByWalkEvent_iff (a := fun ω => Gr ω 0)
        (b := fun ω => Gs ω 0) hmetric hr hs hm hext v).mp hvWalk
    rcases hhit with ⟨z, hzK, hzGeo⟩
    exact (hR u huW v hvW (hRleN.trans hnu) (hRleN.trans hnv) z hzK) hzGeo
  have hbadLimit := tendsto_measure_iInter_atTop (μ := P)
    (s := bad) (fun N => (hbadMeas N).nullMeasurableSet) hbadAnti
    ⟨0, measure_ne_top P (bad 0)⟩
  rw [hbadInterNull] at hbadLimit
  have hbadTendsto : Tendsto (fun N => P (bad N)) atTop (𝓝 0) := hbadLimit
  have hpairBound (N : ℕ) (u v : ℤ × ℤ)
      (hN : (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖) :
      P {ω | (∃ z ∈ K, z ∈ geoSet ω u v) ∧
        ∃ (hω : IsMetricConfig ω) (hr : Gr ω 0 ∈ rays ω 0) (hs : Gs ω 0 ∈ rays ω 0)
          (hm : Gm ω 0 ∈ rays ω 0) (hext : EndsCCW (Gs ω 0) (Gm ω 0) (Gr ω 0)),
          u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext) ∧
            v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext)} ≤ P (bad N) := by
    apply measure_mono
    intro ω hω
    rcases hω with ⟨hhit, hmetric, hr, hs, hm, hext, huW, hvW⟩
    change ω ∈ sectorProbabilityBadEvent Gr Gs K N
    apply Set.mem_iUnion.mpr
    refine ⟨u, Set.mem_iUnion.mpr ⟨v, ?_⟩⟩
    change (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖ ∧
      (∃ z ∈ K, z ∈ geoSet ω u v) ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) u ∧
      ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gr ω 0) (fun ω => Gs ω 0) v
    exact ⟨hN.1, hN.2, hhit,
      (Barrier.mem_wedgeByWalkEvent_iff (a := fun ω => Gr ω 0)
        (b := fun ω => Gs ω 0) hmetric hr hs hm hext u).mpr huW,
      (Barrier.mem_wedgeByWalkEvent_iff (a := fun ω => Gr ω 0)
        (b := fun ω => Gs ω 0) hmetric hr hs hm hext v).mpr hvW⟩
  have hsupBound (N : ℕ) :
      (⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (N : ℝ) ≤ ‖toPlane u‖ ∧ (N : ℝ) ≤ ‖toPlane v‖),
          P {ω | (∃ z ∈ K, z ∈ geoSet ω u v) ∧
            ∃ (hω : IsMetricConfig ω) (hr : Gr ω 0 ∈ rays ω 0) (hs : Gs ω 0 ∈ rays ω 0)
              (hm : Gm ω 0 ∈ rays ω 0) (hext : EndsCCW (Gs ω 0) (Gm ω 0) (Gr ω 0)),
              u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext) ∧
                v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext)}) ≤ P (bad N) := by
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    apply iSup_le
    intro hN
    exact hpairBound N u v hN
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbadTendsto
    (fun _ => zero_le) hsupBound

/-- **Stability of finite geodesics** (deterministic): if `ω^{(j)} → ω` coordinatewise, the
`ω^{(j)}` have positive weights and unique finite geodesics, and `ω` lies in the metric event, then for
each pair `x, y` the geodesic walks from `x` to `y` for `ω^{(j)}` and for `ω` are eventually the same. -/
theorem eventually_isGeodesic_iff {ω : Config} (hω : IsMetricConfig ω) {ωs : ℕ → Config}
    (hpos : ∀ j e, 0 < ωs j e) (huniq : ∀ j (u v : ℤ × ℤ), ∃! p : grid.Walk u v, IsGeodesic (ωs j) p)
    (hconv : ∀ e, Tendsto (fun j => ωs j e) atTop (𝓝 (ω e))) (x y : ℤ × ℤ) :
    ∀ᶠ j in atTop, ∀ p : grid.Walk x y, IsGeodesic (ωs j) p ↔ IsGeodesic ω p := by
  classical
  obtain ⟨p₀, hp₀, hp₀uniq⟩ := hω.2.2 x y
  have : Nonempty (grid.Walk x y) := ⟨p₀⟩
  let C : ℝ := (passageTime ω x y : ℝ) + 1
  let B : Set (ℤ × ℤ) := {z | (passageTime ω x z : ℝ) ≤ C}
  have hBfinite : B.Finite := hω.2.1 x C
  have hxB : x ∈ B := by
    change (passageTime ω x x : ℝ) ≤ C
    rw [Shape.passageTime_self]
    dsimp [C]
    positivity
  have hyB : y ∈ B := by
    change (passageTime ω x y : ℝ) ≤ C
    dsimp [C]
    linarith
  let n : ℕ := hBfinite.toFinset.card + 1
  have hSfinite : {q : grid.Walk x y | q.length < n}.Finite := finite_setOf_length_lt x y n
  let S : Finset (grid.Walk x y) := hSfinite.toFinset
  have hlen_in_B {q : grid.Walk x y} (hqpath : q.IsPath)
      (hqB : ∀ z ∈ q.support, z ∈ B) : q.length < n := by
    have hsub : q.support.toFinset ⊆ hBfinite.toFinset := by
      intro z hz
      exact hBfinite.mem_toFinset.mpr (hqB z (List.mem_toFinset.mp hz))
    have hcard := Finset.card_le_card hsub
    have hcard' : q.support.toFinset.card = q.length + 1 := by
      rw [List.toFinset_card_of_nodup hqpath.support_nodup, SimpleGraph.Walk.length_support]
    rw [hcard'] at hcard
    have hlen : q.length < hBfinite.toFinset.card + 1 := by omega
    simpa [n] using hlen
  have hp₀path : p₀.IsPath := Glue.isPath_of_isGeodesic hω.1 hp₀
  have hp₀B : ∀ z ∈ p₀.support, z ∈ B := by
    intro z hz
    have hpass := passageTime_le_of_mem_support ω p₀ hz
    have hpass' : (passageTime ω x z : ℝ) ≤ (walkCost ω p₀ : ℝ) := by
      exact_mod_cast hpass
    have hbound : (walkCost ω p₀ : ℝ) ≤ C := by
      rw [hp₀]
      dsimp [C]
      linarith
    exact Set.mem_ofPred_eq.mpr (hpass'.trans hbound)
  have hp₀short : p₀.length < n := hlen_in_B hp₀path hp₀B
  have hp₀S : p₀ ∈ S := hSfinite.mem_toFinset.mpr hp₀short
  let N : Set (ℤ × ℤ) := ⋃ z ∈ B, grid.neighborSet z
  have hNfinite : N.Finite := by
    change (⋃ z ∈ B, grid.neighborSet z).Finite
    exact hBfinite.biUnion (fun z hz => grid_neighborSet_finite z)
  let F : Finset (Σ z : ℤ × ℤ, grid.Walk x z) :=
    hNfinite.toFinset.sigma (fun z => (finite_setOf_length_lt x z n).toFinset)
  have hExitEach (a : Σ z : ℤ × ℤ, grid.Walk x z) :
      ∀ᶠ j in atTop, a.1 ∉ B → C < (walkCost (ωs j) a.2 : ℝ) := by
    by_cases haB : a.1 ∈ B
    · exact Filter.Eventually.of_forall (fun _ hout => (hout haB).elim)
    · have htime : C < (passageTime ω x a.1 : ℝ) := by
        have hnot : ¬ (passageTime ω x a.1 : ℝ) ≤ C := by
          simpa [B] using haB
        exact lt_of_not_ge hnot
      have hcost : (passageTime ω x a.1 : ℝ) ≤ (walkCost ω a.2 : ℝ) := by
        exact_mod_cast passageTime_le_of_mem_support ω a.2 a.2.end_mem_support
      have hlim : C < (walkCost ω a.2 : ℝ) := htime.trans_le hcost
      filter_upwards [(tendsto_walkCost_real hconv a.2).eventually
        (isOpen_Ioi.mem_nhds hlim)] with j hj hout
      exact hj
  have hExitEventually : ∀ᶠ j in atTop, ∀ a ∈ F,
      a.1 ∉ B → C < (walkCost (ωs j) a.2 : ℝ) :=
    eventually_forall_mem_finset F (fun a ha => hExitEach a)
  have h₀below : ∀ᶠ j in atTop, (walkCost (ωs j) p₀ : ℝ) < C := by
    have hlim : (walkCost ω p₀ : ℝ) < C := by
      rw [hp₀]
      dsimp [C]
      linarith
    exact (tendsto_walkCost_real hconv p₀).eventually (isOpen_Iio.mem_nhds hlim)
  have hcompEach (q : grid.Walk x y) (hq : q ∈ S) :
      ∀ᶠ j in atTop, q ≠ p₀ →
        (walkCost (ωs j) p₀ : ℝ) < (walkCost (ωs j) q : ℝ) := by
    by_cases hqp : q = p₀
    · exact Filter.Eventually.of_forall (fun _ hne => (hne hqp).elim)
    · have hle : walkCost ω p₀ ≤ walkCost ω q := by
        rw [hp₀]
        exact Shape.passageTime_le_walkCost ω q
      have hne : walkCost ω p₀ ≠ walkCost ω q := by
        intro heq
        have hqgeo : IsGeodesic ω q := by
          change walkCost ω q = passageTime ω x y
          calc
            walkCost ω q = walkCost ω p₀ := heq.symm
            _ = passageTime ω x y := hp₀
        exact hqp (hp₀uniq q hqgeo)
      have hstrictNN : walkCost ω p₀ < walkCost ω q := lt_of_le_of_ne hle hne
      have hstrict : (walkCost ω p₀ : ℝ) < (walkCost ω q : ℝ) := by
        exact_mod_cast hstrictNN
      filter_upwards [(tendsto_walkCost_real hconv p₀).eventually_lt
        (tendsto_walkCost_real hconv q) hstrict] with j hj hne
      exact hj
  have hScomp : ∀ᶠ j in atTop, ∀ q ∈ S, q ≠ p₀ →
      (walkCost (ωs j) p₀ : ℝ) < (walkCost (ωs j) q : ℝ) :=
    eventually_forall_mem_finset S hcompEach
  filter_upwards [hExitEventually, h₀below, hScomp] with j hjExit hj₀below hjcomp
  have hgeo_short {q : grid.Walk x y} (hq : IsGeodesic (ωs j) q)
      (hqcost : (walkCost (ωs j) q : ℝ) < C) : q.length < n := by
    have hqpath : q.IsPath := Glue.isPath_of_isGeodesic (hpos j) hq
    have hqB : ∀ z ∈ q.support, z ∈ B := by
      intro z hz
      by_contra hzB
      have hbadIdx : ∃ i, i ≤ q.length ∧ q.getVert i ∉ B := by
        obtain ⟨i, hzi, hi⟩ :=
          (SimpleGraph.Walk.mem_support_iff_exists_getVert).mp hz
        exact ⟨i, hi, by simpa [hzi] using hzB⟩
      let i := Nat.find hbadIdx
      have hi := Nat.find_spec hbadIdx
      have hiPos : 0 < i := by
        by_contra h
        have hiZero : i = 0 := by omega
        have hvert : q.getVert i = x := by
          rw [hiZero, SimpleGraph.Walk.getVert_zero]
        have hmem : q.getVert i ∈ B := by
          rw [hvert]
          exact hxB
        exact hi.2 hmem
      have hbefore : ∀ k < i, q.getVert k ∈ B := by
        intro k hk
        have hkbound : k ≤ q.length := by omega
        by_contra hkB
        exact (Nat.find_min hbadIdx hk) ⟨hkbound, hkB⟩
      have hiCard : i ≤ hBfinite.toFinset.card := by
        let I := Finset.range i
        have hinj : Set.InjOn q.getVert I := by
          intro k hk l hl hkl
          have hk' : k < i := by simpa [I] using hk
          have hl' : l < i := by simpa [I] using hl
          have hkbound : k ≤ q.length := by omega
          have hlbound : l ≤ q.length := by omega
          have hklt : k < q.support.length := by
            rw [SimpleGraph.Walk.length_support]
            omega
          have hllt : l < q.support.length := by
            rw [SimpleGraph.Walk.length_support]
            omega
          have hgetk := q.getVert_eq_support_getElem hkbound
          have hgetl := q.getVert_eq_support_getElem hlbound
          have heq : q.support[k] = q.support[l] := by
            rw [← hgetk, ← hgetl]
            exact hkl
          exact (hqpath.support_nodup.getElem_inj_iff (i := k) (j := l)
            (hi := hklt) (hj := hllt)).mp heq
        have hcard : (I.image q.getVert).card = i := by
          rw [Finset.card_image_iff.mpr hinj, Finset.card_range]
        have hsub : I.image q.getVert ⊆ hBfinite.toFinset := by
          intro w hw
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
          exact hBfinite.mem_toFinset.mpr (hbefore k (Finset.mem_range.mp hk))
        have := Finset.card_le_card hsub
        rw [hcard] at this
        exact this
      have hprevB : q.getVert (i - 1) ∈ B := hbefore (i - 1) (by omega)
      have hout : q.getVert i ∉ B := hi.2
      have hN : q.getVert i ∈ N := by
        change q.getVert i ∈ ⋃ b ∈ B, grid.neighborSet b
        simp only [Set.mem_iUnion]
        refine ⟨q.getVert (i - 1), hprevB, ?_⟩
        change grid.Adj (q.getVert (i - 1)) (q.getVert i)
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
          q.adj_getVert_succ (by omega : i - 1 < q.length)
      let a : Σ z : ℤ × ℤ, grid.Walk x z := ⟨q.getVert i, q.take i⟩
      have hrlen : (q.take i).length < n := by
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi.1]
        dsimp [n]
        omega
      have haF : a ∈ F := by
        simp only [a, F, Finset.mem_sigma]
        exact ⟨hNfinite.mem_toFinset.mpr hN,
          (finite_setOf_length_lt x (q.getVert i) n).mem_toFinset.mpr hrlen⟩
      have hsplit : walkCost (ωs j) (q.take i) + walkCost (ωs j) (q.drop i) =
          walkCost (ωs j) q := by
        rw [← walkCost_append, SimpleGraph.Walk.append_take_drop_eq]
      have hprefix : walkCost (ωs j) (q.take i) ≤ walkCost (ωs j) q := by
        rw [← hsplit]
        exact le_add_of_nonneg_right (by positivity)
      have hprefix' : (walkCost (ωs j) (q.take i) : ℝ) ≤ (walkCost (ωs j) q : ℝ) := by
        exact_mod_cast hprefix
      have hbarrier := hjExit a haF hout
      have : C < (walkCost (ωs j) q : ℝ) := lt_of_lt_of_le hbarrier hprefix'
      exact (not_lt_of_ge hqcost.le this)
    exact hlen_in_B hqpath hqB
  have hmincost : ∀ q : grid.Walk x y, walkCost (ωs j) p₀ ≤ walkCost (ωs j) q := by
    intro q
    by_contra hle
    have hqLt : walkCost (ωs j) q < walkCost (ωs j) p₀ := lt_of_not_ge hle
    obtain ⟨g, hg, hgunique⟩ := huniq j x y
    have hgle : walkCost (ωs j) g ≤ walkCost (ωs j) q := by
      rw [hg]
      exact Shape.passageTime_le_walkCost (ωs j) q
    have hgc : (walkCost (ωs j) g : ℝ) < C := by
      have hgle' : (walkCost (ωs j) g : ℝ) ≤ (walkCost (ωs j) q : ℝ) := by
        exact_mod_cast hgle
      have hqLt' : (walkCost (ωs j) q : ℝ) < (walkCost (ωs j) p₀ : ℝ) := by
        exact_mod_cast hqLt
      exact hgle'.trans_lt (hqLt'.trans hj₀below)
    have hglength := hgeo_short hg hgc
    have hgS : g ∈ S := hSfinite.mem_toFinset.mpr hglength
    have hgne : g ≠ p₀ := by
      intro h
      subst g
      exact (not_lt_of_ge hgle) hqLt
    have hcomparison := hjcomp g hgS hgne
    have hgle'' : (walkCost (ωs j) g : ℝ) ≤ (walkCost (ωs j) q : ℝ) := by
      exact_mod_cast hgle
    have hqLt'' : (walkCost (ωs j) q : ℝ) < (walkCost (ωs j) p₀ : ℝ) := by
      exact_mod_cast hqLt
    linarith
  have hp₀j : IsGeodesic (ωs j) p₀ := by
    unfold IsGeodesic AhlbergHoffman.passageTime
    exact le_antisymm (le_ciInf hmincost) (ciInf_le (OrderBot.bddBelow _) p₀)
  obtain ⟨pⱼ, hpⱼ, hpⱼuniq⟩ := huniq j x y
  have hpⱼ_eq : pⱼ = p₀ := (hpⱼuniq p₀ hp₀j).symm
  have hpuniq : ∀ q : grid.Walk x y, IsGeodesic (ωs j) q → q = p₀ := by
    intro q hq
    exact (hpⱼuniq q hq).trans hpⱼ_eq
  intro p
  exact Iff.intro
    (fun hp => by
    have hpeq := hpuniq p hp
    subst p
    exact hp₀)
    (fun hp => by
    have hpeq := hp₀uniq p hp
    subst p
    exact hp₀j)

end AhlbergHoffman.A2.PartC
