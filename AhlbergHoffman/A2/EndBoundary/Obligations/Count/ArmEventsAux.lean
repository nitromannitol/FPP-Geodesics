/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Helper lemmas for `measurableSet_arm_events`

Borel tests for the arms (Part IV, Section 3) for a measurable
family of paths `g : Config → ℕ → ℤ × ℤ`:

* `armEvents_measurableSet_dir_eq`: `{ω | dir (g ω) = {u}}` is measurable (a countable Boolean
  combination of the coordinates: `u` is a cluster point of the unit directions and, for every `n`,
  the unit directions eventually avoid the compact set of unit vectors at distance `≥ 1/(n+1)`
  from `u`);
* `armEvents_measurableSet_busemannLinearTo`: `{ω | BusemannLinearTo ω (g ω) r}` is measurable
  (the Busemann limits exist for all pairs of sites and the limit function, which is measurable,
  satisfies a countable test along the cofinite filter);
* `armEvents_measurableSet_coalesce`: the coalescence event is measurable.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-! ### Eventually and frequently events -/

theorem armEvents_measurableSet_frequently {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    (hP : ∀ k, MeasurableSet {ω | P k ω}) :
    MeasurableSet {ω | ∃ᶠ k in atTop, P k ω} := by
  have h : {ω | ∃ᶠ k in atTop, P k ω} = ⋂ N : ℕ, ⋃ k ∈ Ici N, {ω | P k ω} := by
    ext ω
    simp [Filter.frequently_atTop]
  rw [h]
  exact MeasurableSet.iInter fun N =>
    MeasurableSet.biUnion (Set.to_countable _) fun k _ => hP k

theorem armEvents_measurableSet_eventually {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    (hP : ∀ k, MeasurableSet {ω | P k ω}) :
    MeasurableSet {ω | ∀ᶠ k in atTop, P k ω} := by
  have h : {ω | ∀ᶠ k in atTop, P k ω} = {ω | ∃ᶠ k in atTop, ¬ P k ω}ᶜ := by
    ext ω
    simp [Filter.not_frequently]
  rw [h]
  exact (armEvents_measurableSet_frequently fun k => (hP k).compl).compl

/-! ### Coalescence -/

theorem armEvents_measurableSet_coalesce {g h : Config → ℕ → ℤ × ℤ}
    (hg : ∀ k, Measurable fun ω => g ω k) (hh : ∀ k, Measurable fun ω => h ω k) :
    MeasurableSet {ω | Coalesce (g ω) (h ω)} := by
  have hset : {ω | Coalesce (g ω) (h ω)} =
      ⋃ i : ℕ, ⋃ j : ℕ, ⋂ k : ℕ, {ω | g ω (i + k) = h ω (j + k)} := by
    ext ω
    simp [Coalesce]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iInter fun k => measurableSet_eq_fun (hg (i + k)) (hh (j + k))

/-! ### The Busemann test -/

/-- The passage time along a measurable family of sites is measurable. -/
theorem armEvents_measurable_passageTime {g : Config → ℕ → ℤ × ℤ}
    (hg : ∀ k, Measurable fun ω => g ω k) (x : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω => (passageTime ω x (g ω k) : ℝ) := by
  have h : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
  exact h.comp (measurable_id.prodMk (hg k))

theorem armEvents_measurableSet_busemannLinearTo {g : Config → ℕ → ℤ × ℤ}
    (hg : ∀ k, Measurable fun ω => g ω k) (r : Plane →L[ℝ] ℝ) :
    MeasurableSet {ω | BusemannLinearTo ω (g ω) r} := by
  let B : Config → ℤ × ℤ → ℤ × ℤ → ℝ := fun ω x y => limUnder atTop fun k =>
    (passageTime ω x (g ω k) : ℝ) - passageTime ω y (g ω k)
  have hT (x : ℤ × ℤ) (k : ℕ) := armEvents_measurable_passageTime hg x k
  have hB (x y : ℤ × ℤ) : Measurable fun ω => B ω x y :=
    (StronglyMeasurable.limUnder
      (fun k => ((hT x k).sub (hT y k)).stronglyMeasurable)).measurable
  have heq (ω : Config) : BusemannLinearTo ω (g ω) r ↔
      IsBusemann ω (g ω) (B ω) ∧
        Tendsto (fun y : ℤ × ℤ => |B ω 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    constructor
    · rintro ⟨b, hb, hbr⟩
      have h : B ω = b := by
        funext x y
        exact (hb x y).limUnder_eq
      rw [h]
      exact ⟨hb, hbr⟩
    · rintro ⟨hb, hbr⟩
      exact ⟨B ω, hb, hbr⟩
  simp_rw [heq, IsBusemann, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      measurableSet_tendsto_fun (fun k => (hT x k).sub (hT y k)) (hB x y)
  · have : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated :=
      HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩
    have hm (y : ℤ × ℤ) : Measurable fun ω => |B ω 0 y - r (toPlane y)| / ‖toPlane y‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((hB 0 y).sub (measurable_const (a := r (toPlane y)))).norm.div_const ‖toPlane y‖
    exact measurableSet_tendsto_fun hm (measurable_const (a := (0 : ℝ)))

/-! ### Directions -/

/-- A normalized lattice point has norm `0` (the origin) or `1`. -/
theorem armEvents_norm_unitDir (z : ℤ × ℤ) : ‖unitDir z‖ = 0 ∨ ‖unitDir z‖ = 1 := by
  by_cases hz : ‖toPlane z‖ = 0
  · left
    rw [unitDir, norm_smul, hz]
    simp
  · right
    rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]

/-- Events about the normalized sites of a measurable family of paths are measurable. -/
theorem armEvents_measurableSet_unitDir {g : Config → ℕ → ℤ × ℤ}
    (hg : ∀ k, Measurable fun ω => g ω k) (k : ℕ) (S : Set Plane) :
    MeasurableSet {ω | unitDir (g ω k) ∈ S} :=
  (hg k) (Set.to_countable (unitDir ⁻¹' S)).measurableSet

/-- Countable reformulation of `{v | ‖v‖ = 1 ∧ v` is a cluster point of `f` `} = {u}` for a
sequence of vectors of norm `0` or `1`. -/
theorem armEvents_dir_eq_iff {f : ℕ → Plane} {u : Plane} (hu : ‖u‖ = 1)
    (hf : ∀ k, ‖f k‖ = 0 ∨ ‖f k‖ = 1) :
    {v : Plane | ‖v‖ = 1 ∧ MapClusterPt v atTop f} = {u} ↔
      MapClusterPt u atTop f ∧ ∀ n : ℕ, ∀ᶠ k in atTop,
        f k ∉ Metric.sphere (0 : Plane) 1 ∩ {v | 1 / ((n : ℝ) + 1) ≤ dist v u} := by
  constructor
  · intro h
    have hmem : u ∈ {v : Plane | ‖v‖ = 1 ∧ MapClusterPt v atTop f} := by rw [h]; rfl
    refine ⟨hmem.2, fun n => ?_⟩
    by_contra hcon
    have hfreq : ∃ᶠ k in atTop,
        f k ∈ Metric.sphere (0 : Plane) 1 ∩ {v | 1 / ((n : ℝ) + 1) ≤ dist v u} := by
      exact (Filter.not_eventually.mp hcon).mono fun k hk => not_not.mp hk
    have hC : IsCompact (Metric.sphere (0 : Plane) 1 ∩ {v | 1 / ((n : ℝ) + 1) ≤ dist v u}) :=
      (isCompact_sphere (0 : Plane) 1).inter_right
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    obtain ⟨v, hvC, hvcl⟩ := hC.exists_mapClusterPt_of_frequently hfreq
    have hvu : v ∈ ({u} : Set Plane) := by
      rw [← h]
      exact ⟨by simpa using hvC.1, hvcl⟩
    have hv : v = u := hvu
    have h1 : 1 / ((n : ℝ) + 1) ≤ dist v u := hvC.2
    rw [hv, dist_self] at h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rintro ⟨hcl, hev⟩
    ext v
    constructor
    · rintro ⟨hv1, hvcl⟩
      by_contra hvu
      have hvu' : v ≠ u := hvu
      have hε : 0 < dist v u := dist_pos.mpr hvu'
      have hε2 : dist v u ≤ 2 := by
        calc dist v u ≤ ‖v‖ + ‖u‖ := by simpa [dist_eq_norm] using norm_sub_le v u
          _ = 2 := by rw [hv1, hu]; norm_num
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      have hfreq : ∃ᶠ k in atTop, f k ∈ Metric.ball v (dist v u / 2) :=
        mapClusterPt_iff_frequently.mp hvcl _ (Metric.ball_mem_nhds v (half_pos hε))
      obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (hev n)).exists
      apply hk2
      rw [Metric.mem_ball] at hk1
      have hk0 : ‖f k‖ ≠ 0 := by
        intro h0
        have h00 : f k = 0 := norm_eq_zero.mp h0
        rw [h00, dist_zero_left, hv1] at hk1
        linarith
      have hk1' : ‖f k‖ = 1 := (hf k).resolve_left hk0
      refine ⟨by simpa using hk1', ?_⟩
      have htri : dist v u ≤ dist v (f k) + dist (f k) u := dist_triangle v (f k) u
      rw [dist_comm v (f k)] at htri
      show 1 / ((n : ℝ) + 1) ≤ dist (f k) u
      linarith
    · intro hv
      have hv' : v = u := hv
      subst hv'
      exact ⟨hu, hcl⟩

theorem armEvents_measurableSet_dir_eq {g : Config → ℕ → ℤ × ℤ}
    (hg : ∀ k, Measurable fun ω => g ω k) (u : Plane) :
    MeasurableSet {ω | dir (g ω) = {u}} := by
  by_cases hu : ‖u‖ = 1
  · have hset : {ω | dir (g ω) = {u}} =
        {ω | ∀ n : ℕ, ∃ᶠ k in atTop, unitDir (g ω k) ∈ Metric.ball u (1 / ((n : ℝ) + 1))} ∩
        ⋂ n : ℕ, {ω | ∀ᶠ k in atTop, unitDir (g ω k) ∉
          Metric.sphere (0 : Plane) 1 ∩ {v | 1 / ((n : ℝ) + 1) ≤ dist v u}} := by
      ext ω
      have h := armEvents_dir_eq_iff (f := fun k => unitDir (g ω k)) hu
        (fun k => armEvents_norm_unitDir (g ω k))
      have hcl : MapClusterPt u atTop (fun k => unitDir (g ω k)) ↔
          ∀ n : ℕ, ∃ᶠ k in atTop, unitDir (g ω k) ∈ Metric.ball u (1 / ((n : ℝ) + 1)) := by
        have hb : (𝓝 u).HasBasis (fun _ : ℕ => True)
            fun n : ℕ => Metric.ball u (1 / ((n : ℝ) + 1)) :=
          Metric.nhds_basis_ball_inv_nat_succ
        rw [hb.mapClusterPt_iff_frequently]
        simp
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [← hcl]
      exact h
    rw [hset]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun n => ?_)
    · simp_rw [ofPred_forall]
      exact MeasurableSet.iInter fun n => armEvents_measurableSet_frequently fun k =>
        armEvents_measurableSet_unitDir hg k _
    · refine armEvents_measurableSet_eventually fun k => ?_
      exact (armEvents_measurableSet_unitDir hg k _).compl
  · have : {ω | dir (g ω) = {u}} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have hmem : u ∈ dir (g ω) := by rw [h]; rfl
      exact hu hmem.1
    rw [this]
    exact MeasurableSet.empty

end AhlbergHoffman.A2.EndBoundary
