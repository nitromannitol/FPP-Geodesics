/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.OrbitSides
public import AhlbergHoffman.A2.PartE.Route.OrbitLine
public import AhlbergHoffman.A2.PartE.Route.VelocityParallel
public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.RayArcs
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketOrder
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal

/-!
# The pocket is thin, the tail of `G_{-a}` and the end order

Cell form of the crossing-system proposition.

* `ae_pocketVertices_thin_route`: `P_+`-almost surely the vertices of the pocket `W_m` far from the origin
  lie in every cone about `u_J`. The rays `g_m^±` have the single direction `u_J` (`PartB.ae_gap_dir_eq_corner`,
  carried to `P_+` by `map_env_plusMeasure_ac_of_varParam`), the vertices `x̃_{-N}^-` go to infinity in the
  direction `-u_J` (the velocity is parallel to `u_J`) and are not on the right of `Λ_m`; the
  planar lemma `eventually_isLeftOf_of_notMem_dir` then puts every far path avoiding `u_J` on the left of
  `Λ_m`.
* `ae_tail_Gm_isLeftOf_route`: the tail of `G_{-a}(x̃_0^-)` avoids the direction `u_J`
  (`Dir(G_{-a}) ⊆ S_{-a}`, `u_J ∉ S_{-a}`), so it is eventually on the left of `Λ_0`.
* `ae_endsOrder_route`: the four-end algebra of the pocket order of the level line of the crossing
  sequence (`pocket_endsCCW`) with the order `G_{-a}, G_a, G_b` of the canonical ends.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Velocities and directions of paths -/

/-- A vector of the plane with lattice coordinates in `[-1, 1]` has norm at most `2`. -/
theorem endsOrder_norm_toPlane_le (v : ℤ × ℤ) (h1 : |v.1| ≤ 1) (h2 : |v.2| ≤ 1) :
    ‖toPlane v‖ ≤ 2 := by
  rw [toPlane, EuclideanSpace.norm_eq]
  have a1 : ((v.1 : ℝ)) ^ 2 ≤ 1 := by
    have : |(v.1 : ℝ)| ≤ 1 := by exact_mod_cast h1
    nlinarith [abs_nonneg (v.1 : ℝ), sq_abs (v.1 : ℝ)]
  have a2 : ((v.2 : ℝ)) ^ 2 ≤ 1 := by
    have : |(v.2 : ℝ)| ≤ 1 := by exact_mod_cast h2
    nlinarith [abs_nonneg (v.2 : ℝ), sq_abs (v.2 : ℝ)]
  rw [Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_two]
  nlinarith

/-- A path with a nonzero velocity goes to infinity in the direction of the velocity. -/
theorem endsOrder_unitDir_tendsto {z : ℕ → ℤ × ℤ} {w : Plane} (hw : w ≠ 0)
    (hz : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (z n)) atTop (𝓝 w)) :
    Tendsto (fun n => unitDir (z n)) atTop (𝓝 (‖w‖⁻¹ • w)) ∧
      Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop := by
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hcont : ContinuousAt (fun x : Plane => ‖x‖⁻¹ • x) w :=
    (continuous_norm.continuousAt.inv₀ hw0).smul continuousAt_id
  have h1 := hcont.tendsto.comp hz
  refine ⟨h1.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, unitDir, norm_smul, norm_inv, Real.norm_natCast, smul_smul]
    congr 1
    field_simp
  · have h2 : Tendsto (fun n : ℕ => ‖((n : ℝ)⁻¹) • toPlane (z n)‖) atTop (𝓝 ‖w‖) := hz.norm
    have h3 := Filter.Tendsto.atTop_mul_pos (norm_pos_iff.2 hw) tendsto_natCast_atTop_atTop h2
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [norm_smul, norm_inv, Real.norm_natCast]
    field_simp

/-- A path whose norms tend to infinity goes to infinity in `ℤ²`. -/
theorem endsOrder_tendsto_cofinite {z : ℕ → ℤ × ℤ}
    (h : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop) : Tendsto z atTop cofinite := by
  refine hasBasis_cofinite.tendsto_right_iff.2 fun s hs => ?_
  obtain ⟨c, hc⟩ := (hs.image fun z => ‖toPlane z‖).bddAbove
  filter_upwards [h.eventually (eventually_gt_atTop c)] with n hn hmem
  exact absurd (hc ⟨z n, hmem, rfl⟩) (not_le.2 hn)

/-- Two paths at bounded distance have the same velocity. -/
theorem endsOrder_velocity_congr {x y : ℕ → ℤ × ℤ} {w : Plane} {C : ℝ}
    (hxy : ∀ n, ‖toPlane (y n) - toPlane (x n)‖ ≤ C)
    (hx : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (x n)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (y n)) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • (toPlane (y n) - toPlane (x n))) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => C * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [norm_smul, norm_inv, Real.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hxy n) (by positivity)
  have := hx.add h0
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  rw [smul_sub]
  abel

/-- A direction different from the limit of the normalized points is not a cluster direction. -/
theorem endsOrder_notMem_dir_of_tendsto {z : ℕ → ℤ × ℤ} {w u : Plane}
    (hz : Tendsto (fun n => unitDir (z n)) atTop (𝓝 w)) (hne : u ≠ w) : u ∉ dir z := by
  rintro ⟨-, hcl⟩
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  exact hne (tendsto_nhds_unique hφlim (hz.comp hφ.tendsto_atTop))

/-- The two endpoints of a corner pair of a unit square are within distance `2`. -/
theorem endsOrder_norm_corner_sub (q : Vertex) (i : Fin 4) :
    ‖toPlane (corner q i) - toPlane q‖ ≤ 2 := by
  rw [← R418.toPlane_sub]
  refine endsOrder_norm_toPlane_le _ ?_ ?_ <;> fin_cases i <;> simp [corner]

/-- The two ends of a crossed edge are within distance `4`. -/
theorem endsOrder_norm_xPlus_sub (D : VarData) (ξ : CrossState D) (n : ℤ) :
    ‖toPlane (xPlus D ξ n) - toPlane (xMinus D ξ n)‖ ≤ 4 := by
  have h1 := endsOrder_norm_corner_sub (crossAt D ξ n).q ((crossAt D ξ n).i + 1)
  have h2 := endsOrder_norm_corner_sub (crossAt D ξ n).q (crossAt D ξ n).i
  have h3 : toPlane (xPlus D ξ n) - toPlane (xMinus D ξ n) =
      (toPlane (xPlus D ξ n) - toPlane (crossAt D ξ n).q) -
        (toPlane (xMinus D ξ n) - toPlane (crossAt D ξ n).q) := by abel
  rw [h3]
  calc _ ≤ ‖toPlane (xPlus D ξ n) - toPlane (crossAt D ξ n).q‖ +
        ‖toPlane (xMinus D ξ n) - toPlane (crossAt D ξ n).q‖ := norm_sub_le _ _
    _ ≤ 2 + 2 := add_le_add h1 h2
    _ = 4 := by norm_num

/-! ### The pocket line of two rays with one direction -/

section Planar

open AhlbergHoffman.Planar

variable {gp gm : ℕ → ℤ × ℤ}

/-- Paths to infinity that avoid the direction `u` are eventually on the left of the pocket line of two
rays with the single direction `u`, once one such path is. -/
theorem endsOrder_eventually_isLeftOf (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) {u : Plane} (hu : ‖u‖ = 1)
    (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u}) {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (hzu : u ∉ dir z) (hzl : ∀ᶠ k in atTop, IsLeftOf (pocketLineOfRays gp gm) (z k))
    {c : ℕ → ℤ × ℤ} (hc : Tendsto c atTop cofinite) (hcu : u ∉ dir c) :
    ∀ᶠ n in atTop, IsLeftOf (pocketLineOfRays gp gm) (c n) := by
  obtain ⟨hline, hneg, -, -⟩ := pocketLineOfRays_facts hgp hgm hadj hdisj
  obtain ⟨-, -, -, hsplit, -⟩ := pocketRay_facts hgp hgm hadj hdisj
  have hlo : dir (fun n : ℕ => pocketLineOfRays gp gm (-(n : ℤ))) ⊆ {u} := by
    have e : (fun n : ℕ => pocketLineOfRays gp gm (-(n : ℤ))) = gp := funext hneg
    rw [e]
    exact hdp
  have hhi : dir (fun n : ℕ => pocketLineOfRays gp gm (n : ℤ)) ⊆ {u} := by
    have e : (fun n : ℕ => pocketLineOfRays gp gm (n : ℤ)) = pocketRay gp gm := by
      funext n
      unfold pocketLineOfRays
      rw [lineOfRays_natCast, hsplit, zero_add]
    rw [e, dir_pocketRay]
    exact hdm
  exact eventually_isLeftOf_of_notMem_dir hline hu hlo hhi hz hzu hzl hc hcu

/-- **The pocket is thin (planar).** With a reference path to infinity that avoids `u` and is eventually on
the left of the pocket line of two rays with the single direction `u`, the vertices on its right are, far from
the origin, in every cone around `u`. -/
theorem endsOrder_thin_of_ref (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) {u : Plane} (hu : ‖u‖ = 1)
    (hdp : dir gp ⊆ {u}) (hdm : dir gm ⊆ {u}) {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop cofinite)
    (hzu : u ∉ dir z) (hzl : ∀ᶠ k in atTop, IsLeftOf (pocketLineOfRays gp gm) (z k))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ w : ℤ × ℤ, IsRightOf (pocketLineOfRays gp gm) w → R ≤ ‖toPlane w‖ →
      ‖(‖toPlane w‖)⁻¹ • toPlane w - u‖ < ε := by
  by_contra hcon
  push Not at hcon
  choose f hfR hfn hfε using hcon
  have hcof : Tendsto (fun n : ℕ => f (n : ℝ)) atTop cofinite :=
    endsOrder_tendsto_cofinite
      (tendsto_atTop_mono (fun n => hfn (n : ℝ)) tendsto_natCast_atTop_atTop)
  have hcu : u ∉ dir (fun n : ℕ => f (n : ℝ)) := by
    rintro ⟨-, hcl⟩
    obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
    have hle : ∀ k, ε ≤ ‖unitDir (f ((φ k : ℕ) : ℝ)) - u‖ := fun k => hfε _
    have hlim : Tendsto (fun k => ‖unitDir (f ((φ k : ℕ) : ℝ)) - u‖) atTop (𝓝 ‖u - u‖) :=
      (hφlim.sub tendsto_const_nhds).norm
    have := ge_of_tendsto' hlim hle
    simp at this
    linarith
  have hev := endsOrder_eventually_isLeftOf hgp hgm hadj hdisj hu hdp hdm hz hzu hzl hcof hcu
  obtain ⟨n, hn⟩ := hev.exists
  exact not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm hadj hdisj _ ⟨hn, hfR (n : ℝ)⟩

end Planar

/-! ### The pocket of a crossing state -/

section Model

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The left ray of a crossed edge is an interior ray at its root, and so is the right ray. -/
theorem endsOrder_interior (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    Interior Ga Gb ξ.ω (xMinus D ξ m) (leftRay D G ξ m) ∧
      Interior Ga Gb ξ.ω (xPlus D ξ m) (rightRay D G ξ m) := by
  obtain ⟨-, hω, ht⟩ := hξ
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  exact ⟨(hΩ.graph_tight ξ.ω hω _ hup _).2, (hΩ.graph_tight ξ.ω hω _ hlow _).2⟩

/-- The directions of the two rays of a crossed edge. -/
theorem endsOrder_dir_sides (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane}
    (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u}) (m : ℤ) :
    dir (leftRay D G ξ m) = {u} ∧ dir (rightRay D G ξ m) = {u} :=
  ⟨hdir _ _ (endsOrder_interior hΩ hξ m).1, hdir _ _ (endsOrder_interior hΩ hξ m).2⟩

/-- The two rays of a crossed edge, as the data of a pocket line. -/
theorem endsOrder_pocket_data (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) :
    Planar.IsRay Planar.squareLattice (rightRay D G ξ m) ∧
      Planar.IsRay Planar.squareLattice (leftRay D G ξ m) ∧
      Planar.squareLattice.Adj (rightRay D G ξ m 0) (leftRay D G ξ m 0) ∧
      Disjoint (Set.range (rightRay D G ξ m)) (Set.range (leftRay D G ξ m)) := by
  obtain ⟨hgm, hgp⟩ := pocketLineRays_isRay hΩ hξ m
  refine ⟨hgp, hgm, ?_, ((sideRay_disjoint_pocketLine_isLine_route hΩ hξ.2.1 hξ.2.2).1 m m).symm⟩
  simpa [leftRay, rightRay, fieldRay_zero, xMinus, xPlus] using
    (Separation.adj_corner (crossAt D ξ m).q (crossAt D ξ m).i).symm

/-- The velocity of a state of `Σ_cross^+`, read backwards, is a path to infinity in the direction `-u`. -/
theorem endsOrder_ref_xMinus {ξ : CrossState D} {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) :
    Tendsto (fun k : ℕ => xMinus D ξ (-(k : ℤ))) atTop cofinite ∧
      u ∉ dir (fun k : ℕ => xMinus D ξ (-(k : ℤ))) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hw : -(c • u) ≠ 0 := by
    rw [neg_ne_zero]
    exact smul_ne_zero hc.ne' hu0
  obtain ⟨h1, h2⟩ := endsOrder_unitDir_tendsto hw hv.2
  refine ⟨endsOrder_tendsto_cofinite h2, endsOrder_notMem_dir_of_tendsto h1 ?_⟩
  have hn : ‖-(c • u)‖ = c := by
    rw [norm_neg, norm_smul, hu, Real.norm_of_nonneg hc.le, mul_one]
  rw [hn, smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  intro h
  have h2 : u + u = 0 := by
    nth_rewrite 1 [h]
    exact neg_add_cancel u
  rw [← two_smul ℝ u] at h2
  exact hu0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The velocity gives a reference path on the left of every pocket line. -/
theorem endsOrder_ref_left (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u})
    (m : ℤ) :
    ∀ᶠ k : ℕ in atTop, Planar.IsLeftOf (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m))
      (xMinus D ξ (-(k : ℤ))) := by
  obtain ⟨hgp, hgm, hadj, hdisj⟩ := endsOrder_pocket_data hΩ hξ m
  obtain ⟨hdl, hdr⟩ := endsOrder_dir_sides hΩ hξ hdir m
  obtain ⟨hz, hzu⟩ := endsOrder_ref_xMinus hu hc hv
  obtain ⟨hline, -, -, hrange⟩ := pocketLineOfRays_facts hgp hgm hadj hdisj
  have hne := rightRay_one_ne_leftRay_zero_of_disjoint D G ξ m hdisj
  filter_upwards [eventually_notMem_range_of_dir hdr.subset hz hzu,
    eventually_notMem_range_of_dir hdl.subset hz hzu, eventually_gt_atTop (-m).toNat] with k h1 h2 h3
  have hoff : xMinus D ξ (-(k : ℤ)) ∉
      Set.range (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m)) := by
    rw [hrange]
    exact fun h => h.elim h1 h2
  rcases Planar.isLeftOf_or_isRightOf hline hoff with hL | hR
  · exact hL
  · exfalso
    have hmem : xMinus D ξ (-(k : ℤ)) ∈ pocketVertices D G ξ m :=
      (mem_pocketVertices_iff_of_ne D G ξ m hne _).2 hR
    exact ((orbit_sides_route hΩ hξ m (-(k : ℤ))).2 (by omega)).1 hmem

/-- The pocket is thin at infinity, for one state. -/
theorem endsOrder_pocketVertices_thin (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u})
    (m : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z ∈ pocketVertices D G ξ m, R ≤ ‖toPlane z‖ →
      ‖(‖toPlane z‖)⁻¹ • toPlane z - u‖ < ε := by
  obtain ⟨hgp, hgm, hadj, hdisj⟩ := endsOrder_pocket_data hΩ hξ m
  obtain ⟨hdl, hdr⟩ := endsOrder_dir_sides hΩ hξ hdir m
  obtain ⟨hz, hzu⟩ := endsOrder_ref_xMinus hu hc hv
  have hne := rightRay_one_ne_leftRay_zero_of_disjoint D G ξ m hdisj
  obtain ⟨R, hR⟩ := endsOrder_thin_of_ref hgp hgm hadj hdisj hu hdr.subset hdl.subset hz hzu
    (endsOrder_ref_left hΩ hξ hu hc hv hdir m) ε hε
  exact ⟨R, fun z hz hRz => hR z ((mem_pocketVertices_iff_of_ne D G ξ m hne z).1 hz) hRz⟩

end Model

/-! ### Almost sure facts for `P_+` -/

section Ae

/-- An almost sure fact about the environment holds `P_+`-almost surely. -/
theorem endsOrder_ae_env (P : Measure Config) [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {Ω : Set Config}
    {u : Plane} {Q : Config → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), Q ξ.ω :=
  ae_of_ae_map (measurable_crossingEnvironment (L := D.L) (B := D.b)).aemeasurable
    ((map_env_plusMeasure_ac_of_varParam P hD).ae_le h)

/-- An `M`-almost sure fact holds `P_+`-almost surely. -/
theorem endsOrder_ae_cross (P : Measure Config) {D : VarData} {Ω : Set Config} {u : Plane}
    {Q : CrossState D → Prop} (h : ∀ᵐ ξ ∂(crossMeasure P D Ω), Q ξ) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), Q ξ :=
  (cond_absolutelyContinuous (μ := crossMeasure P D Ω) (s := plusSet D Ω u)).ae_le h

/-- The gap direction is a unit vector. -/
theorem endsOrder_gapDirection_norm {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : IsGapDirection μ a b u) : ‖u‖ = 1 := by
  obtain ⟨p, hp1, -, rfl⟩ := hu
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp1
    exact zero_ne_one hp1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

/-- The base almost sure facts about `P_+`-typical states: they lie in `Σ_cross^+`, their velocity is a
positive multiple of `u_J`, and the interior rays all have the single direction `u_J`. -/
theorem endsOrder_ae_base (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ plusSet D Ω u ∧
      (∃ c : ℝ, 0 < c ∧ HasCrossVelocity D ξ (c • u)) ∧
      ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u} := by
  have hmeas := (measurableSet_crossSet_plusSet_route hD hΩ u).2.1
  have h1 : ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ plusSet D Ω u := ae_cond_mem hmeas
  have h2 := endsOrder_ae_cross P (u := u)
    (ae_crossVelocity_parallel_route P hP hab hGa hGb hD hΩ hμ hu)
  have h3 : ∀ᵐ ω ∂P, ∀ x g, Interior Ga Gb ω x g → dir g = {u} := by
    obtain ⟨p, hp1, hp2, rfl⟩ := hu
    filter_upwards [PartB.ae_gap_dir_eq_corner P hP μ hμ hab hGa hGb] with ω h x g hg
    exact h p hp1 hp2 x g hg.1 hg.2
  have h4 := endsOrder_ae_env (Ω := Ω) (u := u) P hD h3
  filter_upwards [h1, h2, h4] with ξ hξ hvel hd
  refine ⟨hξ, ?_, hd⟩
  obtain ⟨-, v, hv, hpos⟩ := hξ
  refine ⟨inner ℝ v u, hpos, ?_⟩
  rw [← hvel v hv]
  exact hv

end Ae

/-- The pocket is thin at infinity. -/
theorem ae_pocketVertices_thin_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z ∈ pocketVertices D G ξ m,
      R ≤ ‖toPlane z‖ → ‖(‖toPlane z‖)⁻¹ • toPlane z - u‖ < ε := by
  filter_upwards [endsOrder_ae_base P hP hab hGa hGb hD hΩ hμ hu] with ξ hξ m ε hε
  obtain ⟨hξp, ⟨c, hc, hv⟩, hdir⟩ := hξ
  exact endsOrder_pocketVertices_thin hΩ hξp.1 (endsOrder_gapDirection_norm hu) hc hv hdir m ε hε

/-! ### The tail of `G_{-a}` -/

section Gm

/-- The direction `u_J` is not in the contact arc `S_{-a}`. -/
theorem endsOrder_notMem_contactArc {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane}
    (hu : IsGapDirection μ a b u) : u ∉ contactArc μ (-a) := by
  have ha : IsSupporting μ a := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb : IsSupporting μ b := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  obtain ⟨p, hp1, hJ, rfl⟩ := hu
  have hap : a p = 1 :=
    (PartB.endpoints_eq_one_of_arc_eval μ ha hb hab.2.2.1 p hJ).1
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp1
    exact zero_ne_one hp1
  have hpos : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
  rintro ⟨-, h⟩
  rw [map_smul_eq_mul, hp1, norm_inv, norm_norm, neg_apply, map_smul,
    smul_eq_mul, hap] at h
  linarith

/-- The almost sure facts about `G_{-a}`: its ends are in the order `G_{-a}, G_a, G_b` at every root, and
its rays avoid the direction `u_J`. -/
theorem endsOrder_ae_gm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D)
    {Ω : Set Config}
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), (∀ x, EndsCCW (Gm ξ.ω x) (Ga ξ.ω x) (Gb ξ.ω x)) ∧
      ∀ x, u ∉ dir (Gm ξ.ω x) := by
  have ha : IsSupporting μ a := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb : IsSupporting μ b := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  have hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r (hu.choose) = 1 :=
    hu.choose_spec.2.1
  have hslope : SlopeCCW (-a) a b :=
    ArgCCW.rotate (PartC.Barrier.slopeCCW_neg_of_norming_arc ha hb hab.2.2.1 hJ).2
  have hord : ∀ᵐ ω ∂P, ∀ x, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x) :=
    (PartA.ae_endsCCW_iff_slopeCCW P hP hGm hGa hGb).mono fun ω h x => (h x).2 hslope
  have hdir : ∀ᵐ ω ∂P, ∀ x, u ∉ dir (Gm ω x) := by
    have hnot := endsOrder_notMem_contactArc hP hab hGa hGb hμ hu
    filter_upwards [PartA.ae_dir_subset_contactArc P hP μ hμ hGm] with ω h x hx
    exact hnot (h x hx)
  filter_upwards [endsOrder_ae_env P hD hord,
    endsOrder_ae_env P hD hdir] with ξ h1 h2
  exact ⟨h1, h2⟩

/-- The tail of `G_{-a}(x̃_0^-)` is on the left of `Λ_0`, for one state. -/
theorem endsOrder_tail_Gm {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u})
    (hdu : u ∉ dir (Gm ξ.ω (xMinus D ξ 0))) :
    ∀ᶠ k : ℕ in atTop,
      Planar.IsLeftOf (pocketLine D G ξ 0) (Gm ξ.ω (xMinus D ξ 0) k) := by
  obtain ⟨hgp, hgm, hadj, hdisj⟩ := endsOrder_pocket_data hΩ hξ 0
  obtain ⟨hdl, hdr⟩ := endsOrder_dir_sides hΩ hξ hdir 0
  obtain ⟨hz, hzu⟩ := endsOrder_ref_xMinus hu hc hv
  have hne := rightRay_one_ne_leftRay_zero_of_disjoint D G ξ 0 hdisj
  have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hξ.2.1).1
  have hray : Planar.IsRay Planar.squareLattice (Gm ξ.ω (xMinus D ξ 0)) :=
    AhlbergHoffman.Glue.isRay_planar hpos ((hΩ.families ξ.ω hξ.2.1).1.1 _).2
  have hcof : Tendsto (Gm ξ.ω (xMinus D ξ 0)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hray.injective.tendsto_cofinite
  filter_upwards [endsOrder_eventually_isLeftOf hgp hgm hadj hdisj hu hdr.subset hdl.subset hz hzu
    (endsOrder_ref_left hΩ hξ hu hc hv hdir 0) hcof hdu] with k hk
  exact (mem_outerVertices_iff_of_ne D G ξ 0 hne _).2 hk

end Gm

/-- The tail of `G_{-a}(x̃_0^-)` lies in `U_0`. -/
theorem ae_tail_Gm_isLeftOf_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ᶠ k : ℕ in atTop,
      Planar.IsLeftOf (pocketLine D G ξ 0) (Gm ξ.ω (xMinus D ξ 0) k) := by
  filter_upwards [endsOrder_ae_base P hP hab hGa hGb hD hΩ hμ hu,
    endsOrder_ae_gm P hP hab hGm hGa hGb hD hμ hu] with ξ hξ hgm
  obtain ⟨hξp, ⟨c, hc, hv⟩, hdir⟩ := hξ
  exact endsOrder_tail_Gm hΩ hξp.1 (endsOrder_gapDirection_norm hu) hc hv hdir (hgm.2 _)

/-! ### The end order -/

section Order

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The backward successor orbit of `PartB.CornerFlux` is the crossing sequence read backwards. -/
theorem endsOrder_orb_eq (ξ : CrossState D) (n : ℤ) : orb ξ n = crossAt D ξ (-n) := by
  have h : succEquiv D.L D.b = (crossingPerm D)⁻¹ := by
    ext x
    rfl
  unfold orb crossAt
  rw [h, inv_zpow, ← zpow_neg]

theorem endsOrder_dualEdge (ξ : CrossState D) (n : ℤ) :
    Separation.dualEdge (orbCell ξ) (orbDir ξ) n = (xMinus D ξ (-n), xPlus D ξ (-n)) := by
  simp only [Separation.dualEdge, orbCell, orbDir, xMinus, xPlus, endsOrder_orb_eq]

theorem endsOrder_orbCell (ξ : CrossState D) (n : ℤ) : orbCell ξ n = (crossAt D ξ (-n)).q := by
  simp [orbCell, endsOrder_orb_eq]

/-- The orbit read backwards is a level line of the high set `{a_t > s}`, once the crossed edges are
distinct. -/
theorem endsOrder_isLevelLine {ξ : CrossState D}
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n) :
    IsLevelLine (orbCell ξ) (orbDir ξ) {v | ξ.s < Profile D.b ξ.ω ξ.t v} where
  step k := orbCell_succ ξ k
  high k := by
    rw [endsOrder_dualEdge]
    exact (profile_xPlus_lt_lt_xMinus ξ (-k)).2
  low k := by
    rw [endsOrder_dualEdge]
    exact not_lt.2 (profile_xPlus_lt_lt_xMinus ξ (-k)).1.le
  injective := by
    intro j k h
    rw [endsOrder_dualEdge, endsOrder_dualEdge] at h
    have := hinj _ _ h
    omega

/-- The lower-left corners of the cells of the orbit run to infinity in the direction `-u`. -/
theorem endsOrder_ref_cells {ξ : CrossState D} {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) :
    Tendsto (fun k : ℕ => orbCell ξ (0 + 1 + (k : ℤ))) atTop cofinite ∧
      u ∉ dir (fun k : ℕ => orbCell ξ (0 + 1 + (k : ℤ))) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hw : -(c • u) ≠ 0 := by
    rw [neg_ne_zero]
    exact smul_ne_zero hc.ne' hu0
  have hq : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane ((crossAt D ξ (-(n : ℤ))).q)) atTop
      (𝓝 (-(c • u))) :=
    endsOrder_velocity_congr (x := fun n : ℕ => xMinus D ξ (-(n : ℤ))) (C := 2)
      (fun n => by
        rw [norm_sub_rev]
        exact endsOrder_norm_corner_sub _ _) hv.2
  obtain ⟨h1, h2⟩ := endsOrder_unitDir_tendsto hw hq
  have e : (fun k : ℕ => orbCell ξ (0 + 1 + (k : ℤ))) =
      fun k : ℕ => (crossAt D ξ (-((k + 1 : ℕ) : ℤ))).q := by
    funext k
    rw [endsOrder_orbCell]
    have : -(0 + 1 + (k : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]
  rw [e]
  have h3 := h1.comp (tendsto_add_atTop_nat 1)
  have h4 := h2.comp (tendsto_add_atTop_nat 1)
  have hn : ‖-(c • u)‖ = c := by
    rw [norm_neg, norm_smul, hu, Real.norm_of_nonneg hc.le, mul_one]
  refine ⟨endsOrder_tendsto_cofinite h4, endsOrder_notMem_dir_of_tendsto h3 ?_⟩
  rw [hn, smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  intro h
  have h2 : u + u = 0 := by
    nth_rewrite 1 [h]
    exact neg_add_cancel u
  rw [← two_smul ℝ u] at h2
  exact hu0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Coalescence of two rays contradicts their strict order with a third. -/
theorem endsOrder_not_coalesce_of_ccw {g h k : Ray} (hg : EndsCCW g h k) : ¬ Coalesce g h := by
  intro hc
  have h1 : EndsCCW h h k := (PartA.endsCCW_congr_coalesce_aux hc).1 hg
  exact PartA.not_endsCCW_same h1.rotate

/-- The end order is the same at every root of a coalescing family. -/
theorem endsOrder_ccw_root {ω : Config} {Ga Gb : Config → Vertex → Ray} (hfa : IsFamilyAt Ga ω)
    (hfb : IsFamilyAt Gb ω) (x y : Vertex) (g : Ray) :
    EndsCCW (Ga ω x) g (Gb ω x) ↔ EndsCCW (Ga ω y) g (Gb ω y) :=
  PartB.GapSetAux.endsCCW_congr_coalesce_all (hfa.2.1 x y) (rayArcs_coalesce_refl g) (hfb.2.1 x y)

/-- The pocket order at the crossed edge `0` (for the level line of the orbit): the ends of
`(g_0^+, g_0^-, G_{-a}(x̃_0^-))` are in counterclockwise order. -/
theorem endsOrder_pocket_ccw (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u})
    (hord : EndsCCW (Gm ξ.ω (xMinus D ξ 0)) (Ga ξ.ω (xMinus D ξ 0)) (Gb ξ.ω (xMinus D ξ 0)))
    (hdu : u ∉ dir (Gm ξ.ω (xMinus D ξ 0))) :
    EndsCCW (rightRay D G ξ 0) (leftRay D G ξ 0) (Gm ξ.ω (xMinus D ξ 0)) := by
  have hω : ξ.ω ∈ Ω := hξ.2.1
  have ht : ξ.t ∈ D.goodTimes ξ.ω := hξ.2.2
  obtain ⟨hgp, hgm, hadj, hdisj⟩ := endsOrder_pocket_data hΩ hξ 0
  obtain ⟨hdl, hdr⟩ := endsOrder_dir_sides hΩ hξ hdir 0
  obtain ⟨hint_l, hint_r⟩ := endsOrder_interior hΩ hξ 0
  have hinj := (injective_crossAt_route hΩ hω ht).2
  have hL := endsOrder_isLevelLine hinj
  have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hω).1
  obtain ⟨hfm, hfa, hfb⟩ := hΩ.families ξ.ω hω
  have hGna : Planar.IsRay Planar.squareLattice (Gm ξ.ω (xMinus D ξ 0)) :=
    AhlbergHoffman.Glue.isRay_planar hpos (hfm.1 _).2
  have hGa : Planar.IsRay Planar.squareLattice (Ga ξ.ω (xMinus D ξ 0)) :=
    AhlbergHoffman.Glue.isRay_planar hpos (hfa.1 _).2
  have hpo : EndsCCW (Ga ξ.ω (xMinus D ξ 0)) (rightRay D G ξ 0) (Gb ξ.ω (xMinus D ξ 0)) :=
    (endsOrder_ccw_root hfa hfb (xPlus D ξ 0) (xMinus D ξ 0) _).1 hint_r.2
  have hmo : EndsCCW (Ga ξ.ω (xMinus D ξ 0)) (leftRay D G ξ 0) (Gb ξ.ω (xMinus D ξ 0)) := hint_l.2
  have hGaoff : ∀ᶠ n in atTop, Ga ξ.ω (xMinus D ξ 0) n ∉
      Set.range (rightRay D G ξ 0) ∪ Set.range (leftRay D G ξ 0) := by
    have hray : Ga ξ.ω (xMinus D ξ 0) ∈ rays ξ.ω (Ga ξ.ω (xMinus D ξ 0) 0) :=
      rayArcs_mem_rays_self (hfa.1 _)
    filter_upwards [eventually_notMem_pocketLine_route hΩ hξ 0 hray
      (endsOrder_not_coalesce_of_ccw hpo) (endsOrder_not_coalesce_of_ccw hmo)] with n hn hmem
    refine hn ?_
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨-((j : ℤ)) - 1, ?_⟩
      rw [pocketLine_neg D G ξ 0 (by omega)]
      rw [← hj]
      congr 1
      omega
    · refine ⟨(j : ℤ), ?_⟩
      rw [pocketLine_nonneg D G ξ 0 (by omega)]
      rw [← hj]
      simp
  have hphase := sideRay_phase_route hΩ hω ht ξ.s
  obtain ⟨hxp, hxm⟩ := profile_xPlus_lt_lt_xMinus ξ 0
  have hgpH : ∀ j, rightRay D G ξ 0 j ∉ {v | ξ.s < Profile D.b ξ.ω ξ.t v} := fun j hj =>
    not_lt.2 ((hphase (xPlus D ξ 0)).2 hxp j).le hj
  have hgmH : ∀ j, leftRay D G ξ 0 j ∈ {v | ξ.s < Profile D.b ξ.ω ξ.t v} := fun j =>
    (hphase (xMinus D ξ 0)).1 hxm j
  have hgp0 : rightRay D G ξ 0 0 = (Separation.dualEdge (orbCell ξ) (orbDir ξ) 0).2 := by
    rw [endsOrder_dualEdge]
    simp [rightRay, fieldRay_zero]
  have hgm0 : leftRay D G ξ 0 0 = (Separation.dualEdge (orbCell ξ) (orbDir ξ) 0).1 := by
    rw [endsOrder_dualEdge]
    simp [leftRay, fieldRay_zero]
  obtain ⟨hfwd, hfwdu⟩ := endsOrder_ref_cells hu hc hv
  exact (pocket_endsCCW hL hgp hgm hgp0 hgm0 hgpH hgmH hu hdr.subset hdl.subset hfwd hfwdu hGna hdu
    hGa hGaoff hord.rotate.rotate hpo hmo).1

/-- The five clauses of the end order for one state. -/
theorem endsOrder_clauses (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) {u : Plane} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hv : HasCrossVelocity D ξ (c • u)) (hdir : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u})
    (hord : ∀ x, EndsCCW (Gm ξ.ω x) (Ga ξ.ω x) (Gb ξ.ω x)) (hdu : ∀ x, u ∉ dir (Gm ξ.ω x)) :
    EndsCCW (Ga ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) ∧
      EndsCCW (Ga ξ.ω 0) (rightRay D G ξ 0) (Gb ξ.ω 0) ∧
      EndsLT (Gm ξ.ω 0) (Ga ξ.ω 0) (rightRay D G ξ 0) ∧
      EndsLT (Gm ξ.ω 0) (rightRay D G ξ 0) (leftRay D G ξ 0) ∧
      EndsLT (Gm ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) := by
  have hω : ξ.ω ∈ Ω := hξ.2.1
  obtain ⟨hfm, hfa, hfb⟩ := hΩ.families ξ.ω hω
  obtain ⟨hint_l, hint_r⟩ := endsOrder_interior hΩ hξ 0
  have hT := endsOrder_pocket_ccw hΩ hξ hu hc hv hdir (hord _) (hdu _)
  have hT' : EndsCCW (rightRay D G ξ 0) (leftRay D G ξ 0) (Gm ξ.ω 0) :=
    PartB.GapSetAux.endsCCW_congr_coalesce_all (rayArcs_coalesce_refl _) (rayArcs_coalesce_refl _)
      (hfm.2.1 _ 0) |>.1 hT
  have hpo : EndsCCW (Ga ξ.ω 0) (rightRay D G ξ 0) (Gb ξ.ω 0) :=
    (endsOrder_ccw_root hfa hfb (xPlus D ξ 0) 0 _).1 hint_r.2
  have hmo : EndsCCW (Ga ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) :=
    (endsOrder_ccw_root hfa hfb (xMinus D ξ 0) 0 _).1 hint_l.2
  refine ⟨hmo, hpo, Or.inr (rayArcs_ccw_left (hord 0) hpo), Or.inr hT'.rotate.rotate,
    Or.inr (rayArcs_ccw_right (hord 0) hmo)⟩

end Order

/-- The end order. -/
theorem ae_endsOrder_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u),
      EndsCCW (Ga ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) ∧
        EndsCCW (Ga ξ.ω 0) (rightRay D G ξ 0) (Gb ξ.ω 0) ∧
        EndsLT (Gm ξ.ω 0) (Ga ξ.ω 0) (rightRay D G ξ 0) ∧
        EndsLT (Gm ξ.ω 0) (rightRay D G ξ 0) (leftRay D G ξ 0) ∧
        EndsLT (Gm ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) := by
  filter_upwards [endsOrder_ae_base P hP hab hGa hGb hD hΩ hμ hu,
    endsOrder_ae_gm P hP hab hGm hGa hGb hD hμ hu] with ξ hξ hgm
  obtain ⟨hξp, ⟨c, hc, hv⟩, hdir⟩ := hξ
  exact endsOrder_clauses hΩ hξp.1 (endsOrder_gapDirection_norm hu) hc hv hdir hgm.1 hgm.2

end AhlbergHoffman.A2.PartE
