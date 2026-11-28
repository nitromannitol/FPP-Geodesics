/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmExtension
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.A2.PartC.Barrier.Support

/-! # Deterministic bounds and direction identification for marked cocycles -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- A common scalar error bound survives affine interpolation. -/
theorem abs_affine_sub_le {l r t a b c M : ℝ} (hlr : l < r) (ht : t ∈ Icc l r)
    (ha : |a - c| ≤ M) (hb : |b - c| ≤ M) :
    |(r - t) / (r - l) * a + (t - l) / (r - l) * b - c| ≤ M := by
  have hw₁ : 0 ≤ (r - t) / (r - l) := div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hlr).le
  have hw₂ : 0 ≤ (t - l) / (r - l) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlr).le
  have hw : (r - t) / (r - l) + (t - l) / (r - l) = 1 := by
    rw [← add_div, show r - t + (t - l) = r - l by ring, div_self (sub_ne_zero.mpr hlr.ne')]
  have he : (r - t) / (r - l) * a + (t - l) / (r - l) * b - c =
      (r - t) / (r - l) * (a - c) + (t - l) / (r - l) * (b - c) := by
    linear_combination c * hw
  rw [he]
  calc
    _ ≤ |(r - t) / (r - l) * (a - c)| + |(t - l) / (r - l) * (b - c)| := abs_add_le _ _
    _ = (r - t) / (r - l) * |a - c| + (t - l) / (r - l) * |b - c| := by
      rw [abs_mul, abs_of_nonneg hw₁, abs_mul, abs_of_nonneg hw₂]
    _ ≤ (r - t) / (r - l) * M + (t - l) / (r - l) * M :=
      add_le_add (mul_le_mul_of_nonneg_left ha hw₁) (mul_le_mul_of_nonneg_left hb hw₂)
    _ = M := by rw [← add_mul, hw, one_mul]

/-- Uniform bounds on generating values extend to the nodes and their gaps. -/
theorem bound_on_marked_interval {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {D : MarkedVarData}
    (hsub : varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ))
    (h0 : 0 ∈ varNodes C J O ω ρ) (hL : D.L ω ρ ∈ varNodes C J O ω ρ)
    (hat : ∀ g (hg : g ∈ varFamily C J O ω ρ) t, t ∈ Icc 0 (D.L ω ρ) →
      varValue C J O ω ρ g = ENNReal.ofReal t → D.b ω ρ t = rayCocycle ω g hg.1)
    (hc : ∀ x y, ContinuousOn (fun t => D.b ω ρ t x y) (varNodes C J O ω ρ))
    (haff : ∀ l r, (l = 0 ∨ l ∈ varNodes C J O ω ρ) →
      (r = D.L ω ρ ∨ r ∈ varNodes C J O ω ρ) → l < r →
      Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ →
      ∀ t ∈ Icc l r, ∀ x y, D.b ω ρ t x y =
        (r - t) / (r - l) * D.b ω ρ l x y + (t - l) / (r - l) * D.b ω ρ r x y)
    (x y : Vertex) (a M : ℝ)
    (hbound : ∀ g (hg : g ∈ varFamily C J O ω ρ), |rayCocycle ω g hg.1 x y - a| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 (D.L ω ρ)) : |D.b ω ρ t x y - a| ≤ M := by
  have hnodes (u : ℝ) (hu : u ∈ varNodes C J O ω ρ) : |D.b ω ρ u x y - a| ≤ M := by
    obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.mp hu
    have hsn (n : ℕ) : s n ∈ varNodes C J O ω ρ := subset_closure (hs n)
    have hb (n : ℕ) : |D.b ω ρ (s n) x y - a| ≤ M := by
      obtain ⟨_, g, hg, hv⟩ := hs n
      rw [hat g hg _ (hsub (hsn n)) hv]
      exact hbound g hg
    have hlim := (hc x y u hu).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsu, Eventually.of_forall hsn⟩)
    exact le_of_tendsto ((hlim.sub_const a).abs) (Eventually.of_forall hb)
  let l := sSup (varNodes C J O ω ρ ∩ Icc 0 t)
  let r := sInf (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ))
  have hp := adjacent_nodes_properties isClosed_closure hsub h0 hL ht
  by_cases he : l = r
  · rw [(hp.2.2.2.2.1 he)]
    exact hnodes l hp.1
  · have hlr : l < r := lt_of_le_of_ne (hp.2.2.1.trans hp.2.2.2.1) he
    rw [haff l r (Or.inr hp.1) (Or.inr hp.2.1) hlr (hp.2.2.2.2.2 hlr) t
      ⟨hp.2.2.1, hp.2.2.2.1⟩ x y]
    exact abs_affine_sub_le hlr ⟨hp.2.2.1, hp.2.2.2.1⟩ (hnodes l hp.1) (hnodes r hp.2.1)

/-- Every family ray has the marked slope, including endpoint rays rooted at
arbitrary vertices and cylinder extrema. -/
theorem family_busemannLinearTo {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    (hend : ∀ x, (O.Gp ρ ω x ∈ labelRays ω x ρ) ∧ O.Gm ρ ω x ∈ labelRays ω x ρ)
    (heq : ∀ x, labelRays ω x ρ = endInterval C J O ω x ρ)
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) : BusemannLinearTo ω g ρ := by
  rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, _, _, _, hmin | hmax⟩
  · exact (hend y).1.2
  · exact (hend y).2.2
  · exact ((heq y).symm ▸ hmin.1.2).2
  · exact ((heq y).symm ▸ hmax.1.2).2

/-- Tight edge equalities telescope to calibration from the initial vertex. -/
theorem calibration_of_tight {ω : Config} {B : Cocycle} (hadd : Additive B)
    {g : Ray} (hg : TightFor ω B g) (n : ℕ) :
    B (g 0) (g n) = (passageTime ω (g 0) (g n) : ℝ) := by
  induction n with
  | zero => rw [hadd.self, Shape.passageTime_self, NNReal.coe_zero]
  | succ n ih =>
    rw [hadd _ (g n), ih, hg.2 n, R418.passageTime_ray_add hg.1 (Nat.zero_le n) (Nat.le_succ n)]

/-- A smooth slope has the unique support at each of its contact directions. -/
theorem eq_of_smooth_common_contact {μ : PlaneNorm} {D Q : Set Slope} {ρ σ : Slope}
    (hsm : ρ ∈ smoothSlopes μ D Q) (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    {u : Plane} (huρ : u ∈ contactArc μ ρ) (huσ : u ∈ contactArc μ σ) : σ = ρ := by
  have hu0 : u ≠ 0 := by
    intro he
    simpa only [he, norm_zero, zero_ne_one] using huρ.1
  have hpos := Convex.pos_of_ne_zero μ.2 hu0
  have hunit : μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hr := (PartC.Barrier.mem_contactArc_iff_mem_supportSet hρ huρ.1).mp huρ
  have hs := (PartC.Barrier.mem_contactArc_iff_mem_supportSet hσ huσ.1).mp huσ
  by_contra hne
  exact hsm.2 (Or.inl (Or.inr ⟨hsm.1, _, ⟨hunit, ⟨σ, hs, ρ, hr, hne⟩⟩, hr⟩))

/-- A cocycle with a uniform linear asymptote calibrates only rays with that
slope, provided the slope is smooth and all rays have supporting asymptotes. -/
theorem tight_label_of_linear {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {ω : Config} (hmet : IsMetricConfig ω) (hU : R418.UniformShape μ ω)
    (hall : ∀ x, ∀ g ∈ rays ω x, ∃! ρ : Slope, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
      BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    {ρ : Slope} (hsupp : IsSupporting μ ρ) (hsm : ρ ∈ smoothSlopes μ (slopeSet P) Q)
    {B : Cocycle} (hadd : Additive B)
    (hlin : ∀ ε > 0, ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ → |B 0 z - ρ (toPlane z)| ≤ ε * ‖toPlane z‖)
    {x : Vertex} {g : Ray} (hg : g ∈ tightRaysFrom ω B x) : g ∈ labelRays ω x ρ := by
  have hr : g ∈ rays ω x := by simpa only [hg.1] using hg.2.1
  have ha : R418.AsympLinearTo (B 0) ρ := by
    rw [R418.AsympLinearTo, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hlin (ε / 2) (by positivity)
    filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually_ge_atTop N,
      R418.tendsto_norm_toPlane_cofinite.eventually_gt_atTop 0] with z hz hpos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le)]
    exact ((div_le_iff₀ hpos).mpr (hN z hz)).trans_lt (by linarith)
  have hdir := R418.Exist.isDirectedIn_of_calibrated hU hsupp
    (R418.isRay_injective_of_pos hmet.1 hr.2) hadd (calibration_of_tight hadd hg.2) ha
  obtain ⟨σ, ⟨_, hσ, hσlin, hσdir⟩, _⟩ := hall x g hr
  obtain ⟨u, hu⟩ := R418.Sector.dir_nonempty hdir.1
  have huρ := R418.Sector.mem_of_mem_dir (Convex.isCompact_contactArc (μ := μ.1) ρ).isClosed hdir hu
  have he := eq_of_smooth_common_contact hsm hsupp hσ huρ (hσdir hu)
  exact ⟨hr, he ▸ hσlin⟩

end VarParamGraphAux
end AhlbergHoffman.A2.PartF
