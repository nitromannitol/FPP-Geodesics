/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Round
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import AhlbergHoffman.A2.PartE.Route.CovK

/-!
# Deterministic parameter and coordinate calculus

The inverse of an interval bijection with a positive lower increment bound is
continuous in the interior. Additive coordinates inherit edge differentiability.
These are pointwise lemmas, with no exceptional sets suppressed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- A positive lower increment bound makes the inverse continuous in the interior. -/
theorem continuousAt_invFunOn_of_lower_bound {f : ℝ → ℝ} {L M c u : ℝ}
    (hc : 0 < c) (hb : BijOn f (Icc 0 L) (Icc 0 M))
    (hl : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → c * (t - s) ≤ f t - f s)
    (hu : u ∈ Ioo 0 M) : ContinuousAt (Function.invFunOn f (Icc 0 L)) u := by
  let g := Function.invFunOn f (Icc 0 L)
  have hgmem : ∀ y ∈ Icc 0 M, g y ∈ Icc 0 L := hb.surjOn.mapsTo_invFunOn
  have hfg : ∀ y ∈ Icc 0 M, f (g y) = y := hb.surjOn.rightInvOn_invFunOn
  have hbound : ∀ y ∈ Icc 0 M, c * |g y - g u| ≤ |y - u| := by
    intro y hy
    have hgu := hgmem u (Ioo_subset_Icc_self hu)
    have hgy := hgmem y hy
    rcases le_total (g y) (g u) with he | he
    · have hh := hl _ hgy _ hgu he
      rw [hfg u (Ioo_subset_Icc_self hu), hfg y hy] at hh
      have hyu : y ≤ u := by nlinarith only [hh, hc, sub_nonneg.mpr he]
      rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonpos (sub_nonpos.mpr hyu)]
      linarith only [hh]
    · have hh := hl _ hgu _ hgy he
      rw [hfg u (Ioo_subset_Icc_self hu), hfg y hy] at hh
      have huy : u ≤ y := by nlinarith only [hh, hc, sub_nonneg.mpr he]
      rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg (sub_nonneg.mpr huy)]
      exact hh
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (min u (M - u)) (c * ε), lt_min (lt_min hu.1 (sub_pos.mpr hu.2))
    (mul_pos hc hε), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have hsmall := lt_of_lt_of_le hy (min_le_left _ _)
  have hsmall' := abs_lt.mp hsmall
  have hymem : y ∈ Icc 0 M := by
    constructor <;> linarith only [hsmall'.1, hsmall'.2, min_le_left u (M - u), min_le_right u (M - u)]
  have hh := hbound y hymem
  have hyε := lt_of_lt_of_le hy (min_le_right _ _)
  nlinarith only [hh, hyε, hc]

/-- Every cocycle coordinate is differentiable when the edge coordinates are. -/
theorem differentiableAt_coordinate_of_edges {B : ℝ → Cocycle} {L t : ℝ}
    (ha : ∀ r ∈ Icc 0 L, Additive (B r)) (ht : t ∈ Ioo 0 L)
    (hedge : ∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (B r) e) t)
    (x y : Vertex) : DifferentiableAt ℝ (fun r => B r x y) t := by
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hadj : ∀ {u v : Vertex}, grid.Adj u v → DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v huv
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj huv
    · exact hedge e
    · have heq : (fun r => B r (edgeHead e) e.1) =ᶠ[𝓝 t] fun r => -edgeValue (B r) e := by
        filter_upwards [hnhds] with r hr
        exact (ha r hr).reverse _ _
      exact ((hedge e).neg).congr_of_eventuallyEq heq
  have hconn : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  have hwalk : ∀ {u v : Vertex} (q : grid.Walk u v), DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v q
    induction q with
    | @nil w =>
      have heq : (fun r => B r w w) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with r hr
        exact (ha r hr).self w
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq heq
    | @cons a c d hac q ih =>
      have heq : (fun r => B r a d) =ᶠ[𝓝 t] fun r => B r a c + B r c d := by
        filter_upwards [hnhds] with r hr
        exact ha r hr a c d
      exact ((hadj hac).add ih).congr_of_eventuallyEq heq
  obtain ⟨q⟩ := hconn.preconnected x y
  exact hwalk q

theorem mShift_pos_of_goodTime {ω : Config} {D : MarkedVarData} {ρ : Slope} {t : ℝ}
    (ht : t ∈ D.goodTimes ω ρ)
    (z : Vertex) : 0 < mShift (D.bAt ρ) ω z t := by
  obtain ⟨-, -, hsum, -⟩ := ht
  have hs : Summable fun e : EdgeIndex =>
      edgeCoeff e * |deriv (fun r => edgeValue (D.b ω ρ r) e) t| := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hsum
    exact zero_ne_one hsum
  have hK : 0 < (2 : ℝ) ^ (|z.1| + |z.2|) := zpow_pos (by norm_num) _
  have hup : ∀ e : EdgeIndex, edgeCoeff (shiftEdge z e) *
      |deriv (fun r => edgeValue (D.b ω ρ r) e) t| ≤
      (2 : ℝ) ^ (|z.1| + |z.2|) * (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω ρ r) e) t|) := by
    intro e
    have := mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e)
      (abs_nonneg (deriv (fun r => edgeValue (D.b ω ρ r) e) t))
    simpa only [mul_assoc] using this
  have hs' : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      |deriv (fun r => edgeValue (D.b ω ρ r) e) t| :=
    (hs.mul_left _).of_nonneg_of_le (fun e => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _)) hup
  have hlow : ∀ e : EdgeIndex, ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ *
      (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω ρ r) e) t|) ≤
      edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (D.b ω ρ r) e) t| := by
    intro e
    have h2 : ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * edgeCoeff e ≤ edgeCoeff (shiftEdge z e) := by
      rw [inv_mul_le_iff₀ hK]
      exact PartE.covK_edgeCoeff_le_shift z e
    calc ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ *
          (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω ρ r) e) t|) =
          (((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * edgeCoeff e) *
            |deriv (fun r => edgeValue (D.b ω ρ r) e) t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h := (hs.mul_left ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹).tsum_le_tsum hlow hs'
  rw [tsum_mul_left, hsum, mul_one] at h
  exact lt_of_lt_of_le (inv_pos.mpr hK) h

/-- A positive lower increment bound sends interior points to interior points. -/
theorem mem_Ioo_of_lower_bound {f : ℝ → ℝ} {L M c t : ℝ}
    (hc : 0 < c) (hb : BijOn f (Icc 0 L) (Icc 0 M)) (h0 : f 0 = 0)
    (hl : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → c * (t - s) ≤ f t - f s)
    (ht : t ∈ Ioo 0 L) : f t ∈ Ioo 0 M := by
  have ht' := Ioo_subset_Icc_self ht
  have hzero : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ht.1.le.trans ht.2.le⟩
  have htop : L ∈ Icc 0 L := ⟨hzero.2, le_rfl⟩
  have hlow := hl 0 hzero t ht' ht.1.le
  have hhigh := hl t ht' L htop ht.2.le
  have htop' := (hb.mapsTo htop).2
  rw [h0] at hlow
  constructor
  · nlinarith only [hlow, mul_pos hc ht.1]
  · nlinarith only [hhigh, htop', mul_pos hc (sub_pos.mpr ht.2)]

/-- Differentiate the coordinate covariance through the continuous local inverse. -/
theorem hasDerivAt_shift_coordinate {D : MarkedVarData} {ω : Config} {ρ : Slope}
    {z : Vertex} {c t : ℝ} (hc : 0 < c)
    (hb : BijOn (rParam (D.lAt ρ) (D.bAt ρ) ω z)
      (Icc 0 (D.L ω ρ)) (Icc 0 (D.L (latticeShift z ω) ρ)))
    (hl : ∀ s ∈ Icc 0 (D.L ω ρ), ∀ v ∈ Icc 0 (D.L ω ρ), s ≤ v →
      c * (v - s) ≤ rParam (D.lAt ρ) (D.bAt ρ) ω z v - rParam (D.lAt ρ) (D.bAt ρ) ω z s)
    (hcov : ∀ v ∈ Icc 0 (D.L ω ρ), ∀ x y,
      D.b (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z v) x y =
        D.b ω ρ v (x + z) (y + z))
    (ha : ∀ v ∈ Icc 0 (D.L ω ρ), Additive (D.b ω ρ v))
    (ht : t ∈ D.goodTimes ω ρ) (x y : Vertex) :
    HasDerivAt (fun v => D.b (latticeShift z ω) ρ v x y)
      (deriv (fun v => D.b ω ρ v (x + z) (y + z)) t * (mShift (D.bAt ρ) ω z t)⁻¹)
      (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
  let f := rParam (D.lAt ρ) (D.bAt ρ) ω z
  let g := Function.invFunOn f (Icc 0 (D.L ω ρ))
  have h0 : f 0 = 0 := by simp [f]
  have hu := mem_Ioo_of_lower_bound hc hb h0 hl ht.1
  have hgu : g (f t) = t := hb.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self ht.1)
  have hgc : ContinuousAt g (f t) := continuousAt_invFunOn_of_lower_bound hc hb hl hu
  have hgd : HasDerivAt g (mShift (D.bAt ρ) ω z t)⁻¹ (f t) := by
    apply HasDerivAt.of_local_left_inverse hgc
    · rw [hgu]
      exact ht.2.2.2 z
    · exact (mShift_pos_of_goodTime ht z).ne'
    · filter_upwards [Icc_mem_nhds hu.1 hu.2] with u huu
      exact hb.surjOn.rightInvOn_invFunOn huu
  have heq : (fun v => D.b (latticeShift z ω) ρ v x y) =ᶠ[𝓝 (f t)]
      (fun v => D.b ω ρ (g v) (x + z) (y + z)) := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with u huu
    have hh := hcov (g u) (hb.surjOn.mapsTo_invFunOn huu) x y
    rw [hb.surjOn.rightInvOn_invFunOn huu] at hh
    exact hh
  have hdf := (differentiableAt_coordinate_of_edges ha ht.1 ht.2.1 (x + z) (y + z)).hasDerivAt
  have hdf' : HasDerivAt (fun v => D.b ω ρ v (x + z) (y + z))
      (deriv (fun v => D.b ω ρ v (x + z) (y + z)) t) (g (f t)) := by
    rw [hgu]
    exact hdf
  exact (hdf'.comp _ hgd).congr_of_eventuallyEq heq

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
