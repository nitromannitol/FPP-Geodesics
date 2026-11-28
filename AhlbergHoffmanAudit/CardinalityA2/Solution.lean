/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.CardinalityA2.SolutionDefs
public import AhlbergHoffman.A2.Extension.Surface.CardRaysConstant
public import AhlbergHoffman.A2.Extension.Surface.GapEndIntervalsEmpty
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Release.ShapeLimit

/-!
# Solution: the number of geodesic rays under A2

The theorems of the CardinalityA2 challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage times,
geodesics, rays, Busemann functions, the shifts and symmetries, the time constant, the clauses of
A2, coalescing and canonical families, the slope set, the counterclockwise orders, the components
of `𝒮 \ D` and the orders of ends coincide with the library's (`AhlbergHoffman.grid`,
`AhlbergHoffman.A2.latticeShift`, `AhlbergHoffman.A2.AssumptionA2`, `AhlbergHoffman.A2.slopeSet`,
`AhlbergHoffman.A2.IsGap`, `AhlbergHoffman.A2.EndsCCW`, ...), by definition or, for rays, by
induction along the path.

* The two theorems are the library's `AhlbergHoffman.A2.exists_card_rays_eq` and
  `AhlbergHoffman.A2.gap_end_intervals_empty`, after the identification of the definitions.
* Under A2 the library's shape norm `μ` (`AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2`)
  equals the time constant on `ℤ²`. Since `μ(v) ≤ C |v|` (`AhlbergHoffman.Convex.exists_le_mul_norm`)
  and `|⌊n x⌋ − n x| ≤ 2` (`AhlbergHoffman.Release.norm_toPlane_floorPt_sub_le`),
  `|μ(⌊n x⌋) / n − μ(x)| ≤ 2 C / n`, so `shapeNorm P = μ`; this gives the four companions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA2

namespace Bridge

/-- The walks along a path agree with the library's. -/
theorem raySegment_eq (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ n : ℕ, raySegment g hg i n = AhlbergHoffman.raySegment g hg i n
  | 0 => rfl
  | n + 1 => by
    show (raySegment g hg i n).concat (hg (i + n)) =
      (AhlbergHoffman.raySegment g hg i n).concat (hg (i + n))
    rw [raySegment_eq g hg i n]
    rfl

/-- Geodesic rays are the library's. -/
theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) : IsRay ω g ↔ AhlbergHoffman.IsRay ω g :=
  exists_congr fun hg ↦ forall₂_congr fun i n ↦ by
    rw [raySegment_eq]
    exact Iff.rfl

/-- The sets of geodesic rays are the library's. -/
theorem rays_eq : (rays : Config → ℤ × ℤ → Set (ℕ → ℤ × ℤ)) = AhlbergHoffman.rays :=
  funext₂ fun ω _ ↦ Set.ext fun g ↦ and_congr Iff.rfl (isRay_iff ω g)

/-- The shifts are the library's. -/
theorem latticeShift_eq : latticeShift = AhlbergHoffman.A2.latticeShift := rfl

/-- The configuration maps of the quarter turn and the reflection are the library's. -/
theorem rotateConfig_eq : rotateConfig = AhlbergHoffman.A2.rotateConfig := rfl

theorem reflectConfig_eq : reflectConfig = AhlbergHoffman.A2.reflectConfig := rfl

/-- Assumption A2 is the library's. -/
theorem assumptionA2 {P : Measure Config} (hP : AssumptionA2 P) :
    AhlbergHoffman.A2.AssumptionA2 P :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2⟩

/-- The slope set is the library's. -/
theorem slopeSet_eq (P : Measure Config) : slopeSet P = AhlbergHoffman.A2.slopeSet P := by
  ext r
  simp only [slopeSet, AhlbergHoffman.A2.slopeSet, IsCanonicalFamily,
    AhlbergHoffman.A2.IsCanonicalFamily, IsCoalescingFamily, AhlbergHoffman.A2.IsCoalescingFamily,
    rays_eq]
  rfl

/-- The coalescing families are the library's. -/
theorem isCoalescingFamily_eq :
    (IsCoalescingFamily : Measure Config → (Config → ℤ × ℤ → ℕ → ℤ × ℤ) → Prop) =
      AhlbergHoffman.A2.IsCoalescingFamily := by
  funext P G
  simp only [IsCoalescingFamily, AhlbergHoffman.A2.IsCoalescingFamily, rays_eq]
  rfl

/-- The canonical families are the library's. -/
theorem isCanonicalFamily_eq :
    (IsCanonicalFamily : Measure Config → (Config → ℤ × ℤ → ℕ → ℤ × ℤ) → (Plane →L[ℝ] ℝ) → Prop) =
      AhlbergHoffman.A2.IsCanonicalFamily := by
  funext P G r
  simp only [IsCanonicalFamily, AhlbergHoffman.A2.IsCanonicalFamily, isCoalescingFamily_eq]
  rfl

/-- The components of the complement of the slope set are the library's. -/
theorem isGap_eq : IsGap = AhlbergHoffman.A2.IsGap := rfl

/-- The orders of ends are the library's. -/
theorem endsCCW_eq : EndsCCW = AhlbergHoffman.A2.EndsCCW := rfl

/-- Under A2, `shapeNorm P` is the library's shape norm `μ`, which extends the time constant and is
the limit of `μ(⌊n x⌋) / n`. -/
theorem exists_shapeNorm {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ μ : AhlbergHoffman.PlaneNorm, AhlbergHoffman.IsShapeNorm P μ ∧
      (∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z) ∧
      (∀ x : Plane, Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
        (𝓝 (μ.1 x))) ∧
      shapeNorm P = ⇑μ.1 := by
  obtain ⟨μ, hμ, hagree, -⟩ :=
    @AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2 P ‹_› (assumptionA2 hP)
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  have hlim : ∀ x : Plane, Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n)
      atTop (𝓝 (μ.1 x)) := by
    intro x
    have hbound : ∀ n : ℕ, 0 < n →
        |timeConstant P (floorPt ((n : ℝ) • x)) / n - μ.1 x| ≤ 2 * C / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : timeConstant P (floorPt ((n : ℝ) • x)) =
          μ.1 (toPlane (floorPt ((n : ℝ) • x))) := (hagree _).symm
      have h2 : μ.1 ((n : ℝ) • x) = n * μ.1 x := by
        rw [map_smul_eq_mul, Real.norm_natCast]
      have h3 : |μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)| ≤ 2 * C := by
        calc |μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)|
            ≤ μ.1 (toPlane (floorPt ((n : ℝ) • x)) - (n : ℝ) • x) := abs_sub_map_le_sub μ.1 _ _
          _ ≤ C * ‖toPlane (floorPt ((n : ℝ) • x)) - (n : ℝ) • x‖ := hC _
          _ ≤ C * 2 := mul_le_mul_of_nonneg_left
              (AhlbergHoffman.Release.norm_toPlane_floorPt_sub_le ((n : ℝ) • x)) hC0
          _ = 2 * C := mul_comm _ _
      have h4 : timeConstant P (floorPt ((n : ℝ) • x)) / n - μ.1 x =
          (μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)) / n := by
        rw [h1, h2]
        field_simp
      rw [h4, abs_div, abs_of_pos hn']
      exact div_le_div_of_nonneg_right h3 hn'.le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
    exact (eventually_gt_atTop 0).mono fun n hn => by
      rw [Real.norm_eq_abs]
      exact hbound n hn
  exact ⟨μ, hμ, hagree, hlim, funext fun x => (hlim x).limUnder_eq⟩

end Bridge

/-! ## The theorems -/

/-- **Theorem 2.4 of Ahlberg and Hoffman under A2.** Under A2 there is a deterministic
cardinal `κ`, a positive multiple of `4`, `ℵ₀` or `2^ℵ₀`, such that almost surely every vertex has
exactly `κ` geodesic rays. Moreover `κ = 2^ℵ₀` if `D` is uncountable; and if `D` is countable, then
for canonical families `G_a, G_b` at the endpoints of the components `J = (a, b)` of `𝒮 \ D`,
`κ = |D|` when almost surely every end interval `𝒪_J` is empty at every root, and `κ` is `ℵ₀` or
`2^ℵ₀` otherwise. -/
theorem exists_card_rays_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ κ : Cardinal,
      ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧
        (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) ∧
        (¬ (slopeSet P).Countable → κ = Cardinal.continuum) ∧
        ((slopeSet P).Countable →
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
              IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
            ((∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.mk (slopeSet P)) ∧
            (¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum)) := by
  rw [Bridge.slopeSet_eq, Bridge.isCanonicalFamily_eq, Bridge.isGap_eq, Bridge.endsCCW_eq,
    Bridge.rays_eq]
  exact @AhlbergHoffman.A2.exists_card_rays_eq P ‹_› (Bridge.assumptionA2 hP)

/-- **Every end interval is empty.** Under A2, for
canonical families `G_a, G_b` at the endpoints of every component `J = (a, b)` of `𝒮 \ D`, almost
surely no geodesic ray from any root `x` has its end strictly counterclockwise between those of
`G_a(x)` and `G_b(x)`. -/
theorem gap_end_intervals_empty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x) := by
  revert hG
  rw [Bridge.slopeSet_eq, Bridge.isCanonicalFamily_eq, Bridge.isGap_eq, Bridge.endsCCW_eq,
    Bridge.rays_eq]
  exact fun hG => @AhlbergHoffman.A2.gap_end_intervals_empty P ‹_› (Bridge.assumptionA2 hP) G hG

/-! ## Companions -/

/-- Under A2, the limit defining `shapeNorm P x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_timeConstant_floorPt_div (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : Plane) :
    Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
      (𝓝 (shapeNorm P x)) := by
  obtain ⟨μ, -, -, hlim, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hlim x

/-- Under A2, the shape norm extends the time constant. -/
theorem shapeNorm_toPlane (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (z : ℤ × ℤ) : shapeNorm P (toPlane z) = timeConstant P z := by
  obtain ⟨μ, -, hagree, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hagree z

/-- Under A2, the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at `0`. -/
theorem shapeNorm_isNorm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm P x) ∧ ∀ x, ν x = 0 → x = 0 := by
  obtain ⟨μ, -, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  exact ⟨μ.1, fun x => (congrFun heq x).symm, μ.2⟩

/-- **The shape theorem** under A2, from the library. -/
theorem shape_theorem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm P (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hμ

end AhlbergHoffmanA2
