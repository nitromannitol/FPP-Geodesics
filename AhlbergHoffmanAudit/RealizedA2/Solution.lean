/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.RealizedA2.SolutionDefs
public import AhlbergHoffman.A2.Extension.Surface.RealizedSlopesEqSlopeSet
public import AhlbergHoffman.A2.Surface.Main.RealizedSlopes
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
public import AhlbergHoffman.A2.Surface.Main.SlopeSetSupports
public import AhlbergHoffman.A2.Surface.Main.SlopeBijection
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Release.ShapeLimit

/-!
# Solution: the realized Busemann slopes under A2

The theorems of the RealizedA2 challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage times,
geodesics, rays, directions, Busemann functions, supporting and tangent functionals, contact arcs,
the shifts and symmetries, the time constant, the clauses of A2, coalescing and canonical families,
the slope set and the counterclockwise orders coincide with the library's, by definition or, for
rays, by induction along the path.

* Under A2 the library's shape norm `μ` (`AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2`)
  equals the time constant on `ℤ²`. Since `μ(v) ≤ C |v|` (`AhlbergHoffman.Convex.exists_le_mul_norm`)
  and `|⌊n x⌋ − n x| ≤ 2` (`AhlbergHoffman.Release.norm_toPlane_floorPt_sub_le`),
  `|μ(⌊n x⌋) / n − μ(x)| ≤ 2 C / n`, so `shapeNorm P = μ`.

With these, each theorem is the corresponding theorem of the library for the norm `μ`.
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

/-- Environmental coalescing families are the library's. -/
theorem isCoalescingFamily_eq :
    (IsCoalescingFamily : Measure Config → (Config → ℤ × ℤ → ℕ → ℤ × ℤ) → Prop) =
      AhlbergHoffman.A2.IsCoalescingFamily := by
  funext P G
  simp only [IsCoalescingFamily, AhlbergHoffman.A2.IsCoalescingFamily, rays_eq]
  rfl

/-- Canonical families are the library's. -/
theorem isCanonicalFamily_eq :
    (IsCanonicalFamily : Measure Config → (Config → ℤ × ℤ → ℕ → ℤ × ℤ) → (Plane →L[ℝ] ℝ) → Prop) =
      AhlbergHoffman.A2.IsCanonicalFamily := by
  funext P G r
  simp only [IsCanonicalFamily, AhlbergHoffman.A2.IsCanonicalFamily, isCoalescingFamily_eq]
  rfl

/-- The counterclockwise order of functionals is the library's. -/
theorem slopeCCW_eq :
    (SlopeCCW : (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) → Prop) =
      AhlbergHoffman.A2.SlopeCCW := rfl

/-- The components of the complement of a set of slopes are the library's. -/
theorem isGap_eq :
    (IsGap : Set (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) → (Plane →L[ℝ] ℝ) → Prop) =
      AhlbergHoffman.A2.IsGap := rfl

/-- The counterclockwise order of ends is the library's. -/
theorem endsCCW_eq :
    (EndsCCW : (ℕ → ℤ × ℤ) → (ℕ → ℤ × ℤ) → (ℕ → ℤ × ℤ) → Prop) = AhlbergHoffman.A2.EndsCCW := rfl

/-- The quarter turn of the plane is the library's. -/
theorem planeRot_eq : planeRot = AhlbergHoffman.A2.planeRot := rfl

/-- The reflection of the plane is the library's. -/
theorem planeRefl_eq : planeRefl = AhlbergHoffman.A2.planeRefl := rfl

/-- The direction set of a path is the library's. -/
theorem dir_eq : dir = AhlbergHoffman.dir := rfl

/-- Supporting functionals of a norm are the library's. -/
theorem isSupporting_eq (μ : AhlbergHoffman.PlaneNorm) :
    IsSupporting ⇑μ.1 = AhlbergHoffman.IsSupporting μ := rfl

/-- Tangent functionals of a norm are the library's. -/
theorem isTangent_eq (μ : AhlbergHoffman.PlaneNorm) :
    IsTangent ⇑μ.1 = AhlbergHoffman.IsTangent μ := rfl

/-- The contact arc of a norm is the library's. -/
theorem contactArc_eq (μ : AhlbergHoffman.PlaneNorm) :
    contactArc ⇑μ.1 = AhlbergHoffman.contactArc μ := rfl

end Bridge

/-! ## The theorems -/

/-- **`C = D`, the core of Theorem 2.6 of Ahlberg and Hoffman under A2.** Under A2,
almost surely, at every root `x`, the slopes of the Busemann-linear geodesic rays from `x` form
exactly the slope set `D`; and for canonical families `G_a, G_b` at the endpoints of the components
`J = (a, b)` of `𝒮 \ D`, almost surely no geodesic ray from any root `x` whose end lies strictly
counterclockwise between those of `G_a(x)` and `G_b(x)` (a ray of `𝒪_J`) is Busemann-linear. -/
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r := by
  rw [Bridge.rays_eq, Bridge.slopeSet_eq, Bridge.isCanonicalFamily_eq, Bridge.isGap_eq,
    Bridge.endsCCW_eq]
  exact @AhlbergHoffman.A2.realized_slopes_eq_slopeSet P ‹_› (Bridge.assumptionA2 hP)

/-- **Realized slopes.** Under A2 there is a deterministic
compact set `C` with `D ⊆ C ⊆ 𝒮` such that almost surely the slopes of the Busemann-linear rays
from every root form `C`; for each component `J = (a, b)` of `𝒮 \ D`, either no ray of `𝒪_J` is
Busemann-linear or all of them are linear to one deterministic `r_J` strictly between `a` and `b`;
each point of `C \ D` lies in a component `J`, is the only point of `C` there, and is isolated in
`C`; and for every canonical family `G` with slope `r`, almost surely, at every root `x`, `G(x)` is
Busemann-linear to `r` and is the only geodesic ray from `x` that is. -/
theorem realized_slopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting (shapeNorm P) r} ∧
      IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
        ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting (shapeNorm P) rJ ∧ SlopeCCW a rJ b ∧
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
            ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
              BusemannLinearTo ω g rJ) ∧
      (∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r) ∧
      ∀ (r : Plane →L[ℝ] ℝ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G ω x) r ∧
          ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = G ω x := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq, Bridge.rays_eq, Bridge.slopeSet_eq, Bridge.isCanonicalFamily_eq, Bridge.isGap_eq,
    Bridge.endsCCW_eq, Bridge.slopeCCW_eq, Bridge.isSupporting_eq]
  exact @AhlbergHoffman.A2.realized_slopes P ‹_› (Bridge.assumptionA2 hP) μ hμ

/-- **Fixed-slope uniqueness.** Under A2, for a countable set
`S` of slopes with canonical families `G_r` (`r ∈ S`), almost surely every geodesic ray `g` from
any root `v` that is Busemann-linear to some `r ∈ S` is `G_r(v)`. -/
theorem fixed_slope_uniqueness (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v := by
  rw [Bridge.rays_eq]
  rw [Bridge.isCanonicalFamily_eq] at hG
  exact @AhlbergHoffman.A2.fixed_slope_uniqueness P ‹_› (Bridge.assumptionA2 hP) S hS G hG

/-- **The slope set is compact and symmetric.**
Under A2, the slope set `D` consists of supporting functionals, is compact, and is invariant under
the quarter turn and the reflection of the plane. -/
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    slopeSet P ⊆ {r | IsSupporting (shapeNorm P) r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq, Bridge.slopeSet_eq, Bridge.isSupporting_eq, Bridge.planeRot_eq, Bridge.planeRefl_eq]
  exact @AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric P ‹_› (Bridge.assumptionA2 hP) μ hμ

/-- **Tangent functionals and corners.** Under A2, `D`
contains every tangent functional and, for every `p` with `μ(p) = 1`, both endpoints (the extreme
points) of the segment `I_p = {r ∈ 𝒮 : r(p) = 1}`; and every component `J = (a, b)` of `𝒮 \ D`
lies in the interior of `I_{p_J}` for a corner `p_J` (a boundary point with more than one supporting
functional). -/
theorem slopeSet_supports_and_gaps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ ρ : Plane →L[ℝ] ℝ, IsTangent (shapeNorm P) ρ → ρ ∈ slopeSet P) ∧
    (∀ p : Plane, shapeNorm P p = 1 →
      {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.extremePoints ℝ ⊆
        slopeSet P) ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∃ p : Plane, shapeNorm P p = 1 ∧
      {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting (shapeNorm P) r → SlopeCCW a r b →
        r ∈ {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1} \
          {s : Plane →L[ℝ] ℝ | IsSupporting (shapeNorm P) s ∧ s p = 1}.extremePoints ℝ := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq, Bridge.slopeSet_eq, Bridge.isSupporting_eq, Bridge.isTangent_eq, Bridge.isGap_eq,
    Bridge.slopeCCW_eq]
  exact @AhlbergHoffman.A2.slopeSet_supports_and_gaps P ‹_› (Bridge.assumptionA2 hP) μ hμ

/-- **Coalescing families and their slopes.** Under A2,
every environmental coalescing family has an asymptotic slope; two families with the same slope
agree almost surely at every root; and every family `G` with slope `r` has, almost surely,
directions in the contact arc of `r` and finitely many ancestors at every vertex, and a
deterministic common direction set, a nonempty compact connected subset of the contact arc. -/
theorem coalescingFamily_slope_bijection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingFamily P G →
      ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r) ∧
    (∀ (G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      IsCanonicalFamily P H r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x) ∧
    ∀ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc (shapeNorm P) r) ∧
      (∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, {x : ℤ × ℤ | ∃ k : ℕ, G ω x k = y}.Finite) ∧
      ∃ K ⊆ contactArc (shapeNorm P) r, IsCompact K ∧ IsConnected K ∧
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq, Bridge.isCoalescingFamily_eq, Bridge.isCanonicalFamily_eq, Bridge.dir_eq,
    Bridge.contactArc_eq]
  exact @AhlbergHoffman.A2.coalescingFamily_slope_bijection P ‹_› (Bridge.assumptionA2 hP) μ hμ

/-! ## Companions: the explicit formula is the paper's shape norm -/

/-- Under A2, the limit defining `shapeNorm P x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_timeConstant_floorPt_div (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : Plane) :
    Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
      (𝓝 (shapeNorm P x)) := by
  obtain ⟨μ, -, -, hlim, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hlim x

/-- Under A2, the shape norm extends the time constant: `μ(z) = inf_{n ≥ 1} E T(0, n z) / n` for
`z ∈ ℤ²`. -/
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

/-- **The shape theorem** under A2: almost surely `|T(0, z) − μ(z)| / |z| → 0` as `|z| → ∞`,
for the shape norm `μ`. -/
theorem shape_theorem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm P (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hμ

end AhlbergHoffmanA2
