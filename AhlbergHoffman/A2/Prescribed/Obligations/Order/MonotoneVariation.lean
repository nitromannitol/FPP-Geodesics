/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.CyclicOrder
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.PartA.MonotoneConvergenceAuxOrder
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneVariationAuxChart

/-!
# Summable variation along a monotone sequence of extreme slopes
Part III, Section 4.3 (subsec:means: "lem:quad puts each finite initial list of the H_i in this order or its reversal; consequently sum_i |B_{H_{i+1}} - B_{H_i}| <= 4 T(x, y) by eq:variation"); for arbitrary monotone sequences, remove repeats.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Summable variation along a monotone sequence of extreme slopes** (Part III, Section 4.3). Let `s n` be extreme slopes moving monotonically in the dual circle towards `r`, and `Gs n`
canonical families of slope `s n` that agree almost surely whenever their slopes agree. Then, almost surely, for every choice of
Busemann functions `Bs n` of the rays `Gs n ω 0`, at every pair `(x, y)` the differences `Bs (n + 1) x y - Bs n x y`
are absolutely summable with total at most `4 T(x, y)`. -/
theorem ae_summable_busemann_diff_of_monotone (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (s : ℕ → Plane →L[ℝ] ℝ)
    (r : Plane →L[ℝ] ℝ) (hs : ∀ n, s n ∈ extremeSlopes μ) (hr : r ∈ extremeSlopes μ)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n))
    (hrep : ∀ n m : ℕ, s n = s m → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Gs n ω x = Gs m ω x) :
    ∀ᵐ ω ∂P, ∀ Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ, (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) →
      ∀ x y : ℤ × ℤ, Summable (fun n => |Bs (n + 1) x y - Bs n x y|) ∧
        ∑' n, |Bs (n + 1) x y - Bs n x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  have hsup : ∀ n, IsSupporting μ (s n) := fun n => isSupporting_of_mem_extremeSlopes μ _ (hs n)
  have hrsup : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  obtain ⟨f, hfm, hfinj, hfccw⟩ :=
    AhlbergHoffman.A2.PartA.exists_monotone_slope_chart hsup hrsup hmono
  -- one representative index for each slope
  let ι : (Plane →L[ℝ] ℝ) → ℕ := fun q => if h : ∃ n, s n = q then Nat.find h else 0
  have hι : ∀ n, s (ι (s n)) = s n := by
    intro n
    have h : ∃ k, s k = s n := ⟨n, rfl⟩
    simp only [ι, h, ↓reduceDIte]
    exact Nat.find_spec h
  let G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun q => Gs (ι q)
  have hG : ∀ q ∈ Set.range s, IsCanonicalFamily P (G q) q := by
    rintro q ⟨n, rfl⟩
    have h := hGs (ι (s n))
    rwa [hι n] at h
  have hcyc := cyclic_order_extreme P hP μ hμ (Set.range s) (Set.countable_range s)
    (by rintro _ ⟨n, rfl⟩; exact hs n) G hG
  have hrep' : ∀ᵐ ω ∂P, ∀ n m : ℕ, s n = s m → ∀ x : ℤ × ℤ, Gs n ω x = Gs m ω x := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases h : s n = s m
    · filter_upwards [hrep n m h] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  have hrays : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x : ℤ × ℤ, Gs n ω x ∈ rays ω x :=
    ae_all_iff.2 fun n => (hGs n).1.2.1
  filter_upwards [ae_isMetricConfig P hP, hcyc, hrep', hrays] with ω hω hc hr' hray Bs hBs x y
  have hGeq : ∀ n, G (s n) ω = Gs n ω := by
    intro n
    funext z
    exact hr' (ι (s n)) n (hι n) z
  have hg : ∀ n, Gs n ω 0 ∈ rays ω (Gs n ω 0 0) := by
    intro n
    have h := hray n 0
    rwa [h.1]
  have hsame : ∀ i j, f i = f j → Bs i = Bs j := by
    intro i j hij
    have hsij : s i = s j := hfinj i j hij
    have hGij : Gs i ω 0 = Gs j ω 0 := hr' i j hsij 0
    refine R418.isBusemann_unique (hBs i) ?_
    rw [hGij]
    exact hBs j
  have hccw : ∀ i j l, f i < f j → f j < f l → EndsCCW (Gs i ω 0) (Gs j ω 0) (Gs l ω 0) := by
    intro i j l hij hjl
    have h := (hc 0 (s i) ⟨i, rfl⟩ (s j) ⟨j, rfl⟩ (s l) ⟨l, rfl⟩).2 (hfccw i j l hij hjl)
    simpa only [hGeq] using h
  have hpartial : ∀ N : ℕ, ∑ i ∈ Finset.range N, |Bs (i + 1) x y - Bs i x y| ≤
      4 * (passageTime ω x y : ℝ) := fun N =>
    monotoneVariation_partial_sum_le hω hg hBs hfm hsame hccw x y N
  have hnn : ∀ n, 0 ≤ |Bs (n + 1) x y - Bs n x y| := fun n => abs_nonneg _
  exact ⟨summable_of_sum_range_le hnn hpartial, Real.tsum_le_of_sum_range_le hnn hpartial⟩

end AhlbergHoffman.A2.Prescribed
