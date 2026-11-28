/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.MassTransport
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RowMomentAuxGeometry

/-!
# The mean charge of a retained row site is at most `4 E T(0, τ)`
Part IV, Section 6 (X_d(i), the charge of the links, "Moving these nonnegative charges to their starting sites gives by stationarity and Tonelli E X_d(0) <= 4 E T(0, tau)").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The mean charge of a retained row site is at most `4 E T(0, τ)`** (Part IV, Section 6). Let `d` be a Borel, almost surely covariant direction field, `Bf z s ω` Borel, almost surely
covariant Busemann functions of the arms `s = ±1` of the line at `z`, and `κ m` Borel cell indices of depth `m`
that are slope intervals of the half circle `{⟨n, u⟩ > 0}` (`U` a set of directions in it). Call `iτ` retained as in
`ae_rowRetained_successor`, `τ = Rot n`, and let `X m ω` be, at a retained site `0`, the total variation of the Busemann
differences of the two lines of the pair `(0, j)` over the links `t = 0, …, j - 1`, where `j` is the next retained site of
the same cell of depth `m`. Then `E X m ≤ 4 E T(0, τ)`. -/
theorem lintegral_rowCharge_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (hdc : ∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (hdir : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z →
      dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)})
    (hqr : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      (fun k : ℕ => q ω z (s * k)) ∈ rays ω z)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ z s x y, Measurable fun ω => Bf z s ω x y)
    (hBb : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (s : ℤ), IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω))
    (hBc : ∀ᵐ ω ∂P, ∀ (w z : ℤ × ℤ) (s : ℤ), IsOccupied ω (z + w) → (s = 1 ∨ s = -1) →
      ∀ x y, Bf z s (latticeShift w ω) x y = Bf (z + w) s ω (x + w) (y + w))
    (n : ℤ × ℤ) (hn : n ≠ 0) (τ : ℤ × ℤ) (hτ : τ = (-n.2, n.1))
    (σ : Plane → ℝ) (hσ : ∀ w, σ w = inner ℝ (toPlane τ) w / inner ℝ (toPlane n) w)
    (U : Set Plane) (hUm : MeasurableSet U) (hU : ∀ u ∈ U, 0 < inner ℝ (toPlane n) u)
    (κ : ℕ → Plane → ℕ) (hκm : ∀ m, Measurable (κ m))
    (hκcell : ∀ (m : ℕ) (u w u' : Plane), u ∈ U → w ∈ U → u' ∈ U → σ u ≤ σ w → σ w ≤ σ u' →
      κ m u = κ m u' → κ m w = κ m u)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ))
    (X : ℕ → Config → ℝ≥0∞)
    (hX : ∀ m ω, X m ω = ∑' j : ℤ,
      {j : ℤ | Ret ω 0 ∧ Ret ω j ∧ 0 < j ∧ κ m (d ω (j • τ)) = κ m (d ω ((0 : ℤ) • τ)) ∧
          ∀ l : ℤ, 0 < l → l < j → Ret ω l → κ m (d ω (l • τ)) ≠ κ m (d ω ((0 : ℤ) • τ))}.indicator
        (fun j => ∑ t ∈ Finset.Ico (0 : ℤ) j, ENNReal.ofReal
          (|Bf (j • τ) 1 ω (t • τ) ((t + 1) • τ) - Bf ((0 : ℤ) • τ) 1 ω (t • τ) ((t + 1) • τ)| +
            |Bf (j • τ) (-1) ω (t • τ) ((t + 1) • τ) - Bf ((0 : ℤ) • τ) (-1) ω (t • τ) ((t + 1) • τ)|)) j)
    (m : ℕ) :
    ∫⁻ ω, X m ω ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 τ : ℝ) ∂P := by
  classical
  let D : Config → ℤ → ℕ := fun ω i => κ m (d ω (i • τ))
  let V : Config → ℤ → ℤ → ℤ → ℝ≥0∞ := fun ω i j t => ENNReal.ofReal
    (|Bf (j • τ) 1 ω (t • τ) ((t + 1) • τ) - Bf (i • τ) 1 ω (t • τ) ((t + 1) • τ)| +
    |Bf (j • τ) (-1) ω (t • τ) ((t + 1) • τ) - Bf (i • τ) (-1) ω (t • τ) ((t + 1) • τ)|)
  let f : Config → ℤ → ℤ → ℝ≥0∞ := fun ω i t => ∑' j, rowMoment_charge Ret D V ω i j t
  have hR := rowMoment_measurable_retained d hdm τ U hUm Ret hRet
  have hD : ∀ i, Measurable fun ω => D ω i := fun i => (hκm m).comp (hdm (i • τ))
  have hV : ∀ i j t, Measurable fun ω => V ω i j t := by
    intro i j t
    exact Measurable.ennreal_ofReal
      ((continuous_abs.measurable.comp ((hBm _ _ _ _).sub (hBm _ _ _ _))).add
        (continuous_abs.measurable.comp ((hBm _ _ _ _).sub (hBm _ _ _ _))))
  have hf : ∀ i t, Measurable fun ω => f ω i t := by
    intro i t
    exact Measurable.tsum (fun j => rowMoment_measurable_charge Ret D V hR hD hV i j t)
  have hcov : ∀ k i t, ∀ᵐ ω ∂P,
      f (latticeShift (k • τ) ω) i t = f ω (i + k) (t + k) := by
    intro k i t
    filter_upwards [hdc, hBc] with ω hdc' hBc'
    have hRc := rowMoment_retained_cov d τ U Ret hRet ω hdc' k
    have hDc : ∀ i, Ret ω (i + k) → D (latticeShift (k • τ) ω) i = D ω (i + k) := by
      intro i hi
      have ho := ((hRet ω (i + k)).1 hi).1
      have he := hdc' (k • τ) (i • τ) (by simpa only [add_zsmul] using ho)
      simpa only [D, add_zsmul] using congrArg (κ m) he
    have hVc : ∀ i j t, rowMoment_pair Ret D ω (i + k) (j + k) →
        V (latticeShift (k • τ) ω) i j t = V ω (i + k) (j + k) (t + k) := by
      intro i j t hp
      have hi := ((hRet ω _).1 hp.1).1
      have hj := ((hRet ω _).1 hp.2.1).1
      have hb (a : ℤ) (ha : IsOccupied ω ((a + k) • τ)) (s : ℤ)
          (hs : s = 1 ∨ s = -1) :
          Bf (a • τ) s (latticeShift (k • τ) ω) (t • τ) ((t + 1) • τ) =
          Bf ((a + k) • τ) s ω ((t + k) • τ) ((t + k + 1) • τ) := by
        have he := hBc' (k • τ) (a • τ) s (by simpa only [add_zsmul] using ha) hs
          (t • τ) ((t + 1) • τ)
        simpa only [add_zsmul, add_assoc, add_comm, add_left_comm] using he
      dsimp only [V]
      rw [hb i hi 1 (Or.inl rfl), hb j hj 1 (Or.inl rfl),
        hb i hi (-1) (Or.inr rfl), hb j hj (-1) (Or.inr rfl)]
    change (∑' j, rowMoment_charge Ret D V (latticeShift (k • τ) ω) i j t) =
      ∑' j, rowMoment_charge Ret D V ω (i + k) j (t + k)
    rw [← (Equiv.addRight k).tsum_eq
      (fun j => rowMoment_charge Ret D V ω (i + k) j (t + k))]
    apply tsum_congr
    intro j
    exact rowMoment_charge_cov Ret D V ω (latticeShift (k • τ) ω) k hRc hDc hVc i j t
  have hmass := rowMoment_massTransport P (fun k => latticeShift (k • τ))
    (fun k => hP.ergodic.1 (k • τ)) f hf hcov
  have hOut : ∀ ω, X m ω = ∑' t, f ω 0 t := by
    intro ω
    rw [hX]
    dsimp only [f]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro j
    exact (rowMoment_tsum_charge Ret D V ω 0 j).symm
  have hIn : ∀ᵐ ω ∂P, ∑' i, f ω i 0 ≤
      4 * ENNReal.ofReal (passageTime ω 0 τ : ℝ) := by
    filter_upwards [ae_isMetricConfig P hP, hdir, hqr, hBb] with ω hω hd hq hB
    dsimp only [f]
    rw [← ENNReal.tsum_prod]
    have hb := rowMoment_incoming_le ω hω q d hd hq Bf hB n hn τ hτ σ hσ U hU
      (κ m) (hκcell m) Ret hRet
    simpa only [V, D, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] using hb
  calc
    ∫⁻ ω, X m ω ∂P = ∫⁻ ω, ∑' t, f ω 0 t ∂P := by simp_rw [hOut]
    _ = ∫⁻ ω, ∑' i, f ω i 0 ∂P := hmass
    _ ≤ ∫⁻ ω, 4 * ENNReal.ofReal (passageTime ω 0 τ : ℝ) ∂P := lintegral_mono_ae hIn
    _ = 4 * ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 τ : ℝ) ∂P :=
      lintegral_const_mul' _ _ (by norm_num)

end AhlbergHoffman.A2.EndBoundary
