/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAuxRow
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RowMoment
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.DyadicSuccessor
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RetainedSites
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.Bigeo.Core.Paths

/-!
# No retained site at the origin (`measure_isOccupied_eq_zero`, Fatou step)

Part IV, Section 6: the mean bound of `X m` and its divergence at a
retained site contradict Fatou's lemma.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- Almost surely the origin is not a retained site of the row `ℤ • Rot n` with directions in the cell
`U n a b`. -/
theorem noOccSite_ae_not_ret (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)),
        HasBlockBounds ω (q ω o) hq)
    (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (hdc : ∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (hd : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} ∧
        contactArc μ r₁ = {d ω z} ∧ contactArc μ r₂ = {-(d ω z)} ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z (-(k : ℤ))) r₂)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ z s x y, Measurable fun ω => Bf z s ω x y)
    (hBb : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (s : ℤ), IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω))
    (hBc : ∀ᵐ ω ∂P, ∀ (w z : ℤ × ℤ) (s : ℤ), IsOccupied ω (z + w) → (s = 1 ∨ s = -1) →
      ∀ x y, Bf z s (latticeShift w ω) x y = Bf (z + w) s ω (x + w) (y + w))
    (n : ℤ × ℤ) (hn : n ≠ 0) (a b : ℝ) (hab : a < b) :
    ∀ᵐ ω ∂P, ¬ noOccSite_Ret d (noOccSite_rot n) (noOccSite_U n a b) ω 0 := by
  have hUm := noOccSite_measurableSet_U n a b
  have hκm := noOccSite_measurable_kappa n a b
  have hsucc := ae_rowRetained_successor P hP d hdm hdc (noOccSite_rot n) (noOccSite_U n a b) hUm
    (noOccSite_kappa n a b) hκm
    (fun u hu v hv huv => noOccSite_kappa_sep hn hab hu hv huv)
    (noOccSite_Ret d (noOccSite_rot n) (noOccSite_U n a b)) (fun ω i => Iff.rfl)
  have hdir : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z →
      dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} := by
    filter_upwards [hd] with ω h z hz
    obtain ⟨r₁, r₂, h1, h2, -⟩ := h z hz
    exact ⟨h1, h2⟩
  have hqr : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      (fun k : ℕ => q ω z (s * k)) ∈ rays ω z := by
    filter_upwards [hql] with ω h z hz s hs
    obtain ⟨hq0, -, hbi, -⟩ := h z hz
    rcases hs with rfl | rfl
    · have h1 := Bigeo.upperArm_mem_rays hbi
      rw [hq0] at h1
      have e : (fun k : ℕ => q ω z ((1 : ℤ) * k)) = Bigeo.upperArm (q ω z) := by
        funext k; simp
      rw [e]
      exact h1
    · have h1 := Bigeo.lowerArm_mem_rays hbi
      rw [hq0] at h1
      have e : (fun k : ℕ => q ω z ((-1 : ℤ) * k)) = Bigeo.lowerArm (q ω z) := by
        funext k; simp
      rw [e]
      exact h1
  have hmom := fun m => lintegral_rowCharge_le P hP q d hdm hdc hdir hqr Bf hBm hBb hBc n hn
    (noOccSite_rot n) rfl (noOccSite_slope n) (fun w => rfl) (noOccSite_U n a b) hUm
    (fun u hu => hu.2.1) (noOccSite_kappa n a b) hκm
    (fun m u w u' _ _ _ h1 h2 h3 => noOccSite_kappa_cell hab m h1 h2 h3)
    (noOccSite_Ret d (noOccSite_rot n) (noOccSite_U n a b)) (fun ω i => Iff.rfl)
    (noOccSite_X d Bf (noOccSite_rot n) (noOccSite_U n a b) (noOccSite_kappa n a b))
    (fun m ω => rfl) m
  have hXm := fun m => noOccSite_measurable_X d hdm Bf hBm (noOccSite_rot n) (noOccSite_U n a b)
    hUm (noOccSite_kappa n a b) hκm m
  have hT : ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 (noOccSite_rot n) : ℝ) ∂P < ∞ :=
    (integrable_passageTime_of_moment hP.moment 0 (noOccSite_rot n)).lintegral_lt_top
  have hC : 4 * ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 (noOccSite_rot n) : ℝ) ∂P ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) hT.ne
  have hfat : ∫⁻ ω, liminf (fun m => noOccSite_X d Bf (noOccSite_rot n) (noOccSite_U n a b)
      (noOccSite_kappa n a b) m ω) atTop ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 (noOccSite_rot n) : ℝ) ∂P :=
    (lintegral_liminf_le hXm).trans (liminf_le_of_frequently_le' (Frequently.of_forall hmom))
  have hlt : ∀ᵐ ω ∂P, liminf (fun m => noOccSite_X d Bf (noOccSite_rot n) (noOccSite_U n a b)
      (noOccSite_kappa n a b) m ω) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hXm) (ne_top_of_le_ne_top hC hfat)
  filter_upwards [hlt, ae_isShapeConfig P hP hμ, hql, hd, hBb, hsucc] with ω h1 h2 h3 h4 h5 h6
  intro hRet0
  have htend := noOccSite_tendsto_X μ ω h2 q d Bf (noOccSite_rot n) (noOccSite_U n a b)
    (noOccSite_kappa n a b) h3 h4 h5 (fun u hu => noOccSite_not_parallel hn hu) h6.1 h6.2 hRet0
  rw [htend.liminf_eq] at h1
  exact lt_irrefl _ h1


/-- Stationarity along the row: no retained site at `0` gives none at any `i`. -/
theorem noOccSite_ae_not_ret_all (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (d : Config → ℤ × ℤ → Plane)
    (hdc : ∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (τ : ℤ × ℤ) (U : Set Plane) (h0 : ∀ᵐ ω ∂P, ¬ noOccSite_Ret d τ U ω 0) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, ¬ noOccSite_Ret d τ U ω i := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ ω ∂P, ¬ noOccSite_Ret d τ U (latticeShift (i • τ) ω) 0 :=
    (hP.ergodic.1 (i • τ)).quasiMeasurePreserving.ae h0
  filter_upwards [h1, hdc] with ω h1 hdc hRet
  apply h1
  obtain ⟨hocc, hdU, hlater⟩ := hRet
  have hs : ∀ l : ℤ, IsOccupied (latticeShift (i • τ) ω) (l • τ) ↔
      IsOccupied ω ((l + i) • τ) := fun l => by
    rw [(latticeShift_line_iff ω (i • τ)).2.2 (l • τ), ← add_smul]
  have hdd : ∀ l : ℤ, IsOccupied ω ((l + i) • τ) →
      d (latticeShift (i • τ) ω) (l • τ) = d ω ((l + i) • τ) := fun l hl => by
    rw [hdc (i • τ) (l • τ) (by rwa [← add_smul]), ← add_smul]
  have h0i : IsOccupied ω ((0 + i) • τ) := by simpa using hocc
  refine ⟨(hs 0).2 h0i, ?_, ?_⟩
  · rw [hdd 0 h0i]
    simpa using hdU
  · intro l hl hocc'
    rw [hs] at hocc'
    rw [hdd l hocc', hdd 0 h0i]
    simpa using hlater (l + i) (by omega) hocc'

/-- Almost surely a fixed site is not occupied with direction in the cell `U n a b`. -/
theorem noOccSite_ae_not_occupied_cell (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)),
        HasBlockBounds ω (q ω o) hq)
    (hthree : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k))
        (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)),
              ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (hdc : ∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (hd : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} ∧
        contactArc μ r₁ = {d ω z} ∧ contactArc μ r₂ = {-(d ω z)} ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z (-(k : ℤ))) r₂)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ z s x y, Measurable fun ω => Bf z s ω x y)
    (hBb : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (s : ℤ), IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω))
    (hBc : ∀ᵐ ω ∂P, ∀ (w z : ℤ × ℤ) (s : ℤ), IsOccupied ω (z + w) → (s = 1 ∨ s = -1) →
      ∀ x y, Bf z s (latticeShift w ω) x y = Bf (z + w) s ω (x + w) (y + w))
    (o n : ℤ × ℤ) (hn : n ≠ 0) (a b : ℝ) (hab : a < b) :
    ∀ᵐ ω ∂P, ¬ (IsOccupied ω o ∧ d ω o ∈ noOccSite_U n a b) := by
  have h0 := noOccSite_ae_not_ret P hP μ hμ q hql d hdm hdc hd Bf hBm hBb hBc n hn a b hab
  have hall := noOccSite_ae_not_ret_all P hP d hdc (noOccSite_rot n) (noOccSite_U n a b) h0
  have hlast := ae_exists_lastOccupied_of_direction P hP μ q hql hthree d hd (noOccSite_rot n)
  have hrow : ∀ᵐ ω ∂P, ¬ (IsOccupied ω 0 ∧ d ω 0 ∈ noOccSite_U n a b) := by
    filter_upwards [hall, hlast] with ω h1 h2 ⟨hocc, hdU⟩
    have hocc' : IsOccupied ω ((0 : ℤ) • noOccSite_rot n) := by simpa using hocc
    have hdU' : d ω ((0 : ℤ) • noOccSite_rot n) ∈ noOccSite_U n a b := by simpa using hdU
    obtain ⟨j, -, hjocc, hjd, hjlast⟩ := h2 0 hocc' (by
      rintro ⟨c, hc⟩
      exact noOccSite_not_parallel hn hdU' ⟨c, hc⟩)
    exact h1 j ⟨hjocc, by rw [hjd]; exact hdU', fun l hl ho => by rw [hjd]; exact hjlast l hl ho⟩
  have hshift : ∀ᵐ ω ∂P, ¬ (IsOccupied (latticeShift o ω) 0 ∧
      d (latticeShift o ω) 0 ∈ noOccSite_U n a b) := (hP.ergodic.1 o).quasiMeasurePreserving.ae hrow
  filter_upwards [hshift, hdc] with ω h1 h2 ⟨hocc, hdU⟩
  apply h1
  have hocc' : IsOccupied ω (0 + o) := by simpa using hocc
  refine ⟨(latticeShift_line_iff ω o).2.2 0 |>.2 hocc', ?_⟩
  rw [h2 o 0 hocc', zero_add]
  exact hdU

end AhlbergHoffman.A2.EndBoundary
